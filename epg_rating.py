#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
epg_rating.py — добавляет рейтинги Кинопоиска / IMDb к названиям фильмов в EPG (XMLTV).

Как работает:
  1. Распаковывает epg.xml.gz (если входной файл уже .xml — обрабатывает его напрямую).
  2. Читает playlist.m3u8 и сохраняет в локальную БД (SQLite) номера каналов из группы «Кино».
     Номер канала — число из URL потока: http://host/.../<НОМЕР>/index.m3u8
  3. По названиям каналов находит их id в EPG (<channel> / display-name).
  4. Для каждого <programme> этих каналов ищет рейтинг по названию фильма сначала в локальной БД.
     Если в БД нет — запрашивает неофициальный API Кинопоиска (kinopoiskapiunofficial.tech):

       а) поиск:   GET /api/v2.1/films/search-by-keyword?keyword=<название>&page=1
          (fuzzy-совпадение: понимает украинскую «і» и т.п.; год из названия используется
           для выбора нужного фильма из нескольких результатов);
       б) детали:  GET /api/v2.2/films/<id>   — только за IMDb-рейтингом
          (в результатах поиска IMDb нет; пропустите --kp-only, чтобы экономить лимит вдвое).

     Результат сохраняется обратно в БД — повторные показы не тратят лимит API.
  5. Найденный рейтинг добавляется к <title>:   «Фильм (2019) KP: 7.8 / IMDB: 8.4»
  6. Готовый EPG упаковывается обратно в .gz архив.

Лимиты API и несколько ключей:
  * до 5 запросов/сек на поиск (в скрипте ~4 зап/сек) — пауза между всеми запросами;
  * дневной лимит на каждый ключ (по умолчанию 500): счётчики хранятся в БД по каждому ключу и
    переживают перезапуски. Задайте несколько ключей — они используются по кругу, суммарный
    дневной бюджет = N × дневной_лимит:
        --api-keys "КЛЮЧ1,КЛЮЧ2"  |  env KINOPOISK_API_KEYS="КЛЮЧ1, КЛЮЧ2"
  * при исчерпании лимита ключа скрипт переходит к следующему; все исчерпаны — оставшиеся
    названия добираются на следующем запуске.

API-ключ(и) не хранятся открытым текстом, по приоритету:
  1) --api-keys / --api-key             (явные параметры)
  2) env KINOPOISK_API_KEYS (через запятую/пробел) или KINOPOISK_API_KEY   <-- для GitHub Actions
  3) config.json рядом со скриптом: {"kinopoisk_api_keys": ["...", "..."]} или "kinopoisk_api_key"
  4) встроенные значения в base64 (обфускация, не шифрование — замените на свои!)

Примеры:
  python epg_rating.py                 # ./epg.xml.gz -> epg_rated.xml.gz
  python epg_rating.py --inplace       # перезаписать исходный архив
  python epg_rating.py --kp-only       # только KP-рейтинги (вдвое меньше запросов к API)
  python epg_rating.py --all-dates     # все даты EPG, а не только с сегодняшней
  python epg_rating.py --dry-run       # статистика без записи и без API
"""

import argparse
import base64
import collections
import gzip
import html
import io
import json
import os
import re
import sqlite3
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from datetime import date, datetime

# ---------------------------------------------------------------------------
# Константы / настройки по умолчанию
# ---------------------------------------------------------------------------

API_BASE = "https://kinopoiskapiunofficial.tech/"
SEARCH_URL = "/api/v2.1/films/search-by-keyword"   # keyword=...&page=N  (лимит ~5 зап/сек)
DETAILS_URL = "/api/v2.2/films/%d"                 # полные данные фильма, в т.ч. ratingImdb

DAILY_LIMIT = 500          # запросов в день НА КАЖДЫЙ КЛЮЧ (лимит бесплатного аккаунта)
REQUEST_INTERVAL = 0.25    # пауза между любыми HTTP-запросами (~4 зап/сек, запас до 5/сек)
NOT_FOUND_TTL_DAYS = 30    # как долго «кэшируем» отрицательный результат поиска

DEFAULT_INPUT = "epg.xml.gz"
DEFAULT_PLAYLIST = "playlist.m3u8"
DEFAULT_DB = "ratings.db"
DEFAULT_FETCH_URL = "http://epg.one/epg.xml.gz"
KINO_GROUP = "Кино"        # группа каналов в playlist.m3u8

# Встроенные ключи (base64) — обфускация, а не шифрование.
# [0] — личный ключ; 
_BUILTIN_KEYS_B64 = [
    "YjI3ODkw" + "ZDQtMjhjZS00ZTIwLThiNjUt" + "YzU0MjczM2YzNTBj",   # b27890d4-...
    "YzIwNTk1YTEt" + "M2Q4Yy00Y2JkLTkyZWItZmQ3YjBmYTc1YzY3",      # c20595a1-... (kp_source.js)
]


# ---------------------------------------------------------------------------
# Нормализация названий
# ---------------------------------------------------------------------------

_YEAR_PAREN_RE = re.compile(r"\s*[\(\[]\s*(\d{4})\s*[\)\]]")
_PARENS_RE = re.compile(r"[\(\[][^\(\)\[\]]*[\)\]]")


def _fold_cyr(t: str) -> str:
    """Сводим варианты написания к одному виду (для ключа БД и для запроса в API)."""
    t = unicodedata.normalize("NFKC", t)
    return (t.lower()
            .replace("ё", "е").replace("Ё", "Е")
            .replace("і", "и").replace("І", "И").replace("ї", "и"))


def norm_key(title: str) -> str:
    """Ключ для локальной БД: регистр, пунктуация и варианты написания не важны."""
    t = _fold_cyr(html.unescape(title))
    t = re.sub(r"[^0-9a-zа-яіїє\s]", " ", t)
    return re.sub(r"\s+", " ", t).strip()


def make_query(title: str):
    """Формирует строку запроса к API и год (если он указан в названии).

      «Голдфінгер (1964)» -> («голдфингер», 1964)
      «Титаник (повтор)»  -> («титаник», None)   -- скобки без года отбрасываются
    """
    t = _fold_cyr(html.unescape(title)).strip()
    year = None
    m = _YEAR_PAREN_RE.search(t)
    if m:
        y = int(m.group(1))
        if 1900 <= y <= 2100:
            year = y
    t = _PARENS_RE.sub(" ", t)                      # убираем все скобочные группы
    return re.sub(r"\s+", " ", t).strip(), year


def fmt_rating(v):
    """8.4 -> '8.4', 8.0 -> '8'."""
    if v is None:
        return None
    s = f"{v:.1f}".rstrip("0").rstrip(".")
    return s or "0"


# ---------------------------------------------------------------------------
# API Кинопоиска (kinopoiskapiunofficial.tech): пул ключей + лимиты
# ---------------------------------------------------------------------------

class QuotaExhausted(Exception):
    pass


class ApiRequestFailed(Exception):
    """Ошибка запроса (сеть/сервер), не связанная с исчерпанием лимитов всех ключей."""


def _key_id(key: str) -> str:
    return key[:8] if len(key) >= 8 else base64.b32encode(key.encode()).decode()[:8].lower()


def load_api_keys(args, verbose=False):
    """Возвращает (keys:list[str], source:str). Порядок приоритетов см. в docstring."""
    raw = None
    source = ""
    if args.api_keys:
        raw, source = args.api_keys, "--api-keys"
    elif os.environ.get("KINOPOISK_API_KEYS"):
        raw, source = os.environ["KINOPOISK_API_KEYS"], "env KINOPOISK_API_KEYS"
    elif os.environ.get("KINOPOISK_API_KEY"):
        raw, source = os.environ["KINOPOISK_API_KEY"], "env KINOPOISK_API_KEY"

    keys = []
    if raw:
        keys = [k.strip() for k in re.split(r"[,;\s]+", raw) if k.strip()]

    if not keys:
        for d in (os.getcwd(), os.path.dirname(os.path.abspath(__file__))):
            cfg = os.path.join(d, "config.json")
            try:
                with open(cfg, encoding="utf-8") as f:
                    data = json.load(f)
                v = data.get("kinopoisk_api_keys") or data.get("kinopoisk_api_key")
                if isinstance(v, str):
                    keys = [v.strip()]
                    source = "config.json"
                elif isinstance(v, list):
                    keys = [str(x).strip() for x in v]
                    source = "config.json"
            except (OSError, ValueError):
                pass

    if not keys:
        try:
            keys = [base64.b64decode(b.encode()).decode() for b in _BUILTIN_KEYS_B64]
            source = "встроенные (base64)"
            if verbose:
                print("   ! ключ(и) из встроенных base64-значений (замените на свои)")
        except Exception:
            pass

    seen, uniq = set(), []
    for k in keys:
        if k not in seen:
            seen.add(k)
            uniq.append(k)
    return uniq, source


class ApiPool:
    """Пул API-ключей с учётом дневных лимитов, частоты и (опционально) прокси."""

    def __init__(self, conn, keys, daily_limit=500, proxy=None, verbose=False):
        self.conn = conn
        self.keys = keys
        self.daily_limit = daily_limit
        self.proxy = proxy.rstrip("/") + "/" if proxy else None
        self.verbose = verbose
        self.today = date.today().isoformat()

        # ключ -> использовано сегодня (из БД)
        self.used = {}
        for k in keys:
            row = conn.execute(
                "SELECT count FROM api_usage WHERE day=? AND key_id=?",
                (self.today, _key_id(k))).fetchone()
            self.used[k] = row[0] if row else 0

        self.bad = set()          # ключи с 401/403 в этом запуске
        self.rr_index = 0         # round-robin
        self.direct_fails = 0     # для автоматического переключения на прокси
        self.http_requests = 0

    # -- лимиты / выбор ключа -------------------------------------------------
    def _bump(self, key):
        self.used[key] = self.used.get(key, 0) + 1
        self.conn.execute(
            "INSERT INTO api_usage(day,key_id,count) VALUES(?,?,1) "
            "ON CONFLICT(day,key_id) DO UPDATE SET count=count+1",
            (self.today, _key_id(key)))
        self.conn.commit()

    def next_key(self):
        """Следующий ключ с остатком лимита; None — все исчерпаны/недействительны."""
        for i in range(len(self.keys)):
            k = self.keys[(self.rr_index + i) % len(self.keys)]
            if k not in self.bad and self.used.get(k, 0) < self.daily_limit:
                self.rr_index = (self.rr_index + i + 1) % len(self.keys)
                return k
        return None

    # -- HTTP -----------------------------------------------------------------
    def http_get(self, path):
        """GET по API с выбором ключа и повторными попытками.

        Возвращает dict JSON или None. Повторные попытки — только для 429/5xx/сетевых
        сбоев (каждая попытка тратит лимит). Смена ключа — при исчерпании лимита (402)
        или недействительном ключе (401/403).
        Бросает QuotaExhausted, если все ключи без остатка лимита.
        """
        last_status = "nokey"
        for _ in range(len(self.keys) + 1):          # не больше, чем число ключей попыток
            key = self.next_key()
            if key is None:
                break
            base = self.proxy if (self.proxy and self.direct_fails >= 3) else API_BASE
            url = base + path.lstrip("/")
            rotate = False                          # сменить ли ключ после попыток
            for attempt in (1, 2):
                time.sleep(REQUEST_INTERVAL)        # <= ~5 зап/сек
                self._bump(key)
                self.http_requests += 1
                req = urllib.request.Request(url, headers={
                    "x-api-key": key, "Content-Type": "application/json",
                    "User-Agent": "epg-kinorating/2.0"})
                try:
                    with urllib.request.urlopen(req, timeout=20) as r:
                        if base == API_BASE:
                            self.direct_fails = 0
                        return json.load(r)
                except urllib.error.HTTPError as e:
                    last_status = f"http{e.code}"
                    if e.code in (401, 403):        # не тот ключ/забанен — следующий ключ
                        self.bad.add(key)
                        rotate = True
                        break
                    if e.code == 402:               # исчерпан лимит именно этого ключа
                        self.used[key] = max(self.used.get(key, 0), self.daily_limit)
                        rotate = True
                        break
                    if e.code in (429, 451, 500, 502, 503, 504) and attempt == 1:
                        # повторная попытка с тем же ключом
                        if base == API_BASE:
                            self.direct_fails += 1
                        time.sleep(1.5 * attempt)
                        continue
                    raise ApiRequestFailed(last_status)   # ошибка запроса, а не ключа
                except Exception:                   # сеть/таймаут
                    if base == API_BASE:
                        self.direct_fails += 1
                    last_status = "net"
                    if attempt == 1:
                        time.sleep(1.5 * attempt)
                        continue
                    raise ApiRequestFailed(last_status) from None
            if not rotate:                          # исчерпали попытки без смены ключа
                break
        raise QuotaExhausted(f"все ключи без остатка дневного лимита ({last_status})")

    # -- доменные операции ----------------------------------------------------
    def search(self, title):
        """Поиск фильма по названию. Возвращает (kp_rating|None, film_id|None, nameRu, year).

        Если ни один запрос не дал «чистого» ответа (ошибки сети) — бросает
        ApiRequestFailed: вызывающий тогда не кэширует результат.
        """
        query, _year = make_query(title)
        first_word = query.split(" ", 1)[0] if query else ""
        candidates = [query] + ([first_word] if len(first_word) >= 4 and first_word != query else [])

        seen_clean = False
        last_err = None
        for q in candidates:
            try:
                data = self.http_get(f"{SEARCH_URL}?keyword={urllib.parse.quote(q)}&page=1")
            except ApiRequestFailed as e:
                last_err = e                        # попробуем следующую формулировку запроса
                continue
            seen_clean = True
            films = (data or {}).get("films") or []
            if films:
                it = pick_result(films, _year)
                try:
                    kp = float(it.get("rating")) if it.get("rating") not in (None, "") else None
                except ValueError:
                    kp = None
                name = it.get("nameRu") or it.get("nameOriginal") or ""
                y = it.get("year")
                try:
                    y = int(y) if y is not None else None
                except (TypeError, ValueError):
                    y = None
                return kp, it.get("filmId"), name, y
        if seen_clean:
            return None, None, "", None             # API ответил: фильмов не найдено
        raise last_err or ApiRequestFailed("search")

    def details(self, film_id):
        """Детали фильма: (kp_rating|None, imdb_rating|None)."""
        data = self.http_get(DETAILS_URL % int(film_id))
        if not isinstance(data, dict):
            return None, None
        kp = data.get("ratingKinopoisk")
        try:
            kp = float(kp) if kp is not None else None
        except (TypeError, ValueError):
            kp = None
        imdb = data.get("ratingImdb")
        try:
            imdb = float(imdb) if imdb is not None else None
        except (TypeError, ValueError):
            imdb = None
        return kp, imdb


def pick_result(items, year):
    """Выбираем самый вероятный фильм из результатов поиска.

    Список приходит отсортированным по рейтингу (убывание). Если год известен —
    берём результат с точным совпадением года; иначе с минимальной разницей;
    при равенстве — вариант с более высоким рейтингом (первый в списке).
    """
    if not items:
        return None
    if year is None:
        return items[0]

    def dist(it):
        y = it.get("year")
        try:
            y = int(y)
        except (TypeError, ValueError):
            y = None
        return abs(y - year) if y is not None else 10 ** 6

    dmin = min(dist(it) for it in items)
    return next(it for it in items if dist(it) == dmin)


# ---------------------------------------------------------------------------
# База данных
# ---------------------------------------------------------------------------

SCHEMA = """
CREATE TABLE IF NOT EXISTS channels(
  num      TEXT PRIMARY KEY,   -- номер канала из URL playlist.m3u8
  name     TEXT NOT NULL,      -- название канала в плейлисте
  grp      TEXT DEFAULT 'Кино',
  epg_id   TEXT                -- id канала в EPG (заполняется при обработке)
);
CREATE TABLE IF NOT EXISTS ratings(
  norm_key    TEXT PRIMARY KEY,  -- нормализованное название фильма
  title       TEXT,              -- оригинальное название из EPG
  kp_rating   REAL,
  imdb_rating REAL,
  film_id     INTEGER,           -- kinopoiskId (для дозапроса деталей)
  film_name   TEXT,              -- название на Кинопоиске (для проверки соответствия)
  film_year   INTEGER,
  found       INTEGER DEFAULT 1, -- 0 = фильм не найден (кэшируем с TTL)
  fetched_at  TEXT               -- ISO-дата получения из API
);
CREATE TABLE IF NOT EXISTS api_usage(
  day    TEXT NOT NULL,          -- YYYY-MM-DD
  key_id TEXT NOT NULL DEFAULT '',
  count  INTEGER NOT NULL DEFAULT 0,
  PRIMARY KEY (day, key_id)
);
"""


def open_db(path):
    conn = sqlite3.connect(path)
    # миграция из схемы v1 (нет film_id / key_id): старый кэш небольшой — сбрасываем
    need_ratings_migrate = "film_id" not in {r[1] for r in conn.execute("PRAGMA table_info(ratings)")} if \
        conn.execute("SELECT name FROM sqlite_master WHERE type='table' AND name='ratings'").fetchone() else False
    if need_ratings_migrate:
        n = conn.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        conn.execute("DROP TABLE ratings")
        print(f"-- БД: сброшен старый кэш рейтингов ({n} записей, новая схема поиска)")
    usage_exists = conn.execute(
        "SELECT name FROM sqlite_master WHERE type='table' AND name='api_usage'").fetchone()
    if usage_exists:
        usage_cols = {r[1] for r in conn.execute("PRAGMA table_info(api_usage)")}
        if "key_id" not in usage_cols:     # старая схема (PK=day) — сбрасываем счётчики
            conn.execute("DROP TABLE api_usage")
    conn.executescript(SCHEMA)
    return conn


def save_playlist_channels(conn, playlist_path, group=KINO_GROUP):
    """Разбирает m3u8 и сохраняет номера каналов указанной группы в БД."""
    entries = []
    name, grp = None, None
    with open(playlist_path, encoding="utf-8") as f:
        for line in f.read().splitlines():
            if line.startswith("#EXTINF"):
                name = line.rsplit(",", 1)[-1].strip()
            elif line.startswith("#EXTGRP:"):
                grp = line.split(":", 1)[1].strip()
            elif line and not line.startswith("#") and name is not None:
                m = re.search(r"/(\d+)/index\.m3u8", line)
                if grp == group and m:
                    entries.append((m.group(1), name))
                name = None
    conn.executemany(
        "INSERT INTO channels(num,name,grp) VALUES(?,?,?) "
        "ON CONFLICT(num) DO UPDATE SET name=excluded.name, grp=excluded.grp",
        [(n, t, group) for n, t in entries])
    conn.commit()
    return len(entries)


def get_ratings_row(conn, key):
    """Возвращает (kp|None, imdb|None, film_id|None, valid:bool).

    found=1 — всегда валидно. found=0 («не найдено») — валиден NOT_FOUND_TTL_DAYS дней.
    """
    row = conn.execute(
        "SELECT kp_rating,imdb_rating,film_id,found,fetched_at FROM ratings WHERE norm_key=?",
        (key,)).fetchone()
    if not row:
        return None, None, None, False
    kp, imdb, film_id, found, fetched = row
    if found:
        return kp, imdb, film_id, True
    try:
        d0 = datetime.fromisoformat(fetched).date()
        age = (date.today() - d0).days
    except Exception:
        age = 10 ** 6
    return kp, imdb, film_id, age < NOT_FOUND_TTL_DAYS


def save_rating(conn, key, title, kp, imdb, film_id, name, year):
    conn.execute(
        "INSERT INTO ratings(norm_key,title,kp_rating,imdb_rating,film_id,"
        "film_name,film_year,found,fetched_at) VALUES(?,?,?,?,?,?,?,?,?) "
        "ON CONFLICT(norm_key) DO UPDATE SET kp_rating=excluded.kp_rating,"
        "imdb_rating=excluded.imdb_rating, film_id=excluded.film_id,"
        "film_name=excluded.film_name, film_year=excluded.film_year,"
        "found=excluded.found, fetched_at=excluded.fetched_at",
        (key, title, kp, imdb, film_id, name, year, int(bool(kp or imdb)), date.today().isoformat()))
    conn.commit()


# ---------------------------------------------------------------------------
# Обработка EPG
# ---------------------------------------------------------------------------

CHAN_START_RE = re.compile(r'<channel id="([^"]+)"\s*>')
DISP_NAME_RE = re.compile(r"<display-name(?:\s[^>]*)?>(.*?)</display-name>")
PROG_START_RE = re.compile(r'^<programme\s[^>]*?channel="([^"]+)"')
TITLE_LINE_RE = re.compile(r"^(\s*<title(?:\s[^>]*)?>)(.*?)(</title>)([^\r\n]*)([\r\n]*)$")


def open_epg_text(path):
    if path.endswith(".gz"):
        return io.TextIOWrapper(gzip.open(path, "rb"), encoding="utf-8", newline="")
    return open(path, encoding="utf-8", newline="")


def build_name_to_ids(f):
    """Читает секцию <channel> (пока не встретится первый <programme>).

    Возвращает dict: название канала -> set(epg_id).
    """
    name2ids = collections.defaultdict(set)
    cur = None
    for line in f:
        if "<programme" in line:
            break
        cs = CHAN_START_RE.search(line)
        if cs:
            cur = cs.group(1)
            continue
        if cur is not None and "</channel>" in line:
            cur = None
            continue
        m = DISP_NAME_RE.search(line)
        if m and cur:
            name2ids[html.unescape(m.group(1)).strip()].add(cur)
    return name2ids


def process_epg(conn, src_path, out_path, target_ids, pool, args):
    """Одиночный потоковый проход по XML: добавляем рейтинги к <title>."""
    stats = collections.Counter()
    from_date = None if args.all_dates else date.today()
    verbose = args.verbose
    kp_only = args.kp_only

    mem_cache = {}          # norm_key -> (kp, imdb)  — на время этого прогона
    seen_keys = set()       # все уникальные названия за проход
    api_exhausted = False   # исчерпан суммарный дневной лимит
    exhausted_reason = ""

    def handle_title(title_text):
        """Возвращает суффикс для <title> ('' если ничего не добавлять)."""
        nonlocal api_exhausted, exhausted_reason
        key = norm_key(title_text)
        if not key:
            stats["no_rating"] += 1
            return ""
        stats["titles"] += 1
        seen_keys.add(key)

        if key in mem_cache:                      # уже разбирались с этим названием
            kp, imdb = mem_cache[key]
        else:
            kp, imdb, film_id, valid = get_ratings_row(conn, key)
            if valid and not (kp_only is False and kp and not imdb and film_id):
                mem_cache[key] = (kp, imdb)       # есть в БД — используем и кэшируем
            elif pool is not None and not api_exhausted:
                in_window = from_date is None or start_day is None or start_day >= from_date
                if args.max_api_calls is not None and stats["api_calls"] >= args.max_api_calls:
                    api_exhausted, exhausted_reason = True, "лимит --max-api-calls"
                    mem_cache[key] = (kp, imdb)   # на время этого прогона — как есть
                elif in_window:
                    try:                          # API-запрос только для актуальных дат
                        if kp and not imdb and film_id:
                            # KP уже известен из старой записи — дозапрашиваем только детали
                            _, d_imdb = pool.details(film_id)
                            stats["api_calls"] += 1
                            if d_imdb is not None:
                                imdb = d_imdb
                                save_rating(conn, key, title_text, kp, imdb, film_id, "", None)
                        else:
                            r_kp, film_id, name, year = pool.search(title_text)
                            stats["api_calls"] += 1
                            if film_id is not None and not kp_only:
                                d_kp, d_imdb = pool.details(film_id)   # за IMDb-рейтингом
                                if d_kp is not None:
                                    r_kp = d_kp
                                imdb = d_imdb
                            else:
                                imdb = None
                            save_rating(conn, key, title_text, r_kp, imdb, film_id, name, year)
                            kp = r_kp
                            if film_id is None:
                                stats["api_notfound"] += 1
                    except QuotaExhausted as e:
                        api_exhausted, exhausted_reason = True, str(e)
                    except Exception as e:
                        # не кэшируем — повторим при следующем показе
                        stats["api_errors"] += 1
                        if verbose:
                            print(f"    ! ошибка API для «{title_text[:50]}»: {e}")
                    else:
                        mem_cache[key] = (kp, imdb)   # результат поиска — в кэш прогона
                else:
                    stats["window_skips"] += 1
                    # не кэшируем: позже может быть актуальный показ этого фильма

        kp_v, imdb_v = mem_cache.get(key, (None, None))
        parts = []
        s_kp, s_imdb = fmt_rating(kp_v), fmt_rating(imdb_v)
        if s_kp is not None:
            parts.append(f"KP: {s_kp}")
        if s_imdb is not None:
            parts.append(f"IMDB: {s_imdb}")
        if parts:
            stats["titled"] += 1
            return " " + " / ".join(parts)
        stats["no_rating"] += 1
        return ""

    with open_epg_text(src_path) as fin, gzip.open(out_path, "wb") as fout:
        in_prog = False          # внутри <programme> целевого канала
        title_done = False       # заголовок уже обработан/не найден
        start_day = None         # дата старта текущего programme
        multiline_buf = []

        for line in fin:
            term = "\r\n" if line.endswith("\r\n") else ("\n" if line.endswith("\n") else "")
            out_line = line

            if in_prog and not title_done:
                tm = TITLE_LINE_RE.match(line)
                if tm:
                    inner = html.unescape(tm.group(2)).strip()
                    suffix = handle_title(inner) if inner else ""
                    out_line = (tm.group(1) + tm.group(2) + suffix
                                + tm.group(3) + tm.group(4) + term)
                    title_done = True
                elif "<title" in line:
                    # редкий многострочный <title>: ждём закрывающий тег
                    multiline_buf.append(line)
                    out_line = None
                    if "</title>" in line:
                        full = "".join(multiline_buf)
                        m2 = re.search(r"(<title(?:\s[^>]*)?>)(.*?)(</title>)(.*)$",
                                       full, re.S)
                        if m2:
                            inner = html.unescape(m2.group(2)).strip()
                            suffix = handle_title(inner) if inner else ""
                            out_line = (m2.group(1) + m2.group(2) + suffix
                                        + m2.group(3) + m2.group(4)) + term
                        multiline_buf = []
                    title_done = True
                elif "</programme>" in line:
                    stats["no_title"] += 1
            if in_prog and "</programme>" in line and not multiline_buf:
                in_prog = False

            if not in_prog:
                pm = PROG_START_RE.match(line)
                if pm and pm.group(1) in target_ids:
                    stats["programmes"] += 1
                    sm = re.search(r'start="(\d{8})', line)
                    try:
                        start_day = datetime.strptime(sm.group(1), "%Y%m%d").date() if sm else None
                    except Exception:
                        start_day = None
                    in_prog, title_done = True, False

            if out_line is not None:
                fout.write(out_line.encode("utf-8"))

            if verbose and stats["api_calls"] and \
                    stats["api_calls"] % 50 == 0:
                print(f"    ... названий запрошено в API: {stats['api_calls']}", flush=True)

    if api_exhausted and not verbose:
        print(f"\n  ! исчерпан {exhausted_reason} — часть названий будет "
              f"обработана при следующем запуске (счётчик в БД).")
    stats["unique_titles"] = len(seen_keys)
    return stats


def dry_run_stats(conn, src_path, target_ids):
    """Считает статистику без записи и без API."""
    stats = collections.Counter()
    seen = set()
    in_prog = False
    with open_epg_text(src_path) as fin:
        for line in fin:
            if not in_prog:
                pm = PROG_START_RE.match(line)
                if pm and pm.group(1) in target_ids:
                    stats["programmes"] += 1
                    in_prog = True
            else:
                tm = TITLE_LINE_RE.match(line)
                if tm:
                    k = norm_key(tm.group(2))
                    if k:
                        seen.add(k)
                    in_prog = False
                elif "</programme>" in line:
                    in_prog = False
    cached = 0
    for k in seen:
        kp, imdb, _, valid = get_ratings_row(conn, k)
        if valid and (kp or imdb):
            cached += 1
    stats["titles"] = len(seen)
    stats["titled"] = cached
    stats["no_rating"] = len(seen) - cached
    return stats


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def out_path_for(input_path):
    """epg.xml.gz -> epg_rated.xml.gz ; epg.xml -> epg_rated.xml (расширения сохраняем)."""
    stem, exts = input_path, []
    while True:
        new, ext = os.path.splitext(stem)
        if ext in (".xml", ".gz") and new:
            exts.append(ext)
            stem = new
        else:
            break
    return stem + "_rated" + "".join(reversed(exts))


def main(argv=None):
    global DAILY_LIMIT

    ap = argparse.ArgumentParser(
        description="Рейтинги Кинопоиска/IMDb для каналов «Кино» в EPG (XMLTV).")
    ap.add_argument("--input", default=DEFAULT_INPUT,
                    help=f"входной EPG: .xml.gz или .xml (по умолчанию {DEFAULT_INPUT})")
    ap.add_argument("--output", default=None,
                    help="выходной архив (по умолчанию <имя>_rated.xml.gz)")
    ap.add_argument("--inplace", action="store_true",
                    help="записать результат поверх входного файла")
    ap.add_argument("--playlist", default=None,
                    help=f"m3u8 плейлист (по умолчанию {DEFAULT_PLAYLIST})")
    ap.add_argument("--db", default=DEFAULT_DB,
                    help=f"файл SQLite БД (по умолчанию {DEFAULT_DB})")
    ap.add_argument("--fetch-url", default=DEFAULT_FETCH_URL,
                    help="URL EPG для скачивания, если входной файл отсутствует")
    ap.add_argument("--refresh", action="store_true",
                    help="всегда качать свежий EPG с --fetch-url перед обработкой")
    ap.add_argument("--api-keys", default=None,
                    help="ключ(и) API через запятую (иначе env KINOPOISK_API_KEYS/"
                         "KINOPOISK_API_KEY / config.json)")
    ap.add_argument("--kp-only", action="store_true",
                    help="только KP-рейтинги: не делать второй запрос за IMDb "
                         "(вдвое меньше расход лимита)")
    ap.add_argument("--proxy", default=None,
                    help="прокси-префикс для API (напр. https://cors.kp556.workers.dev/); "
                         "используется автоматически после нескольких сбоев прямого доступа")
    ap.add_argument("--all-dates", action="store_true",
                    help="искать рейтинги для всех дат EPG, а не только начиная с сегодняшней")
    ap.add_argument("--max-api-calls", type=int, default=None,
                    help="лимит поисковых операций в этом запуске (страховка)")
    ap.add_argument("--daily-limit", type=int, default=DAILY_LIMIT,
                    help=f"дневной лимит НА КАЖДЫЙ КЛЮЧ (по умолчанию {DAILY_LIMIT})")
    ap.add_argument("--dry-run", action="store_true",
                    help="не писать выходной файл и не дёргать API — только статистика")
    ap.add_argument("--verbose", action="store_true", help="подробный вывод")
    args = ap.parse_args(argv)

    DAILY_LIMIT = args.daily_limit

    t0 = time.time()
    print(f"== EPG rating: {args.input}")

    # --- входной файл -------------------------------------------------------
    if (args.refresh or not os.path.exists(args.input)) and args.fetch_url:
        print(f"-- скачиваю {args.fetch_url} ...")
        urllib.request.urlretrieve(args.fetch_url, args.input)
        print(f"   сохранено: {args.input}")
    if not os.path.exists(args.input):
        sys.exit(f"файл не найден: {args.input} (можно указать --fetch-url/--refresh)")

    out_path = args.output or (args.input if args.inplace else out_path_for(args.input))

    # --- БД и каналы --------------------------------------------------------
    conn = open_db(args.db)
    keys, key_src = load_api_keys(args, verbose=args.verbose)
    pool = None if args.dry_run else ApiPool(conn, keys, DAILY_LIMIT,
                                             proxy=args.proxy, verbose=args.verbose)
    if pool is not None:
        total_quota = len(keys) * DAILY_LIMIT
        print(f"-- API-ключей: {len(keys)} (источник: {key_src}) | "
              f"дневной бюджет: до {total_quota} запросов")


    print("====================== I'm here!!!! ====================")

    total_in_db = conn.execute("SELECT COUNT(*) FROM channels").fetchone()[0]
    ratings_total = conn.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]

    if args.playlist:
        n_new = save_playlist_channels(conn, args.playlist, KINO_GROUP)
        
        print(f"-- БД: {args.db} | каналов из «{KINO_GROUP}» в списке: {total_in_db} "
            f"(записано из плейлиста: {n_new}) | записей рейтингов: {ratings_total}")
    
    print(f"-- БД: {args.db} | каналов из «{KINO_GROUP}» в списке: {total_in_db} "
        f" записей рейтингов: {ratings_total}")
    # --- проход 1: названия -> epg_id ---------------------------------------
    with open_epg_text(args.input) as f1:
        name2ids = build_name_to_ids(f1)

    target_ids, unmatched = set(), []
    for num, cname in conn.execute("SELECT num,name FROM channels"):
        ids = name2ids.get(cname.strip())
        if ids:
            i = next(iter(ids))
            target_ids.add(i)
            conn.execute("UPDATE channels SET epg_id=? WHERE num=?", (i, num))
        else:
            unmatched.append((num, cname))
    conn.commit()
    print(f"-- каналов EPG для обработки: {len(target_ids)} из {total_in_db}"
          + (f" | нет в EPG: {len(unmatched)}" if unmatched else ""))
    for num, cname in unmatched[:10]:
        print(f"     (нет в EPG) #{num} {cname}")

    # --- проход 2: рейтинги -------------------------------------------------
    if pool is not None and not keys:
        print("   ! API-ключи не заданы — используются только записи из локальной БД")

    if args.dry_run:
        stats = dry_run_stats(conn, args.input, target_ids)
    else:
        stats = process_epg(conn, args.input, out_path, target_ids, pool, args)
        if pool is not None:
            stats["http_requests"] = pool.http_requests

    print(f"== готово за {time.time() - t0:.1f} c")
    print("-- итоги:")
    print(f"   программ целевых каналов:       {stats.get('programmes', 0)}")
    print(f"   заголовков просмотрено:         {stats.get('titles', 0)} "
          f"(уникальных названий: {stats.get('unique_titles', stats.get('titles', 0))})")
    print(f"   получено рейтингов (в EPG):     {stats.get('titled', 0)}")
    if not args.dry_run:
        print(f"   поисковых операций в API:       {stats.get('api_calls', 0)} "
              f"(HTTP-запросов: {stats.get('http_requests', 0)}, "
              f"ошибок: {stats.get('api_errors', 0)}, не найдено: {stats.get('api_notfound', 0)})")
    else:
        print(f"   из них уже в локальной БД:      {stats.get('titled', 0)} "
              f"(остальные потребовали бы запросы к API)")
    if stats.get("window_skips"):
        print(f"   пропущено (дата раньше сегодня): {stats['window_skips']}")
    if not args.dry_run:
        size = os.path.getsize(out_path) / 1e6 if os.path.exists(out_path) else 0
        print(f"   выходной архив:               {out_path} ({size:.1f} МБ)")

    # остаток лимита по ключам на сегодня
    rows = conn.execute("SELECT key_id, SUM(count) FROM api_usage WHERE day=? GROUP BY key_id",
                        (date.today().isoformat(),)).fetchall()
    if rows:
        used_total = sum(c for _, c in rows)
        print(f"   использовано API-лимитов за сегодня: {used_total} "
              f"(всего доступно по ключам: {len(keys) * DAILY_LIMIT})")
        for kid, cnt in rows:
            print(f"     ключ …{kid}: {cnt}/{DAILY_LIMIT}")
    conn.close()


if __name__ == "__main__":
    main()
