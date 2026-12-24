#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
epg_rating.py — добавляет рейтинги Кинопоиска / IMDb к названиям фильмов в EPG (XMLTV).

Как работает:
  1. Распаковывает epg.xml.gz (если входной файл уже .xml — обрабатывает его напрямую).
  2. Список каналов группы «Кино» берётся из локальной БД (SQLite). Пересчитывается из
     playlist.m3u8 ТОЛЬКО при запуске с --playlist (иначе список в БД не трогается).
  3. По названиям каналов находит их id в EPG (<channel> / display-name).
  4. Для каждого <programme> целевых каналов сначала проверяется длительность:
     stop - start >= MIN_FILM_MINUTES (70 мин, --min-film-minutes) — иначе это не
     фильм, и запросов к БД/API не делается. Затем ищет рейтинг:
       а) в локальной БД: ключ = (нормализованное название БЕЗ года, год из названия);
          если точной записи нет — переиспользуется запись того же фильма, найденная
          по году на Кинопоиске или единственная запись по названию (без запроса к API);
       б) если в БД нет — неофициальный API Кинопоиска (kinopoiskapiunofficial.tech):
          поиск:   GET /api/v2.1/films/search-by-keyword?keyword=<название>&page=1
          детали:  GET /api/v2.2/films/<id>   — только за IMDb-рейтингом (--kp-only пропускает)
     Результат сохраняется в БД — повторные показы не тратят лимит API.
  5. Найденный рейтинг добавляется к <title>: «Фильм (2019). KP: 7.8 / IMDB: 8.4»
  6. Готовый EPG упаковывается обратно в .gz архив.

Ключи API (base64-«встроенных» ключей больше нет):
  * сначала используются ПУБЛИЧНЫЕ ключи — список через запятую:
    --public-api-keys "П1,П2" | env PUBLIC_API_KEYS / PUBLIC_API_KEY |
    config.json ("public_api_keys": ["...", "..."] или "public_api_key": "...");
    дневной лимит у них не гарантирован: --public-daily-limit, по умолчанию 0 = без лимита.
    Публичные ключи используются по кругу; ключ, отклонённый API (401/403/402) или
    выдавший PUBLIC_FAIL_THRESHOLD сетевых сбоев подряд, отключается до конца запуска.
  * когда все публичные ключи отключены (или не заданы) — скрипт переключается на личные:
    --api-keys "К1,К2" | env KINOPOISK_API_KEYS / KINOPOISK_API_KEY | config.json
  * личные ключи используются по кругу, дневной лимит на каждый (--daily-limit, 500).
  * расход по ключу сверяется с сервером (GET /api/v1/api_keys/{apiKey}, поле
    dailyQuota): при старте — для каждого ключа, при ответе 402 — перепроверка.
    Если dailyQuota.used >= dailyQuota.value, ключ действительно исчерпан —
    скрипт переходит к следующему ключу.

Примеры:
  python epg_rating.py --playlist            # заполнить/обновить каналы из playlist.m3u8 и обработать
  python epg_rating.py                       # обычный прогон: каналы и кэш из БД
  python epg_rating.py --inplace             # перезаписать исходный архив
  python epg_rating.py --kp-only             # только KP-рейтинги (вдвое меньше запросов)
  python epg_rating.py --all-dates           # все даты EPG, а не только с сегодняшней
  python epg_rating.py --dry-run             # статистика без записи и без API
  python epg_rating.py --time-limit-minutes 300  # лимит времени работы (Actions: 6 ч)
"""

import argparse
import collections
import gzip
import hashlib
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
QUOTA_URL = "/api/v1/api_keys/%s"                  # GET /api/v1/api_keys/{apiKey} — квоты ключа

DAILY_LIMIT = 500           # запросов в день НА КАЖДЫЙ личный ключ
PUBLIC_DAILY_LIMIT = 0      # дневной лимит публичных ключей; 0 = не ограничиваем
PUBLIC_FAIL_THRESHOLD = 3   # столько сбоев подряд -> отключение публичного ключа до конца запуска
REQUEST_INTERVAL = 0.25     # пауза между любыми HTTP-запросами (~4 зап/сек, запас до 5/сек)
NOT_FOUND_TTL_DAYS = 30     # как долго кэшируем отрицательный результат поиска
YEAR_REUSE_TOLERANCE = 1    # насколько может отличаться год Кинопоиска, чтобы переиспользовать запись
YEAR_SEARCH_TOLERANCE = 10  # максимальная разница лет при выборе фильма из результатов поиска
MIN_FILM_MINUTES = 70       # минимальная длительность <programme> (stop - start),
                            # чтобы считаться фильмом; короче — не фильм, запросов к БД/API нет
MAX_RUN_MINUTES = 330       # лимит времени работы скрипта: GitHub Actions даёт заданию 6 часов,
                            # 330 мин = 30 мин запаса. По достижении лимита обработка названий
                            # прекращается, остаток файла дописывается как есть (--time-limit-minutes)

DEFAULT_INPUT = "epg.xml.gz"
DEFAULT_PLAYLIST = "playlist.m3u8"
DEFAULT_DB = "ratings.db"
DEFAULT_FETCH_URL = "http://epg.one/epg.xml.gz"
KINO_GROUP = "Кино"         # группа каналов в playlist.m3u8

# ---------------------------------------------------------------------------
# Нормализация названий: название отдельно, год отдельно
# ---------------------------------------------------------------------------
_YEAR_TOKEN = r"(?:19\d{2}|20\d{2}|2100)"
_BRACKET_RE = re.compile(r"[\(\[]([^()\[\]]*)[\)\]]")
_YEAR_IN_TEXT_RE = re.compile(r"\b" + _YEAR_TOKEN + r"\b")
_TRAIL_YEAR_SEP_RE = re.compile(r"[,;:–—\-]\s*(" + _YEAR_TOKEN + r")\s*(?:г\.?|год)?\s*$")
_TRAIL_YEAR_G_RE = re.compile(r"\b(" + _YEAR_TOKEN + r")\s*(?:г\.|год)\s*$")
_TRAIL_YEAR_BARE_RE = re.compile(r"\s(" + _YEAR_TOKEN + r")\s*$")
_AGE_RE = re.compile(r"\b\d{1,2}\s*\+")
_PREFIX_RE = re.compile(
    r"^\s*(?:х\s*[/.\-]?\s*ф|т\s*[/.\-]?\s*[фс]|м\s*[/.\-]?\s*с|д\s*[/.\-]?\s*ф"
    r"|художественный\s+фильм|документальный\s+фильм|анимационный\s+фильм"
    r"|мультипликационный\s+фильм)\b[\s.:,\-]*")
# уже добавленный суффикс с рейтингами (чтобы не задваивать при повторной обработке)
_RATING_SUFFIX_RE = re.compile(
    r"\s+(?:КП\s*:\s*[\d.,]+\s*(?:/\s*IMDB\s*:\s*[\d.,]+)?|IMDB\s*:\s*[\d.,]+)\s*$",
    re.IGNORECASE)

# «шум» в скобках: такие группы выбрасываются целиком, значимые («часть 1», «2 сезон») — остаются
_NOISE_WORDS = {
    "х", "ф", "т", "с", "м", "д", "hd", "fullhd", "full", "4k", "3d", "imax", "uhd",
    "повтор", "повторный", "показ", "премьера", "новинка", "субтитры", "русские", "суб",
    "дублированный", "дубляж", "многоголосый", "закадровый", "оригинал", "ozv",
    "сша", "ссср", "россия", "украина", "франция", "германия", "великобритания", "италия",
    "испания", "япония", "канада", "индия", "корея", "южная", "китай", "австралия",
    "польша", "чехия", "швеция", "норвегия", "дания", "финляндия", "бельгия",
    "нидерланды", "мексика", "бразилия", "аргентина", "турция", "иран", "казахстан",
    "беларусь", "грузия", "азербайджан", "г", "год",
}


def _fold_cyr(t: str) -> str:
    """Сводим варианты написания к одному виду (для ключа БД и для запроса в API)."""
    t = unicodedata.normalize("NFKC", t)
    return (t.lower()
            .replace("ё", "е").replace("Ё", "Е")
            .replace("і", "и").replace("І", "И").replace("ї", "и"))


def _clean(t: str) -> str:
    """Пунктуация -> пробелы, схлопывание пробелов (буквы/цифры любых алфавитов сохраняем)."""
    t = re.sub(r"[\W_]+", " ", t, flags=re.UNICODE)
    return re.sub(r"\s+", " ", t).strip()


def parse_title(title: str):
    """Разбирает название из EPG -> (нормализованное название БЕЗ года, год | None).

    «Зеленая миля (1999).»                 -> («зеленая миля», 1999)
    «Зеленая миля»                         -> («зеленая миля», None)
    «Х/ф Титаник (повтор)»                 -> («титаник», None)
    «Гарри Поттер и Дары Смерти (часть 1)» -> («гарри поттер и дары смерти часть 1», None)
    «Бегущий по лезвию 2049»               -> («бегущий по лезвию 2049», None)  — год в будущем
    """
    t = _fold_cyr(html.unescape(title or ""))
    t = _RATING_SUFFIX_RE.sub("", t).strip()
    year = None

    def _brackets(m):
        nonlocal year
        inner = m.group(1)
        ym = _YEAR_IN_TEXT_RE.search(inner)
        if ym:
            if year is None:
                year = int(ym.group(0))
            inner = inner[:ym.start()] + " " + inner[ym.end():]
        words = _clean(inner).split()
        if not words or all(w in _NOISE_WORDS or w.isdigit() for w in words):
            return " "                      # «(1999)», «(12+)», «(США, 1999)», «(повтор)»
        return " " + " ".join(words) + " "   # значимое содержимое скобок сохраняем

    t = _BRACKET_RE.sub(_brackets, t)
    t = _AGE_RE.sub(" ", t)
    t = _PREFIX_RE.sub(" ", t)

    # год вне скобок: «Фильм, 1999», «Фильм 1999 г.», «Фильм 1999»
    for rx in (_TRAIL_YEAR_SEP_RE, _TRAIL_YEAR_G_RE, _TRAIL_YEAR_BARE_RE):
        m = rx.search(t)
        if not m:
            continue
        y = int(m.group(1))
        rest = _clean(t[:m.start()])
        # голый год без разделителя берём осторожно: не «...2049» и не однословное название
        if rx is _TRAIL_YEAR_BARE_RE and (y > date.today().year + 1 or len(rest.split()) < 2):
            continue
        if year is None:
            year = y
        t = t[:m.start()]
        break

    return _clean(t), year


def title_key(title: str):
    """Ключ записи в БД: (norm_key без года, year; 0 = год не указан)."""
    key, year = parse_title(title)
    return key, (year or 0)


def norm_key(title: str) -> str:
    return parse_title(title)[0]


def make_query(title: str):
    """Строка запроса к API и год (если он указан в названии)."""
    return parse_title(title)


def fmt_rating(v):
    """8.4 -> '8.4', 8.0 -> '8'."""
    if v is None:
        return None
    s = f"{v:.1f}".rstrip("0").rstrip(".")
    return s or "0"


# ---------------------------------------------------------------------------
# API Кинопоиска: пул публичных + личных ключей, лимиты, прокси
# ---------------------------------------------------------------------------
class QuotaExhausted(Exception):
    pass


class ApiRequestFailed(Exception):
    """Ошибка запроса (сеть/сервер), не связанная с исчерпанием лимитов всех ключей."""


def _key_id(key: str) -> str:
    """Короткий идентификатор ключа для БД (без хранения ключа целиком)."""
    if len(key) >= 8:
        return key[:8]
    return hashlib.sha1(key.encode("utf-8")).hexdigest()[:8]


def _read_config():
    """config.json из cwd или рядом со скриптом; имена полей и значения нормализуются."""
    for d in (os.getcwd(), os.path.dirname(os.path.abspath(__file__))):
        path = os.path.join(d, "config.json")
        try:
            with open(path, encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError):
            continue
        if isinstance(data, dict):
            return {str(k).strip().lower(): v for k, v in data.items()}
    return {}


def _as_key_list(v):
    if isinstance(v, str):
        return [k.strip() for k in re.split(r"[,;\s]+", v) if k.strip()]
    if isinstance(v, list):
        return [str(x).strip() for x in v if str(x).strip()]
    return []


def load_api_keys(args):
    """-> (personal_keys, public_keys, source_personal, source_public).

    Личные:  --api-keys -> env KINOPOISK_API_KEYS / KINOPOISK_API_KEY -> config.json
    Публичные: --public-api-keys -> env PUBLIC_API_KEYS / PUBLIC_API_KEY ->
               config.json (public_api_keys / public_api_key)
    """
    cfg = _read_config()

    raw, source = None, ""
    if args.api_keys:
        raw, source = args.api_keys, "--api-keys"
    elif os.environ.get("KINOPOISK_API_KEYS"):
        raw, source = os.environ["KINOPOISK_API_KEYS"], "env KINOPOISK_API_KEYS"
    elif os.environ.get("KINOPOISK_API_KEY"):
        raw, source = os.environ["KINOPOISK_API_KEY"], "env KINOPOISK_API_KEY"
    keys = _as_key_list(raw) if raw else []
    if not keys:
        keys = _as_key_list(cfg.get("kinopoisk_api_keys") or cfg.get("kinopoisk_api_key"))
        if keys:
            source = "config.json"

    raw_pub, pub_source = None, ""
    if args.no_public_key:
        pub_source = "отключён (--no-public-key)"
    elif args.public_api_keys:
        raw_pub, pub_source = args.public_api_keys, "--public-api-keys"
    elif os.environ.get("PUBLIC_API_KEYS"):
        raw_pub, pub_source = os.environ["PUBLIC_API_KEYS"], "env PUBLIC_API_KEYS"
    elif os.environ.get("PUBLIC_API_KEY"):
        raw_pub, pub_source = os.environ["PUBLIC_API_KEY"], "env PUBLIC_API_KEY"
    else:
        raw_pub = cfg.get("public_api_keys") or cfg.get("public_api_key")
        if raw_pub:
            pub_source = "config.json"
    pub_keys = _as_key_list(raw_pub)

    # дедупликация публичных + публичные ключи не должны дублироваться в личных
    pub_seen, pub_uniq = set(), []
    for k in pub_keys:
        if k not in pub_seen:
            pub_seen.add(k)
            pub_uniq.append(k)
    seen, uniq = set(), []
    for k in keys:
        if k not in seen and k not in pub_seen:
            seen.add(k)
            uniq.append(k)
    return uniq, pub_uniq, source, pub_source


class ApiPool:
    """Пул ключей: сначала публичные (по кругу), затем личные по кругу. Учёт лимитов
    в БД плюс сверка с сервером (GET /api/v1/api_keys/{apiKey}, dailyQuota)."""

    def __init__(self, conn, keys, public_keys=None, daily_limit=DAILY_LIMIT,
                 public_daily_limit=PUBLIC_DAILY_LIMIT, proxy=None, verbose=False):
        self.conn = conn
        self.personal = list(keys)
        self.public_keys = list(public_keys or [])
        self.public_set = set(self.public_keys)
        self.keys = self.public_keys + self.personal
        self.daily_limit = daily_limit
        self.public_daily_limit = public_daily_limit
        self.proxy = proxy.rstrip("/") + "/" if proxy else None
        self.verbose = verbose
        self.today = date.today().isoformat()

        self.used = {}
        self.bad = set()            # ключи, отключённые в этом запуске (401/403/402/сбои)
        self.public_off = set()     # отключённые публичные ключи
        self.public_fails = {}      # ключ -> число сетевых сбоев подряд
        self.public_requests = 0
        self.public_rr = 0          # round-robin по публичным ключам
        self.rr_index = 0
        self.direct_fails = 0       # для автоматического переключения на прокси
        self.http_requests = 0

        for row in conn.execute("SELECT key_id,count,disabled FROM api_usage WHERE day=?",
                                (self.today,)):
            for k in self.keys:
                if _key_id(k) == row["key_id"]:
                    self.used[k] = row["count"]
                    if row["disabled"]:
                        self.bad.add(k)
                        if k in self.public_set:
                            self.public_off.add(k)

    # -- лимиты / выбор ключа -------------------------------------------------
    def is_public(self, key):
        return key in self.public_set

    def limit_for(self, key):
        return self.public_daily_limit if self.is_public(key) else self.daily_limit

    def _kind(self, key):
        return "public" if self.is_public(key) else "personal"

    def _has_quota(self, key):
        lim = self.limit_for(key)
        return lim <= 0 or self.used.get(key, 0) < lim

    def _persist_count(self, key):
        self.conn.execute(
            "INSERT INTO api_usage(day,key_id,kind,count) VALUES(?,?,?,?) "
            "ON CONFLICT(day,key_id) DO UPDATE SET count=MAX(count,excluded.count)",
            (self.today, _key_id(key), self._kind(key), self.used.get(key, 0)))
        self.conn.commit()

    def _bump(self, key):
        self.used[key] = self.used.get(key, 0) + 1
        self.conn.execute(
            "INSERT INTO api_usage(day,key_id,kind,count) VALUES(?,?,?,1) "
            "ON CONFLICT(day,key_id) DO UPDATE SET count=count+1",
            (self.today, _key_id(key), self._kind(key)))
        self.conn.commit()

    def _disable(self, key, reason):
        self.bad.add(key)
        self.conn.execute(
            "INSERT INTO api_usage(day,key_id,kind,count,disabled) VALUES(?,?,?,?,1) "
            "ON CONFLICT(day,key_id) DO UPDATE SET disabled=1",
            (self.today, _key_id(key), self._kind(key), self.used.get(key, 0)))
        self.conn.commit()
        if self.is_public(key):
            self._public_off(key, reason)

    def _public_off(self, key, reason):
        """Отключает один публичный ключ. Сигналит, когда публичные кончатся."""
        self.public_off.add(key)
        live = sum(1 for k in self.public_keys if k not in self.public_off)
        if live:
            print(f"   ! публичный ключ …{_key_id(key)} отключён ({reason}) — "
                  f"остальных публичных: {live}", flush=True)
        else:
            print(f"   ! публичный ключ …{_key_id(key)} отключён ({reason}) — все публичные "
                  f"ключи отключены, перехожу на личные ключи ({len(self.personal)} шт.)",
                  flush=True)

    def _public_fail(self, key):
        self.public_fails[key] = self.public_fails.get(key, 0) + 1
        if self.public_fails[key] >= PUBLIC_FAIL_THRESHOLD:
            self._public_off(key, f"{self.public_fails[key]} сбоев подряд")

    def _exhaust(self, key):
        lim = self.limit_for(key)
        if lim > 0:
            self.used[key] = max(self.used.get(key, 0), lim)
            self._persist_count(key)
        else:
            self._disable(key, "http402")   # у «безлимитного» публичного ключа лимит всё же кончился

    # -- серверная сверка квот (GET /api/v1/api_keys/{apiKey}) -----------------
    def _server_daily_quota(self, key):
        """Спрашивает у API дневную квоту ключа. -> (value, used) | None (сбой/не JSON).
        Служебный запрос: в ротацию ключей не входит, счётчик не инкрементирует.
        """
        base = self.proxy if (self.proxy and self.direct_fails >= 3) else API_BASE
        url = base + (QUOTA_URL % urllib.parse.quote(str(key), safe=""))
        self.http_requests += 1
        time.sleep(REQUEST_INTERVAL)
        req = urllib.request.Request(url, headers={
            "x-api-key": key, "Content-Type": "application/json",
            "User-Agent": "epg-kinorating/3.0"})
        try:
            with urllib.request.urlopen(req, timeout=20) as r:
                data = json.load(r)
            if base == API_BASE:
                self.direct_fails = 0
        except Exception:
            return None
        q = (data or {}).get("dailyQuota") or {}
        try:
            return int(q.get("value")), int(q.get("used"))
        except (TypeError, ValueError):
            return None

    def _verify_quota(self, key):
        """Сверяет локальный счётчик ключа с сервером (dailyQuota).
        -> True  — сервер подтвердил: used >= value (ключ действительно исчерпан);
        -> False — сервер ответил: used < value (запас ещё есть, счётчик скорректирован);
        -> None  — сервер не ответил/не распознан (верим локальному счёту и 402).
        """
        res = self._server_daily_quota(key)
        if res is None:
            return None
        value, used = res
        local = self.used.get(key, 0)
        if used != local:
            self.used[key] = used
            self.conn.execute(
                "INSERT INTO api_usage(day,key_id,kind,count) VALUES(?,?,?,?) "
                "ON CONFLICT(day,key_id) DO UPDATE SET count=MAX(count,excluded.count)",
                (self.today, _key_id(key), self._kind(key), used))
            self.conn.commit()
            if self.verbose:
                print(f"   ~ ключ …{_key_id(key)}: расход скорректирован "
                      f"{local} -> {used} (по данным API)")
        if value > 0:
            return used >= value
        return None            # value = 0 — дневная квота сервером не задана

    def sync_quotas(self):
        """Перед стартом: подтягивает реальный расход по каждому ключу с сервера —
        локальный счётчик в БД может отставать (другой запуск/машина с тем же ключом).
        -> сколько ключей сервер подтвердил как исчерпанные.
        """
        confirmed = 0
        for k in self.keys:
            ex = self._verify_quota(k)
            if ex is True:
                confirmed += 1
                print(f"   ! ключ …{_key_id(k)}"
                      f"{' (публичный)' if self.is_public(k) else ''}: сервер подтвердил "
                      f"исчерпание дневной квоты")
            elif self.verbose:
                state = "исчерпан" if ex else f"остаток есть"
                print(f"     ключ …{_key_id(k)}: расход {self.used.get(k, 0)} — {state}")
        return confirmed

    def next_key(self):
        """Публичные ключи по кругу (пока живы), затем личные по кругу; None — все недоступны."""
        n = len(self.public_keys)
        for i in range(n):
            k = self.public_keys[(self.public_rr + i) % n]
            if k not in self.bad and k not in self.public_off and self._has_quota(k):
                self.public_rr = (self.public_rr + i + 1) % n
                return k
        m = len(self.personal)
        for i in range(m):
            k = self.personal[(self.rr_index + i) % m]
            if k not in self.bad and self._has_quota(k):
                self.rr_index = (self.rr_index + i + 1) % m
                return k
        return None

    # -- HTTP -----------------------------------------------------------------
    def http_get(self, path):
        """GET по API. Повторы — только для 429/5xx/сетевых сбоев (каждая попытка тратит лимит).
        Смена ключа — при 401/403 (недействителен) и 402 (лимит). QuotaExhausted — все недоступны.
        """
        last_status = "nokey"
        for _ in range(len(self.keys) + 1):
            key = self.next_key()
            if key is None:
                break
            base = self.proxy if (self.proxy and self.direct_fails >= 3) else API_BASE
            url = base + path.lstrip("/")
            rotate = False
            for attempt in (1, 2):
                time.sleep(REQUEST_INTERVAL)        # <= ~5 зап/сек
                self._bump(key)
                self.http_requests += 1
                if self.is_public(key):
                    self.public_requests += 1
                req = urllib.request.Request(url, headers={
                    "x-api-key": key, "Content-Type": "application/json",
                    "User-Agent": "epg-kinorating/3.0"})
                try:
                    with urllib.request.urlopen(req, timeout=20) as r:
                        data = json.load(r)
                    if base == API_BASE:
                        self.direct_fails = 0
                    if self.is_public(key):
                        self.public_fails[key] = 0
                    return data
                except urllib.error.HTTPError as e:
                    last_status = f"http{e.code}"
                    if self.is_public(key):
                        self._public_fail(key)
                    if e.code in (401, 403):        # не тот ключ/забанен — следующий ключ
                        self._disable(key, last_status)
                        rotate = True
                        break
                    if e.code == 402:               # API вернул «лимит» — перепроверяем на сервере
                        confirmed = self._verify_quota(key)
                        if confirmed is None:
                            confirmed = True        # сервер не ответил — верим 402
                        if confirmed:
                            self._exhaust(key)      # dailyQuota.used >= value — ключ исчерпан
                        elif self.verbose:
                            print(f"   ~ 402 по ключу …{_key_id(key)} не подтвердился "
                                  f"(запас ещё есть) — счётчик сверен, ключ остаётся в пуле")
                        rotate = True               # запрос уже потрачен — пробуем следующий ключ
                        break
                    if e.code in (429, 451, 500, 502, 503, 504) and attempt == 1:
                        if base == API_BASE:
                            self.direct_fails += 1
                        time.sleep(1.5 * attempt)
                        continue
                    raise ApiRequestFailed(last_status)
                except Exception:                   # сеть/таймаут
                    if base == API_BASE:
                        self.direct_fails += 1
                    if self.is_public(key):
                        self._public_fail(key)
                    last_status = "net"
                    if attempt == 1:
                        time.sleep(1.5 * attempt)
                        continue
                    raise ApiRequestFailed(last_status) from None
            if not rotate:
                break
        raise QuotaExhausted(f"все ключи недоступны/без остатка дневного лимита ({last_status})")

    # -- доменные операции ----------------------------------------------------
    def search(self, title):
        """Поиск фильма. -> (kp_rating|None, kinopoisk_id|None, nameRu, year)."""
        query, year = make_query(title)
        if not query:
            return None, None, "", None
        first_word = query.split(" ", 1)[0]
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
            it = pick_result(films, year)
            if it:
                try:
                    kp = float(it["rating"]) if it.get("rating") not in (None, "") else None
                except (TypeError, ValueError):
                    kp = None
                name = it.get("nameRu") or it.get("nameOriginal") or ""
                try:
                    y = int(it["year"]) if it.get("year") is not None else None
                except (TypeError, ValueError):
                    y = None
                return kp, it.get("filmId"), name, y
        if seen_clean:
            return None, None, "", None             # API ответил: фильмов не найдено
        raise last_err or ApiRequestFailed("search")

    def details(self, kinopoisk_id):
        """Детали фильма: (kp_rating|None, imdb_rating|None)."""
        data = self.http_get(DETAILS_URL % int(kinopoisk_id))
        if not isinstance(data, dict):
            return None, None

        def num(v):
            try:
                return float(v) if v is not None else None
            except (TypeError, ValueError):
                return None

        return num(data.get("ratingKinopoisk")), num(data.get("ratingImdb"))


def pick_result(items, year):
    """Выбираем самый вероятный фильм: точный год, иначе ближайший (в пределах
    YEAR_SEARCH_TOLERANCE); при равенстве — с более высоким рейтингом (список отсортирован).
    """
    if not items:
        return None
    if year is None:
        return items[0]

    def dist(it):
        try:
            y = int(it.get("year"))
        except (TypeError, ValueError):
            return 10 ** 6
        return abs(y - year)

    dmin = min(dist(it) for it in items)
    if dmin > YEAR_SEARCH_TOLERANCE:
        return None
    return next(it for it in items if dist(it) == dmin)


# ---------------------------------------------------------------------------
# База данных
# ---------------------------------------------------------------------------
CHANNELS_SCHEMA = """
CREATE TABLE IF NOT EXISTS channels(
    num    TEXT PRIMARY KEY,       -- номер канала из URL playlist.m3u8
    name   TEXT NOT NULL,          -- название канала в плейлисте
    grp    TEXT DEFAULT 'Кино',
    epg_id TEXT                    -- id канала в EPG (заполняется при обработке)
);
"""

RATINGS_SCHEMA = """
CREATE TABLE IF NOT EXISTS ratings(
    norm_key            TEXT NOT NULL,   -- нормализованное название БЕЗ года
    year                INTEGER NOT NULL DEFAULT 0,  -- год из названия EPG (0 = не указан)
    title               TEXT,            -- оригинальное название из EPG
    kp_rating           REAL,
    imdb_rating         REAL,
    kinopoisk_id        INTEGER,         -- filmId / kinopoiskId
    kinopoisk_film_name TEXT,            -- название на Кинопоиске (аудит соответствия)
    kinopoisk_film_year INTEGER,         -- год фильма на Кинопоиске
    found               INTEGER DEFAULT 1,  -- 0 = фильм не найден (кэшируется с TTL)
    fetched_at          TEXT,            -- ISO-дата получения из API
    PRIMARY KEY (norm_key, year)
);
CREATE INDEX IF NOT EXISTS ratings_norm_key_idx ON ratings(norm_key);
"""

USAGE_SCHEMA = """
CREATE TABLE IF NOT EXISTS api_usage(
    day      TEXT NOT NULL,           -- YYYY-MM-DD
    key_id   TEXT NOT NULL DEFAULT '',
    kind     TEXT DEFAULT 'personal', -- personal | public
    count    INTEGER NOT NULL DEFAULT 0,
    disabled INTEGER NOT NULL DEFAULT 0,  -- 401/403/402: ключ отключён на этот день
    PRIMARY KEY (day, key_id)
);
"""

SCHEMA = CHANNELS_SCHEMA + RATINGS_SCHEMA + USAGE_SCHEMA

# Версия схемы БД: миграции (_migrate_ratings/_migrate_usage) выполняются только
# ОДИН раз на файл БД — версия хранится в PRAGMA user_version. Ужемигрированные БД
# миграции полностью пропускают.
#   v3: ratings содержит year/kinopoisk_*, api_usage — kind/disabled.
SCHEMA_VERSION = 3


def _row_score(r):
    """Чем «лучше» запись при выборе из нескольких кандидатов/при дедупликации."""
    return (1 if r.get("kinopoisk_id") else 0,
            1 if r.get("found") else 0,
            r.get("kp_rating") or 0.0,
            r.get("imdb_rating") or 0.0,
            r.get("fetched_at") or "")


def _migrate_ratings(conn):
    # v2 -> v3: film_id/film_name/film_year -> kinopoisk_*, добавляется year,
    # norm_key пересчитывается без года, повторы склеиваются. Данные сохраняются.
    
    cols = {r[1] for r in conn.execute("PRAGMA table_info(ratings)")}
    if not cols or ("year" in cols and "kinopoisk_id" in cols):
        return
    rows = [dict(r) for r in conn.execute("SELECT * FROM ratings")]
    best = {}
    for d in rows:
        key, year = title_key(d.get("title") or d.get("norm_key") or "")
        if not key:
            continue
        kp_id = d.get("kinopoisk_id", d.get("film_id"))
        cand = {
            "norm_key": key, "year": year, "title": d.get("title"),
            "kp_rating": d.get("kp_rating"), "imdb_rating": d.get("imdb_rating"),
            "kinopoisk_id": kp_id,
            "kinopoisk_film_name": d.get("kinopoisk_film_name", d.get("film_name")),
            "kinopoisk_film_year": d.get("kinopoisk_film_year", d.get("film_year")),
            "found": 1 if kp_id else 0,
            "fetched_at": d.get("fetched_at"),
        }
        prev = best.get((key, year))
        if prev is None or _row_score(cand) > _row_score(prev):
            best[(key, year)] = cand
    conn.execute("ALTER TABLE ratings RENAME TO ratings_old")
    conn.executescript(RATINGS_SCHEMA)
    conn.executemany(
        "INSERT INTO ratings(norm_key,year,title,kp_rating,imdb_rating,kinopoisk_id,"
        "kinopoisk_film_name,kinopoisk_film_year,found,fetched_at) "
        "VALUES(:norm_key,:year,:title,:kp_rating,:imdb_rating,:kinopoisk_id,"
        ":kinopoisk_film_name,:kinopoisk_film_year,:found,:fetched_at)",
        list(best.values()))
    conn.execute("DROP TABLE ratings_old")
    conn.commit()
    print(f"-- БД: миграция кэша рейтингов: {len(rows)} -> {len(best)} записей "
          f"(повторов убрано: {len(rows) - len(best)}); добавлено поле year, "
          f"поля переименованы в kinopoisk_id/kinopoisk_film_name/kinopoisk_film_year")


def _migrate_usage(conn):
    cols = {r[1] for r in conn.execute("PRAGMA table_info(api_usage)")}
    if not cols:
        return
    if "disabled" not in cols or "kind" not in cols:
        conn.execute("ALTER TABLE api_usage RENAME TO api_usage_old")
        conn.executescript(USAGE_SCHEMA)
        conn.execute("INSERT INTO api_usage(day,key_id,kind,count,disabled) "
                     "SELECT day,key_id,'personal',count,0 FROM api_usage_old")
        conn.execute("DROP TABLE api_usage_old")
        conn.commit()
        print("-- БД: таблица api_usage обновлена (добавлены kind/disabled)")


def open_db(path):
    """Открывает БД. Миграции запускаются только если PRAGMA user_version < SCHEMA_VERSION,
    т.е. БД, один раз промингрированная, при следующих запусках не модифицируется."""
    conn = sqlite3.connect(path)
    conn.row_factory = sqlite3.Row
    try:
        ver = conn.execute("PRAGMA user_version").fetchone()[0]
    except sqlite3.Error:
        ver = 0
    if ver < SCHEMA_VERSION:
        _migrate_ratings(conn)
        _migrate_usage(conn)
        conn.execute("PRAGMA user_version=%d" % SCHEMA_VERSION)
        conn.commit()
        print(f"-- БД: схема обновлена до версии {SCHEMA_VERSION} (выполнены миграции)")
    conn.executescript(SCHEMA)
    return conn


def save_playlist_channels(conn, playlist_path, group=KINO_GROUP):
    """Разбирает m3u8 и обновляет список каналов группы в БД (upsert + удаление устаревших).
    Вызывается ТОЛЬКО при запуске с --playlist.
    """
    entries = []
    name, grp = None, None
    with open(playlist_path, encoding="utf-8") as f:
        for line in f.read().splitlines():
            if line.startswith("#EXTINF"):
                name = line.rsplit(",", 1)[-1].strip()
                gm = re.search(r'group-title="([^"]*)"', line)
                grp = gm.group(1).strip() if gm else None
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
    removed = 0
    if entries:
        actual = {n for n, _ in entries}
        stale = [r["num"] for r in conn.execute("SELECT num FROM channels WHERE grp=?", (group,))
                 if r["num"] not in actual]
        if stale:
            conn.executemany("DELETE FROM channels WHERE num=?", [(n,) for n in stale])
            removed = len(stale)
    conn.commit()
    return len(entries), removed


def _row_valid(r):
    """found=1 — валидно всегда; found=0 («не найдено») — NOT_FOUND_TTL_DAYS дней."""
    if r.get("found"):
        return True
    try:
        age = (date.today() - datetime.fromisoformat(r["fetched_at"]).date()).days
    except Exception:
        age = 10 ** 6
    return age < NOT_FOUND_TTL_DAYS


def get_rating(conn, key, year):
    """Поиск записи в БД. -> (row_dict|None, способ).

    Порядок (всё без запросов к API):
      exact     — точное совпадение (norm_key, year);
      kp_year   — год фильма на Кинопоиске совпал с годом из EPG;
      kp_near   — год на Кинопоиске отличается не больше чем на YEAR_REUSE_TOLERANCE;
      single    — единственная запись по названию (год в EPG не указан/не подтверждён);
      title     — год в EPG не указан, а все записи по названию — один и тот же фильм;
      miss      — нужно искать в API;
      ambiguous — год не указан, а в кэше несколько РАЗНЫХ фильмов с этим названием.
    """
    rows = [dict(r) for r in conn.execute("SELECT * FROM ratings WHERE norm_key=?", (key,))]
    valid = [r for r in rows if _row_valid(r)]
    if not valid:
        return None, "miss"

    exact = [r for r in valid if (r["year"] or 0) == year]
    if exact:
        return max(exact, key=_row_score), "exact"

    if year:
        same = [r for r in valid if r.get("kinopoisk_film_year") == year]
        if same:
            return max(same, key=_row_score), "kp_year"
        near = [r for r in valid
                if r.get("kinopoisk_film_year") is not None
                and abs(r["kinopoisk_film_year"] - year) <= YEAR_REUSE_TOLERANCE]
        if near:
            return max(near, key=_row_score), "kp_near"
        if len(valid) == 1 and (valid[0]["year"] or 0) == 0 \
                and valid[0].get("kinopoisk_film_year") is None:
            return valid[0], "single"
        return None, "miss"

    ids = {r.get("kinopoisk_id") for r in valid if r.get("found")}
    if len(ids) <= 1:
        return max(valid, key=_row_score), "title"
    return None, "ambiguous"


def save_rating(conn, key, year, title, kp, imdb, kinopoisk_id, kp_name, kp_year):
    """Записывает/обновляет результат. Пустые имя/год не затирают уже сохранённые."""
    found = 1 if kinopoisk_id else 0
    conn.execute(
        "INSERT INTO ratings(norm_key,year,title,kp_rating,imdb_rating,kinopoisk_id,"
        "kinopoisk_film_name,kinopoisk_film_year,found,fetched_at) VALUES(?,?,?,?,?,?,?,?,?,?) "
        "ON CONFLICT(norm_key,year) DO UPDATE SET "
        "title=excluded.title, kp_rating=excluded.kp_rating, imdb_rating=excluded.imdb_rating, "
        "kinopoisk_id=COALESCE(excluded.kinopoisk_id, ratings.kinopoisk_id), "
        "kinopoisk_film_name=COALESCE(NULLIF(excluded.kinopoisk_film_name,''),"
        " ratings.kinopoisk_film_name), "
        "kinopoisk_film_year=COALESCE(excluded.kinopoisk_film_year, ratings.kinopoisk_film_year), "
        "found=excluded.found, fetched_at=excluded.fetched_at",
        (key, year, title, kp, imdb, kinopoisk_id, kp_name, kp_year, found,
         date.today().isoformat()))
    conn.commit()


# ---------------------------------------------------------------------------
# Обработка EPG
# ---------------------------------------------------------------------------
CHAN_START_RE = re.compile(r'<channel id="([^"]+)"\s*>')
DISP_NAME_RE = re.compile(r"<display-name(?:\s[^>]*)?>(.*?)</display-name>")
PROG_START_RE = re.compile(r'^\s*<programme\s[^>]*?channel="([^"]+)"')
TITLE_LINE_RE = re.compile(r"^(\s*<title(?:\s[^>]*)?>)(.*?)(</title>)([^\r\n]*)([\r\n]*)$")
_PROG_START_TIME_RE = re.compile(r'start="(\d{8})(\d{6})')
_PROG_STOP_TIME_RE = re.compile(r'stop="(\d{8})(\d{6})')


def programme_minutes(line):
    """Длительность <programme> в минутах (stop - start).
    None — время не распознано (тогда показ НЕ считается коротким)."""
    m1, m2 = _PROG_START_TIME_RE.search(line), _PROG_STOP_TIME_RE.search(line)
    if not (m1 and m2):
        return None
    try:
        t1 = datetime.strptime(m1.group(1) + m1.group(2), "%Y%m%d%H%M%S")
        t2 = datetime.strptime(m2.group(1) + m2.group(2), "%Y%m%d%H%M%S")
    except ValueError:
        return None
    return (t2 - t1).total_seconds() / 60.0


def open_epg_text(path):
    """Текстовый поток EPG. gzip определяется по магическим байтам (\\x1f\\x8b),
    а не по расширению: выходной файл всегда пишется как gzip, даже если имя .xml.
    """
    with open(path, "rb") as probe:
        if probe.read(2) == b"\x1f\x8b":
            return io.TextIOWrapper(gzip.open(path, "rb"), encoding="utf-8", newline="")
    return open(path, encoding="utf-8", newline="")


def build_name_to_ids(f):
    """Читает секцию <channel> (до первого <programme>): название канала -> set(epg_id)."""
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
    mem_cache = {}          # (norm_key, year) -> (kp, imdb) — на время этого прогона
    seen_keys = set()
    dur_ok = True           # текущий <programme> достаточно длинный, чтобы быть фильмом
    api_exhausted = False
    exhausted_reason = ""
    start_day = None
    time_up = False          # лимит времени: названия больше не обрабатываются
    start_ts = time.monotonic()
    limit_s = args.time_limit_minutes * 60 if args.time_limit_minutes > 0 else None

    def in_window():
        return from_date is None or start_day is None or start_day >= from_date

    def may_query():
        return (pool is not None and not api_exhausted and not time_up and in_window()
                and (args.max_api_calls is None or stats["api_calls"] < args.max_api_calls))

    def handle_title(title_text):
        """Возвращает суффикс для <title> ('' если нечего добавлять)."""
        nonlocal api_exhausted, exhausted_reason
        key, year = title_key(title_text)
        if not key:
            stats["no_rating"] += 1
            return ""
        stats["titles"] += 1
        if not dur_ok:                      # короткий показ (< MIN_FILM_MINUTES) — не фильм
            stats["short_skips"] += 1
            return ""
        mk = (key, year)
        seen_keys.add(mk)

        if mk in mem_cache:
            kp, imdb = mem_cache[mk]
        else:
            kp = imdb = None
            store = True
            row, how = get_rating(conn, key, year)
            if row is not None:
                stats["cache_hits"] += 1
                if how != "exact":
                    stats["db_reused"] += 1     # тот же фильм под другим написанием/годом
                kp, imdb = row["kp_rating"], row["imdb_rating"]
                kp_id = row["kinopoisk_id"]
                # KP известен, IMDb нет — дозапрашиваем только детали (1 запрос)
                if not kp_only and kp and not imdb and kp_id and may_query():
                    try:
                        _, d_imdb = pool.details(kp_id)
                        stats["api_calls"] += 1
                        if d_imdb is not None:
                            imdb = d_imdb
                            save_rating(conn, key, row["year"] or 0, title_text, kp, imdb,
                                        kp_id, row["kinopoisk_film_name"],
                                        row["kinopoisk_film_year"])
                    except QuotaExhausted as e:
                        api_exhausted, exhausted_reason = True, str(e)
                    except Exception as e:
                        stats["api_errors"] += 1
                        if verbose:
                            print(f"    ! ошибка API (детали) для «{title_text[:50]}»: {e}")
            elif pool is not None and not api_exhausted:
                if args.max_api_calls is not None and stats["api_calls"] >= args.max_api_calls:
                    api_exhausted, exhausted_reason = True, "лимит --max-api-calls"
                elif not in_window():
                    stats["window_skips"] += 1
                    store = False       # позже может быть актуальный показ этого фильма
                else:
                    try:
                        r_kp, kp_id, name, k_year = pool.search(title_text)
                        stats["api_calls"] += 1
                        if kp_id is not None and not kp_only:
                            d_kp, d_imdb = pool.details(kp_id)   # за IMDb-рейтингом
                            if d_kp is not None:
                                r_kp = d_kp
                            imdb = d_imdb
                        save_rating(conn, key, year, title_text, r_kp, imdb, kp_id, name, k_year)
                        kp = r_kp
                        if kp_id is None:
                            stats["api_notfound"] += 1
                    except QuotaExhausted as e:
                        api_exhausted, exhausted_reason = True, str(e)
                    except Exception as e:
                        stats["api_errors"] += 1     # не кэшируем — повторим при следующем показе
                        if verbose:
                            print(f"    ! ошибка API для «{title_text[:50]}»: {e}")
            if store:
                mem_cache[mk] = (kp, imdb)

        parts = []
        s_kp, s_imdb = fmt_rating(kp), fmt_rating(imdb)
        if s_kp is not None:
            parts.append(f"| КП: {s_kp}")
        if s_imdb is not None:
            parts.append(f"IMDB: {s_imdb}")
        if parts:
            stats["titled"] += 1
            return " " + " / ".join(parts)
        stats["no_rating"] += 1
        return ""

    # --inplace: вход и выход — один файл; gzip.open(out,"wb") усёк бы его прямо
    # во время чтения. Пишем во временный файл и атомарно заменяем им исходный.
    write_path = out_path
    inplace = (os.path.exists(out_path) and os.path.exists(src_path)
               and os.path.samefile(src_path, out_path))
    if inplace:
        write_path = out_path + ".tmp"

    with open_epg_text(src_path) as fin, gzip.open(write_path, "wb") as fout:
        in_prog = False
        title_done = False
        multiline_buf = []
        line_no = 0
        for line in fin:
            line_no += 1
            # лимит времени: сверяем часы раз в 4096 строк, чтобы не дёргать clock на каждой
            if limit_s is not None and not time_up and (line_no & 4095) == 0 \
                    and time.monotonic() - start_ts >= limit_s:
                time_up = True
                stats["timed_out"] = 1
                print(f"\n! достигнут лимит времени ({args.time_limit_minutes} мин): "
                      f"названия больше не обрабатываются, остаток файла дописывается как есть",
                      flush=True)
            term = "\r\n" if line.endswith("\r\n") else ("\n" if line.endswith("\n") else "")
            out_line = line

            if in_prog and not title_done and not time_up:
                tm = TITLE_LINE_RE.match(line)
                if tm:
                    raw = _RATING_SUFFIX_RE.sub("", tm.group(2)).rstrip()
                    inner = html.unescape(raw).strip()
                    suffix = handle_title(inner) if inner else ""
                    out_line = tm.group(1) + raw + suffix + tm.group(3) + tm.group(4) + term
                    title_done = True
                elif "<title" in line or multiline_buf:
                    # редкий многострочный <title>: буферизуем ВСЕ строки до </title>,
                    # иначе промежуточные строки запишутся без открывающего тега
                    multiline_buf.append(line)
                    out_line = None
                    if "</title>" in line:
                        full = "".join(multiline_buf)
                        m2 = re.search(r"(<title(?:\s[^>]*)?>)(.*?)(</title>)(.*)$", full, re.S)
                        if m2:
                            raw = _RATING_SUFFIX_RE.sub("", m2.group(2)).rstrip()
                            inner = html.unescape(raw).strip()
                            suffix = handle_title(inner) if inner else ""
                            out_line = m2.group(1) + raw + suffix + m2.group(3) + m2.group(4)
                        else:
                            out_line = full
                        multiline_buf = []
                        title_done = True
                elif "</programme>" in line:
                    if multiline_buf:               # незакрытый <title> — отдаём как есть
                        for b in multiline_buf:
                            fout.write(b.encode("utf-8"))
                        multiline_buf = []
                    stats["no_title"] += 1
                    title_done = True

            if in_prog and "</programme>" in line and not multiline_buf:
                in_prog = False

            if not in_prog:
                pm = PROG_START_RE.match(line)
                if pm and pm.group(1) in target_ids:
                    stats["programmes"] += 1
                    mins = programme_minutes(line)
                    # stop - start не распознан -> не считаем коротким (лишняя проверка не вредит)
                    dur_ok = mins is None or mins >= args.min_film_minutes
                    sm = re.search(r'start="(\d{8})', line)
                    try:
                        start_day = datetime.strptime(sm.group(1), "%Y%m%d").date() if sm else None
                    except Exception:
                        start_day = None
                    in_prog, title_done = True, False

            if out_line is not None:
                fout.write(out_line.encode("utf-8"))

            if verbose and stats["api_calls"] and stats["api_calls"] % 50 == 0:
                print(f"    ... названий запрошено в API: {stats['api_calls']}", flush=True)

    # --inplace: атомарно заменяем исходный файл готовым (иначе — обычный выход)
    if inplace:
        os.replace(write_path, out_path)

    if api_exhausted and not verbose:
        print(f"\n! исчерпан {exhausted_reason} — часть названий будет "
              f"обработана при следующем запуске (счётчик в БД).")
    stats["unique_titles"] = len(seen_keys)
    return stats


def dry_run_stats(conn, src_path, target_ids, min_film_minutes=MIN_FILM_MINUTES,
                  time_limit_minutes=MAX_RUN_MINUTES):
    """Считает статистику без записи и без API. Короткие показы (< min_film_minutes)
    пропускаются так же, как в process_epg — они не потребовали бы запросов к API.
    По достижении time_limit_minutes подсчёт прекращается (как в process_epg)."""
    stats = collections.Counter()
    seen = set()
    in_prog = False
    dur_ok = True
    ml_buf = []               # буфер многострочного <title> (только для статистики)
    time_up = False
    start_ts = time.monotonic()
    limit_s = time_limit_minutes * 60 if time_limit_minutes > 0 else None
    line_no = 0
    with open_epg_text(src_path) as fin:
        for line in fin:
            line_no += 1
            if limit_s is not None and not time_up and (line_no & 4095) == 0 \
                    and time.monotonic() - start_ts >= limit_s:
                time_up = True
                stats["timed_out"] = 1
            if time_up:
                continue
            if not in_prog:
                pm = PROG_START_RE.match(line)
                if pm and pm.group(1) in target_ids:
                    stats["programmes"] += 1
                    mins = programme_minutes(line)
                    dur_ok = mins is None or mins >= min_film_minutes
                    in_prog = True
            else:
                tm = TITLE_LINE_RE.match(line)
                if tm:
                    if dur_ok:
                        k = title_key(tm.group(2))
                        if k[0]:
                            seen.add(k)
                    else:
                        stats["short_skips"] += 1
                    in_prog = False
                elif ml_buf:
                    # продолжаем копить строки многострочного <title>
                    ml_buf.append(line)
                    if "</title>" in line:
                        full = "".join(ml_buf)
                        m2 = re.search(r"<title(?:\s[^>]*)?>(.*?)</title>", full, re.S)
                        if m2 and dur_ok:
                            k = title_key(m2.group(1))
                            if k[0]:
                                seen.add(k)
                        elif not dur_ok:
                            stats["short_skips"] += 1
                        ml_buf = []
                        in_prog = False
                elif "<title" in line:
                    ml_buf = [line]          # начало многострочного <title>
                elif "</programme>" in line:
                    ml_buf = []
                    in_prog = False
    for key, year in seen:
        row, _how = get_rating(conn, key, year)
        if row is None:
            stats["need_api"] += 1
        elif row["kp_rating"] or row["imdb_rating"]:
            stats["titled"] += 1
        else:
            stats["cached_no_rating"] += 1
    stats["titles"] = len(seen)
    stats["unique_titles"] = len(seen)
    stats["no_rating"] = len(seen) - stats["titled"]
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
    ap = argparse.ArgumentParser(
        description="Рейтинги Кинопоиска/IMDb для каналов «Кино» в EPG (XMLTV).")
    ap.add_argument("--input", default=DEFAULT_INPUT,
                    help=f"входной EPG: .xml.gz или .xml (по умолчанию {DEFAULT_INPUT})")
    ap.add_argument("--output", default=None,
                    help="выходной архив (по умолчанию <имя>_rated.xml.gz)")
    ap.add_argument("--inplace", action="store_true",
                    help="записать результат поверх входного файла")
    ap.add_argument("--playlist", nargs="?", const=DEFAULT_PLAYLIST, default=None,
                    help=f"пересчитать каналы группы «{KINO_GROUP}» из m3u8 и обновить их в БД "
                         f"(без значения — {DEFAULT_PLAYLIST}). Без этого флага список каналов "
                         f"берётся из БД как есть")
    ap.add_argument("--db", default=DEFAULT_DB,
                    help=f"файл SQLite БД (по умолчанию {DEFAULT_DB})")
    ap.add_argument("--fetch-url", default=DEFAULT_FETCH_URL,
                    help="URL EPG для скачивания, если входной файл отсутствует")
    ap.add_argument("--refresh", action="store_true",
                    help="всегда качать свежий EPG с --fetch-url перед обработкой")
    ap.add_argument("--api-keys", "--api-key", dest="api_keys", default=None,
                    help="личные ключ(и) API через запятую (иначе env KINOPOISK_API_KEYS/"
                         "KINOPOISK_API_KEY / config.json)")
    ap.add_argument("--public-api-keys", "--public-api-key", dest="public_api_keys",
                    default=None,
                    help="публичные ключ(и) API через запятую (иначе env PUBLIC_API_KEYS / "
                         "PUBLIC_API_KEY / config.json); используются первыми")
    ap.add_argument("--public-daily-limit", type=int, default=PUBLIC_DAILY_LIMIT,
                    help="дневной лимит публичного ключа (0 = без лимита, по умолчанию 0)")
    ap.add_argument("--no-public-key", action="store_true",
                    help="не использовать публичные ключи, только личные")
    ap.add_argument("--kp-only", action="store_true",
                    help="только KP-рейтинги: не делать второй запрос за IMDb")
    ap.add_argument("--proxy", default=None,
                    help="прокси-префикс для API (напр. https://cors.kp556.workers.dev/); "
                         "используется автоматически после нескольких сбоев прямого доступа")
    ap.add_argument("--all-dates", action="store_true",
                    help="искать рейтинги для всех дат EPG, а не только начиная с сегодняшней")
    ap.add_argument("--max-api-calls", type=int, default=None,
                    help="лимит поисковых операций в этом запуске (страховка)")
    ap.add_argument("--min-film-minutes", type=int, default=MIN_FILM_MINUTES,
                    help=f"минимальная длительность показа (stop - start) в минутах, чтобы "
                         f"считать его фильмом; короче — запросов к БД/API нет "
                         f"(по умолчанию {MIN_FILM_MINUTES})")
    ap.add_argument("--daily-limit", type=int, default=DAILY_LIMIT,
                    help=f"дневной лимит НА КАЖДЫЙ личный ключ (по умолчанию {DAILY_LIMIT})")
    ap.add_argument("--dry-run", action="store_true",
                    help="не писать выходной файл и не дёргать API — только статистика")
    ap.add_argument("--time-limit-minutes", type=int, default=MAX_RUN_MINUTES,
                    help=f"лимит времени работы в минутах (GitHub Actions даёт заданию 6 ч; "
                         f"по достижении лимита обработка названий прекращается, файл дописывается "
                         f"как есть; 0 = без лимита; по умолчанию {MAX_RUN_MINUTES})")
    ap.add_argument("--verbose", action="store_true", help="подробный вывод")
    args = ap.parse_args(argv)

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

    # --- БД, ключи ----------------------------------------------------------
    conn = open_db(args.db)
    keys, public_keys, key_src, pub_src = load_api_keys(args)

    pool = None
    if not args.dry_run:
        if keys or public_keys:
            pool = ApiPool(conn, keys, public_keys=public_keys, daily_limit=args.daily_limit,
                           public_daily_limit=args.public_daily_limit,
                           proxy=args.proxy, verbose=args.verbose)
            pub_lim = ("без дневного лимита" if args.public_daily_limit <= 0
                       else f"{args.public_daily_limit}/день")
            if public_keys:
                ids = ", ".join("…" + _key_id(k) for k in public_keys)
                print(f"-- API: публичных ключей: {len(public_keys)} ({pub_lim}): {ids}")
            else:
                print("-- API: публичные ключи не заданы")
            print(f"   личных ключей: {len(keys)} (источник: {key_src or '—'}) | "
                  f"по {args.daily_limit}/день, бюджет {len(keys) * args.daily_limit}"
                  + (f" | публичные: {pub_src}" if public_keys else ""))
            exhausted = pool.sync_quotas()   # сверка расхода с сервером до первого запроса
            if exhausted:
                print(f"   сервер подтвердил исчерпание дневной квоты: {exhausted} из {len(pool.keys)}")
        else:
            print("   ! API-ключи не заданы — используются только записи из локальной БД")

    ratings_total = conn.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
    if args.playlist:
        if not os.path.exists(args.playlist):
            sys.exit(f"плейлист не найден: {args.playlist}")
        n_new, n_del = save_playlist_channels(conn, args.playlist, KINO_GROUP)
        print(f"-- плейлист {args.playlist}: каналов группы «{KINO_GROUP}»: {n_new}"
              + (f" | удалено устаревших: {n_del}" if n_del else ""))
    total_in_db = conn.execute("SELECT COUNT(*) FROM channels").fetchone()[0]
    print(f"-- БД: {args.db} | каналов «{KINO_GROUP}»: {total_in_db} | "
          f"записей рейтингов: {ratings_total}")
    if not total_in_db:
        print(f"   ! список каналов пуст — запустите с --playlist [{DEFAULT_PLAYLIST}]")

    # --- проход 1: названия каналов -> epg_id -------------------------------
    with open_epg_text(args.input) as f1:
        name2ids = build_name_to_ids(f1)
    target_ids, unmatched = set(), []
    for num, cname in conn.execute("SELECT num,name FROM channels"):
        ids = name2ids.get(cname.strip())
        if ids:
            i = sorted(ids)[0]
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
    if args.dry_run:
        stats = dry_run_stats(conn, args.input, target_ids, args.min_film_minutes,
                              args.time_limit_minutes)
    else:
        stats = process_epg(conn, args.input, out_path, target_ids, pool, args)
    if pool is not None:
        stats["http_requests"] = pool.http_requests
        stats["public_requests"] = pool.public_requests

    print(f"== готово за {time.time() - t0:.1f} c")
    print("-- итоги:")
    print(f"   программ целевых каналов:        {stats.get('programmes', 0)}")
    print(f"   заголовков просмотрено:          {stats.get('titles', 0)} "
          f"(уникальных названий: {stats.get('unique_titles', 0)})")
    print(f"   получено рейтингов (в EPG):      {stats.get('titled', 0)}")
    if args.dry_run:
        print(f"   уже в локальной БД:              {stats.get('titled', 0)} "
              f"(в кэше без рейтинга: {stats.get('cached_no_rating', 0)})")
        print(f"   потребовали бы запросов к API:   {stats.get('need_api', 0)}")
    else:
        print(f"   взято из БД (без API):           {stats.get('cache_hits', 0)} "
              f"(в т.ч. повторы названий: {stats.get('db_reused', 0)})")
        print(f"   поисковых операций в API:        {stats.get('api_calls', 0)} "
              f"(HTTP-запросов: {stats.get('http_requests', 0)}, "
              f"публичным ключом: {stats.get('public_requests', 0)}, "
              f"ошибок: {stats.get('api_errors', 0)}, не найдено: {stats.get('api_notfound', 0)})")
        if stats.get("window_skips"):
            print(f"   пропущено (дата раньше сегодня): {stats['window_skips']}")
        if stats.get("short_skips"):
            print(f"   пропущено (не фильм, < {args.min_film_minutes} мин): "
                  f"{stats['short_skips']}")
        size = os.path.getsize(out_path) / 1e6 if os.path.exists(out_path) else 0
        print(f"   выходной архив:                  {out_path} ({size:.1f} МБ)")
        if pool is not None:
            print("-- расход лимитов за сегодня:")
            used_total = 0
            for k in pool.keys:
                cnt = pool.used.get(k, 0)
                used_total += cnt
                lim = pool.limit_for(k)
                lim_s = "∞" if lim <= 0 else str(lim)
                mark = " (публичный)" if pool.is_public(k) else ""
                state = " [отключён]" if k in pool.bad else ""
                print(f"     ключ …{_key_id(k)}{mark}: {cnt}/{lim_s}{state}")
            print(f"   всего запросов сегодня: {used_total}")
    if stats.get("timed_out"):
        print(f"   ! достигнут лимит времени ({args.time_limit_minutes} мин) — остальные "
              f"названия записаны без рейтинговых суффиксов")
    conn.close()


if __name__ == "__main__":
    main()