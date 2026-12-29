#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
CaseList Fetcher (HTTP-only, no browser window)
===============================================
Login is done by the program with HTTP requests, from the HAR flow:
    GET  /Login/Authenticate                  (login page + cookies)
    POST /Login/CheckPersonLogin              (national code + person password)
    POST /Login/CheckPersonOtpLogin           (temporary SMS password)
    <handoff>                                 (tokenId form -> session cookie)

The handoff address is not guessed. It is read from the JavaScript of the
login page (inline scripts and linked .js files).

Then the case list is fetched:
    POST /ResultCase/GetCaseListForLawyer

Captcha: GET /Login/GetCaptchaImage returns {"Id","Url"} (base64 image).
The user types the code; the same Id is sent back in CheckPersonLogin.

Requirements:
    pip install jdatetime
Usage:
    python eblagh_viewer_enhanced.py
"""

import base64
import hashlib
import hmac
import gzip
import html as html_lib
import http.client
import http.cookiejar
import json
import os
import re
import secrets
import shutil
import ssl
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
import zlib
from datetime import datetime, timedelta, date
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse, parse_qs, quote

try:
    import jdatetime
except ImportError:
    jdatetime = None

CASELIST_LOGIN_URL = "https://resultcase.adliran.ir/ResultCase/CaseListForLawyer"
CASELIST_HOST = "resultcase.adliran.ir"
SSO_HOST = "iehraz.adliran.ir"
SSO_BASE = "https://" + SSO_HOST
# --- License settings -------------------------------------------------------
# راهنما: LICENSE-SETUP.txt
# مقادیر زیر از فایل license_config.json کنار برنامه (یا کنار exe) خوانده
# می‌شود. متغیر محیطی فقط برای تست است. وقتی فایل باشد، مقدار فایل برنده است.
# اگر PRODUCT_CODE یا PUBLIC_KEY_N_HEX خالی باشد، برنامه بدون لایسنس می‌ماند
# و فعال‌سازی کار نمی‌کند. کلید خصوصی هرگز در برنامه نیست.
def _load_license_config():
    cfg = {}
    here = Path(__file__).resolve().parent
    if getattr(sys, "frozen", False):
        here = Path(sys.executable).resolve().parent
    for cand in (here / "license_config.json",
                 Path(os.getcwd()) / "license_config.json"):
        try:
            data = json.loads(cand.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                cfg = data
                break
        except Exception:
            pass
    return cfg


_LIC_CFG = _load_license_config()
LICENSE_SERVER = str(_LIC_CFG.get("license_server") or
                     os.environ.get("EBLAGH_LICENSE_SERVER") or
                     "https://alirezarouhani.ir").strip().rstrip("/") or \
    "https://alirezarouhani.ir"
PRODUCT_CODE = str(_LIC_CFG.get("product_code") or
                   os.environ.get("EBLAGH_PRODUCT_CODE") or "").strip()
PUBLIC_KEY_N_HEX = str(_LIC_CFG.get("public_key_n_hex") or
                       os.environ.get("EBLAGH_LICENSE_PUBLIC_N") or "").strip()
PUBLIC_KEY_E_HEX = str(_LIC_CFG.get("public_key_e_hex") or
                       os.environ.get("EBLAGH_LICENSE_PUBLIC_E") or "010001").strip()
FILE_KEY_B64 = str(_LIC_CFG.get("file_key_b64") or
                   "H5SICXHxC1tLJOn6aWz/9P9PWtry5pLE6TceQ5mQhyk=").strip()
EXPIRY_WARN_DAYS = 7
OFFLINE_CHECK_SECONDS = 24 * 3600  # اگر تا این مدت چک آنلاین موفق نبود، قفل
LICENSE_CHECK_SECONDS = 600        # وقتی سرور در دسترس است، هر ۱۰ دقیقه لایسنس بررسی و بروز می‌شود
CLOCK_SKEW_SECONDS = 3600
# اختیاری: اثر انگشت SHA-256 گواهی سرور لایسنس (برای جلوگیری از جایگزینی گواهی)
TLS_PIN_SHA256 = str(_LIC_CFG.get("tls_pin_sha256") or
                     os.environ.get("EBLAGH_LICENSE_TLS_PIN") or "").strip().lower()
# مهلت آفلاین: اگر تا این مدت چک آنلاین موفق نبود، برنامه قفل می‌شود.
OFFLINE_LIMIT_SECONDS = 24 * 3600
LICENSE_NET_LOCK = threading.Lock()
FATAL_LICENSE_CODES = {"NOT_FOUND", "REVOKED", "EXPIRED", "DEVICE_MISMATCH", "DEVICE_BLOCKED"}


def _app_dir():
    import platform as _platform
    if os.name == "nt":
        return Path(os.environ.get("APPDATA") or Path.home()) / "EblaghViewer"
    if _platform.system() == "Darwin":
        return Path.home() / "Library" / "Application Support" / "EblaghViewer"
    return Path.home() / ".local" / "share" / "EblaghViewer"


APP_DIR = _app_dir()
APP_DIR.mkdir(parents=True, exist_ok=True)
LICENSE_FILE = APP_DIR / "license.prvlic"  # legacy single file; now only a marker
LICENSES_DIR = APP_DIR / "licenses"        # one encrypted file per national id
ACTIVE_USER_FILE = APP_DIR / "active_user.json"
SYSTEM_CODE_FILE = APP_DIR / "system.id"
DISK_CACHE_FILE = APP_DIR / "adliran_cache.json"  # legacy; cache is per user now
LICENSES_DIR.mkdir(parents=True, exist_ok=True)
USER_AGENT = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/109.0.0.0 Safari/537.36")

APP_SERVER = [None]
APP_WAKE = [None]


def _icon_path():
    if getattr(sys, "frozen", False):
        cands = [Path(getattr(sys, "_MEIPASS", "")) / "app_icon.png",
                 Path(sys.executable).resolve().parent / "app_icon.png"]
    else:
        cands = [Path(__file__).resolve().parent / "app_icon.png",
                 Path(os.getcwd()) / "app_icon.png"]
    for c in cands:
        try:
            if c.is_file():
                return c
        except Exception:
            pass
    return None


SYSTEM = {
    "key": "caselist",
    "system_name": "ResultCaseService",
    "login_title": "سامانه اطلاع رساني پرونده- حقيقي",
    "return_url": CASELIST_LOGIN_URL,
    "verify_url": CASELIST_LOGIN_URL,
    "verify_marker": "ResultCaseApp",
}

ENOTICE_HOST = "eblagh1.adliran.ir"
ENOTICE_BASE = "https://" + ENOTICE_HOST
ENOTICE = {
    "key": "enotice",
    "system_name": "ENoticeServices",
    "login_title": "سامانه ابلاغ الكترونيك قضايي",
    "return_url": ENOTICE_BASE + "/ENotice/Index",
    "verify_url": ENOTICE_BASE + "/Notice/Home/GetNewEnoticeCount",
    "verify_marker": "",
    "verify_json": True,
}
ENOTICE_INDEX_URL = ENOTICE_BASE + "/ENotice/Index"
SYSTEMS = {"caselist": SYSTEM, "enotice": ENOTICE}
TARGET_FILE = Path(os.environ.get("TEMP", ".")) / "eblagh_targets.json"
TARGETS = {"caselist": True, "enotice": False}
ENOTICE_CACHE = {"docs": [], "count": 0, "at": 0.0, "error": None, "key": None, "new_ids": [], "new_count": None}
ENOTICE_VIEW = {"from": "", "to": ""}
SYSTEM_NAMES = {"caselist": "لیست پرونده‌ها", "enotice": "ابلاغ‌ها"}
TARGET_STATE = {"caselist": {"ok": False, "at": "", "error": None},
                "enotice": {"ok": False, "at": "", "error": None}}

CACHE_DIR = APP_DIR / "cache"
CACHE_DIR.mkdir(parents=True, exist_ok=True)
CACHE_TTL_SECONDS = 60 * 60  # 1 ساعت


# --------------------------------------------------------------------------- #
# License                                                                     #
# --------------------------------------------------------------------------- #
class LicenseError(Exception):
    def __init__(self, message, code="", fatal=False):
        super().__init__(message)
        self.code = code or "ERROR"
        self.fatal = bool(fatal)


LICENSE_RECORD = [None]
LICENSE_USER = [""]  # national id of the active license holder
ACCOUNT_SWITCH = [False]  # wait for the user to choose another account after logout
_LICENSE_LOCK = threading.RLock()
LICENSE_MAGIC = b"PRVLIC01"
LEGACY_LICENSE_MAGIC = b"PRVLIC01"


def _lic_norm(value):
    return normalize_digits(value).replace(" ", "").upper()


def _lic_digits(value):
    return re.sub(r"\D", "", normalize_digits(value or ""))


def secure_server(server):
    server = str(server or "").strip().rstrip("/")
    low = server.lower()
    if low.startswith("https://"):
        return server
    if low.startswith("http://127.0.0.1") or low.startswith("http://localhost"):
        return server
    raise LicenseError("آدرس سرور لایسنس باید https باشد.", code="BAD_SERVER")


def get_system_code():
    try:
        code = SYSTEM_CODE_FILE.read_text(encoding="utf-8").strip()
    except Exception:
        code = ""
    if not code:
        h = uuid.uuid4().hex.upper()
        code = "%s-%s-%s" % (h[0:4], h[4:8], h[8:12])
        try:
            APP_DIR.mkdir(parents=True, exist_ok=True)
            SYSTEM_CODE_FILE.write_text(code, encoding="utf-8")
        except Exception:
            pass
    return code


def token_payload(product, mobile, nid, system, bucket):
    return "tok2|%s|%s|%s|%s|%s" % (
        _lic_norm(product), _lic_norm(mobile), _lic_norm(nid),
        _lic_norm(system), int(bucket))


def rsa_verify(payload_text, signature_b64, n_hex, e_hex):
    try:
        sig = base64.b64decode(signature_b64 or "")
        n = int(str(n_hex).strip(), 16)
        e = int(str(e_hex or "010001").strip(), 16)
        s_int = int.from_bytes(sig, "big")
        if s_int >= n:
            return False
        k = (n.bit_length() + 7) // 8
        em = pow(s_int, e, n).to_bytes(k, "big")
        digest = hashlib.sha256(payload_text.encode("utf-8")).digest()
        prefix = bytes.fromhex("3031300d060960864801650304020105000420")
        t = prefix + digest
        if k < len(t) + 11:
            return False
        expected = b"\x00\x01" + b"\xff" * (k - len(t) - 3) + b"\x00" + t
        return hmac.compare_digest(em, expected)
    except Exception:
        return False


def _lic_file_key(salt):
    raw = base64.b64decode(FILE_KEY_B64)
    return hashlib.pbkdf2_hmac("sha256", raw, salt, 200000, dklen=32)


def _xor_stream(key, nonce, data):
    out = bytearray()
    counter = 0
    while len(out) < len(data):
        out += hmac.new(key, nonce + counter.to_bytes(8, "big"),
                        hashlib.sha256).digest()
        counter += 1
    return bytes(a ^ b for a, b in zip(data, out))


def _lic_user_id(nid):
    nid = _lic_digits(nid or "")
    return nid


def _lic_file_for(nid):
    nid = _lic_user_id(nid)
    if not nid:
        return None
    return LICENSES_DIR / ("license_%s.prvlic" % re.sub(r"[^0-9A-Za-z_-]", "_", nid))


def _write_lic_file(path, record):
    APP_DIR.mkdir(parents=True, exist_ok=True)
    path.parent.mkdir(parents=True, exist_ok=True)
    salt = secrets.token_bytes(16)
    nonce = secrets.token_bytes(16)
    plain = json.dumps(record, ensure_ascii=False).encode("utf-8")
    key = _lic_file_key(salt)
    cipher = _xor_stream(key, nonce, plain)
    tag = hmac.new(key, LICENSE_MAGIC + salt + nonce + cipher,
                   hashlib.sha256).digest()
    path.write_bytes(LICENSE_MAGIC + salt + nonce + cipher + tag)


def _read_lic_file(path):
    try:
        raw = path.read_bytes()
        head = len(LICENSE_MAGIC) + 16 + 16
        if len(raw) < head + 32 or not raw.startswith(LICENSE_MAGIC):
            return None
        o = len(LICENSE_MAGIC)
        salt = raw[o:o + 16]
        nonce = raw[o + 16:head]
        cipher = raw[head:-32]
        tag = raw[-32:]
        key = _lic_file_key(salt)
        expect = hmac.new(key, LICENSE_MAGIC + salt + nonce + cipher,
                          hashlib.sha256).digest()
        if not hmac.compare_digest(tag, expect):
            return None
        rec = json.loads(_xor_stream(key, nonce, cipher).decode("utf-8"))
        return rec if isinstance(rec, dict) else None
    except Exception:
        return None


def _active_user_id():
    if ACCOUNT_SWITCH[0]:
        return ""
    if LICENSE_USER[0]:
        return LICENSE_USER[0]
    try:
        data = json.loads(ACTIVE_USER_FILE.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            nid = _lic_user_id(data.get("national_id") or "")
            if nid:
                LICENSE_USER[0] = nid
                return nid
    except Exception:
        pass
    # legacy single file becomes the active user (moved on first use)
    rec = _read_lic_file(LICENSE_FILE) if LICENSE_FILE.exists() else None
    if rec:
        nid = _lic_user_id(rec.get("national_id") or "")
        if nid:
            LICENSE_USER[0] = nid
            return nid
    return ""


def _set_active_user(nid):
    nid = _lic_user_id(nid)
    LICENSE_USER[0] = nid
    try:
        if nid:
            ACTIVE_USER_FILE.write_text(
                json.dumps({"national_id": nid}, ensure_ascii=False), encoding="utf-8")
        elif ACTIVE_USER_FILE.exists():
            ACTIVE_USER_FILE.unlink(missing_ok=True)
    except Exception:
        pass


def save_license(record, nid=None):
    nid = _lic_user_id(nid or (record or {}).get("national_id") or LICENSE_USER[0])
    if not nid:
        nid = _lic_user_id(record.get("national_id") or "")
    if not nid:
        return
    _write_lic_file(_lic_file_for(nid), record)
    # NOTE: saving a license does not by itself change the active user.
    # activate_license() and select_license_user() set the active user.


def load_license_record(nid=None):
    explicit_nid = nid is not None and bool(str(nid).strip())
    if not explicit_nid and ACCOUNT_SWITCH[0]:
        return None
    nid = _lic_user_id(nid or LICENSE_USER[0] or _active_user_id())
    path = _lic_file_for(nid) if nid else None
    rec = _read_lic_file(path) if path and path.exists() else None
    if rec is None and nid:
        # legacy single license file for this user
        leg = _read_lic_file(LICENSE_FILE) if LICENSE_FILE.exists() else None
        if leg and _lic_user_id(leg.get("national_id") or "") == nid:
            rec = leg
            try:
                save_license(rec, nid)
                LICENSE_FILE.unlink(missing_ok=True)
            except Exception:
                pass
    if rec is None and not nid:
        leg = _read_lic_file(LICENSE_FILE) if LICENSE_FILE.exists() else None
        if leg:
            rec = leg
            lnid = _lic_user_id(rec.get("national_id") or "")
            if lnid:
                try:
                    save_license(rec, lnid)
                    LICENSE_FILE.unlink(missing_ok=True)
                except Exception:
                    pass
    return rec


def list_license_users():
    users = []
    try:
        for path in sorted(LICENSES_DIR.glob("license_*.prvlic")):
            rec = _read_lic_file(path)
            if rec:
                nid = _lic_user_id(rec.get("national_id") or "")
                if nid and nid not in users:
                    users.append(nid)
    except Exception:
        pass
    if not users:
        leg = _read_lic_file(LICENSE_FILE) if LICENSE_FILE.exists() else None
        if leg:
            nid = _lic_user_id(leg.get("national_id") or "")
            if nid:
                users.append(nid)
    return users


def reset_license(nid=None, all_users=False):
    with _LICENSE_LOCK:
        targets = []
        if all_users:
            targets = list_license_users()
        elif nid or _lic_user_id(nid or ""):
            targets = [_lic_user_id(nid)]
        elif LICENSE_USER[0]:
            targets = [LICENSE_USER[0]]
        else:
            targets = list_license_users()
        for t in targets:
            if not t:
                continue
            for pth in (_lic_file_for(t),):
                try:
                    if pth and pth.exists():
                        pth.unlink(missing_ok=True)
                except Exception:
                    pass
            # legacy file belongs to whoever it holds
            try:
                if LICENSE_FILE.exists():
                    leg = _read_lic_file(LICENSE_FILE)
                    if leg and _lic_user_id(leg.get("national_id") or "") == t:
                        LICENSE_FILE.unlink(missing_ok=True)
            except Exception:
                pass
            # per-user data of this user is removed with his license
            try:
                uf = user_cache_file(t)
                if uf.exists():
                    uf.unlink(missing_ok=True)
            except Exception:
                pass
            try:
                udir = user_cache_dir(t)
                if udir.exists():
                    shutil.rmtree(udir, ignore_errors=True)
            except Exception:
                pass
        if all_users or (targets and LICENSE_USER[0] in targets):
            LICENSE_RECORD[0] = None
            LICENSE_USER[0] = ""
            try:
                if ACTIVE_USER_FILE.exists():
                    ACTIVE_USER_FILE.unlink(missing_ok=True)
            except Exception:
                pass
        LICENSE_INFO.clear()
        LICENSE_INFO.update({"valid": False})


class _LicenseNoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise LicenseError("سرور لایسنس مسیر درخواست را تغییر داد. اتصال امن برقرار نشد.",
                           code="BAD_REDIRECT")


def _license_ssl_context():
    ctx = ssl.create_default_context()
    try:
        ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    except Exception:
        pass
    return ctx


def _license_https_handler():
    ctx = _license_ssl_context()
    pin = TLS_PIN_SHA256.replace(":", "").lower()
    if not pin:
        return urllib.request.HTTPSHandler(context=ctx)

    class _PinnedConn(http.client.HTTPSConnection):
        def connect(self):
            http.client.HTTPSConnection.connect(self)
            try:
                der = self.sock.getpeercert(binary_form=True) or b""
                got = hashlib.sha256(der).hexdigest().lower()
            except Exception:
                got = ""
            if not got or not hmac.compare_digest(got, pin):
                try:
                    self.sock.close()
                except Exception:
                    pass
                raise ssl.SSLError("certificate pin mismatch")

    class _PinnedHTTPSHandler(urllib.request.HTTPSHandler):
        def https_open(self, req):
            return self.do_open(_PinnedConn, req, context=ctx)

    return _PinnedHTTPSHandler()


def fetch_license(server, license_key, mobile, nid, system_code):
    server = secure_server(server)
    fields = {
        "license_key": str(license_key or "").strip(),
        "mobile": _lic_digits(mobile),
        "national_id": _lic_digits(nid),
        "system_code": str(system_code or "").strip(),
    }
    if PRODUCT_CODE:
        fields["product_code"] = PRODUCT_CODE
    data = urllib.parse.urlencode(fields).encode("utf-8")
    req = urllib.request.Request(
        server + "/api/license/verify", data=data,
        headers={"User-Agent": "Mozilla/5.0",
                 "Content-Type": "application/x-www-form-urlencoded",
                 "Accept": "application/json"})
    opener = urllib.request.build_opener(_LicenseNoRedirect(), _license_https_handler())
    status = 200
    try:
        with opener.open(req, timeout=15) as r:
            raw = r.read(65537)
    except LicenseError:
        raise
    except urllib.error.HTTPError as exc:
        status = exc.code
        try:
            raw = exc.read(65537)
        except Exception:
            raw = b""
    except ssl.SSLError:
        raise LicenseError("اتصال امن به سرور لایسنس برقرار نشد. اتصال اینترنت یا فیلترشکن را بررسی کنید.",
                           code="NETWORK")
    except urllib.error.URLError as exc:
        reason = getattr(exc, "reason", None)
        rtext = str(reason or "").lower()
        if isinstance(reason, ssl.SSLError) or "ssl" in rtext or "certificate" in rtext:
            msg = "اتصال امن به سرور لایسنس برقرار نشد. اتصال اینترنت یا فیلترشکن را بررسی کنید."
        elif "timed out" in rtext or isinstance(reason, TimeoutError):
            msg = "سرور لایسنس به موقع پاسخ نداد. کمی بعد دوباره تلاش کنید."
        elif "name or service" in rtext or "getaddrinfo" in rtext or "resolution" in rtext:
            msg = "آدرس سرور لایسنس پیدا نشد. اتصال اینترنت را بررسی کنید."
        else:
            msg = "اتصال به سرور لایسنس برقرار نشد. اینترنت خود را بررسی کنید."
        raise LicenseError(msg, code="NETWORK")
    except TimeoutError:
        raise LicenseError("سرور لایسنس به موقع پاسخ نداد. کمی بعد دوباره تلاش کنید.",
                           code="NETWORK")
    except OSError:
        raise LicenseError("اتصال به سرور لایسنس برقرار نشد. اینترنت خود را بررسی کنید.",
                           code="NETWORK")
    raw = raw or b""
    if len(raw) > 65536:
        raise LicenseError("پاسخ سرور لایسنس بیش از حد بزرگ بود.", code="BAD_RESPONSE")
    text = raw.decode("utf-8", errors="replace")
    try:
        payload = json.loads(text)
    except Exception:
        payload = None
    if not isinstance(payload, dict):
        if status == 429:
            raise LicenseError("سرور لایسنس درخواست‌های زیاد را نپذیرفت. کمی بعد دوباره تلاش کنید.",
                               code="SERVER")
        if status >= 500:
            raise LicenseError("سرور لایسنس موقتاً در دسترس نیست (HTTP %s). کمی بعد دوباره تلاش کنید." % status,
                               code="SERVER")
        raise LicenseError("پاسخ سرور لایسنس معتبر نبود.", code="BAD_RESPONSE")
    code = str(payload.get("code") or "")
    if not payload.get("success"):
        raise LicenseError(str(payload.get("message") or "لایسنس معتبر نیست."),
                           code=code or "ERROR",
                           fatal=code in FATAL_LICENSE_CODES)
    if PRODUCT_CODE and payload.get("product_code") \
            and _lic_norm(payload["product_code"]) != _lic_norm(PRODUCT_CODE):
        raise LicenseError("این لایسنس برای محصول دیگری است.", code="PRODUCT",
                           fatal=True)
    token = str(payload.get("token") or "")
    alg = str(payload.get("alg") or "").lower()
    bucket = payload.get("bucket")
    local_test = server.lower().startswith("http://127.0.0.1") or \
        server.lower().startswith("http://localhost")
    try:
        step = int(payload.get("step") or 300)
    except Exception:
        step = 300
    step = max(60, min(step, 3600))
    try:
        server_time = int(payload.get("server_time") or 0)
    except Exception:
        server_time = 0
    now = int(time.time())
    signed = bool(token) and alg not in ("", "none")
    if not PUBLIC_KEY_N_HEX and not local_test:
        raise LicenseError(
            "کلید عمومی لایسنس در برنامه تنظیم نشده است. "
            "مدیر باید PUBLIC_KEY_N_HEX را از پنل در برنامه بگذارد.",
            code="NO_PUBLIC_KEY")
    if signed:
        if not PUBLIC_KEY_N_HEX:
            raise LicenseError(
                "کلید عمومی لایسنس در برنامه تنظیم نشده است. "
                "مدیر باید PUBLIC_KEY_N_HEX را از پنل در برنامه بگذارد.",
                code="NO_PUBLIC_KEY")
        if bucket is None:
            raise LicenseError("پاسخ سرور توکن ندارد.", code="BAD_RESPONSE")
        try:
            bucket_i = int(bucket)
        except Exception:
            raise LicenseError("پاسخ سرور توکن معتبر ندارد.", code="BAD_RESPONSE")
        now_bucket = now // step
        tolerance = CLOCK_SKEW_SECONDS // step + 2
        if abs(bucket_i - now_bucket) > tolerance:
            raise LicenseError(
                "پاسخ سرور لایسنس قدیمی یا نامعتبر است. اتصال امن برقرار نشد.",
                code="STALE_TOKEN")
        if server_time and abs(server_time - now) > CLOCK_SKEW_SECONDS * 2:
            raise LicenseError(
                "ساعت کامپیوتر شما با سرور لایسنس هماهنگ نیست. ساعت را درست کنید و دوباره تلاش کنید.",
                code="CLOCK_SKEW")
        ok = False
        for cand in (bucket_i - 1, bucket_i, bucket_i + 1):
            text_payload = token_payload(
                payload.get("product_code") or PRODUCT_CODE,
                fields["mobile"], fields["national_id"], system_code, cand)
            if rsa_verify(text_payload, token, PUBLIC_KEY_N_HEX, PUBLIC_KEY_E_HEX):
                ok = True
                break
        if not ok:
            raise LicenseError("امضای توکن لایسنس معتبر نیست. اتصال امن برقرار نشد.",
                               code="BAD_TOKEN")
    else:
        # توکن امضاشده لازم است. فقط سرور آزمایشی محلی بدون کلید عمومی مجاز است.
        if not local_test or PUBLIC_KEY_N_HEX:
            raise LicenseError("پاسخ سرور لایسنس امضاشده نیست. اتصال امن برقرار نشد.",
                               code="BAD_TOKEN")
    online_only = not signed
    return {
        "server": server,
        "license_key": str(payload.get("license_key") or fields["license_key"]).strip(),
        "product_code": str(payload.get("product_code") or PRODUCT_CODE),
        "product_name": str(payload.get("product_name") or ""),
        "plan": str(payload.get("plan") or ""),
        "status": str(payload.get("status") or "active"),
        "starts_at": str(payload.get("starts_at") or ""),
        "expires_at": str(payload.get("expires_at") or ""),
        "transferable": bool(payload.get("transferable", False)),
        "lock_type": str(payload.get("lock_type") or "system"),
        "device_bound": bool(payload.get("device_bound", True)),
        "mobile": fields["mobile"],
        "national_id": fields["national_id"],
        "system_code": system_code,
        "token": token,
        "alg": alg,
        "bucket": bucket,
        "step": payload.get("step") or 300,
        "server_time": server_time,
        "online_only": online_only,
        "last_seen": max(now, server_time),
        "last_server_ok": max(now, server_time),
        "saved_at": now,
    }


def _parse_license_date(value):
    """سرور تاریخ میلادی ISO می‌فرستد. تاریخ شمسی هم قبول است."""
    text = normalize_digits(str(value or "")).strip()
    if not text:
        return None
    try:
        return date.fromisoformat(text[:10])
    except Exception:
        pass
    p = parse_persian_date(text[:10])
    if p and jdatetime is not None:
        try:
            return jdatetime.date(*p).togregorian()
        except Exception:
            return None
    return None


def _to_persian_date_str(value):
    """هر تاریخ (میلادی یا شمسی) را به شکل شمسی برمی‌گرداند."""
    greg = _parse_license_date(value)
    if greg is None:
        return str(value or "")
    if jdatetime is not None:
        try:
            jd = jdatetime.date.fromgregorian(date=greg)
            return format_persian_date(jd.year, jd.month, jd.day)
        except Exception:
            pass
    return greg.isoformat()


def _today_gregorian():
    if jdatetime is not None:
        try:
            return jdatetime.date.today().togregorian()
        except Exception:
            pass
    return date.today()


def days_left(record):
    exp = _parse_license_date((record or {}).get("expires_at"))
    if exp is None:
        return None
    return (exp - _today_gregorian()).days


def purchase_url(record=None):
    rec = record or LICENSE_RECORD[0] or {}
    server = str(rec.get("server") or LICENSE_SERVER).strip().rstrip("/")
    try:
        server = secure_server(server)
    except Exception:
        server = LICENSE_SERVER
    product = PRODUCT_CODE or str(rec.get("product_code") or "")
    if product:
        url = server + "/license/" + urllib.parse.quote(product)
    else:
        url = server + "/license"
    if not (rec.get("transferable") or str(rec.get("lock_type") or "") == "nid"):
        url += "?system=" + urllib.parse.quote(get_system_code())
    return url


def offline_overdue(record=None):
    rec = record or LICENSE_RECORD[0]
    if not rec:
        return False
    last_ok = int(rec.get("last_server_ok") or rec.get("saved_at") or 0)
    return bool(last_ok and int(time.time()) - last_ok > OFFLINE_LIMIT_SECONDS)


def license_config_missing():
    missing = []
    if not PRODUCT_CODE:
        missing.append("product_code")
    if not PUBLIC_KEY_N_HEX:
        missing.append("public_key_n_hex")
    if not LICENSE_SERVER.startswith("https://"):
        missing.append("license_server")
    return missing


def _license_public(record, error="", offline=False, locked=False):
    if not record:
        return {"valid": False, "locked": False, "error": error,
                "purchase_url": purchase_url(),
                "config_missing": license_config_missing(),
                "system_code": get_system_code()}
    left = days_left(record)
    return {
        "valid": not locked,
        "locked": bool(locked),
        "error": error,
        "offline": bool(offline),
        "product_name": record.get("product_name", ""),
        "product_code": record.get("product_code", ""),
        "plan": record.get("plan", ""),
        "status": record.get("status", ""),
        "license_key": record.get("license_key", ""),
        "mobile": record.get("mobile", ""),
        "national_id": record.get("national_id", ""),
        "starts_at": _to_persian_date_str(record.get("starts_at", "")),
        "expires_at": _to_persian_date_str(record.get("expires_at", "")),
        "days_left": left,
        "last_server_ok_str": _to_persian_date_str(
            datetime.fromtimestamp(int(record.get("last_server_ok") or 0)).strftime("%Y-%m-%d")
            ) if record.get("last_server_ok") else "",
        "offline_deadline": offline_deadline(record),
        "offline_limit_hours": OFFLINE_LIMIT_SECONDS // 3600,
        "warn": (left is not None and left <= EXPIRY_WARN_DAYS),
        "lock_type": record.get("lock_type", ""),
        "transferable": bool(record.get("transferable", False)),
        "device_bound": bool(record.get("device_bound", True)),
        "system_code": record.get("system_code", ""),
        "purchase_url": purchase_url(record),
    }


def _set_license_info(record, error="", offline=False, locked=False):
    LICENSE_INFO.clear()
    LICENSE_INFO.update(_license_public(record, error, offline, locked))
    return LICENSE_INFO


def activate_license(server, license_key, mobile, nid):
    mobile = _lic_digits(mobile)
    nid = _lic_digits(nid)
    if not str(license_key or "").strip() or not mobile or not nid:
        raise LicenseError("شناسه لایسنس، موبایل و کد ملی را وارد کنید.",
                           code="BAD_REQUEST")
    record = fetch_license(server, license_key, mobile, nid, get_system_code())
    with _LICENSE_LOCK:
        prev = LICENSE_USER[0]
        save_license(record, nid)
        _set_active_user(nid)
        LICENSE_RECORD[0] = record
        _set_license_info(record)
        ACCOUNT_SWITCH[0] = False
        if prev and prev != nid:
            _clear_session_and_state()
    return record


def _clear_session_and_state():
    """Clear the SSO session and in-memory user data. Called when the active user changes."""
    try:
        SESSION.jar.clear()
    except Exception:
        try:
            SESSION.jar = http.cookiejar.CookieJar()
        except Exception:
            pass
    try:
        CAPTCHA_STATE.update({"id": "", "image_url": "", "data_url": ""})
    except Exception:
        pass
    try:
        with STATE_LOCK:
            CASELIST.records = []
            CASELIST.total = 0
            CASELIST.last_error = None
            CASELIST.mode = "active"
            CASELIST.from_date = ""
            CASELIST.to_date = ""
            CASELIST.page_number = 1
            CASELIST.page_size = 100
    except Exception:
        pass
    try:
        ENOTICE_CACHE.update({"docs": [], "count": 0, "at": 0.0, "error": None, "key": None, "new_ids": [], "new_count": None})
        ENOTICE_VIEW.update({"from": "", "to": ""})
    except Exception:
        pass
    try:
        for _k in TARGET_STATE:
            TARGET_STATE[_k] = {"ok": False, "at": "", "error": None}
        LOGIN_STATE.update({"ok": False, "error": None, "at": ""})
        CSRF_STATE.update({"token": "", "at": 0.0})
    except Exception:
        pass
    try:
        HANDOFF_CACHE.clear()
    except Exception:
        pass
    try:
        DISK_CACHE["caselist"] = None
        DISK_CACHE["enotice"] = {}
        DISK_CACHE["enotice_case"] = {}
    except Exception:
        pass
    try:
        CALENDAR_STORE.clear()
        CALENDAR_READY[0] = False
        CALENDAR_SEEDED[0] = False
    except Exception:
        pass
    try:
        enotice_user_state_reset()
    except Exception:
        pass


def logout_active_user():
    """End the SSO session and ask for another account without deleting licenses."""
    with _LICENSE_LOCK:
        ACCOUNT_SWITCH[0] = True
        try:
            save_persistent_cache()
        except Exception:
            pass
        _clear_session_and_state()
        LICENSE_RECORD[0] = None
        _set_active_user("")
        LICENSE_INFO.clear()
        LICENSE_INFO.update({"valid": False})
    return {"ok": True, "message": "از حساب کاربری خارج شدید."}


def select_license_user(nid):
    """Make nid the active user if he has a stored license. Loads his cache."""
    nid = _lic_user_id(nid)
    if not nid:
        return None
    with _LICENSE_LOCK:
        prev = LICENSE_USER[0]
        rec = load_license_record(nid)
        if not rec:
            return None
        if prev and prev != nid:
            try:
                save_persistent_cache()
            except Exception:
                pass
            _clear_session_and_state()
        LICENSE_USER[0] = nid
        LICENSE_RECORD[0] = rec
        try:
            license_local_check(rec)
            _set_license_info(rec, offline=True)
        except LicenseError as exc:
            if exc.code == "OFFLINE_LIMIT":
                _set_license_info(rec, error=str(exc), offline=True, locked=True)
            elif exc.fatal:
                reset_license(nid)
                _set_license_info(None, error=str(exc))
                return None
            else:
                _set_license_info(rec, error=str(exc), offline=True)
        load_persistent_cache()
        load_targets()
        ACCOUNT_SWITCH[0] = False
        return rec


def license_local_check(record):
    now = int(time.time())
    last_seen = int(record.get("last_seen") or 0)
    last_ok = int(record.get("last_server_ok") or record.get("saved_at") or 0)
    lock_type = str(record.get("lock_type") or "system").lower()
    if not record.get("transferable") and lock_type != "nid":
        bound = str(record.get("system_code") or "").strip()
        if bound and bound != get_system_code():
            raise LicenseError("این لایسنس برای این کامپیوتر صادر نشده است.",
                               code="DEVICE_MISMATCH", fatal=True)
    if last_seen and now < last_seen - CLOCK_SKEW_SECONDS:
        raise LicenseError(
            "ساعت کامپیوتر شما عقب رفته است. ساعت را درست کنید و برنامه را باز کنید.",
            code="CLOCK_ROLLBACK")
    left = days_left(record)
    if left is not None and left < 0:
        raise LicenseError("لایسنس منقضی شده است.", code="EXPIRED", fatal=True)
    # مهلت آفلاین ۲۴ ساعته: اگر بیشتر از یک شبانه‌روز چک آنلاین موفق نبود، قفل شود.
    # مهم: فایل لایسنس پاک نمی‌شود. فقط تا چک موفق آنلاین قفل می‌ماند.
    if last_ok and now - last_ok > OFFLINE_LIMIT_SECONDS:
        raise LicenseError(
            "مهلت استفاده آفلاین تمام شده است (۲۴ ساعت). به اینترنت وصل شوید تا لایسنس بررسی شود.",
            code="OFFLINE_LIMIT", fatal=False)
    if now > last_seen:
        record["last_seen"] = now
        try:
            save_license(record)
        except Exception:
            pass
    return record


def ensure_license(nid=None):
    record = load_license_record(nid)
    if not record:
        LICENSE_RECORD[0] = None
        _set_license_info(None)
        return None
    try:
        license_local_check(record)
    except LicenseError as exc:
        if exc.code == "OFFLINE_LIMIT":
            # فایل لایسنس دست نخورد. رکورد نگه داشته می‌شود تا با اولین چک
            # آنلاین موفق، خودکار باز شود.
            LICENSE_RECORD[0] = record
            _set_license_info(record, error=str(exc), offline=True, locked=True)
            return None
        if exc.fatal:
            reset_license()
            _set_license_info(None, error=str(exc))
            return None
        LICENSE_RECORD[0] = record
        _set_license_info(record, error=str(exc), offline=True)
        return None
    _set_active_user(_lic_user_id(record.get("national_id") or LICENSE_USER[0]))
    LICENSE_RECORD[0] = record
    _set_license_info(record, offline=True)
    return record


def offline_deadline(record):
    """آخرین مهلت آفلاین به صورت رشته شمسی (برای نمایش)."""
    if not record:
        return ""
    last_ok = int(record.get("last_server_ok") or record.get("saved_at") or 0)
    if not last_ok:
        return ""
    deadline = datetime.fromtimestamp(last_ok + OFFLINE_LIMIT_SECONDS)
    if jdatetime is not None:
        try:
            jd = jdatetime.datetime.fromgregorian(datetime=deadline)
            return format_persian_date(jd.year, jd.month, jd.day)
        except Exception:
            pass
    return deadline.strftime("%Y/%m/%d")


def _license_check_loop():
    """وقتی سرور در دسترس است هر ۱۰ دقیقه لایسنس را بررسی و بروز می‌کند.
    اگر مهلت آفلاین گذشته و قفل شده‌ایم، هر ۵ دقیقه دوباره تلاش می‌کند."""
    while True:
        try:
            overdue = offline_overdue()
        except Exception:
            overdue = False
        time.sleep(300 if overdue else LICENSE_CHECK_SECONDS)
        try:
            rec = LICENSE_RECORD[0] or load_license_record()
            if rec:
                LICENSE_RECORD[0] = rec
                silent_server_check(rec)
        except Exception:
            pass


def silent_server_check(record=None):
    record = record or LICENSE_RECORD[0] or load_license_record()
    if not record:
        return ""
    if not LICENSE_NET_LOCK.acquire(blocking=False):
        return ""
    try:
        try:
            fresh = fetch_license(record.get("server") or LICENSE_SERVER,
                                  record.get("license_key", ""),
                                  record.get("mobile", ""),
                                  record.get("national_id", ""),
                                  record.get("system_code") or get_system_code())
        except LicenseError as exc:
            if exc.fatal:
                reset_license()
                _set_license_info(None, error=str(exc))
                return str(exc)
            # خطای شبکه یا سرور: لایسنس ذخیره‌شده می‌ماند و پیام به کاربر می‌رسد.
            left = days_left(record)
            locked = bool(offline_overdue(record) or (left is not None and left < 0))
            _set_license_info(record, error=str(exc), offline=True, locked=locked)
            return str(exc)
        rnid = _lic_user_id(record.get("national_id") or fresh.get("national_id") or "")
        with _LICENSE_LOCK:
            # only update the active record if still the same user
            if LICENSE_USER[0] and rnid and LICENSE_USER[0] != rnid:
                _write_lic_file(_lic_file_for(rnid), fresh)
                return ""
            save_license(fresh, rnid or None)
            LICENSE_RECORD[0] = fresh
            _set_license_info(fresh)
        return ""
    except Exception:
        return ""
    finally:
        try:
            LICENSE_NET_LOCK.release()
        except Exception:
            pass


def license_is_valid():
    rec = LICENSE_RECORD[0]
    if not rec or not LICENSE_INFO.get("valid"):
        return False
    left = days_left(rec)
    if left is not None and left < 0:
        return False
    last_ok = int(rec.get("last_server_ok") or rec.get("saved_at") or 0)
    if last_ok and int(time.time()) - last_ok > OFFLINE_LIMIT_SECONDS:
        return False
    return True


def licensed_national_id():
    rec = LICENSE_RECORD[0] or {}
    return _lic_digits(rec.get("national_id") or LICENSE_USER[0] or "")


def lic_user_list():
    users = list_license_users()
    active = LICENSE_USER[0] or _active_user_id()
    return {"users": users, "active": active}



# --------------------------------------------------------------------------- #
# Persian date helpers                                                        #
# --------------------------------------------------------------------------- #
def normalize_digits(value):
    value = str(value or "")
    table = str.maketrans(
        "۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩",
        "01234567890123456789"
    )
    return value.translate(table)


def parse_persian_date(s):
    if jdatetime is None:
        return None
    s = normalize_digits(s).strip()
    m = re.fullmatch(r"(\d{4})[/\-](\d{1,2})[/\-](\d{1,2})", s)
    if not m:
        return None
    try:
        jy, jm, jd = map(int, m.groups())
        d = jdatetime.date(jy, jm, jd)
        return d.year, d.month, d.day
    except (ValueError, OverflowError):
        return None


def format_persian_date(jy, jm, jd):
    return f"{jy:04d}/{jm:02d}/{jd:02d}"


def persian_today():
    if jdatetime is None:
        return None
    try:
        d = jdatetime.date.today()
        return d.year, d.month, d.day
    except Exception:
        return None


def persian_today_str():
    t = persian_today()
    return format_persian_date(*t) if t else ""


def persian_days_ago_years_str(years):
    if jdatetime is None:
        return ""
    try:
        d = jdatetime.date.today()
        return format_persian_date(d.year - years, d.month, d.day)
    except Exception:
        return ""


def persian_now_str():
    if jdatetime is None:
        return datetime.now().strftime("%Y-%m-%d %H:%M")
    try:
        return jdatetime.datetime.now().strftime("%Y/%m/%d %H:%M")
    except Exception:
        return datetime.now().strftime("%Y-%m-%d %H:%M")


# --------------------------------------------------------------------------- #
# HTTP session (no browser)                                                   #
# --------------------------------------------------------------------------- #
class HttpResponse:
    def __init__(self, status, headers, text, url, raw=None):
        self.status = status
        self.headers = headers or []
        self.text = text or ""
        self.url = url
        self.raw = raw or b""

    def header(self, name, default=""):
        wanted = name.lower()
        for key, value in self.headers:
            if key.lower() == wanted:
                return value
        return default


def _decode_body(raw, encoding):
    enc = (encoding or "").lower()
    if "gzip" in enc:
        try:
            raw = gzip.decompress(raw)
        except Exception:
            pass
    elif "deflate" in enc:
        try:
            raw = zlib.decompress(raw)
        except Exception:
            try:
                raw = zlib.decompress(raw, -zlib.MAX_WBITS)
            except Exception:
                pass
    return raw.decode("utf-8", errors="replace")


MAX_RESPONSE_BYTES = 40 * 1024 * 1024


def _net_error_message(exc, site="سامانه"):
    text = str(exc or "")
    low = text.lower()
    reason = getattr(exc, "reason", None)
    rtext = str(reason or "").lower()
    if isinstance(reason, ssl.SSLError) or isinstance(exc, ssl.SSLError) \
            or "ssl" in low or "certificate" in low or "ssl" in rtext or "certificate" in rtext:
        return ("اتصال امن به %s برقرار نشد. "
                "اتصال اینترنت، فیلترشکن یا تنظیمات SSL/TLS را بررسی کنید. "
                "گاهی غیرفعال کردن موقت VPN مشکل را حل می‌کند.") % site
    if "timed out" in low or "timed out" in rtext or "timeout" in low:
        return ("پاسخ %s دیر آمد (مهلت اتصال تمام شد). "
                "سرور ممکن است شلوغ باشد یا اتصال اینترنت شما کند باشد. "
                "کمی بعد دوباره تلاش کنید.") % site
    if "name or service" in rtext or "getaddrinfo" in rtext or "nodename" in rtext \
            or "temporary failure in name resolution" in rtext:
        return ("آدرس %s پیدا نشد. "
                "اتصال اینترنت یا تنظیمات DNS را بررسی کنید. "
                "ممکن است دامنه توسط ISP شما مسدود شده باشد.") % site
    if "refused" in rtext or "refused" in low:
        return ("%s اتصال را نپذیرفت. "
                "سرور ممکن است موقتاً در دسترس نباشد. "
                "کمی بعد دوباره تلاش کنید.") % site
    if "reset" in rtext or "aborted" in rtext or "remote end closed" in rtext:
        return ("اتصال به %s قطع شد. "
                "اتصال اینترنت یا فایروال را بررسی کنید. "
                "دوباره تلاش کنید.") % site
    if "connection" in low and "refused" in low:
        return ("اتصال به %s رد شد. سرور در دسترس نیست یا پورت بسته است.") % site
    return ("ارتباط با %s برقرار نشد. "
            "اتصال اینترنت، فیلترشکن یا تنظیمات شبکه را بررسی کنید. "
            "جزئیات: %s") % (site, text[:100])


def _http_status_message(status, site="سامانه"):
    try:
        status = int(status)
    except Exception:
        status = 0
    messages = {
        400: "%s درخواست نامعتبر بود (HTTP 400). پارامترها را بررسی کنید.",
        401: "نشست شما در %s تمام شده است (HTTP 401). دوباره وارد شوید.",
        403: "دسترسی به %s مجاز نیست (HTTP 403). ممکن است نشست شما منقضی شده باشد.",
        404: "%s این بخش را پیدا نکرد (HTTP 404). آدرس ممکن است تغییر کرده باشد.",
        405: "متد درخواست در %s مجاز نیست (HTTP 405).",
        408: "مهلت درخواست به %s تمام شد (HTTP 408). دوباره تلاش کنید.",
        409: "تضاد در %s رخ داد (HTTP 409). دوباره تلاش کنید.",
        429: "%s درخواست‌های زیاد را نپذیرفت (HTTP 429). کمی بعد (۳۰ تا ۶۰ ثانیه) دوباره تلاش کنید.",
        500: "%s خطای داخلی سرور داشت (HTTP 500). مشکل از سمت سرور است؛ کمی بعد دوباره تلاش کنید.",
        502: "%s پاسخ نامعتبر دریافت کرد (HTTP 502). سرور موقتاً در دسترس نیست.",
        503: "%s موقتاً در دسترس نیست (HTTP 503). سرور شلوغ یا در حال تعمیر است.",
        504: "مهلت اتصال به %s تمام شد (HTTP 504). سرور پاسخ نمی‌دهد.",
    }
    if status in messages:
        return messages[status] % site if "%s" in messages[status] else messages[status]
    if status >= 500:
        return "%s خطای سرور داشت (HTTP %s). کمی بعد دوباره تلاش کنید." % (site, status)
    if status >= 400:
        return "%s درخواست را نپذیرفت (HTTP %s)." % (site, status)
    return "%s پاسخ نامعتبری داد (HTTP %s)." % (site, status)


class HttpSession:
    """One cookie jar for all hosts: sends requests like the browser would."""

    def __init__(self, timeout=35):
        self.timeout = timeout
        self.jar = http.cookiejar.CookieJar()
        self._lock = threading.RLock()
        self._opener = urllib.request.build_opener(
            urllib.request.HTTPCookieProcessor(self.jar),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()),
        )

    def request(self, method, url, data=None, headers=None, timeout=None):
        method = method.upper()
        parsed = urllib.parse.urlparse(url)
        hdrs = {
            "User-Agent": USER_AGENT,
            "Accept-Language": "fa-IR,fa;q=0.9,en-US;q=0.8,en;q=0.7",
            "Accept-Encoding": "gzip, deflate",
        }
        if method == "POST":
            hdrs["Origin"] = "%s://%s" % (parsed.scheme, parsed.netloc)
        if headers:
            hdrs.update(headers)
        req = urllib.request.Request(url, data=data, headers=hdrs, method=method)
        status = 0
        rheaders = []
        raw = b""
        final_url = url
        encoding = ""
        with self._lock:
            try:
                resp = self._opener.open(req, timeout=timeout or self.timeout)
                status = getattr(resp, "status", 200) or 200
                rheaders = list(resp.headers.items())
                encoding = resp.headers.get("Content-Encoding", "")
                raw = resp.read(MAX_RESPONSE_BYTES + 1)
                final_url = resp.geturl()
                resp.close()
            except urllib.error.HTTPError as exc:
                status = exc.code
                final_url = url
                try:
                    rheaders = list(exc.headers.items()) if exc.headers else []
                    encoding = exc.headers.get("Content-Encoding", "") if exc.headers else ""
                    raw = exc.read(MAX_RESPONSE_BYTES + 1)
                except Exception:
                    raw = b""
            except Exception as exc:
                raise RuntimeError(_net_error_message(exc, "سامانه")) from exc
            if len(raw) > MAX_RESPONSE_BYTES:
                raise RuntimeError("پاسخ سامانه بیش از حد بزرگ بود و دریافت نشد.")
        return HttpResponse(status, rheaders, _decode_body(raw, encoding), final_url, raw)

    def get(self, url, headers=None, timeout=None):
        h = {"Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8"}
        if headers:
            h.update(headers)
        return self.request("GET", url, headers=h, timeout=timeout)

    def post_form(self, url, fields, headers=None):
        h = {
            "Content-Type": "application/x-www-form-urlencoded",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        }
        if headers:
            h.update(headers)
        body = urllib.parse.urlencode(fields).encode("utf-8")
        return self.request("POST", url, data=body, headers=h)

    def post_json(self, url, payload, headers=None):
        h = {
            "Content-Type": "application/json;charset=UTF-8",
            "Accept": "application/json, text/plain, */*",
            "X-Requested-With": "XMLHttpRequest",
        }
        if headers:
            h.update(headers)
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        return self.request("POST", url, data=body, headers=h)


SESSION = HttpSession()
SESSION_LOCK = threading.Lock()
LOGIN_STATE = {"ok": False, "error": None, "at": ""}
LOGIN_LOG = Path(os.environ.get("TEMP", ".")) / "eblagh_login_debug.log"
HANDOFF_CACHE = {}


# --------------------------------------------------------------------------- #
# Login helpers                                                               #
# --------------------------------------------------------------------------- #
def _log_login(text):
    try:
        with LOGIN_LOG.open("a", encoding="utf-8") as fh:
            fh.write("%s | %s\n" % (datetime.now().strftime("%Y-%m-%d %H:%M:%S"), text))
    except Exception:
        pass


def _strip_html(text):
    text = str(text or "")
    text = re.sub(r"<br\s*/?>", " ", text, flags=re.I)
    text = re.sub(r"<[^>]+>", " ", text)
    text = (text.replace("&nbsp;", " ").replace("&amp;", "&")
                .replace("&lt;", "<").replace("&gt;", ">"))
    return re.sub(r"\s+", " ", text).strip()


def _json_or_none(text):
    text = text or ""
    try:
        return json.loads(text)
    except Exception:
        pass
    first, last = text.find("{"), text.rfind("}")
    if 0 <= first < last:
        try:
            return json.loads(text[first:last + 1])
        except Exception:
            return None
    return None


def _unwrap_json(text):
    data = _json_or_none(text)
    for _ in range(3):
        if isinstance(data, str):
            try:
                data = json.loads(data)
            except Exception:
                return None
        elif isinstance(data, dict) and isinstance(data.get("result"), str):
            try:
                data = json.loads(data["result"])
            except Exception:
                return None
        else:
            break
    return data


def _document_list(text):
    data = _unwrap_json(text)
    if isinstance(data, list):
        return data
    if isinstance(data, dict):
        for key in ("DocumentList", "documentList", "Data", "data", "Items", "items"):
            if isinstance(data.get(key), list):
                return data[key]
    return None


def _document_total(text):
    data = _unwrap_json(text)
    if isinstance(data, dict):
        total = data.get("TotalCount") or data.get("totalCount") or 0
        try:
            return int(total)
        except (TypeError, ValueError):
            return 0
    return 0


def _attr(attrs, name):
    pattern = r"""\b%s\s*=\s*("([^"]*)"|'([^']*)'|([^\s>]+))""" % re.escape(name)
    m = re.search(pattern, attrs or "", flags=re.I)
    if not m:
        return ""
    return m.group(2) or m.group(3) or m.group(4) or ""


def _parse_forms(html):
    forms = []
    for m in re.finditer(r"<form\b([^>]*)>(.*?)</form>", html or "", flags=re.I | re.S):
        attrs, body = m.group(1), m.group(2)
        fields = {}
        for inp in re.finditer(r"<input\b([^>]*)>", body, flags=re.I):
            raw_attrs = inp.group(1)
            name = _attr(raw_attrs, "name")
            if not name:
                continue
            fields[name] = _attr(raw_attrs, "value")
        forms.append({"action": _attr(attrs, "action"), "fields": fields})
    return forms


def _find_token_id(text):
    text = text or ""
    for pattern in (r"""["']?tokenId["']?\s*[:=]\s*["']([^"']+)["']""",
                    r"""(PersonSecurityTokenId[^"'<>\s&]+)"""):
        m = re.search(pattern, text, flags=re.I)
        if m:
            return urllib.parse.unquote(m.group(1))
    return ""


def _find_redirect(text):
    text = text or ""
    for pattern in (
        r"""<meta[^>]+http-equiv=["']?refresh["']?[^>]*content=["'][^"']*url=([^"'>\s]+)""",
        r"""window\.location(?:\.href)?\s*=\s*["']([^"']+)["']""",
        r"""location\.(?:replace|assign)\(\s*["']([^"']+)["']""",
        r"""(?:redirectUrl|RedirectUrl|redirectTo|tokenRedirectUrl)["']?\s*:\s*["']([^"']+)["']""",
    ):
        m = re.search(pattern, text, flags=re.I)
        if m:
            return m.group(1).replace("\\/", "/")
    return ""


def _find_captcha_id(text):
    for pattern in (
        r"""captcha_?[Ii]d["']?\s*[:=]\s*["']([^"']{8,})["']""",
        r"""name=["']captcha_?[Ii]d["'][^>]*value=["']([^"']+)["']""",
        r"""id=["']captcha_?[Ii]d["'][^>]*value=["']([^"']+)["']""",
    ):
        m = re.search(pattern, text or "")
        if m:
            return m.group(1)
    return ""


CAPTCHA_STATE = {"id": "", "image_url": "", "data_url": "",
                 "bytes": b"", "mime": "image/png", "at": 0.0}


def _find_captcha_image(text, page_url):
    """نشانی تصویر کپچا را از صفحه ورود پیدا می‌کند. حدس نمی‌زند."""
    text = text or ""
    for m in re.finditer(r"<img\b([^>]*)>", text, flags=re.I):
        attrs = m.group(1)
        blob = attrs.lower()
        if "captcha" in blob or "کپچا" in blob:
            src = _attr(attrs, "src") or _attr(attrs, "data-src")
            if src:
                return urllib.parse.urljoin(page_url, src)
    for m in re.finditer(r"""["']([^"']*[Cc]aptcha[^"']*)["']""", text):
        cand = m.group(1)
        low = cand.lower()
        if any(w in low for w in ("value", "id", ".js", ".css")):
            continue
        if any(w in low for w in ("pic", "image", "img", "get", "axd", "png", "jpg", "jpeg", "gif")):
            return urllib.parse.urljoin(page_url, cand)
    # الگوی رایج خود سامانه: /Login/GetCaptcha/<id> یا ?captchaId=
    cid = _find_captcha_id(text)
    m = re.search(r'id\s*=\s*["\']captcha_?[Ii]d["\'][^>]*>\s*([A-Za-z0-9\-]{3,})', text or "", flags=re.I)
    if not cid and m:
        cid = m.group(1)
    if cid and re.search(r"captcha|کپچا", text or "", flags=re.I):
        for tmpl in ("/Login/GetCaptcha/%s", "/Login/GetCaptchaImage/%s",
                     "/Login/CaptchaImage?captchaId=%s", "/Login/GetCaptcha?captchaId=%s"):
            return urllib.parse.urljoin(page_url, tmpl % urllib.parse.quote(cid))
    return ""


def _captcha_headers(auth_url):
    """Same headers as the browser in captcha.har. The site needs them."""
    return {"Accept": "application/json, text/plain, */*",
            "Accept-Language": "fa-IR,fa;q=0.9,en-US;q=0.8,en;q=0.7",
            "X-Requested-With": "XMLHttpRequest",
            "Referer": auth_url}


def _is_image_bytes(blob):
    if not isinstance(blob, (bytes, bytearray)) or len(blob) < 12:
        return False
    head = bytes(blob[:12])
    return (head.startswith(b"\x89PNG") or head.startswith(b"\xff\xd8\xff")
            or head[:3] == b"GIF"
            or (head[:4] == b"RIFF" and head[8:12] == b"WEBP"))


def _decode_data_url(value):
    """data:image/png;base64,... -> (bytes, mime)."""
    m = re.match(r"^data:([^;,]*)(;base64)?,(.*)$", value or "", flags=re.S | re.I)
    if not m:
        return b"", ""
    mime = (m.group(1) or "image/png").strip().lower()
    body = m.group(3) or ""
    try:
        if m.group(2):
            blob = base64.b64decode(re.sub(r"\s+", "", body), validate=False)
        else:
            blob = urllib.parse.unquote_to_bytes(body)
    except Exception:
        return b"", ""
    return blob, (mime if mime.startswith("image/") else "image/png")


def _captcha_bytes(value, auth_url, sess=None):
    """The image of the captcha endpoint value: data URL, image URL or token."""
    sess = sess or SESSION
    value = (value or "").strip()
    if not value:
        return b"", ""
    if value.startswith("data:"):
        blob, mime = _decode_data_url(value)
        return (blob, mime) if _is_image_bytes(blob) else (b"", "")
    if value.startswith("http"):
        urls = [value]
    elif "://" not in value:
        urls = [urllib.parse.urljoin(auth_url, value)] if value.startswith("/") else []
        urls += [SSO_BASE + tmpl % urllib.parse.quote(value) for tmpl in
                 ("/Login/GetCaptchaImage/%s", "/Login/GetCaptcha/%s",
                  "/Login/CaptchaImage?captchaId=%s")]
    else:
        urls = []
    for url in urls:
        try:
            res = sess.get(url, headers={"Referer": auth_url,
                                         "Accept": "image/*,*/*;q=0.8"})
        except Exception:
            continue
        raw = res.raw or b""
        if res.status < 400 and _is_image_bytes(raw):
            ctype = (res.header("Content-Type") or "").split(";")[0].strip().lower()
            return raw, (ctype if ctype.startswith("image/") else "image/png")
    return b"", ""


def fetch_captcha_image(session=None, cfg=None):
    """Get a fresh captcha exactly as in captcha.har.

    GET /Login/GetCaptchaImage  ->  {"Id": "<uuid>", "Url": "data:image/..."}
    The returned Id must be sent back as captchaId in CheckPersonLogin.
    The image bytes are kept next to the Id, so the picture the user sees and
    the captchaId sent to the site always belong to the same captcha.
    """
    cfg = cfg or SYSTEM
    sess = session or SESSION
    # Use the asset helper only to remember the auth page for handoff discovery.
    auth_url = "%s/Login/Authenticate?ReturnUrl=%s&SystemName=%s" % (
        SSO_BASE, urllib.parse.quote(cfg["return_url"], safe=""), cfg["system_name"])
    page = None
    try:
        page = sess.get(auth_url, headers={"Referer": SSO_BASE + "/"})
        if page.status < 400:
            HANDOFF_CACHE["page_text"] = page.text
            HANDOFF_CACHE["page_url"] = page.url or auth_url
    except Exception:
        page = None
    try:
        res = sess.get(SSO_BASE + "/Login/GetCaptchaImage",
                       headers=_captcha_headers(auth_url))
    except Exception as exc:
        return {"ok": False, "error": "اتصال به سامانه ورود ناموفق بود: %s" % exc}
    _log_login("GetCaptchaImage %s len=%d body=%s" %
               (res.status, len(res.text or ""), (res.text or "")[:160]))
    data = _json_or_none(res.text)
    cid = ""
    blob, mime = b"", ""
    if isinstance(data, dict):
        cid = str(data.get("Id") or data.get("id") or "").strip()
        blob, mime = _captcha_bytes(str(data.get("Url") or data.get("url") or ""),
                                   auth_url, sess)
    # fallback: the captcha <img> of the login page
    if page is not None and getattr(page, "text", ""):
        if not cid:
            cid = _find_captcha_id(page.text) or ""
        if not blob:
            img = _find_captcha_image(page.text, page.url or auth_url)
            if img:
                blob, mime = _captcha_bytes(img, page.url or auth_url, sess)
    if not cid or not blob:
        _log_login("captcha unusable id=%s bytes=%d" % (cid, len(blob)))
        return {"ok": False,
                "error": "تصویر کپچا از سرور نیامد. دکمه «تصویر تازه» را بزنید.",
                "need_captcha": True, "captcha_id": cid,
                "captcha_image": "/api/captcha/image"}
    CAPTCHA_STATE.update({"id": cid, "image_url": "", "data_url": "",
                          "bytes": blob, "mime": mime, "at": time.time()})
    _log_login("captcha ok id=%s mime=%s bytes=%d" % (cid, mime, len(blob)))
    return {"ok": True, "captcha_id": cid, "captcha_image": "/api/captcha/image",
            "image_url": "/api/captcha/image"}


def _captcha_needed_from(data):
    """captcha.har: after 2 bad logins the site asks for a captcha (countLogin>=2)."""
    if not isinstance(data, dict):
        return False
    try:
        cnt = int(data.get("countLogin") or 0)
    except Exception:
        cnt = 0
    # errorCode/message text wins: any captcha word means needed
    blob = " ".join(str(data.get(k) or "") for k in ("message", "messageErrorCode", "errorMsg", "captcha"))
    if _looks_like_captcha(blob):
        return True
    code = str(data.get("errorCode") or "")
    if code and code != "200" and cnt >= 2:
        return True
    return False


def _looks_like_captcha(text):
    small = (text or "").lower()
    return any(word in small for word in
               ("captcha", "کپچا", "کپ‌چا", "تصویر امنیتی", "کد امنیتی"))


def _submit_handoff(session, text, cfg=None):
    """Send the tokenId form to the target system. It creates the login cookie."""
    cfg = cfg or SYSTEM
    target_url = cfg["return_url"]
    if not text:
        return None
    for form in _parse_forms(text):
        keys = {k.lower() for k in form["fields"]}
        if "tokenid" not in keys:
            continue
        target = urllib.parse.urljoin(target_url, form["action"] or target_url)
        try:
            res = session.post_form(target, form["fields"],
                                    headers={"Origin": SSO_BASE, "Referer": SSO_BASE + "/"})
            _log_login("handoff form -> %s status=%s" % (target, res.status))
            return res
        except Exception as exc:
            _log_login("handoff form failed: %s" % exc)
    token_id = _find_token_id(text)
    if token_id:
        try:
            res = session.post_form(target_url,
                                    {"tokenId": token_id, "systemName": cfg["system_name"]},
                                    headers={"Origin": SSO_BASE, "Referer": SSO_BASE + "/"})
            _log_login("handoff token -> %s status=%s" % (target_url, res.status))
            return res
        except Exception as exc:
            _log_login("handoff token failed: %s" % exc)
    return None


def _verify_target(session, cfg):
    """Check that the target system accepts the session."""
    try:
        if cfg.get("verify_json"):
            res = session.get(cfg["verify_url"], headers={
                "Accept": "application/json, text/plain, */*",
                "X-Requested-With": "XMLHttpRequest",
                "Referer": cfg["return_url"]})
        else:
            res = session.get(cfg["verify_url"])
    except Exception as exc:
        return False, "بررسی ورود ناموفق بود: %s" % exc
    body = (res.text or "").strip()
    name = SYSTEM_NAMES.get(cfg.get("key"), "سامانه")
    if cfg.get("verify_json"):
        if res.status < 400 and re.fullmatch(r"-?\d+", body):
            return True, ""
        if "Authenticate" in (res.url or ""):
            return False, "سامانه %s شما را واردشده نشناخت." % name
        return False, "سامانه %s پاسخ شمارش ابلاغ‌ها را نداد (HTTP %s)." % (name, res.status)
    if cfg["verify_marker"] in body:
        return True, ""
    if "Authenticate" in (res.url or ""):
        return False, "سامانه شما را واردشده نشناخت."
    return False, "پاسخ مورد انتظار از سامانه دریافت نشد."


def _verify_caselist(session):
    ok, detail = _verify_target(session, SYSTEM)
    if not ok:
        return ok, detail
    try:
        session.get("https://%s/ResultCase/GetInitialResultCaseData" % CASELIST_HOST,
                    headers={"Accept": "application/json, text/plain, */*",
                             "X-Requested-With": "XMLHttpRequest"})
    except Exception:
        pass
    return True, ""


def _targets_path():
    try:
        tf = targets_file_for()
        tf.parent.mkdir(parents=True, exist_ok=True)
        return tf
    except Exception:
        return TARGET_FILE


def load_targets():
    try:
        data = json.loads(_targets_path().read_text(encoding="utf-8"))
        if isinstance(data, dict):
            for key in TARGETS:
                if key in data:
                    TARGETS[key] = bool(data[key])
    except Exception:
        pass
    return TARGETS


def save_targets(targets):
    for key in TARGETS:
        TARGETS[key] = bool(targets.get(key))
    try:
        _targets_path().write_text(json.dumps(TARGETS), encoding="utf-8")
    except Exception:
        pass
    return TARGETS


def login_targets(national_code, person_password, otp_password, targets, persist=True,
                  captcha_value="", captcha_id=""):
    """Log in to each checked system on the same SSO session."""
    if persist:
        save_targets(targets)
    else:
        for key in TARGETS:
            TARGETS[key] = bool((targets or {}).get(key))
    results = {}
    need_otp = False
    captcha = False
    for key in ("caselist", "enotice"):
        if not TARGETS.get(key):
            continue
        cfg = SYSTEMS[key]
        already, _reason = _verify_target(SESSION, cfg)
        if already:
            results[key] = {"ok": True, "already": True}
            TARGET_STATE[key] = {"ok": True, "at": persian_now_str(), "error": None}
            continue
        res = sso_login(SESSION, national_code, person_password, otp_password, cfg,
                        captcha_value=captcha_value, captcha_id=captcha_id)
        results[key] = res
        TARGET_STATE[key] = {"ok": bool(res.get("ok")),
                             "at": persian_now_str() if res.get("ok") else "",
                             "error": None if res.get("ok") else res.get("error")}
        need_otp = need_otp or bool(res.get("need_otp"))
        captcha = captcha or bool(res.get("captcha"))
    if not results:
        return {"ok": False, "error": "حداقل یک سامانه را تیک بزنید.", "targets": {}}

    ok_keys = [k for k, v in results.items() if v.get("ok")]
    bad_keys = [k for k, v in results.items() if not v.get("ok")]
    ok_all = not bad_keys
    message = ""
    error = None
    if ok_all:
        message = "ورود به هر دو سامانه انجام شد." if len(ok_keys) > 1 else \
                  "ورود به سامانه %s انجام شد." % SYSTEM_NAMES.get(ok_keys[0], "")
    else:
        parts = []
        for key in bad_keys:
            parts.append("سامانه %s وصل نشد: %s" %
                         (SYSTEM_NAMES.get(key, key), results[key].get("error") or "ناموفق"))
        error = " ؛ ".join(parts)
        if ok_keys:
            error = "به سامانه %s وصل شدید. %s" % (
                " و ".join(SYSTEM_NAMES.get(k, k) for k in ok_keys), error)
        if need_otp:
            error += (" اگر سامانه رمز پیامکی تازه خواست، رمز جدید را در کادر بگذارید "
                      "و دکمه «دوباره تلاش» همان سامانه را بزنید.")
    return {"ok": ok_all, "error": error, "message": message, "need_otp": need_otp,
            "captcha": captcha, "need_captcha": captcha,
            "captcha_image": "/api/captcha/image" if captcha else "",
            "captcha_id": CAPTCHA_STATE.get("id", ""),
            "targets": results}


def _login_scripts(session, page_text, page_url):
    """Return [(source_url, javascript)] of the login page: inline + linked."""
    sources = []
    linked = 0
    for m in re.finditer(r"<script\b([^>]*)>(.*?)</script>", page_text or "", flags=re.I | re.S):
        attrs, body = m.group(1), m.group(2)
        src = _attr(attrs, "src")
        if src:
            if linked >= 12:
                continue
            linked += 1
            url = urllib.parse.urljoin(page_url, src)
            try:
                res = session.get(url, headers={"Accept": "*/*", "Referer": page_url})
                sources.append((url, res.text))
                _log_login("script %s status=%s len=%d" % (url, res.status, len(res.text)))
            except Exception as exc:
                _log_login("script load failed %s: %s" % (url, exc))
        elif body.strip():
            sources.append((page_url + " (inline)", body))
    if not sources and page_text:
        sources.append((page_url + " (page)", page_text))
    return sources


def _url_literals(source):
    out = []
    for m in re.finditer(
            r"""["']((?:https?://[^"'\s]+)|(?:/[A-Za-z0-9_\-][^"'\s]*))["']""", source or ""):
        literal = m.group(1)
        if len(literal) <= 300:
            out.append(literal)
    return out


def discover_handoff_url(session, page_text, page_url, cfg=None):
    """Read the post-OTP redirect from the login page scripts. No guessing."""
    cfg = cfg or SYSTEM
    slot = _handoff_slot(cfg)
    if "template" in slot:
        return slot["template"]

    scripts = _login_scripts(session, page_text, page_url)
    candidates = []
    for src_url, source in scripts:
        index = source.find("CheckPersonOtpLogin")
        regions = []
        if index >= 0:
            regions.append(source[max(0, index - 2500): index + 6000])
        regions.append(source)
        for priority, region in enumerate(regions):
            for literal in _url_literals(region):
                low = literal.lower()
                if "checkperson" in low or "captcha" in low or ".js" in low or ".css" in low:
                    continue
                if not (literal.startswith("/") or "adliran" in low):
                    continue
                score = 200 if priority == 0 else 0
                for word, weight in (("success", 40), ("redirect", 40), ("token", 25),
                                     ("handoff", 25), ("sso", 20), ("login", 15),
                                     ("otp", 10)):
                    if word in low:
                        score += weight
                candidates.append((score, literal))

    candidates.sort(key=lambda item: -item[0])
    ordered = []
    for _, literal in candidates:
        if literal not in ordered:
            ordered.append(literal)
    slot["candidates"] = ordered[:8]
    _log_login("handoff candidates %s: %s" % (cfg.get("key"), slot["candidates"]))
    if not ordered:
        return None
    slot["template"] = ordered[0]
    return ordered[0]


def _handoff_slot(cfg):
    key = cfg.get("key") or cfg.get("system_name") or "default"
    return HANDOFF_CACHE.setdefault(key, {})


def _build_handoff_url(template, token, cfg=None):
    cfg = cfg or SYSTEM
    url = template
    if "{" in url and "}" in url:
        try:
            url = url.format(token=urllib.parse.quote(token or ""),
                             returnUrl=urllib.parse.quote(cfg["return_url"], safe=""),
                             systemName=cfg["system_name"])
        except Exception:
            pass
    if url.endswith("=") or url.endswith("?") or url.endswith("&"):
        url = url + urllib.parse.quote(token or "", safe="")
    elif "token" in url.lower() and "=" not in url:
        url = url + ("&" if "?" in url else "?") + "token=" + urllib.parse.quote(token or "", safe="")
    return urllib.parse.urljoin(SSO_BASE, url)


def _follow_handoff(session, page, token, cfg=None):
    """Try handoff pages in order: real data first, then discovered script URLs."""
    cfg = cfg or SYSTEM
    slot = _handoff_slot(cfg)
    texts = []
    if page.text:
        texts.append(page.text)
    redirect = page.header("Location") or _find_redirect(page.text)
    if redirect and not redirect.lower().startswith("javascript"):
        try:
            mid = session.get(urllib.parse.urljoin(page.url or SSO_BASE, redirect))
            _log_login("handoff redirect %s status=%s" % (mid.url, mid.status))
            texts.append(mid.text)
        except Exception as exc:
            _log_login("handoff redirect failed: %s" % exc)

    templates = []
    template = slot.get("template") or discover_handoff_url(
        session, HANDOFF_CACHE.get("page_text", ""), HANDOFF_CACHE.get("page_url", SSO_BASE), cfg)
    if template:
        templates.append(template)
    for extra in slot.get("candidates", []):
        if extra not in templates:
            templates.append(extra)

    for template in templates[:8]:
        url = _build_handoff_url(template, token, cfg)
        try:
            res = session.get(url)
        except Exception as exc:
            _log_login("handoff url failed %s: %s" % (url, exc))
            continue
        _log_login("handoff url %s status=%s len=%d" % (url, res.status, len(res.text)))
        texts.append(res.text)
        if res.status in (404, 405):
            try:
                res2 = session.post_form(url, {"token": token, "systemName": cfg["system_name"]})
                _log_login("handoff post %s status=%s" % (url, res2.status))
                texts.append(res2.text)
            except Exception as exc:
                _log_login("handoff post failed: %s" % exc)
        if _find_token_id(res.text) or _parse_forms(res.text):
            break

    for text in texts:
        res = _submit_handoff(session, text, cfg)
        if res is not None:
            return True
    return False


def sso_login(session, national_code, person_password="", otp_password="", cfg=None,
              captcha_value="", captcha_id=""):
    """Full login on iehraz SSO + handoff to one target system. No browser."""
    cfg = cfg or SYSTEM
    national_code = normalize_digits(national_code).strip()
    person_password = normalize_digits(person_password).strip()
    otp_password = normalize_digits(otp_password).strip()
    if not national_code or not person_password:
        return {"ok": False, "error": "کد ملی و رمز شخصی را وارد کنید."}

    auth_url = "%s/Login/Authenticate?ReturnUrl=%s&SystemName=%s" % (
        SSO_BASE, urllib.parse.quote(cfg["return_url"], safe=""), cfg["system_name"])
    captcha_value = normalize_digits(captcha_value or "").strip()
    captcha_id = str(captcha_id or "").strip()
    if captcha_value and not captcha_id:
        captcha_id = str(CAPTCHA_STATE.get("id") or "").strip()
    if captcha_value and not captcha_id:
        # بدون شناسه کپچا هیچ پاسخی فرستاده نمی‌شود؛ تصویر تازه لازم است.
        fresh = fetch_captcha_image(session, cfg)
        return {"ok": False, "captcha": True, "need_captcha": True,
                "captcha_id": fresh.get("captcha_id", ""),
                "captcha_image": "/api/captcha/image",
                "error": "کد امنیتی با تصویر جور نبود. تصویر تازه را ببینید و دوباره وارد شوید."}
    if captcha_id and captcha_value:
        # کاربر تصویر کپچا را دیده و مقدارش را داده؛ همان id قبلی استفاده می‌شود.
        _log_login("captcha retry id=%s" % captcha_id)
        HANDOFF_CACHE.setdefault("page_url", auth_url)
    else:
        try:
            page = session.get(auth_url)
        except Exception as exc:
            return {"ok": False, "error": "اتصال به سامانه ورود برقرار نشد: %s" % exc}
        if page.status >= 400:
            return {"ok": False, "error": "صفحه ورود باز نشد (HTTP %s)." % page.status}
        HANDOFF_CACHE["page_text"] = page.text
        HANDOFF_CACHE["page_url"] = page.url or auth_url
        captcha_id = _find_captcha_id(page.text) or ""
        CAPTCHA_STATE.update({"id": captcha_id,
                              "image_url": _find_captcha_image(page.text, page.url or auth_url)})
        _log_login("auth page %s len=%d captchaId=%s" % (page.status, len(page.text), captcha_id))

    login_message = {
        "NationalityCode": national_code,
        "PersonPassword": person_password,
        "SystemName": cfg["system_name"],
        "returnUrl": cfg["return_url"],
        "systemName": cfg["system_name"],
        "personLoginType": "1",
        "loginTitle": cfg["login_title"],
        "OtpType": 1,
    }
    _log_login("CheckPersonLogin captcha id=%s value_len=%d" % (captcha_id, len(captcha_value)))
    try:
        r1 = session.post_json(
            SSO_BASE + "/Login/CheckPersonLogin",
            {"requestMessage": json.dumps(login_message, ensure_ascii=False),
             "captchaValue": captcha_value, "captchaId": captcha_id},
            headers={"Referer": auth_url})
    except Exception as exc:
        return {"ok": False, "error": "ارسال اطلاعات ورود ناموفق بود: %s" % exc}
    _log_login("CheckPersonLogin %s %s" % (r1.status, r1.text[:600]))
    data1 = _json_or_none(r1.text)
    if not isinstance(data1, dict):
        return {"ok": False, "error": "پاسخ سرور ورود قابل خواندن نبود (HTTP %s)." % r1.status}
    code1 = str(data1.get("errorCode", "") or "")
    message = _strip_html(data1.get("message") or "")
    if code1 and code1 != "200":
        if _captcha_needed_from(data1):
            fresh = fetch_captcha_image(session, cfg)
            cid = fresh.get("captcha_id") or CAPTCHA_STATE.get("id") or captcha_id
            return {"ok": False, "captcha": True, "need_captcha": True,
                    "captcha_id": cid, "captcha_image": "/api/captcha/image",
                    "error": "برای ادامه ورود، کد امنیتی لازم است. عدد روی تصویر را وارد کنید و دوباره ورود بزنید."}
        return {"ok": False, "error": "ورود ناموفق: %s" % (message or ("کد " + code1))}
    token = str(data1.get("token") or "")
    otp_hint = _strip_html(data1.get("result") or "")
    if not otp_password:
        return {"ok": False, "need_otp": True,
                "error": "رمز موقت پیامکی لازم است." + ((" " + otp_hint) if otp_hint else "")}

    otp_message = {
        "NationalityCode": national_code,
        "PersonPassword": person_password,
        "OTPPassword": otp_password,
        "SystemName": cfg["system_name"],
        "ReturnUrl": cfg["return_url"],
        "OtpType": 1,
    }
    try:
        r2 = session.post_json(
            SSO_BASE + "/Login/CheckPersonOtpLogin",
            {"requestMessage": json.dumps(otp_message, ensure_ascii=False), "token": token},
            headers={"Referer": auth_url})
    except Exception as exc:
        return {"ok": False, "error": "ارسال رمز موقت ناموفق بود: %s" % exc}
    _log_login("CheckPersonOtpLogin %s loc=%s body=%s" %
               (r2.status, r2.header("Location"), r2.text[:600]))
    data2 = _json_or_none(r2.text)
    if isinstance(data2, dict):
        code2 = str(data2.get("errorCode", "") or "")
        if code2 and code2 != "200":
            msg2 = _strip_html(data2.get("message") or data2.get("result") or "")
            if _looks_like_captcha(msg2) or _captcha_needed_from(data2):
                fresh = fetch_captcha_image(session, cfg)
                cid = fresh.get("captcha_id") or CAPTCHA_STATE.get("id") or captcha_id
                return {"ok": False, "captcha": True, "need_captcha": True,
                        "captcha_id": cid, "captcha_image": "/api/captcha/image",
                        "error": "برای ادامه ورود، کد امنیتی لازم است. عدد روی تصویر را وارد کنید و دوباره ورود بزنید."}
            return {"ok": False, "error": "رمز موقت پذیرفته نشد: %s" % (msg2 or ("کد " + code2))}

    if not _follow_handoff(session, r2, token, cfg):
        return {"ok": False,
                "error": "آدرس انتقال توکن در اسکریپت‌های صفحه ورود پیدا نشد یا پاسخ نداد. "
                         "فایل لاگ را ببینید: %s" % LOGIN_LOG}

    ok, detail = (_verify_caselist(session) if cfg is SYSTEM
                  else _verify_target(session, cfg))
    if ok:
        return {"ok": True}
    _log_login("verify %s failed: %s" % (cfg.get("key"), detail))
    return {"ok": False, "error": "ورود انجام شد ولی دسترسی تأیید نشد. " + detail}


# --------------------------------------------------------------------------- #
# State                                                                       #
# --------------------------------------------------------------------------- #
class CaseListState:
    def __init__(self):
        self.records = []
        self.total = 0
        self.last_error = None
        self.busy = False
        self.mode = "active"
        self.from_date = ""
        self.to_date = ""
        self.page_number = 1
        self.page_size = 100


# حالت‌های سامانه لیست پرونده‌ها طبق درخواست واقعی سامانه:
# فعال (مختومه نشده) = ArchivedCase=false, LiveCase=true
# مختومه شده = ArchivedCase=true, LiveCase=false
# کل پرونده‌ها = ArchivedCase=true, LiveCase=true
CASELIST_MODES = {
    "active": {"archived": False, "live": True},
    "archived": {"archived": True, "live": False},
    "both": {"archived": True, "live": True},
}
CASELIST_MODE_LABELS = {
    "active": "مختومه نشده‌ها",
    "archived": "مختومه شده‌ها",
    "both": "کل پرونده‌ها",
}


def _caselist_mode(value):
    key = str(value or "").strip().lower()
    return key if key in CASELIST_MODES else "active"


STATE_LOCK = threading.Lock()
CASELIST = CaseListState()
STATE_PORT = [0]
LICENSE_INFO = {"valid": False}


# --------------------------------------------------------------------------- #
# Per-user cache                                                            #
# --------------------------------------------------------------------------- #
def user_cache_dir(nid=None):
    nid = _lic_user_id(nid or LICENSE_USER[0] or _active_user_id() or "shared")
    folder = APP_DIR / "users" / ("u_" + re.sub(r"[^0-9A-Za-z_-]", "_", nid or "shared"))
    try:
        folder.mkdir(parents=True, exist_ok=True)
        try:
            os.chmod(folder, 0o700)
        except Exception:
            pass
    except Exception:
        pass
    return folder


def user_cache_file(nid=None):
    return user_cache_dir(nid) / "adliran_cache.json"


def targets_file_for(nid=None):
    return user_cache_dir(nid) / "targets.json"


# --------------------------------------------------------------------------- #
# Encrypted per-user storage                                                  #
# --------------------------------------------------------------------------- #
# هر کاربر پوشه جدا دارد. همه فایل‌های داده (کش، ابلاغ‌ها، تقویم، تنظیمات و
# پذیرش قوانین) با کلیدی که از کد ملی کاربر + شناسه این کامپیوتر ساخته می‌شود
# رمزگذاری می‌شوند. پس فایل یک کاربر روی کامپیوتر دیگر یا برای کاربر دیگر
# قابل خواندن نیست.
SECURE_MAGIC = b"EBL1"
SECURE_LOCK = threading.RLock()


def _secure_key(uid=None):
    uid = _lic_user_id(uid or LICENSE_USER[0] or _active_user_id() or "shared") or "shared"
    try:
        syscode = get_system_code()
    except Exception:
        syscode = ""
    seed = ("EblaghViewer-user-data-v1|%s|%s" % (uid, syscode)).encode("utf-8")
    return hashlib.sha256(seed).digest()


def _secure_xor(key, nonce, data):
    out = bytearray()
    ctr = 0
    while len(out) < len(data):
        out.extend(hmac.new(key, nonce + ctr.to_bytes(4, "big"), hashlib.sha256).digest())
        ctr += 1
    return bytes(a ^ b for a, b in zip(data, out[:len(data)]))


def _secure_encrypt(raw, uid=None):
    key = _secure_key(uid)
    enc_key = hashlib.sha256(key + b"|enc").digest()
    mac_key = hashlib.sha256(key + b"|mac").digest()
    nonce = secrets.token_bytes(16)
    ct = _secure_xor(enc_key, nonce, raw)
    tag = hmac.new(mac_key, SECURE_MAGIC + nonce + ct, hashlib.sha256).digest()
    return SECURE_MAGIC + nonce + tag + ct


def _secure_decrypt(blob, uid=None):
    if not isinstance(blob, (bytes, bytearray)) or not blob.startswith(SECURE_MAGIC):
        return None
    if len(blob) < 4 + 16 + 32:
        return None
    key = _secure_key(uid)
    enc_key = hashlib.sha256(key + b"|enc").digest()
    mac_key = hashlib.sha256(key + b"|mac").digest()
    nonce = bytes(blob[4:20])
    tag = bytes(blob[20:52])
    ct = bytes(blob[52:])
    want = hmac.new(mac_key, SECURE_MAGIC + nonce + ct, hashlib.sha256).digest()
    if not hmac.compare_digest(tag, want):
        return None
    return _secure_xor(enc_key, nonce, ct)


def secure_write_bytes(path, raw, uid=None):
    path = Path(path)
    with SECURE_LOCK:
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            try:
                os.chmod(path.parent, 0o700)
            except Exception:
                pass
            blob = _secure_encrypt(bytes(raw), uid)
            tmp = path.with_name(path.name + ".tmp")
            tmp.write_bytes(blob)
            try:
                os.replace(tmp, path)
            except Exception:
                path.write_bytes(blob)
                try:
                    tmp.unlink()
                except Exception:
                    pass
            try:
                os.chmod(path, 0o600)
            except Exception:
                pass
            return True
        except Exception:
            return False


def secure_read_bytes(path, uid=None):
    try:
        path = Path(path)
        if not path.is_file():
            return None
        blob = path.read_bytes()
        if not blob:
            return b""
        if blob.startswith(SECURE_MAGIC):
            return _secure_decrypt(blob, uid)
        return blob  # فایل قدیمی بدون رمز؛ فقط برای انتقال یک‌باره
    except Exception:
        return None


def secure_write_json(path, obj, uid=None):
    try:
        raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        return secure_write_bytes(path, raw, uid)
    except Exception:
        return False


def secure_read_json(path, uid=None):
    raw = secure_read_bytes(path, uid)
    if not raw:
        return None
    try:
        return json.loads(raw.decode("utf-8"))
    except Exception:
        return None


# --------------------------------------------------------------------------- #
# User settings, terms and clear-data                                        #
# --------------------------------------------------------------------------- #
DEFAULT_USER_SETTINGS = {"font_scale": 1.0}
TERMS_VERSION = "1.1"
TERMS_SECTIONS = [
    ("ماهیت برنامه",
     "این برنامه یک ابزار کمکی برای نمایش پرونده‌ها، ابلاغ‌ها و وقت‌های ثبت‌شده در "
     "سامانه‌های رسمی قضایی است. جایگزین سامانه رسمی، وکیل، مشاور حقوقی یا مرجع "
     "قضایی نیست و هیچ تصمیم یا اقدام حقوقی توسط آن انجام نمی‌شود. برنامه صرفاً "
     "واسطی برای مشاهده اطلاعات است."),
    ("منبع اطلاعات",
     "اطلاعات از سامانه‌های رسمی قوه قضاییه جمهوری اسلامی ایران (عدل ایران) دریافت "
     "می‌شود. درستی، کامل بودن و به‌روز بودن آن به سامانه مبدأ و ارتباط اینترنت "
     "وابسته است. برای اقدام قانونی باید به سامانه رسمی یا دفتر شعبه مراجعه کنید."),
    ("رفع مسئولیت",
     "توسعه‌دهنده و فروشنده مسئول اشتباه در نمایش اطلاعات، تاخیر، نقص، قطعی اینترنت "
     "یا سامانه، تغییر اطلاعات توسط مراجع، حملات سایبری، بدافزار، یا هر خسارت مستقیم "
     "و غیرمستقیم ناشی از استفاده یا عدم استفاده از برنامه نیستند. پیگیری مهلت‌ها، "
     "وقت‌ها و ابلاغ‌ها تنها بر عهده کاربر است."),
    ("محرمانگی اطلاعات",
     "اطلاعات پرونده‌ها و ابلاغ‌ها محرمانه است. کاربر مسئول حفظ رمز شخصی، رمز پیامکی، "
     "کد ملی و دستگاه خود است. هرگونه انتشار یا استفاده غیرمجاز از این اطلاعات، "
     "مسئولیت قانونی دارد. برنامه از رمزگذاری برای ذخیره‌سازی محلی استفاده می‌کند."),
    ("لایسنس و استفاده",
     "لایسنس شخصی است و جز با شرایط فروش قابل انتقال نیست. کپی‌برداری، فروش مجدد، "
     "اشتراک‌گذاری کلید، مهندسی معکوس، دور زدن برنامه یا استفاده تجاری بدون مجوز "
     "ممنوع است. لایسنس به کد ملی و دستگاه خاصی متصل است."),
    ("داده‌های ذخیره‌شده",
     "اطلاعات کش‌شده برای هر کاربر جداگانه و به‌صورت رمزگذاری‌شده روی همین کامپیوتر "
     "ذخیره می‌شود. کاربر می‌تواند آن‌ها را در تنظیمات پاک کند. با حذف برنامه، تغییر "
     "دستگاه یا پاک کردن داده‌ها، این اطلاعات از بین می‌رود. برنامه به سرور خارجی "
     "اطلاعات پرونده‌ها را ارسال نمی‌کند."),
    ("اتصال اینترنت",
     "برنامه برای دریافت اطلاعات به اتصال اینترنت نیاز دارد. قطعی اینترنت، فیلتر شدن "
     "سامانه‌های دولتی یا مشکلات سرور می‌تواند باعث عدم دسترس‌پذیری شود. برنامه "
     "مسئول این موارد نیست."),
    ("امنیت حساب کاربری",
     "کاربر مسئول امنیت حساب کاربری خود در سامانه عدل ایران است. برنامه رمز عبور را "
     "فقط برای ورود خودکار استفاده می‌کند و آن را برای شخص ثالث ارسال نمی‌کند. "
     "فعال‌سازی احراز هویت دو مرحله‌ای توصیه می‌شود."),
    ("به‌روزرسانی‌ها",
     "برنامه ممکن است به‌روزرسانی‌هایی دریافت کند. استفاده از نسخه‌های قدیمی ممکن است "
     "با تغییرات سامانه‌های دولتی سازگار نباشد. به‌روزرسانی‌ها اختیاری هستند."),
    ("حل اختلاف",
     "هرگونه اختلاف ناشی از استفاده از برنامه ابتدا از طریق مذاکره و در صورت نیاز از "
     "طریق مراجع قانونی جمهوری اسلامی ایران حل و فصل می‌شود."),
    ("تغییر شرایط و پذیرش",
     "استفاده از برنامه به معنای پذیرش این شرایط است. ادامه استفاده پس از تغییر "
     "شرایط، به معنای پذیرش نسخه جدید است. قوانین جمهوری اسلامی ایران حاکم است. "
     "در صورت عدم پذیرش هر بخش، از استفاده از برنامه خودداری کنید."),
]


def user_settings_load():
    raw = secure_read_json(user_cache_dir() / "settings.json") or {}
    out = dict(DEFAULT_USER_SETTINGS)
    if isinstance(raw, dict):
        try:
            scale = float(raw.get("font_scale", 1.0))
            out["font_scale"] = round(max(0.9, min(1.5, scale)), 2)
        except (TypeError, ValueError):
            pass
    return out


def user_settings_save(values):
    cur = user_settings_load()
    if isinstance(values, dict) and "font_scale" in values:
        try:
            cur["font_scale"] = round(max(0.9, min(1.5, float(values.get("font_scale")))), 2)
        except (TypeError, ValueError):
            pass
    cur["updated_at"] = persian_now_str()
    secure_write_json(user_cache_dir() / "settings.json", cur)
    return user_settings_load()


def user_terms_load():
    raw = secure_read_json(user_cache_dir() / "terms.json") or {}
    return raw if isinstance(raw, dict) else {}


def user_terms_accept():
    data = {"accepted": True, "version": TERMS_VERSION,
            "accepted_at": persian_now_str(), "accepted_ts": time.time()}
    secure_write_json(user_cache_dir() / "terms.json", data)
    return data


def user_terms_payload():
    rec = user_terms_load()
    accepted = bool(rec.get("accepted")) and str(rec.get("version") or "") == TERMS_VERSION
    return {"ok": True, "version": TERMS_VERSION, "accepted": accepted,
            "accepted_at": rec.get("accepted_at", "") if accepted else "",
            "sections": [{"title": t, "body": b} for t, b in TERMS_SECTIONS],
            "user": _lic_user_id(LICENSE_USER[0] or _active_user_id() or "")}


def clear_user_stored_data():
    """Delete cached case/notice data and local preferences of this user (not the license)."""
    folder = user_cache_dir()
    keep = {"settings.json", "terms.json"}
    removed = 0
    try:
        for item in sorted(folder.rglob("*")):
            try:
                if item.is_file():
                    rel = item.relative_to(folder)
                    if len(rel.parts) == 1 and rel.name in keep:
                        continue
                    item.unlink(missing_ok=True)
                    removed += 1
            except Exception:
                pass
        for sub in sorted(folder.rglob("*")):
            try:
                if sub.is_dir() and not any(sub.iterdir()):
                    sub.rmdir()
            except Exception:
                pass
    except Exception:
        pass
    # فایل‌های قدیمی کش مشترک این کاربر
    try:
        uid = re.sub(r"[^A-Za-z0-9_.@-]", "_",
                     str(LICENSE_USER[0] or _active_user_id() or "shared"))
        for old in CACHE_DIR.glob(uid + "_*")[:2000]:
            try:
                if old.is_file():
                    old.unlink(missing_ok=True)
                    removed += 1
            except Exception:
                pass
    except Exception:
        pass
    try:
        with STATE_LOCK:
            CASELIST.records = []
            CASELIST.total = 0
            CASELIST.last_error = None
            CASELIST.mode = "active"
            CASELIST.from_date = ""
            CASELIST.to_date = ""
            CASELIST.page_number = 1
            CASELIST.page_size = 100
    except Exception:
        pass
    try:
        ENOTICE_CACHE.update({"docs": [], "count": 0, "at": 0.0, "error": None, "key": None,
                              "new_ids": [], "new_count": None})
        ENOTICE_VIEW.update({"from": "", "to": ""})
    except Exception:
        pass
    try:
        DISK_CACHE["caselist"] = None
        DISK_CACHE["enotice"] = {}
        DISK_CACHE["enotice_case"] = {}
    except Exception:
        pass
    try:
        CALENDAR_STORE.clear()
        CALENDAR_READY[0] = False
        CALENDAR_SEEDED[0] = False
    except Exception:
        pass
    try:
        enotice_user_state_reset()
    except Exception:
        pass
    return {"ok": True, "removed": removed,
            "message": "اطلاعات ذخیره‌شده این کاربر پاک شد."}


# --------------------------------------------------------------------------- #
# Cache helpers                                                               #
# --------------------------------------------------------------------------- #
def cache_key(*parts):
    uid = LICENSE_USER[0] or _active_user_id() or "shared"
    raw = "|".join([uid] + [str(p) for p in parts])
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:32]
    head = re.sub(r"[^A-Za-z0-9_.@-]", "_", str(parts[0]) if parts else "item")[:24] or "item"
    return user_cache_dir() / "cache" / (head + "_" + digest + ".json")


def cache_write(path, payload):
    try:
        data = {"saved_at": time.time(), "saved_at_str": persian_now_str(), "payload": payload}
        secure_write_json(path, data)
    except Exception:
        pass


# --------------------------------------------------------------------------- #
# Optional saved person password (this computer only)                         #
# --------------------------------------------------------------------------- #
_SAVE_KEY = b"EblaghViewer-local-key-2026"


def _login_save_path():
    return user_cache_dir() / "login_saved.json"


def _save_unmask(text):
    try:
        raw = base64.b64decode(str(text or "").encode("ascii"))
    except Exception:
        return ""
    out = bytes(b ^ _SAVE_KEY[i % len(_SAVE_KEY)] for i, b in enumerate(raw))
    try:
        return out.decode("utf-8")
    except Exception:
        return ""


def save_person_password(pw):
    """Keep the person password on this computer, encrypted for this user."""
    try:
        path = _login_save_path()
        secure_write_json(path, {"fmt": "secure", "person_password": str(pw or ""),
                                 "saved_at_str": persian_now_str()})
    except Exception:
        pass


def read_saved_password():
    try:
        path = _login_save_path()
        if not path.is_file():
            return ""
        data = secure_read_json(path)
        if not isinstance(data, dict):
            return ""
        if data.get("fmt") == "secure":
            return str(data.get("person_password") or "")
        return _save_unmask(str(data.get("person_password") or ""))
    except Exception:
        return ""


def clear_saved_password():
    try:
        path = _login_save_path()
        if path.is_file():
            path.unlink()
    except Exception:
        pass


# --------------------------------------------------------------------------- #
# Case calendar (وقت نظارت / وقت رسیدگی)                                      #
# --------------------------------------------------------------------------- #
CALENDAR_STORE = {}
CALENDAR_READY = [False]
CALENDAR_SEEDED = [False]


def calendar_file(nid=None):
    return user_cache_dir(nid) / "calendar.json"


def calendar_load():
    if CALENDAR_READY[0]:
        return
    CALENDAR_READY[0] = True
    try:
        path = calendar_file()
        if path.is_file():
            data = secure_read_json(path)
            if isinstance(data, dict):
                for key, val in data.items():
                    if isinstance(val, dict) and val.get("case_no"):
                        CALENDAR_STORE[str(key)] = val
    except Exception:
        pass


def calendar_save():
    try:
        secure_write_json(calendar_file(), CALENDAR_STORE)
    except Exception:
        pass


def calendar_remember(case_no, sub_no, unit_name, archive_no, structured):
    """Save the next sessions of one case. A changed session replaces the old one."""
    case_no = str(case_no or "").strip()
    if not case_no:
        return
    calendar_load()
    key = "%s|%s" % (case_no, str(sub_no or ""))
    rec = dict(CALENDAR_STORE.get(key) or {})

    def pick(kind):
        ev = (structured or {}).get(kind) if isinstance(structured, dict) else None
        if not isinstance(ev, dict) or not ev.get("date"):
            return None
        return {"date": str(ev.get("date") or ""), "time": str(ev.get("time") or "")}

    sup, hea = pick("supervision"), pick("hearing")
    if rec.get("supervision") == sup and rec.get("hearing") == hea \
            and (rec.get("unit_name") or "") == (unit_name or ""):
        return
    rec.update({"case_no": case_no, "sub_no": str(sub_no or ""),
                "unit_name": unit_name or rec.get("unit_name", ""),
                "archive_no": archive_no or rec.get("archive_no", ""),
                "supervision": sup, "hearing": hea,
                "updated": persian_now_str()})
    CALENDAR_STORE[key] = rec
    calendar_save()


def calendar_events(from_date="", to_date=""):
    calendar_load()
    events = []
    for rec in CALENDAR_STORE.values():
        for kind, label in (("supervision", "وقت نظارت"), ("hearing", "وقت رسیدگی")):
            ev = rec.get(kind)
            if not isinstance(ev, dict) or not ev.get("date"):
                continue
            day = str(ev.get("date") or "")
            if from_date and day < from_date:
                continue
            if to_date and day > to_date:
                continue
            events.append({"date": day, "time": ev.get("time") or "",
                           "kind": kind, "label": label,
                           "case_no": rec.get("case_no", ""),
                           "sub_no": rec.get("sub_no", ""),
                           "unit_name": rec.get("unit_name", ""),
                           "archive_no": rec.get("archive_no", "")})
    events.sort(key=lambda e: (e["date"], e["time"], e["case_no"], e["kind"]))
    return {"ok": True, "count": len(events), "events": events,
            "cases": len(CALENDAR_STORE), "at": persian_now_str()}


def calendar_seed():
    """Read saved case flows once, so the calendar also works offline."""
    calendar_load()
    if CALENDAR_SEEDED[0]:
        return
    CALENDAR_SEEDED[0] = True
    files = []
    try:
        # فقط پرونده‌های همان کاربر فعال خوانده می‌شود
        files = sorted((user_cache_dir() / "cache").glob("flow_*.json"))[:400]
        uid = re.sub(r"[^A-Za-z0-9_.@-]", "_",
                     str(LICENSE_USER[0] or _active_user_id() or "shared"))
        if not files:
            files = sorted(CACHE_DIR.glob(uid + "_flow_*.json"))[:400]
    except Exception:
        return
    for path in files:
        try:
            data = cache_read(path) or JSON_FALLBACK(path)
            payload = (data or {}).get("payload") or {}
            if not payload:
                continue
            case_no = str(payload.get("case_no") or "").strip()
            if not case_no:
                continue
            key = "%s|%s" % (case_no, str(payload.get("sub_no") or ""))
            if key in CALENDAR_STORE:
                continue
            st = parse_flow_text(payload.get("text") or "") or {}
            info = st.get("case") or {}
            calendar_remember(case_no,
                              payload.get("sub_no") or info.get("sub_no") or "",
                              payload.get("unit_name") or info.get("unit_name") or "",
                              payload.get("archive_no") or info.get("archive_no") or "",
                              st)
        except Exception:
            continue



DISK_CACHE = {"caselist": None, "enotice": {}, "enotice_case": {}}


def load_persistent_cache(cls=None):
    ufile = user_cache_file()
    raw = None
    try:
        if ufile.exists():
            raw = secure_read_json(ufile)
        elif DISK_CACHE_FILE.exists():
            # فایل قدیمی مشترک فقط وقتی یک کاربر روی این کامپیوتر است
            try:
                _users = list_license_users()
            except Exception:
                _users = []
            _active = _lic_user_id(LICENSE_USER[0] or _active_user_id() or "")
            if len(_users) == 1 and (not _users or not _active or _users[0] == _active):
                raw = json.loads(DISK_CACHE_FILE.read_text(encoding="utf-8"))
        if isinstance(raw, dict):
            DISK_CACHE["caselist"] = raw.get("caselist")
            if isinstance(raw.get("enotice"), dict):
                DISK_CACHE["enotice"] = raw["enotice"]
            if isinstance(raw.get("enotice_case"), dict):
                DISK_CACHE["enotice_case"] = raw["enotice_case"]
    except Exception:
        pass
    entry = DISK_CACHE.get("caselist") or {}
    data = entry.get("data") or []
    if data:
        with STATE_LOCK:
            CASELIST.records = data
            CASELIST.total = entry.get("total", len(data))
            CASELIST.mode = _caselist_mode(entry.get("mode"))
            CASELIST.from_date = entry.get("from", "")
            CASELIST.to_date = entry.get("to", "")
            try:
                CASELIST.page_number = max(1, int(entry.get("page_number") or 1))
                CASELIST.page_size = max(1, min(100, int(entry.get("page_size") or 100)))
            except (TypeError, ValueError):
                CASELIST.page_number, CASELIST.page_size = 1, 100
            if len(CASELIST.records) > CASELIST.page_size:
                CASELIST.records = CASELIST.records[:CASELIST.page_size]
    latest = None
    for item in (DISK_CACHE.get("enotice") or {}).values():
        if isinstance(item, dict) and (latest is None or
                                       item.get("saved_at", 0) > latest.get("saved_at", 0)):
            latest = item
    if latest and isinstance(latest.get("result"), dict):
        res = latest["result"]
        docs = list(res.get("items") or []) or list(res.get("new") or []) + list(res.get("viewed") or [])
        for _d in docs:
            if isinstance(_d, dict):
                _d.pop("is_new", None)
        ENOTICE_CACHE.update({"docs": docs, "count": res.get("count", 0),
                              "at": latest.get("saved_at", 0), "error": None,
                              "key": None})
        rng = res.get("range") or {}
        ENOTICE_VIEW.update({"from": rng.get("from", ""), "to": rng.get("to", "")})


def save_persistent_cache():
    try:
        secure_write_json(user_cache_file(), DISK_CACHE)
    except Exception:
        pass


def JSON_FALLBACK(path):
    """Read an old plain JSON cache file (migration only)."""
    try:
        raw = json.loads(Path(path).read_text(encoding="utf-8"))
        return raw if isinstance(raw, dict) else None
    except Exception:
        return None


def cache_read(path):
    try:
        if not Path(path).exists():
            return None
        raw = secure_read_json(path)
        if raw is None:
            raw = JSON_FALLBACK(path)
        if not isinstance(raw, dict):
            return None
        return {
            "saved_at": raw.get("saved_at", 0),
            "saved_at_str": raw.get("saved_at_str", ""),
            "payload": raw.get("payload"),
        }
    except Exception:
        return None


# --------------------------------------------------------------------------- #
# CaseList actions                                                            #
# --------------------------------------------------------------------------- #
CSRF_STATE = {"token": "", "at": 0.0}


def _caselist_token(session, force=False):
    """Read the form token (antiforgery) from the CaseList page.

    The site rejects a POST without this token with HTTP 400.
    """
    if not force and CSRF_STATE["token"] and time.time() - CSRF_STATE["at"] < 900:
        return CSRF_STATE["token"]
    token = ""
    try:
        res = session.get(CASELIST_LOGIN_URL, headers={
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Referer": CASELIST_LOGIN_URL})
        text = res.text or ""
        for pat in (r'name="__RequestVerificationToken"[^>]*value="([^"]+)"',
                    r"name='__RequestVerificationToken'[^>]*value='([^']+)'",
                    r'value="([^"]+)"[^>]*name="__RequestVerificationToken"',
                    r'name="__RequestVerificationToken"[^>]*content="([^"]+)"'):
            m = re.search(pat, text)
            if m:
                token = m.group(1).strip()
                break
        if not token:
            m = re.search(r"__RequestVerificationToken['\"]?\s*[:=]\s*['\"]([A-Za-z0-9_\-.:]+)", text)
            if m:
                token = m.group(1).strip()
        _log_login("caselist page %s token_len=%d" % (res.status, len(token)))
    except Exception as exc:
        _log_login("caselist page failed: %s" % exc)
    CSRF_STATE.update({"token": token, "at": time.time()})
    return token


def _looks_like_login(res, needle="Authenticate"):
    final_url = (getattr(res, "url", "") or "").lower()
    if "authenticate" in final_url or "/login" in final_url:
        return True
    text = (getattr(res, "text", "") or "")[:4000].lower()
    if needle and needle.lower() in text and "password" in text:
        return True
    return False


def caselist_fetch(from_date, to_date, page_size=100, page_number=1, mode="active"):
    """دریافت لیست پرونده‌ها از سامانه (طبق درخواست واقعی GetCaseListForLawyer).

    mode: active = مختومه نشده‌ها، archived = مختومه شده‌ها، both = کل پرونده‌ها
    هر صفحه حداکثر ۱۰۰ پرونده دارد و سامانه تعداد کل را در TotalCount می‌دهد.
    """
    from_date = normalize_digits(from_date).strip().replace("-", "/")
    to_date = normalize_digits(to_date).strip().replace("-", "/")
    if not parse_persian_date(from_date):
        return {"ok": False, "error": "تاریخ شروع معتبر نیست."}
    if not parse_persian_date(to_date):
        return {"ok": False, "error": "تاریخ پایان معتبر نیست."}
    mode = _caselist_mode(mode)
    flags = CASELIST_MODES[mode]
    try:
        page_size = int(page_size)
        page_number = int(page_number)
    except (ValueError, TypeError):
        page_size, page_number = 100, 1
    page_size = max(1, min(page_size, 100))  # سامانه حداکثر ۱۰۰ پرونده در هر صفحه می‌دهد
    page_number = max(1, page_number)
    inner = {
        "PageSize": str(page_size),
        "PageNumber": page_number,
        "FromDate": from_date,
        "ToDate": to_date,
        "ArchivedCase": bool(flags["archived"]),
        "LiveCase": bool(flags["live"]),
        "OrderColumn": "UnitName",
        "IsOrderColumnAccending": True,
    }
    inner_json = json.dumps(inner, ensure_ascii=False)
    url = "https://%s/ResultCase/GetCaseListForLawyer" % CASELIST_HOST
    token = _caselist_token(SESSION)

    res = None
    last_body = ""
    last_error = ""
    for round_no in (1, 2):
        base_headers = {
            "Referer": CASELIST_LOGIN_URL,
            "X-Requested-With": "XMLHttpRequest",
            "Accept": "application/json, text/plain, */*",
        }
        if token:
            base_headers["RequestVerificationToken"] = token
            base_headers["__RequestVerificationToken"] = token
            base_headers["X-CSRF-TOKEN"] = token
        # قالب واقعی سامانه: inputMessage یک رشته JSON است.
        attempts = (
            ("json-string", "json", {"inputMessage": inner_json}),
            ("json-object", "json", {"inputMessage": inner}),
            ("form", "form", {"inputMessage": inner_json,
                              "__RequestVerificationToken": token}),
        )
        for name, kind, payload in attempts:
            try:
                if kind == "form":
                    res = SESSION.post_form(url, payload, headers=base_headers)
                else:
                    res = SESSION.post_json(url, payload, headers=base_headers)
            except Exception as exc:
                last_error = str(exc)
                res = None
                _log_login("caselist %s failed: %s" % (name, exc))
                continue
            last_body = res.text or ""
            _log_login("caselist %s status=%s mode=%s page=%s len=%d body=%s" %
                       (name, res.status, mode, page_number, len(last_body), last_body[:400]))
            if res.status < 400:
                break
            last_error = "HTTP %s" % res.status
        if res is not None and res.status < 400:
            break
        if round_no == 2:
            break
        fresh = _caselist_token(SESSION, force=True)
        if not fresh or fresh == token:
            break
        token = fresh

    if res is None:
        return {"ok": False, "error": last_error or "ارتباط با سامانه پرونده ناموفق بود."}
    if res.status in (401, 403) or _looks_like_login(res, "authenticate"):
        return {"ok": False, "error": "نشست سامانه پرونده تمام شده است. دوباره وارد شوید."}
    if res.status >= 400:
        snippet = _strip_html(last_body)[:300]
        msg = _http_status_message(res.status, "سامانه لیست پرونده‌ها")
        if snippet and res.status < 500:
            msg += " پیام سامانه: " + snippet
        return {"ok": False, "error": msg}
    records = _document_list(res.text)
    if records is None:
        if "Authenticate" in res.text or "password" in res.text.lower():
            return {"ok": False, "error": "نشست سامانه پرونده تمام شده است. دوباره وارد شوید."}
        return {"ok": False, "error": "پاسخ سامانه پرونده قابل خواندن نبود. کمی بعد دوباره تلاش کنید."}
    total = _document_total(res.text) or len(records)
    total_pages = max(1, (int(total) + page_size - 1) // page_size)
    return {"ok": True, "data": records, "total": total, "mode": mode,
            "mode_label": CASELIST_MODE_LABELS[mode], "total_pages": total_pages,
            "from": from_date, "to": to_date,
            "page_size": page_size, "page_number": page_number}


def caselist_auto_first(mode="active"):
    """بازیابی خودکار بار اول: پرونده‌های مختومه نشده ۲ سال اخیر (صفحه اول)."""
    mode = _caselist_mode(mode)
    conn = TARGET_STATE.get("caselist") or {}
    if not conn.get("ok"):
        return {"ok": False, "skipped": True,
                "error": "ابتدا وارد سامانه لیست پرونده‌ها شوید."}
    with STATE_LOCK:
        if CASELIST.busy:
            return {"ok": False, "busy": True, "error": "دریافت لیست پرونده‌ها در حال انجام است."}
        if CASELIST.records:
            return {"ok": True, "skipped": True, "count": len(CASELIST.records),
                    "total": CASELIST.total, "mode": CASELIST.mode,
                    "page_number": CASELIST.page_number, "page_size": CASELIST.page_size,
                    "total_pages": max(1, (CASELIST.total + CASELIST.page_size - 1) // CASELIST.page_size),
                    "from": CASELIST.from_date or (DISK_CACHE.get("caselist") or {}).get("from", ""),
                    "to": CASELIST.to_date or (DISK_CACHE.get("caselist") or {}).get("to", "")}
        CASELIST.busy = True
    try:
        to_date = persian_today_str()
        from_date = persian_days_ago_years_str(2)
        res = caselist_fetch(from_date, to_date, 100, 1, mode)
        if res.get("ok"):
            with STATE_LOCK:
                CASELIST.records = res["data"]
                CASELIST.total = res.get("total", len(res["data"]))
                CASELIST.last_error = None
                CASELIST.mode = res.get("mode", mode)
                CASELIST.from_date = from_date
                CASELIST.to_date = to_date
                CASELIST.page_number = 1
                CASELIST.page_size = res.get("page_size", 100)
            DISK_CACHE["caselist"] = {
                "data": res["data"], "total": CASELIST.total,
                "saved_at": time.time(), "saved_at_str": persian_now_str(),
                "from": from_date, "to": to_date, "mode": CASELIST.mode,
                "page_number": 1, "page_size": CASELIST.page_size,
            }
            save_persistent_cache()
            return {"ok": True, "count": len(CASELIST.records), "total": CASELIST.total,
                    "mode": CASELIST.mode, "mode_label": CASELIST_MODE_LABELS.get(CASELIST.mode, ""),
                    "page_number": 1, "page_size": CASELIST.page_size,
                    "total_pages": res.get("total_pages", 1),
                    "from": from_date, "to": to_date}
        with STATE_LOCK:
            CASELIST.last_error = res.get("error", "خطا")
        return {"ok": False, "error": res.get("error", "خطا")}
    except Exception as exc:
        with STATE_LOCK:
            CASELIST.last_error = str(exc)
        return {"ok": False, "error": str(exc)}
    finally:
        with STATE_LOCK:
            CASELIST.busy = False


# --------------------------------------------------------------------------- #
# Case flow text -> structured timeline                                       #
# --------------------------------------------------------------------------- #
FLOW_KIND_INFO = {
    "register": ("ثبت پرونده", "📁"),
    "referral": ("ارجاع", "🔀"),
    "supervision": ("وقت نظارت", "📅"),
    "hearing": ("وقت رسیدگی", "⚖️"),
    "order": ("دستور قضایی", "📝"),
    "ruling": ("رای و دادنامه", "📜"),
    "notice": ("ابلاغیه", "✉️"),
    "exec": ("اجرای حکم", "🏛️"),
    "brief": ("لایحه", "📬"),
    "other": ("اقدام", "•"),
}

# The order matters: the first matching rule wins.
FLOW_KIND_RULES = (
    ("exec", ("اجرای حکم", "اجرای احکام", "شعبه اجرای", "اجرای شعبه")),
    ("notice", ("ابلاغیه",)),
    ("order", ("دستور قضایی", "دستور موقت")),
    ("ruling", ("دادنامه", "متن رای", "رای صادره", "تجدیدنظرخواهی نسبت")),
    ("supervision", ("وقت نظارت", "نظارت دفتر")),
    ("hearing", ("وقت رسیدگی", "جلسه رسیدگی", "جلسه دادگاه", "جلسه محاکمه")),
    ("brief", ("لایحه",)),
    ("register", ("ثبت گردید", "ثبت شد", "تشکیل گردید")),
    ("referral", ("ارجاع شد", "ارجاع گردید", "ارجاع به"))
)

FLOW_DATE_RE = re.compile(r"(?<!\d)(\d{4})[/\-](\d{1,2})[/\-](\d{1,2})(?!\d)")
FLOW_TIME_RE = re.compile(r"(?:راس\s*ساعت|ساعت)\s*(\d{1,2}:\d{2})")
FLOW_ITEM_RE = re.compile(r"(?:^|\n)[ \t]*(\d{1,3})[ \t]*[-–—.)][ \t]*")
FLOW_CANCEL_RE = re.compile(r"(\d{4}[/\-]\d{1,2}[/\-]\d{1,2})[^0-9]{0,80}?باطل\s*شد")
FLOW_BRIEF_RE = re.compile(
    r"لایحه\s*به\s*شماره\s*(\d{6,})\s*مورخ\s*(\d{4}/\d{2}/\d{2})\s*"
    r"از\s*طرف\s*«([^»]*)»\s*با\s*موضوع\s*(.*?)\s*در\s*تاریخ\s*(\d{4}/\d{2}/\d{2})")
FLOW_EXPERT_RE = re.compile(
    r"قرار\s*کارشناسی\s*به\s*شماره\s*(\d{6,})\s*مورخ\s*(\d{4}/\d{2}/\d{2})")
FLOW_UNIT_RE = re.compile(
    r"(?:به|در|با)\s*(?:اجرای\s*احکام\s*)?(شعبه\s*(?:اول|دوم|سوم|چهارم|\d+)[^\n()،]*)")


FLOW_ESCAPE_RE = re.compile(r"\\+r\\+n|\\+n|\\+r|\\+t")


def clean_flow_text(text):
    """Make the flow text plain: real new lines, no escape sequences."""
    if not isinstance(text, str):
        text = "" if text is None else str(text)

    def _esc(m):
        return "\t" if m.group(0).endswith("t") else "\n"

    for _ in range(3):
        new = FLOW_ESCAPE_RE.sub(_esc, text)
        if new == text:
            break
        text = new
    for ch in ("\r\n", "\r", "\u2028", "\u2029", "\x0b", "\x0c"):
        text = text.replace(ch, "\n")
    return text.replace("\u00a0", " ").replace("\u200c\u200c", "\u200c")


def _flow_dates(text):
    """Every valid Persian date of a text, in order and zero padded."""
    out = []
    for m in FLOW_DATE_RE.finditer(text or ""):
        try:
            y, mo, d = (int(x) for x in m.groups())
        except ValueError:
            continue
        if not (1300 <= y <= 1500 and 1 <= mo <= 12 and 1 <= d <= 31):
            continue
        s = "%04d/%02d/%02d" % (y, mo, d)
        if s not in out:
            out.append(s)
    return out


def _flow_first(pattern, text):
    m = re.search(pattern, text or "")
    return m.group(1).strip() if m else ""


def _flow_days_ago(date_str):
    """Exact days between a Persian date and today (negative = future)."""
    p = parse_persian_date(date_str or "")
    today = persian_today()
    if not p or not today:
        return None
    try:
        return (jdatetime.date(*today) - jdatetime.date(*p)).days
    except Exception:
        return None


def _flow_letters(text):
    return (text or "").replace("ي", "ی").replace("ى", "ی").replace("ك", "ک")


def _flow_schedule(norm):
    """Read the session a line sets: supervision or hearing, with its date."""
    marks = []
    for kind, words in (("supervision", ("وقت نظارت", "مقید به وقت نظارت")),
                        ("hearing", ("وقت رسیدگی", "جلسه رسیدگی", "جلسه دادگاه",
                                     "برای رسیدگی", "جهت رسیدگی", "رسیدگی صادر"))):
        for w in words:
            pos = norm.rfind(w)
            if pos >= 0:
                marks.append((pos, kind))
    if not marks:
        return None
    pos, kind = max(marks)
    # The date can come after the mark ("وقت رسیدگی به تاریخ ...")
    # or before it ("در تاریخ ... ساعت ... برای رسیدگی صادر شد").
    # Take the nearest valid date of the line.
    best = None
    for m in FLOW_DATE_RE.finditer(norm):
        try:
            y, mo, d = (int(x) for x in m.groups())
        except ValueError:
            continue
        if not (1300 <= y <= 1500 and 1 <= mo <= 12 and 1 <= d <= 31):
            continue
        dist = abs(m.start() - pos)
        if best is None or dist < best[0]:
            best = (dist, m)
    if best is None:
        return None
    m = best[1]
    date = "%04d/%02d/%02d" % tuple(int(x) for x in m.groups())
    t = (FLOW_TIME_RE.search(norm[m.end():m.end() + 40])
         or FLOW_TIME_RE.search(norm[max(0, m.start() - 40):m.start()]))
    return {"kind": kind, "date": date, "time": t.group(1) if t else ""}


def _flow_item(no, body):
    norm = _flow_letters(body)
    kind = "other"
    for key, words in FLOW_KIND_RULES:
        if any(w in norm for w in words):
            kind = key
            break
    label, icon = FLOW_KIND_INFO[kind]
    dates = _flow_dates(norm)
    time_match = FLOW_TIME_RE.search(norm)
    notice_no = _flow_first(r"ابلاغیه\s*شماره\s*(\d{6,})", norm)
    ruling_no = _flow_first(r"دادنامه\s*(?:شماره\s*)?(\d{8,})", norm)
    archive_no = _flow_first(r"شماره\s*بایگانی\s*(\d+)", norm)
    person = _flow_first(r"مربوط\s*به\s+(.{2,80}?)\s+در\s+تاریخ", norm)
    recipients = _flow_first(r"برای\s+(.{2,160}?)\s+صادر\s+شد", norm)
    status = ""
    if "اعاده شد" in norm:
        status = "ابلاغ و اعاده به شعبه"
    elif "ابلاغ شد" in norm or "ابلاغ گردید" in norm:
        status = "ابلاغ شده"
    elif "صادر شد" in norm:
        status = "صادر شده"
    title = label
    if kind == "notice" and notice_no:
        title = "ابلاغیه " + notice_no
    elif kind == "ruling" and ruling_no:
        title = "دادنامه " + ruling_no
    return {
        "no": no,
        "text": body,
        "kind": kind,
        "label": label,
        "icon": icon,
        "dates": dates,
        "date": dates[0] if dates else "",
        "event_date": dates[-1] if dates else "",
        "time": time_match.group(1) if time_match else "",
        "title": title,
        "notice_no": notice_no,
        "ruling_no": ruling_no,
        "archive_no": archive_no,
        "person": person,
        "recipients": recipients,
        "status": status,
        "days_ago": _flow_days_ago(dates[0] if dates else ""),
        "event_days_ago": _flow_days_ago(dates[-1] if dates else ""),
    }


def parse_flow_text(text):
    """Read the case-flow text: case identity, next sessions, briefs, experts, lines."""
    raw = clean_flow_text(text or "")
    norm = _flow_letters(normalize_digits(raw))
    matches = list(FLOW_ITEM_RE.finditer(norm))
    header_text = norm[:matches[0].start()] if matches else norm

    items = []
    for idx, m in enumerate(matches):
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(norm)
        body = " ".join(line.strip() for line in norm[m.end():end].split("\n") if line.strip())
        if not body:
            continue
        items.append(_flow_item(int(m.group(1)), body))

    ordered = sorted(items, key=lambda it: (it["date"] or "0000/00/00", it["no"]), reverse=True)
    latest = ordered[0] if ordered else None

    # A date that the system cancelled ("... باطل شد") is not a session.
    cancelled = set()
    for m in FLOW_CANCEL_RE.finditer(norm):
        cancelled.update(_flow_dates(m.group(1)))

    scheduled = []
    for it in items:
        s = _flow_schedule(it["text"])
        if not s or s["date"] in cancelled:
            continue
        s["no"] = it["no"]
        s["text"] = it["text"]
        s["days_ago"] = _flow_days_ago(s["date"])
        scheduled.append(s)

    def _next_event(kind):
        cands = [s for s in scheduled
                 if s["kind"] == kind and s["days_ago"] is not None and s["days_ago"] <= 0]
        return max(cands, key=lambda s: s["days_ago"]) if cands else None

    # Case identity: 18 digit class, archive number and branch.
    all_text = "\n".join(it["text"] for it in items) or header_text
    case_no = _flow_first(r"پرونده\s*کلاسه\s*(\d{6,})", all_text)
    sub_no = _flow_first(r"ردیف\s*فرعی\s*(\d+)", all_text)
    archive_no = _flow_first(r"شماره\s*بایگانی(?:\s*شعبه)?\s*:?\s*(\d{3,})", all_text)
    # The branch of the case is in the line that registers its class number.
    unit_name = ""
    case_text = " ".join(it["text"] for it in items if "پرونده کلاسه" in it["text"])
    for scope in (case_text, all_text):
        if not scope:
            continue
        for m in FLOW_UNIT_RE.finditer(scope):
            val = m.group(1)
            for cut in (" ارجاع", " به تاریخ", " ثبت", " و با", " در تاریخ", "."):
                pos = val.find(cut)
                if pos > 3:
                    val = val[:pos]
            val = val.strip(" .،-")
            if val:
                unit_name = val
        if unit_name:
            break

    briefs = []
    for it in items:
        m = FLOW_BRIEF_RE.search(it["text"])
        if not m:
            continue
        briefs.append({
            "no": m.group(1),
            "date": m.group(2),
            "sender": m.group(3).replace("،", "، ").strip(),
            "subject": m.group(4).strip(" .،") or "—",
            "received": m.group(5),
            "reg_no": _flow_first(r"و\s*به\s*شماره\s*(\d{6,})", it["text"]),
            "days_ago": _flow_days_ago(m.group(2)),
            "src_no": it["no"],
        })
    briefs.sort(key=lambda b: (b["date"], b["no"]), reverse=True)

    experts = []
    for it in items:
        m = FLOW_EXPERT_RE.search(it["text"])
        if not m:
            continue
        experts.append({
            "no": m.group(1),
            "date": m.group(2),
            "name": _flow_first(r"مجری\s*قرار\s*:?\s*(.+?)\s*(?:مهلت|$)", it["text"]),
            "fee": _flow_first(r"مبلغ\s*حق\s*الزحمه\s*:?\s*([\d,]+)", it["text"]),
            "deadline": _flow_first(r"مهلت\s*اعلام\s*نظر\s*:?\s*(\d+)", it["text"]),
            "days_ago": _flow_days_ago(m.group(2)),
            "src_no": it["no"],
        })
    experts.sort(key=lambda e: (e["date"], e["no"]), reverse=True)

    flat_header = " ".join(line.strip() for line in header_text.split("\n") if line.strip())
    header_dates = _flow_dates(flat_header)
    header_time = FLOW_TIME_RE.search(flat_header)
    header = {
        "last_change_date": header_dates[0] if header_dates else "",
        "last_change_days_ago": _flow_days_ago(header_dates[0]) if header_dates else None,
        "last_change_time": header_time.group(1) if header_time else "",
        "person": _flow_first(r"رمز\s+وارد\s+شده\s+مربوط\s+به\s+(.+?)\s+می\s*باشد", flat_header),
        "text": flat_header,
    }

    counts = {
        "total": len(items),
        "notice": sum(1 for it in items if it["kind"] == "notice"),
        "brief": len(briefs),
        "expert": len(experts),
    }
    return {
        "header": header,
        "case": {"case_no": case_no, "sub_no": sub_no,
                 "archive_no": archive_no, "unit_name": unit_name},
        "supervision": _next_event("supervision"),
        "hearing": _next_event("hearing"),
        "briefs": briefs,
        "experts": experts,
        "items": items,
        "latest": latest,
        "counts": counts,
    }


def _flow_attach(payload):
    if isinstance(payload, dict):
        try:
            payload["text"] = clean_flow_text(payload.get("text") or "")
            payload["structured"] = parse_flow_text(payload["text"])
        except Exception:
            payload["structured"] = None
    return payload


def auto_refresh_cache(force=False):
    """Refresh saved cases/notices on this computer (hourly / manual)."""
    out = {"ok": True, "refreshed": False}
    entry = DISK_CACHE.get("caselist") or {}
    if entry.get("from") and entry.get("to"):
        mode = _caselist_mode(entry.get("mode"))
        res = caselist_fetch(entry.get("from"), entry.get("to"), 100, 1, mode)
        if res.get("ok"):
            with STATE_LOCK:
                CASELIST.records = res["data"]
                CASELIST.total = res.get("total", len(res["data"]))
                CASELIST.mode = res.get("mode", mode)
                CASELIST.from_date = res.get("from", entry.get("from", ""))
                CASELIST.to_date = res.get("to", entry.get("to", ""))
                CASELIST.page_number = 1
                CASELIST.page_size = res.get("page_size", 100)
            DISK_CACHE["caselist"] = {"data": res["data"], "total": CASELIST.total,
                "saved_at": time.time(), "saved_at_str": persian_now_str(),
                "from": res.get("from", entry.get("from", "")),
                "to": res.get("to", entry.get("to", "")),
                "mode": CASELIST.mode, "page_number": 1, "page_size": CASELIST.page_size}
            out["refreshed_caselist"] = True
            out["refreshed"] = True
    main = (DISK_CACHE.get("enotice") or {}).get("main") or {}
    rng = (main.get("result") or {}).get("range") or {}
    ok, err = enotice_refresh(True, rng.get("from", ENOTICE_VIEW.get("from", "")),
                              rng.get("to", ENOTICE_VIEW.get("to", "")), None)
    if ok:
        docs = ENOTICE_CACHE.get("docs") or []
        for d in docs:
            d.pop("__from_viewed_query", None)
        new_ids = [_enotice_key(d) for d in docs if d.get("is_new")]
        site_new_count = ENOTICE_CACHE.get("new_count")
        res2 = {"ok": True, "items": docs,
                "count": ENOTICE_CACHE.get("count", 0),
                "new_ids": new_ids,
                "new_count": site_new_count if site_new_count is not None else len(new_ids),
                "range": dict(ENOTICE_VIEW), "at": persian_now_str(),
                "cached": False, "saved_at_str": persian_now_str()}
        DISK_CACHE["enotice"]["main"] = {"saved_at": time.time(),
            "saved_at_str": persian_now_str(), "result": res2}
        out["refreshed_enotice"] = True
        out["refreshed"] = True
    else:
        out["error"] = err
    save_persistent_cache()
    return out


def _cache_auto_loop():
    while True:
        time.sleep(3600)
        try:
            if license_is_valid():
                auto_refresh_cache()
        except Exception:
            pass


def caselist_flow(case_no, sub_no, person_password, unit_name="", archive_no="", force=False):
    if not case_no:
        return {"ok": False, "error": "شماره پرونده ناقص"}
    ck = cache_key("flow", case_no, sub_no, person_password)
    cached = None if force else cache_read(ck)
    if cached:
        payload = cached.get("payload") or {}
        payload["cached"] = True
        payload["saved_at"] = cached.get("saved_at", 0)
        payload["saved_at_str"] = cached.get("saved_at_str", "")
        payload["age_seconds"] = int(time.time() - cached.get("saved_at", 0))
        payload["unit_name"] = unit_name or payload.get("unit_name", "")
        payload["archive_no"] = archive_no or payload.get("archive_no", "")
        payload = _flow_attach(payload)
        try:
            st = payload.get("structured") or {}
            info = st.get("case") or {}
            calendar_remember(payload.get("case_no") or info.get("case_no"),
                              payload.get("sub_no") or info.get("sub_no"),
                              payload.get("unit_name") or info.get("unit_name"),
                              payload.get("archive_no") or info.get("archive_no"), st)
        except Exception:
            pass
        return payload

    url = ("https://%s/ResultCase/GetCaseFlowDescription?caseNo=%s&mobileNo=&personPassword=%s&subNo=%s"
           % (CASELIST_HOST, quote(str(case_no)), quote(str(person_password or "")), quote(str(sub_no or ""))))
    try:
        res = SESSION.get(url, headers={"Referer": CASELIST_LOGIN_URL,
                                        "Accept": "application/json, text/plain, */*",
                                        "X-Requested-With": "XMLHttpRequest"})
    except Exception as exc:
        return {"ok": False, "error": str(exc) or "ارتباط با سامانه پرونده ناموفق بود."}
    if res.status in (401, 403) or _looks_like_login(res, "authenticate"):
        return {"ok": False, "error": "نشست سامانه پرونده تمام شده است. دوباره وارد شوید."}
    if res.status >= 400:
        return {"ok": False, "error": _http_status_message(res.status, "سامانه لیست پرونده‌ها")}
    text = res.text
    try:
        j = json.loads(text)
        if isinstance(j, dict) and "result" in j:
            text = j["result"]
    except Exception:
        pass
    if not isinstance(text, str):
        text = json.dumps(text, ensure_ascii=False)
    text = clean_flow_text(text)

    payload = {
        "ok": True,
        "text": text,
        "case_no": case_no,
        "sub_no": sub_no,
        "unit_name": unit_name,
        "archive_no": archive_no,
        "cached": False,
        "saved_at": time.time(),
        "saved_at_str": persian_now_str(),
        "age_seconds": 0,
    }
    cache_write(ck, payload)
    payload = _flow_attach(payload)
    try:
        st = payload.get("structured") or {}
        info = st.get("case") or {}
        calendar_remember(payload.get("case_no") or info.get("case_no"),
                          payload.get("sub_no") or info.get("sub_no"),
                          payload.get("unit_name") or info.get("unit_name"),
                          payload.get("archive_no") or info.get("archive_no"), st)
    except Exception:
        pass
    return payload


# --------------------------------------------------------------------------- #
# E-Notice (سامانه ابلاغ)                                                     #
# --------------------------------------------------------------------------- #
def _enotice_headers():
    return {
        "Accept": "application/json, text/plain, */*",
        "X-Requested-With": "XMLHttpRequest",
        "Referer": ENOTICE["return_url"],
        "Origin": ENOTICE_BASE,
    }


def add_persian_months(date_str, months):
    """Move a Persian date by some months. The day stays the same if possible."""
    p = parse_persian_date(date_str)
    if not p:
        return ""
    y, m, d = p
    total = y * 12 + (m - 1) + int(months)
    ny, nm = divmod(total, 12)
    nm += 1
    last = 31 if nm <= 6 else 30
    if nm == 12:
        last = 29
        try:
            if jdatetime and jdatetime.date(ny, 12, 1).isleap():
                last = 30
        except Exception:
            pass
    return format_persian_date(ny, nm, min(d, last))


def enotice_check_range(from_date, to_date):
    """The site allows one month at most. Return an error text or empty."""
    from_date = normalize_digits(from_date or "").strip().replace("-", "/")
    to_date = normalize_digits(to_date or "").strip().replace("-", "/")
    if not from_date or not to_date:
        return "تاریخ شروع و پایان را وارد کنید."
    p1, p2 = parse_persian_date(from_date), parse_persian_date(to_date)
    if not p1 or not p2:
        return "قالب تاریخ درست نیست. نمونه: 1405/08/22"
    if p2 < p1:
        return "تاریخ پایان باید بعد از تاریخ شروع باشد."
    limit = parse_persian_date(add_persian_months(from_date, 1))
    if limit and p2 > limit:
        return "فاصله دو تاریخ نباید بیشتر از یک ماه باشد."
    return ""


def enotice_shift_range(from_date, months):
    """Same window move as the site: month=-1 is the month before."""
    from_date = normalize_digits(from_date or "").strip()
    if not parse_persian_date(from_date):
        return "", ""
    months = int(months)
    if months < 0:
        return add_persian_months(from_date, months), from_date
    return from_date, add_persian_months(from_date, months)


def _enotice_attachment_items(doc):
    items = []
    for raw in (doc.get("AttachmentList") or []):
        if not isinstance(raw, dict):
            continue
        if not (raw.get("AttachmentId") or raw.get("AttachmentTitle")):
            continue
        items.append({
            "raw": raw,
            "id": raw.get("AttachmentId") or "",
            "title": raw.get("AttachmentTitle") or "پیوست",
            "type": raw.get("AttachmentType") or 0,
            "ext": str(raw.get("ContentType") or "").lstrip(".").lower(),
        })
    return items


def _enotice_json(res):
    try:
        return json.loads(res.text or "")
    except Exception:
        m = re.search(r"\{.*\}", res.text or "", flags=re.S)
        if m:
            try:
                return json.loads(m.group(0))
            except Exception:
                return None
    return None


def _enotice_brief(doc):
    return {
        "object_id": doc.get("ObjectId"),
        "doc_id": doc.get("NoticedDocId") or "",
        "signed": doc.get("NoticeSignedData") or "",
        "doc_no": doc.get("NoticedDocNo") or "",
        "case_no": doc.get("NoticedDocCaseNo") or "",
        "subject": doc.get("SubjectType") or "—",
        "doc_type": doc.get("DocumentType") or "ابلاغیه",
        "issue_date": doc.get("IssueDate") or "",
        "web_date": doc.get("WebDateTime") or "",
        "first_view": doc.get("FirrstViewDateTime") or "",
        "unit": doc.get("IssuerUnitName") or "",
        "head_unit": doc.get("HeadOfficeIssuerUnitName") or "",
        "views": doc.get("ViewCount") or 0,
        "attachments": len(doc.get("AttachmentList") or []),
    }


def _enotice_search_criteria(search):
    search = search or {}
    return {
        "NoticedDocNo": normalize_digits(search.get("doc_no") or "").strip(),
        "NoticedDocCaseNo": normalize_digits(search.get("case_no") or "").strip(),
        "SubjectType": str(search.get("subject") or "").strip(),
        "IssuerUnitName": str(search.get("unit") or "").strip(),
    }


_ENOTICE_LOCK = threading.RLock()
ENOTICE_SEEN = {"ready": False, "user": "", "ids": {}}
ENOTICE_OPENED = {"ready": False, "user": "", "items": {}}
ENOTICE_SEEN_MAX = 5000
ENOTICE_OPENED_MAX = 400
ENOTICE_PRINT_FIELDS = (
    "NoticedDocId", "NoticedDocNo", "NoticedDocCaseNo", "IssueDate",
    "IssuerUnitName", "NationalityCode", "SubjectType", "DocumentTypeId",
    "ObjectId", "NoticeSignedData", "WebDateTime", "HeadOfficeIssuerUnitName",
)


def enotice_user_state_reset():
    with _ENOTICE_LOCK:
        ENOTICE_SEEN.update({"ready": False, "user": "", "ids": {}})
        ENOTICE_OPENED.update({"ready": False, "user": "", "items": {}})


def _enotice_uid():
    return _lic_user_id(LICENSE_USER[0] or _active_user_id() or "shared")


def _enotice_state_path(name):
    return user_cache_dir(_enotice_uid()) / name


def _enotice_key(d):
    if not isinstance(d, dict):
        return ""
    oid = d.get("object_id")
    if oid not in (None, ""):
        return str(oid)
    return str(d.get("doc_no") or "").strip()


def _enotice_seen_load():
    uid = _enotice_uid()
    with _ENOTICE_LOCK:
        if ENOTICE_SEEN["ready"] and ENOTICE_SEEN["user"] == uid:
            return
        ENOTICE_SEEN.update({"ready": True, "user": uid, "ids": {}})
        try:
            raw = secure_read_json(_enotice_state_path("enotice_seen.json"))
            if isinstance(raw, dict) and isinstance(raw.get("ids"), dict):
                ENOTICE_SEEN["ids"] = {str(k): v for k, v in raw["ids"].items()}
        except Exception:
            pass


def enotice_mark_seen(ids):
    clean = [str(x).strip() for x in (ids or []) if str(x).strip()]
    if not clean:
        return 0
    with _ENOTICE_LOCK:
        _enotice_seen_load()
        now = int(time.time())
        store = ENOTICE_SEEN["ids"]
        for k in clean:
            store[k] = now
        if len(store) > ENOTICE_SEEN_MAX:
            try:
                oldest = sorted(store.items(), key=lambda kv: int(kv[1] or 0))
                for k, _v in oldest[:len(store) - ENOTICE_SEEN_MAX]:
                    store.pop(k, None)
            except Exception:
                pass
        try:
            path = _enotice_state_path("enotice_seen.json")
            secure_write_json(path, {"ids": store, "saved_at": now})
        except Exception:
            pass
    return len(clean)


def _enotice_flag_new(docs):
    _enotice_seen_load()
    new_ids = []
    with _ENOTICE_LOCK:
        seen = ENOTICE_SEEN["ids"]
        for d in docs:
            if not isinstance(d, dict):
                continue
            k = _enotice_key(d)
            flag = bool(k) and k not in seen
            d["is_new"] = flag
            if flag:
                new_ids.append(k)
    return new_ids


def _enotice_opened_load():
    uid = _enotice_uid()
    with _ENOTICE_LOCK:
        if ENOTICE_OPENED["ready"] and ENOTICE_OPENED["user"] == uid:
            return
        ENOTICE_OPENED.update({"ready": True, "user": uid, "items": {}})
        try:
            raw = secure_read_json(_enotice_state_path("enotice_opened.json"))
            if isinstance(raw, dict) and isinstance(raw.get("items"), dict):
                ENOTICE_OPENED["items"] = raw["items"]
        except Exception:
            pass


def enotice_opened_get(key):
    key = str(key or "").strip()
    if not key:
        return None
    with _ENOTICE_LOCK:
        _enotice_opened_load()
        rec = ENOTICE_OPENED["items"].get(key)
        if not isinstance(rec, dict):
            return None
        try:
            return json.loads(json.dumps(rec))
        except Exception:
            return None


def enotice_opened_put(key, notice, print_fields):
    key = str(key or "").strip()
    if not key:
        return
    entry = {"saved_at": time.time(), "saved_at_str": persian_now_str(),
             "notice": notice, "print": print_fields or {}}
    with _ENOTICE_LOCK:
        _enotice_opened_load()
        items = ENOTICE_OPENED["items"]
        items[key] = entry
        if len(items) > ENOTICE_OPENED_MAX:
            try:
                oldest = sorted(items.items(), key=lambda kv: float((kv[1] or {}).get("saved_at") or 0))
                for k, _v in oldest[:len(items) - ENOTICE_OPENED_MAX]:
                    items.pop(k, None)
            except Exception:
                pass
        try:
            path = _enotice_state_path("enotice_opened.json")
            secure_write_json(path, {"items": items, "saved_at": time.time()})
        except Exception:
            pass


def _enotice_print_fields(data):
    if not isinstance(data, dict):
        return {}
    out = {}
    for k in ENOTICE_PRINT_FIELDS:
        v = data.get(k)
        out[k] = "" if v is None else str(v)
    return out


def _enotice_query(path, payload):
    try:
        res = SESSION.post_json(ENOTICE_BASE + path, payload, headers=_enotice_headers())
    except Exception as exc:
        return None, str(exc) or "ارتباط با سامانه ابلاغ ناموفق بود."
    if res.status in (401, 403) or _looks_like_login(res, "authenticate"):
        return None, "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."
    if res.status >= 400:
        return None, _http_status_message(res.status, "سامانه ابلاغ")
    data = _enotice_json(res)
    if not isinstance(data, dict):
        if _looks_like_login(res, "login"):
            return None, "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."
        return None, "پاسخ سامانه ابلاغ قابل خواندن نبود. کمی بعد دوباره تلاش کنید."
    return data, ""


def enotice_new_count():
    """Read the number of unviewed notices from the site (GetNewEnoticeCount)."""
    try:
        res = SESSION.get(ENOTICE_BASE + "/Notice/Home/GetNewEnoticeCount",
                          headers=_enotice_headers())
    except Exception as exc:
        return None, str(exc) or "ارتباط با سامانه ابلاغ ناموفق بود."
    if res.status == 401 or res.status == 403:
        return None, "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."
    if res.status >= 400:
        return None, _http_status_message(res.status, "سامانه ابلاغ")
    text = (res.text or "").strip()
    if not text or _looks_like_login(res, "login"):
        return None, "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."
    if _looks_like_login(res, "authenticate"):
        return None, "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."
    digits = normalize_digits(text).strip()
    val = None
    if re.fullmatch(r"-?\d+", digits):
        val = int(digits)
    else:
        data = _enotice_json(res)
        if isinstance(data, (int, float)):
            val = int(data)
        elif isinstance(data, dict):
            for k in ("count", "Count", "result", "Result", "data", "Data"):
                cand = normalize_digits(str(data.get(k))).strip()
                if re.fullmatch(r"-?\d+", cand):
                    val = int(cand)
                    break
    if val is None:
        return None, "پاسخ سامانه ابلاغ برای تعداد ابلاغ‌های جدید قابل خواندن نبود."
    return max(0, val), ""


def enotice_new_docs(view_from="", view_to="", page=1):
    """List unviewed notices from the site (GetNewENoticeWithoutNoticeText).

    طبق درخواست واقعی سامانه: فهرست ابلاغ‌های جدید با بازه درج در سامانه
    (WebDateFrom/WebDateTo) و فیلتر «همه» واحدها، هر صفحه ۵۰ مورد.
    """
    view_to = normalize_digits(view_to or "").strip().replace("-", "/") or persian_today_str()
    view_from = normalize_digits(view_from or "").strip().replace("-", "/") \
        or add_persian_months(view_to, -3)
    try:
        page = max(1, int(page))
    except (TypeError, ValueError):
        page = 1
    criteria = {
        "WebDateFrom": view_from, "WebDateTo": view_to,
        "LtrUnitTypeCode": "-", "LtrUnitTypeTitle": "همه",
    }
    body = {"pageNumber": page, "pageSize": "50", "eNotifySearchCriteria": criteria}
    data, err = _enotice_query("/Notice/Home/GetNewENoticeWithoutNoticeText", body)
    if data is None:
        return None, 0, err
    if "DocumentList" not in data and "TotalCount" not in data:
        return None, 0, "پاسخ فهرست ابلاغ‌های جدید قابل خواندن نبود."
    docs = []
    for raw in (data.get("DocumentList") or []):
        if not isinstance(raw, dict):
            continue
        d = _enotice_brief(raw)
        d["is_new"] = True
        docs.append(d)
    try:
        total = int(normalize_digits(str(data.get("TotalCount"))).strip())
    except Exception:
        total = len(docs)
    return docs, max(total, len(docs)), ""


def enotice_new(view_from="", view_to="", page=1):
    """Count and list of new (unviewed) notices from the site."""
    try:
        page = max(1, int(page))
    except (TypeError, ValueError):
        page = 1
    view_to = normalize_digits(view_to or "").strip().replace("-", "/") or persian_today_str()
    view_from = normalize_digits(view_from or "").strip().replace("-", "/") \
        or add_persian_months(view_to, -3)
    docs, total, list_err = enotice_new_docs(view_from, view_to, page)
    count, count_err = enotice_new_count()
    if count is None and docs is not None:
        count = total
    if docs is None and count is None:
        return {"ok": False, "error": list_err or count_err or "ارتباط با سامانه ابلاغ ناموفق بود.",
                "count": 0, "total": 0, "items": [], "new_ids": [],
                "page": page, "page_size": 50, "total_pages": 1}
    docs = docs or []
    total = max(int(total or 0), len(docs))
    return {"ok": True, "count": count or 0, "total": total, "items": docs,
            "new_ids": [_enotice_key(d) for d in docs],
            "page": page, "page_size": 50,
            "total_pages": max(1, (total + 49) // 50),
            "range": {"from": view_from, "to": view_to},
            "note": list_err or count_err or ""}


def enotice_refresh(force=False, view_from="", view_to="", search=None):
    """ابلا‌غ‌های یک ماه اخیر: یکی با بازه مشاهده، یکی با بازه درج. ادغام بدون «جدید»."""
    view_to = normalize_digits(view_to or "").strip().replace("-", "/") or persian_today_str()
    view_from = normalize_digits(view_from or "").strip().replace("-", "/") \
        or add_persian_months(view_to, -1)
    range_error = enotice_check_range(view_from, view_to)
    if range_error:
        return False, range_error
    criteria_extra = _enotice_search_criteria(search)
    key = (view_from, view_to, tuple(sorted(criteria_extra.items())))
    if (not force and ENOTICE_CACHE["at"] and ENOTICE_CACHE.get("key") == key
            and time.time() - ENOTICE_CACHE["at"] < CACHE_TTL_SECONDS):
        return True, ""
    ENOTICE_VIEW.update({"from": view_from, "to": view_to})
    base = {
        "FirstViewDateFrom": "", "FirstViewDateTo": "",
        "CategoryIdToBeFilter": "", "ShowOnlyNoticeViewByMe": False,
        "DoNotShowNoticeViewByMe": False, "HasHintNote": False,
    }
    base.update(criteria_extra)
    results = []
    last_err = ""
    for date_keys in (("ViewDateFrom", "ViewDateTo"), ("WebDateFrom", "WebDateTo")):
        criteria = dict(base)
        criteria.update({"WebDateFrom": "", "WebDateTo": "",
                         "ViewDateFrom": "", "ViewDateTo": ""})
        criteria.update({date_keys[0]: view_from, date_keys[1]: view_to})
        body = {"pageNumber": 1, "pageSize": "300", "eNotifySearchCriteria": criteria}
        data, err = _enotice_query("/Notice/Home/GetAllENotice", body)
        if data is None:
            last_err = err
        else:
            # Tag docs from the viewed-query so they are never marked as new
            is_viewed = date_keys[0] == "ViewDateFrom"
            for doc in data.get("DocumentList") or []:
                if isinstance(doc, dict):
                    doc["__from_viewed_query"] = is_viewed
            results.append(data)
    if not results:
        ENOTICE_CACHE["error"] = last_err
        return False, last_err
    docs = []
    seen = set()
    for data in results:
        for doc in data.get("DocumentList") or []:
            key_id = str(doc.get("ObjectId") or doc.get("NoticedDocNo") or "")
            if not key_id or key_id in seen:
                continue
            seen.add(key_id)
            brief = _enotice_brief(doc)
            brief["__from_viewed_query"] = bool(doc.get("__from_viewed_query"))
            docs.append(brief)
    docs.sort(key=lambda d: (d.get("web_date") or "", d.get("object_id") or 0), reverse=True)
    _enotice_flag_new(docs)
    # ابلاغ‌های دریافتی از کوئری «مشاهده‌شده» هرگز به‌عنوان «جدید» نمایش داده نمی‌شوند
    for d in docs:
        if d.get("__from_viewed_query"):
            d["is_new"] = False
    new_count = len([d for d in docs if d.get("is_new")])
    if not any(criteria_extra.values()):
        new_docs, new_total, _new_err = enotice_new_docs()
        if new_docs is not None:
            cnt, _cnt_err = enotice_new_count()
            new_count = cnt if cnt is not None else new_total
            new_keys = set(_enotice_key(d) for d in new_docs)
            by_key = {}
            for d in docs:
                by_key[_enotice_key(d)] = d
                if d.get("__from_viewed_query"):
                    d["is_new"] = False
                else:
                    d["is_new"] = _enotice_key(d) in new_keys
            for nd in new_docs:
                k = _enotice_key(nd)
                if not k or k in by_key:
                    if k in by_key and not by_key[k].get("__from_viewed_query"):
                        by_key[k]["is_new"] = True
                    continue
                docs.append(nd)
                by_key[k] = nd
            docs.sort(key=lambda d: (d.get("web_date") or "", d.get("object_id") or 0), reverse=True)
    ENOTICE_CACHE.update({"docs": docs, "count": len(docs),
                          "at": time.time(), "error": None, "key": key,
                          "new_count": new_count,
                          "new_ids": [_enotice_key(d) for d in docs if d.get("is_new")]})
    return True, ""


def enotice_list(view_from="", view_to="", search=None, force=False):
    ok, err = enotice_refresh(force, view_from, view_to, search)
    if not ok:
        saved = DISK_CACHE.get("enotice", {}).get("main") or {}
        res = saved.get("result") if isinstance(saved, dict) else None
        if isinstance(res, dict) and (res.get("items") or res.get("new") or res.get("viewed")):
            items = [dict(d) for d in (res.get("items") or list(res.get("new") or []) + list(res.get("viewed") or []))
                     if isinstance(d, dict)]
            for _d in items:
                _d.pop("is_new", None)
                _d.pop("__from_viewed_query", None)
            new_ids = _enotice_flag_new(items)
            out = dict(res)
            out.update({"ok": True, "items": items, "new_ids": new_ids, "new_count": len(new_ids),
                        "cached": True, "offline": True,
                        "saved_at_str": saved.get("saved_at_str", ""),
                        "error": "اطلاعات ذخیره‌شده روی کامپیوتر نشان داده می‌شود. " + str(err or "")})
            return out
        hint = (" اطلاعات ذخیره‌شده روی کامپیوتر موجود نیست."
                if not (isinstance(saved, dict) and saved.get("saved_at_str")) else "")
        return {"ok": False, "error": str(err or "خطا") + hint, "cached": False,
                "saved_at_str": saved.get("saved_at_str", "") if isinstance(saved, dict) else ""}
    docs = ENOTICE_CACHE["docs"]
    # Remove internal flags before sending to client
    for d in docs:
        d.pop("__from_viewed_query", None)
    new_ids = [_enotice_key(d) for d in docs if d.get("is_new")]
    site_new_count = ENOTICE_CACHE.get("new_count")
    result = {"ok": True,
              "items": docs,
              "count": ENOTICE_CACHE["count"],
              "new_ids": new_ids,
              "new_count": site_new_count if site_new_count is not None else len(new_ids),
              "range": dict(ENOTICE_VIEW),
              "at": persian_now_str(), "cached": False,
              "saved_at_str": persian_now_str()}
    if not search:
        DISK_CACHE["enotice"]["main"] = {
            "saved_at": time.time(), "saved_at_str": persian_now_str(),
            "result": result}
        save_persistent_cache()
    return result


def _enotice_case_body(case_no, view_from, view_to, by_web_date=False):
    criteria = {
        "NoticedDocNo": "", "NoticedDocCaseNo": case_no,
        "SubjectType": "", "IssuerUnitName": "",
        "WebDateFrom": view_from if by_web_date else "",
        "WebDateTo": view_to if by_web_date else "",
        "ViewDateFrom": "" if by_web_date else view_from,
        "ViewDateTo": "" if by_web_date else view_to,
        "FirstViewDateFrom": "", "FirstViewDateTo": "",
        "CategoryIdToBeFilter": "", "ShowOnlyNoticeViewByMe": False,
        "DoNotShowNoticeViewByMe": False, "HasHintNote": False,
    }
    return {"pageNumber": 1, "pageSize": "300", "eNotifySearchCriteria": criteria}


def enotice_for_case(case_no, view_from="", view_to=""):
    """Search the site for the notices of one case, the same way the site does."""
    case_no = normalize_digits(case_no or "").strip()
    if not case_no:
        return {"ok": False, "error": "شماره پرونده ناقص"}
    view_to = normalize_digits(view_to or "").strip().replace("-", "/") or persian_today_str()
    view_from = normalize_digits(view_from or "").strip().replace("-", "/") \
        or add_persian_months(view_to, -1)
    range_error = enotice_check_range(view_from, view_to)
    if range_error:
        return {"ok": False, "error": range_error}

    view_data, err_view = _enotice_query(
        "/Notice/Home/GetAllENotice",
        _enotice_case_body(case_no, view_from, view_to, by_web_date=False))
    new_data, err_new = _enotice_query(
        "/Notice/Home/GetAllENotice",
        _enotice_case_body(case_no, view_from, view_to, by_web_date=True))
    if view_data is None and new_data is None:
        saved = DISK_CACHE.get("enotice_case", {}).get(case_no)
        if saved and isinstance(saved.get("result"), dict):
            res = dict(saved["result"])
            items = [dict(x) for x in (res.get("items") or []) if isinstance(x, dict)]
            for _d in items:
                _d["is_new"] = False
            res.update({"items": items, "new_ids": [], "new_count": 0,
                        "cached": True, "offline": True,
                        "saved_at_str": saved.get("saved_at_str", ""),
                        "note": "ارتباط با سامانه ابلاغ برقرار نشد؛ اطلاعات ذخیره‌شده نشان داده می‌شود. " + (err_view or err_new or "")})
            return res
        return {"ok": False, "error": err_view or err_new or "ارتباط با سامانه ابلاغ ناموفق بود."}

    docs = []
    seen = set()
    for data in (view_data or {}, new_data or {}):
        for doc in data.get("DocumentList") or []:
            key_id = str(doc.get("ObjectId") or doc.get("NoticedDocNo") or "")
            if not key_id or key_id in seen:
                continue
            seen.add(key_id)
            if doc.get("NoticedDocCaseNo") and str(doc.get("NoticedDocCaseNo")) != case_no:
                continue
            docs.append(_enotice_brief(doc))
    docs.sort(key=lambda d: (d.get("web_date") or "", d.get("object_id") or 0), reverse=True)
    for doc in docs:
        doc["is_new"] = False
    result = {"ok": True, "case_no": case_no, "items": docs,
              "count": len(docs), "new_ids": [], "new_count": 0,
              "range": {"from": view_from, "to": view_to},
              "cached": False, "offline": False}
    DISK_CACHE["enotice_case"][case_no] = {
        "saved_at": time.time(), "saved_at_str": persian_now_str(),
        "result": result}
    save_persistent_cache()
    return result


def enotice_open(object_id, doc_id, signed):
    """Show one notice and mark it viewed in the site (moves it to the viewed list)."""
    try:
        object_id = int(object_id)
    except (TypeError, ValueError):
        return {"ok": False, "error": "شناسه ابلاغ نامعتبر است."}
    key = str(object_id)
    cached = enotice_opened_get(key)
    body = {"objectId": object_id, "noticedObjectId": doc_id or "",
            "noticeSignedData": signed or ""}
    err = ""
    res = None
    try:
        res = SESSION.post_json(
            ENOTICE_BASE + "/Notice/Home/SetENoticeToViewStateAndGetEnotice",
            body, headers=_enotice_headers())
    except Exception as exc:
        err = str(exc) or "ارتباط با سامانه ابلاغ ناموفق بود."
    if res is not None:
        if res.status in (401, 403) or _looks_like_login(res, "authenticate"):
            err = "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."
        elif res.status >= 400:
            err = _http_status_message(res.status, "سامانه ابلاغ")
        else:
            data = _enotice_json(res)
            if not isinstance(data, dict):
                if _looks_like_login(res, "login"):
                    err = "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."
                else:
                    err = "متن ابلاغ دریافت نشد. کمی بعد دوباره تلاش کنید."
            elif not (data.get("NoticeText") or data.get("SubjectType") or data.get("NoticedDocNo")):
                msg = (data.get("message") or data.get("Message") or
                       data.get("result") or data.get("Result"))
                err = _strip_html(msg) if isinstance(msg, str) and msg else "متن ابلاغ دریافت نشد."
            else:
                notice = _enotice_brief(data)
                notice["html"] = data.get("NoticeText") or ""
                notice["other"] = data.get("NoticeOtherDataDescription") or ""
                notice["attachment_items"] = _enotice_attachment_items(data)
                pfields = _enotice_print_fields(data)
                notice["print"] = pfields
                enotice_opened_put(key, notice, pfields)
                enotice_mark_seen([key])
                try:
                    if isinstance(ENOTICE_CACHE.get("new_count"), int):
                        ENOTICE_CACHE["new_count"] = max(0, ENOTICE_CACHE["new_count"] - 1)
                    ENOTICE_CACHE["new_ids"] = [x for x in (ENOTICE_CACHE.get("new_ids") or [])
                                                if str(x) != key]
                    for _d in (ENOTICE_CACHE.get("docs") or []):
                        if _enotice_key(_d) == key:
                            _d["is_new"] = False
                except Exception:
                    pass
                ENOTICE_CACHE["at"] = 0.0
                return {"ok": True, "notice": notice, "cached": False}
    if cached and isinstance(cached.get("notice"), dict):
        note = cached["notice"].copy()
        msg = "نسخه ذخیره‌شده روی این کامپیوتر نشان داده می‌شود."
        if err:
            msg = "ارتباط با سامانه ابلاغ برقرار نشد. " + msg + " (" + err + ")"
        return {"ok": True, "notice": note, "cached": True,
                "saved_at_str": cached.get("saved_at_str", ""),
                "message": msg}
    return {"ok": False, "error": err or "ارتباط با سامانه ابلاغ ناموفق بود."}


def enotice_print(object_id, doc_id="", signed=""):
    """Get the site's printable copy of one notice (HTML or PDF)."""
    try:
        oid = int(object_id)
    except (TypeError, ValueError):
        return {"ok": False, "error": "شناسه ابلاغ نامعتبر است."}
    key = str(oid)
    cached = enotice_opened_get(key)
    fields = dict((cached or {}).get("print") or {}) if isinstance(cached, dict) else {}
    if not fields.get("NoticedDocId") or not str(fields.get("ObjectId") or ""):
        res = enotice_open(oid, doc_id, signed)
        if not res.get("ok"):
            return {"ok": False, "error": res.get("error") or "متن ابلاغ برای چاپ در دسترس نیست."}
        fields = dict((res.get("notice") or {}).get("print") or {})
    if not fields:
        return {"ok": False, "error": "اطلاعات چاپ این ابلاغ در دسترس نیست."}
    payload = {k: str(fields.get(k) or "") for k in ENOTICE_PRINT_FIELDS}
    try:
        res = SESSION.post_form(ENOTICE_BASE + "/Report/ENoticePrint.aspx", payload,
                                headers={"Referer": ENOTICE["return_url"],
                                         "Accept": "text/html,application/xhtml+xml,application/pdf,*/*"})
    except Exception as exc:
        return {"ok": False, "error": str(exc) or "ارتباط با سامانه ابلاغ ناموفق بود."}
    if res.status in (401, 403) or _looks_like_login(res, "authenticate"):
        return {"ok": False, "error": "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."}
    if res.status >= 400:
        return {"ok": False, "error": _http_status_message(res.status, "سامانه ابلاغ")}
    raw = res.raw or b""
    if not raw:
        return {"ok": False, "error": "نسخه چاپی ابلاغ از سامانه دریافت نشد."}
    ctype = (res.header("Content-Type") or "").lower()
    if raw[:5] == b"%PDF" or "application/pdf" in ctype:
        kind = "pdf"
    else:
        low = (res.text or "")[:4000].lower()
        if "password" in low and "authenticate" in low and "notice" not in low:
            return {"ok": False, "error": "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."}
        kind = "html"
    doc_no = str(fields.get("NoticedDocNo") or oid)
    safe_no = re.sub(r"[^0-9A-Za-z_-]", "_", doc_no) or str(oid)
    return {"ok": True, "type": kind, "raw": raw,
            "text": res.text if kind == "html" else "",
            "filename": "ENotice-%s.%s" % (safe_no, "pdf" if kind == "pdf" else "html")}


ATTACHMENT_REPORT_PAGES = {
    1: "/Report/PetitionPrint.aspx?attachmentId=%s",
    5: "/Report/HstDocumentPrint.aspx?attachmentId=%s&noticedDocId=%s&attachmentType=5",
    6: "/Report/HstDocumentPrint.aspx?attachmentId=%s&noticedDocId=%s&attachmentType=6",
    7: "/Report/HstDocumentPrint.aspx?attachmentId=%s&noticedDocId=%s&attachmentType=7",
    12: "/Report/HstDocumentPrint.aspx?attachmentId=%s&noticedDocId=%s&attachmentType=12",
}


def _looks_like_html_bytes(raw):
    head = raw[:4096].lstrip(b"\xef\xbb\xbf \t\r\n").lower()
    return (head.startswith(b"<!doctype") or head.startswith(b"<html") or
            b"<html" in head or b"<body" in head or b"<div" in head or
            b"<table" in head or head.startswith(b"<?xml") or
            b"<meta" in head and b"<" in head)


def _attachment_from_bytes(raw, ctype):
    if not raw:
        return None
    ctype = (ctype or "").lower()
    head = raw[:8]
    if head.startswith(b"%PDF"):
        return {"type": "pdf", "data": base64.b64encode(raw).decode("ascii")}
    if head[:3] == b"\xff\xd8\xff" or head.startswith(b"\x89PNG"):
        return {"type": "jpg", "data": base64.b64encode(raw).decode("ascii")}
    # بعضی دادنامه‌ها با نوع pdf برمی‌گردند ولی محتوای آن‌ها HTML است.
    if _looks_like_html_bytes(raw):
        text = raw.decode("utf-8", errors="replace")
        return {"type": "html", "data": text}
    if "pdf" in ctype and raw.lstrip()[:5] == b"%PDF":
        return {"type": "pdf", "data": base64.b64encode(raw).decode("ascii")}
    if "image" in ctype:
        return {"type": "jpg", "data": base64.b64encode(raw).decode("ascii")}
    text = raw.decode("utf-8", errors="replace")
    low = text[:4000].lower()
    if "<html" in low or "<div" in low or "<body" in low:
        return {"type": "html", "data": text}
    return None


def enotice_attachment(attachment):
    """Return one attachment as base64 (pdf/jpg) or as html text."""
    if not isinstance(attachment, dict):
        return {"ok": False, "error": "پیوست نامعتبر است."}
    raw = attachment.get("raw") if isinstance(attachment.get("raw"), dict) else attachment
    attach_id = raw.get("AttachmentId") or ""
    if not attach_id:
        return {"ok": False, "error": "شناسه پیوست ناقص است."}
    try:
        attach_type = int(raw.get("AttachmentType") or 0)
    except (TypeError, ValueError):
        attach_type = 0

    template = ATTACHMENT_REPORT_PAGES.get(attach_type)
    tmpl_err = ""
    if template:
        url = ENOTICE_BASE + template % (
            (quote(attach_id, safe=""), raw.get("NoticedDocId") or "")
            if template.count("%s") > 1 else (quote(attach_id, safe=""),))
        try:
            res = SESSION.get(url, headers={"Referer": ENOTICE["return_url"],
                                           "Accept": "*/*"})
        except Exception as exc:
            return {"ok": False, "error": str(exc) or "دریافت پیوست ناموفق بود."}
        if res.status in (401, 403) or _looks_like_login(res, "authenticate"):
            return {"ok": False, "error": "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."}
        found = _attachment_from_bytes(res.raw, res.header("Content-Type"))
        if found:
            return {"ok": True, "title": raw.get("AttachmentTitle") or "پیوست", **found}
        if res.status >= 400:
            tmpl_err = _http_status_message(res.status, "سامانه ابلاغ")

    try:
        payload = {"attachmentInputDataString": json.dumps(raw, ensure_ascii=False)}
        res = SESSION.post_json(ENOTICE_BASE + "/Notice/Home/GetENoticeAttachmentDataFile",
                                payload, headers=_enotice_headers())
    except Exception as exc:
        return {"ok": False, "error": str(exc) or "ارتباط با سامانه ابلاغ ناموفق بود."}
    if res.status in (401, 403) or _looks_like_login(res, "authenticate"):
        return {"ok": False, "error": "نشست سامانه ابلاغ تمام شده است. دوباره وارد شوید."}
    if res.status >= 400:
        return {"ok": False, "error": _http_status_message(res.status, "سامانه ابلاغ")}
    data = _enotice_json(res)
    if isinstance(data, dict) and data.get("result"):
        result_val = str(data.get("result") or "")
        kind = str(data.get("type") or "").lower()
        if kind in ("jpg", "jpeg", "png"):
            kind = "jpg"
        elif kind not in ("pdf", "html", "jpg"):
            kind = "pdf" if result_val[:5] == "JVBER" else "html"
        if kind == "pdf":
            blob = b""
            try:
                blob = base64.b64decode(result_val, validate=False)
            except Exception:
                blob = b""
            if blob:
                found = _attachment_from_bytes(blob, "application/pdf")
                if found and found.get("type") != "pdf":
                    return {"ok": True, "title": raw.get("AttachmentTitle") or "پیوست", **found}
            elif "<" in result_val[:4000].lower():
                # گاهی خود HTML بدون base64 برگردانده می‌شود
                return {"ok": True, "title": raw.get("AttachmentTitle") or "پیوست",
                        "type": "html", "data": result_val}
        if kind == "html" and "<" not in result_val[:4000] and len(result_val) > 24:
            # HTML ممکن است base64 شده باشد
            try:
                dec = base64.b64decode(result_val, validate=False)
                if _looks_like_html_bytes(dec):
                    return {"ok": True, "title": raw.get("AttachmentTitle") or "پیوست",
                            "type": "html", "data": dec.decode("utf-8", errors="replace")}
            except Exception:
                pass
        return {"ok": True, "title": raw.get("AttachmentTitle") or "پیوست",
                "type": kind, "data": result_val}
    found = _attachment_from_bytes(res.raw, res.header("Content-Type"))
    if found:
        return {"ok": True, "title": raw.get("AttachmentTitle") or "پیوست", **found}
    if isinstance(data, dict) and (data.get("message") or data.get("result")):
        return {"ok": False, "error": _strip_html(data.get("message") or data.get("result"))}
    return {"ok": False, "error": tmpl_err or "محتوای پیوست از سامانه دریافت نشد. کمی بعد دوباره تلاش کنید."}


def _shutdown_app():
    time.sleep(0.35)
    try:
        w = APP_WAKE[0]
        if w is not None:
            try:
                import ctypes
                ctypes.windll.kernel32.PostThreadMessage(w, 0x0012, 0, 0)
                return
            except Exception:
                pass
    except Exception:
        pass
    srv = APP_SERVER[0]
    if srv:
        try:
            srv.shutdown()
        except Exception:
            pass
    os._exit(0)


# --------------------------------------------------------------------------- #
# HTTP handler                                                                #
# --------------------------------------------------------------------------- #
class Handler(BaseHTTPRequestHandler):
    def _send(self, code, body, ctype="text/html; charset=utf-8", extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Frame-Options", "SAMEORIGIN")
        self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        try:
            self.wfile.write(body)
        except Exception:
            pass

    def _json(self, payload, code=200):
        self._send(code, json.dumps(payload, ensure_ascii=False).encode("utf-8"), "application/json")

    def do_OPTIONS(self):
        # فقط همین صفحه محلی می‌تواند از رابط برنامه استفاده کند.
        origin = self.headers.get("Origin", "")
        extra = {}
        if origin and self._origin_allowed(origin):
            extra = {"Access-Control-Allow-Origin": origin,
                     "Access-Control-Allow-Headers": "Content-Type",
                     "Access-Control-Allow-Methods": "POST, GET"}
        self._send(200, b"", "text/plain", extra=extra)

    def _allowed_hosts(self):
        try:
            port = self.server.server_address[1]
        except Exception:
            port = 0
        return {"127.0.0.1:%d" % port, "localhost:%d" % port}

    def _origin_allowed(self, origin):
        try:
            p = urlparse(origin)
            return p.scheme == "http" and p.netloc.lower() in self._allowed_hosts()
        except Exception:
            return False

    def _local_request_ok(self, post=False):
        host = (self.headers.get("Host") or "").strip().lower()
        if host and host not in self._allowed_hosts():
            return False, "درخواست از میزبان غیرمجاز رد شد."
        origin = (self.headers.get("Origin") or "").strip()
        if origin and not self._origin_allowed(origin):
            return False, "درخواست از منبع غیرمجاز رد شد."
        site = (self.headers.get("Sec-Fetch-Site") or "").strip().lower()
        if site and site not in ("same-origin", "none"):
            return False, "درخواست از سایت دیگر رد شد."
        if post:
            ctype = (self.headers.get("Content-Type") or "").split(";")[0].strip().lower()
            if ctype != "application/json":
                return False, "نوع درخواست مجاز نیست."
        return True, ""

    def do_GET(self):
        parsed = urlparse(self.path)
        path = parsed.path
        params = parse_qs(parsed.query)
        ok_local, why = self._local_request_ok(post=False)
        if not ok_local:
            self._json({"ok": False, "error": why}, 403)
            return
        if path.startswith("/api/") and path not in ("/api/status", "/api/captcha/proxy",
                                                       "/api/captcha/image",
                                                       "/api/captcha/fetch",
                                                       "/api/terms",
                                                       "/api/enotice/print") \
                and not license_is_valid():
            self._json({"ok": False, "error": "لایسنس فعال نیست. ابتدا لایسنس را فعال کنید.",
                        "need_license": True, "purchase_url": purchase_url()}, 403)
            return

        if path in ("/favicon.ico", "/favicon.png"):
            ic = _icon_path()
            if ic:
                try:
                    body = ic.read_bytes()
                    ctype = "image/png" if path.endswith(".png") else "image/x-icon"
                    if path.endswith(".ico"):
                        ico = Path(__file__).resolve().parent / "app_icon.ico"
                        if getattr(sys, "frozen", False):
                            ico = Path(getattr(sys, "_MEIPASS", "")) / "app_icon.ico"
                        if ico.is_file():
                            body = ico.read_bytes()
                    self._send(200, body, ctype)
                    return
                except Exception:
                    pass
            self._send(404, b"", "text/plain")
            return
        if path == "/app-icon.png":
            ic = _icon_path()
            if ic:
                try:
                    self._send(200, ic.read_bytes(), "image/png")
                    return
                except Exception:
                    pass
            self._send(404, b"", "text/plain")
            return
        if path in ("/api/captcha/image", "/api/captcha/proxy"):
            blob = CAPTCHA_STATE.get("bytes") or b""
            if not blob:
                got = fetch_captcha_image()
                blob = CAPTCHA_STATE.get("bytes") or b""
                if not got.get("ok") or not blob:
                    self._json({"ok": False,
                                "error": got.get("error") or "تصویر کپچا آماده نشد."},
                               404)
                    return
            self._send(200, blob, CAPTCHA_STATE.get("mime") or "image/png")
            return
        if path in ("/", "/index.html"):
            self._send(200, INDEX_HTML.encode("utf-8"))
        elif path == "/caselist":
            self._send(200, CASELIST_HTML.encode("utf-8"))
        elif path == "/enotice":
            self._send(200, ENOTICE_HTML.encode("utf-8"))
        elif path == "/calendar":
            self._send(200, CALENDAR_HTML.encode("utf-8"))
        elif path == "/api/calendar/events":
            calendar_seed()
            self._json(calendar_events((params.get("from") or [""])[0].strip(),
                                       (params.get("to") or [""])[0].strip()))
        elif path == "/api/login/saved":
            pw = read_saved_password()
            self._json({"ok": True, "has": bool(pw), "person_password": pw})
        elif path == "/api/terms":
            payload = user_terms_payload()
            payload["licensed"] = bool(license_is_valid())
            self._json(payload)
        elif path == "/api/settings":
            self._json({"ok": True, "settings": user_settings_load(),
                        "terms": user_terms_payload()})
        elif path == "/api/status":
            with STATE_LOCK:
                body = {
                    "license": LICENSE_INFO,
                    "login": LOGIN_STATE,
                    "settings": user_settings_load(),
                    "terms": {"accepted": bool((user_terms_payload()).get("accepted")),
                              "version": TERMS_VERSION},
                    "defaults": {
                        "cl_from": persian_days_ago_years_str(2),
                        "cl_to": persian_today_str(),
                    },
                    "caselist": {"has_data": bool(CASELIST.records),
                                 "count": len(CASELIST.records),
                                 "total": CASELIST.total,
                                 "error": CASELIST.last_error,
                                 "busy": CASELIST.busy,
                                 "mode": CASELIST.mode,
                                 "from": CASELIST.from_date,
                                 "to": CASELIST.to_date,
                                 "page_number": CASELIST.page_number,
                                 "page_size": CASELIST.page_size,
                                 "total_pages": max(1, (CASELIST.total + (CASELIST.page_size or 100) - 1) // (CASELIST.page_size or 100))},
                    "targets": dict(TARGETS),
                    "online": bool(LICENSE_RECORD[0]) and not offline_overdue() and not bool(LICENSE_INFO.get("error")),
                    "locked": bool(LICENSE_INFO.get("locked")),
                    "config_missing": LICENSE_INFO.get("config_missing", []),
                    "server_url": LICENSE_SERVER,
                    "lic_users": lic_user_list(),
                    "active_user": LICENSE_USER[0] or _active_user_id(),
                    "connected": {key: dict(val) for key, val in TARGET_STATE.items()},
                    "cache": {"caselist_at": (DISK_CACHE.get("caselist") or {}).get("saved_at_str", ""),
                              "enotice_at": ((DISK_CACHE.get("enotice") or {}).get("main") or {}).get("saved_at_str", ""),
                              "ttl_seconds": CACHE_TTL_SECONDS},
                    "enotice": {"count": ENOTICE_CACHE.get("count", 0),
                                "new_count": (ENOTICE_CACHE.get("new_count")
                                              if ENOTICE_CACHE.get("new_count") is not None else
                                              len([d for d in (ENOTICE_CACHE.get("docs") or [])
                                                   if isinstance(d, dict) and d.get("is_new")])),
                                "error": ENOTICE_CACHE.get("error"),
                                "range": dict(ENOTICE_VIEW),
                                "at": ENOTICE_CACHE.get("at", 0)},
                }
            self._json(body)
        elif path == "/api/caselist/check_login":
            ok, reason = _verify_caselist(SESSION)
            LOGIN_STATE.update({"ok": ok, "error": None if ok else reason,
                                "at": persian_now_str()})
            self._json({"logged_in": ok, "reason": reason})
        elif path == "/api/caselist/records":
            with STATE_LOCK:
                ps = CASELIST.page_size or 100
                self._json({"records": CASELIST.records, "total": CASELIST.total,
                            "mode": CASELIST.mode, "from": CASELIST.from_date,
                            "to": CASELIST.to_date, "page_number": CASELIST.page_number,
                            "page_size": ps,
                            "total_pages": max(1, (CASELIST.total + ps - 1) // ps)})
        elif path == "/api/connection/check":
            checked = {}
            for key in ("caselist", "enotice"):
                cfg = SYSTEMS[key]
                if key == "caselist":
                    ok, reason = _verify_caselist(SESSION)
                else:
                    ok, reason = _verify_target(SESSION, cfg)
                TARGET_STATE[key] = {"ok": ok, "at": persian_now_str(),
                                     "error": None if ok else reason}
                checked[key] = dict(TARGET_STATE[key])
            self._json({"ok": True, "connected": checked})
        elif path == "/api/enotice/new":
            try:
                page_no = int((params.get("page") or ["1"])[0])
            except (TypeError, ValueError):
                page_no = 1
            res = enotice_new((params.get("vfrom") or [""])[0],
                              (params.get("vto") or [""])[0], page_no)
            if res.get("ok"):
                ENOTICE_CACHE["new_count"] = int(res.get("count") or 0)
                ENOTICE_CACHE["new_ids"] = list(res.get("new_ids") or [])
            self._json(res)
        elif path == "/api/enotice/list":
            force = (params.get("force") or [""])[0] == "1"
            if force:
                ENOTICE_CACHE["at"] = 0.0
            search = {k: (params.get(k) or [""])[0]
                      for k in ("doc_no", "case_no", "subject", "unit")}
            self._json(enotice_list((params.get("vfrom") or [""])[0],
                                    (params.get("vto") or [""])[0], search,
                                    force=force))
        elif path == "/api/enotice/month":
            from_date = (params.get("from") or [""])[0]
            try:
                months = int((params.get("month") or ["1"])[0])
            except (TypeError, ValueError):
                months = 1
            new_from, new_to = enotice_shift_range(from_date, months)
            if not new_from:
                self._json({"ok": False, "error": "تاریخ نامعتبر است."})
            else:
                self._json({"ok": True, "from": new_from, "to": new_to})
        elif path == "/api/enotice/print":
            def _print_error(msg):
                html = (
                    "<!DOCTYPE html><html lang='fa' dir='rtl'><head><meta charset='utf-8'>"
                    "<title>چاپ ابلاغ</title><style>body{font-family:Tahoma,sans-serif;background:#f5f7fc;"
                    "color:#1a2340;display:grid;place-items:center;min-height:100vh;margin:0}"
                    ".b{background:#fff;border:1px solid #f2b1b1;border-radius:14px;padding:24px 28px;"
                    "max-width:540px;text-align:center;box-shadow:0 10px 30px rgba(20,30,60,.08)}"
                    "h1{font-size:17px;margin:0 0 8px}p{margin:0 0 16px;color:#8a1c1c;line-height:1.9}"
                    "button{font-family:inherit;font-size:13px;padding:8px 18px;border-radius:10px;"
                    "border:1px solid #c3cadb;background:#f5f7fc;cursor:pointer}</style></head><body>"
                    "<div class='b'><h1>چاپ نسخه چاپی ممکن نشد</h1><p>" + html_lib.escape(str(msg or "خطا")) +
                    "</p><button onclick='window.close()'>بستن</button></div></body></html>")
                self._send(200, html.encode("utf-8"), "text/html; charset=utf-8")
            if not license_is_valid():
                _print_error("لایسنس فعال نیست. ابتدا لایسنس را فعال کنید.")
                return
            object_id = (params.get("object_id") or [""])[0]
            doc_id = (params.get("doc_id") or [""])[0]
            signed = (params.get("signed") or [""])[0]
            download = (params.get("download") or [""])[0] == "1"
            res = enotice_print(object_id, doc_id, signed)
            if not res.get("ok"):
                _print_error(res.get("error") or "نسخه چاپی دریافت نشد.")
                return
            fname = re.sub(r"[^0-9A-Za-z_.-]", "_", res.get("filename") or "ENotice")
            disp = "attachment" if download else "inline"
            extra = {"Content-Disposition": "%s; filename=\"%s\"" % (disp, fname)}
            if res.get("type") == "pdf":
                self._send(200, res.get("raw") or b"", "application/pdf", extra=extra)
                return
            html = res.get("text") or ""
            base = "<base href=\"https://%s/\">" % ENOTICE_HOST
            if "<head" in html.lower():
                html = re.sub(r"(<head\b[^>]*>)", r"\1" + base, html, count=1, flags=re.I)
            else:
                html = ("<!DOCTYPE html><html lang='fa' dir='rtl'><head><meta charset='utf-8'>"
                        + base + "<title>نسخه چاپی ابلاغ</title></head><body>" + html + "</body></html>")
            self._send(200, html.encode("utf-8"), "text/html; charset=utf-8", extra=extra)
        elif path == "/api/enotice/case":
            case_no = (params.get("case_no") or [""])[0]
            self._json(enotice_for_case(case_no,
                                        (params.get("vfrom") or [""])[0],
                                        (params.get("vto") or [""])[0]))
        elif path == "/api/case_flow":
            case_no = (params.get("case_no") or [""])[0]
            sub_no = (params.get("sub_no") or [""])[0]
            person_pw = (params.get("person_password") or [""])[0]
            unit_name = (params.get("unit_name") or [""])[0]
            archive_no = (params.get("archive_no") or [""])[0]
            force = (params.get("force") or [""])[0] == "1"
            ck = cache_key("flow", case_no, sub_no, person_pw)
            if force:
                try:
                    ck.unlink(missing_ok=True)
                except Exception:
                    pass
            else:
                cached = cache_read(ck)
                if cached and (time.time() - cached.get("saved_at", 0)) > CACHE_TTL_SECONDS:
                    try:
                        ck.unlink(missing_ok=True)
                    except Exception:
                        pass
            self._json(caselist_flow(case_no, sub_no, person_pw, unit_name, archive_no, force=force))
        else:
            self._send(404, b"not found", "text/plain")

    def do_POST(self):
        path = urlparse(self.path).path
        ok_local, why = self._local_request_ok(post=True)
        if not ok_local:
            self._json({"ok": False, "error": why}, 403)
            return
        if path == "/api/captcha/fetch":
            self._json(fetch_captcha_image())
            return
        if path == "/api/login/forget":
            clear_saved_password()
            self._json({"ok": True, "has": False})
            return
        if path == "/api/auth/logout":
            self._json(logout_active_user())
            return
        if path == "/api/app/exit":
            self._json({"ok": True, "message": "برنامه بسته می‌شود."})
            threading.Thread(target=_shutdown_app, daemon=True).start()
            return
        if path == "/api/license/activate":
            self._json(self._handle_license_activate())
            return
        if path == "/api/license/select":
            self._json(self._handle_license_select())
            return
        if path == "/api/license/check":
            self._json(self._handle_license_check())
            return
        if path == "/api/license/refresh":
            res = silent_server_check()
            self._json({"ok": license_is_valid(), "error": res,
                        "license": dict(LICENSE_INFO), "cached": True})
            return
        if path == "/api/cache/refresh":
            self._json(auto_refresh_cache(force=True))
            return
        if path == "/api/terms/accept":
            body = self._read_body()
            if not isinstance(body, dict):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            user_terms_accept()
            payload = user_terms_payload()
            payload["licensed"] = bool(license_is_valid())
            payload["message"] = "قوانین و مقررات پذیرفته شد."
            self._json(payload)
            return
        if not license_is_valid():
            self._json({"ok": False, "error": "لایسنس فعال نیست. ابتدا لایسنس را فعال کنید.",
                        "need_license": True, "purchase_url": purchase_url()}, 403)
            return
        if path == "/api/login":
            self._handle_login()
        elif path == "/api/caselist/fetch":
            self._handle_caselist_fetch()
        elif path == "/api/caselist/auto":
            body = self._read_body()
            if not isinstance(body, dict):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            self._json(caselist_auto_first(body.get("mode")))
        elif path == "/api/settings":
            body = self._read_body()
            if not isinstance(body, dict):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            vals = {}
            if "font_scale" in body:
                vals["font_scale"] = body.get("font_scale")
            self._json({"ok": True, "settings": user_settings_save(vals)})
        elif path == "/api/user/clear_data":
            body = self._read_body()
            if not isinstance(body, dict):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            self._json(clear_user_stored_data())
        elif path == "/api/enotice/open":
            body = self._read_body()
            if not isinstance(body, dict):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            self._json(enotice_open(body.get("object_id"), body.get("doc_id"),
                                    body.get("signed")))
        elif path == "/api/enotice/attachment":
            body = self._read_body()
            if not isinstance(body, dict):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            self._json(enotice_attachment(body.get("attachment")))
        elif path == "/api/enotice/targets":
            body = self._read_body()
            if not isinstance(body, dict):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            self._json({"ok": True, "targets": save_targets(body)})
        elif path == "/api/enotice/seen":
            body = self._read_body()
            ids = body.get("ids") if isinstance(body, dict) else None
            if not isinstance(ids, list):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            ids = [str(x) for x in ids if isinstance(x, (str, int))][:1000]
            self._json({"ok": True, "marked": enotice_mark_seen(ids)})
        else:
            self._send(404, b"not found", "text/plain")

    def _read_body(self):
        try:
            length = int(self.headers.get("Content-Length", "0"))
        except (TypeError, ValueError):
            return None
        if length <= 0 or length > 1024 * 1024:
            return None
        try:
            data = json.loads(self.rfile.read(length).decode("utf-8"))
            return data
        except Exception:
            return None

    def _handle_license_select(self):
        body = self._read_body()
        if not isinstance(body, dict):
            return {"ok": False, "error": "درخواست نامعتبر است."}
        nid = _lic_user_id(body.get("national_id") or "")
        if not nid:
            return {"ok": False, "error": "کد ملی را وارد کنید."}
        rec = select_license_user(nid)
        if rec is None:
            err = str(LICENSE_INFO.get("error") or "")
            return {"ok": False, "error": err or "برای این کد ملی لایسنس ذخیره‌شده‌ای روی این کامپیوتر نیست. لایسنس را فعال کنید.",
                    "code": "NO_LOCAL_LICENSE", "license": dict(LICENSE_INFO)}
        threading.Thread(target=silent_server_check, daemon=True).start()
        return {"ok": True, "license": dict(LICENSE_INFO), "lic_users": lic_user_list(),
                "message": "کاربر انتخاب شد."}

    def _handle_license_check(self):
        """Step 1 of the new flow: only the national id. Does it have an active license?"""
        body = self._read_body()
        if not isinstance(body, dict):
            return {"ok": False, "error": "درخواست نامعتبر است."}
        nid = _lic_user_id(body.get("national_id") or "")
        if not nid or len(nid) != 10:
            return {"ok": False, "error": "کد ملی ۱۰ رقمی را وارد کنید.", "code": "BAD_NID"}
        users = list_license_users()
        found = nid in users
        rec = load_license_record(nid) if found else None
        net_err = ""
        if rec:
            # اگر سرور وصل است، اول اعتبار را از سرور بررسی و بروزرسانی کن.
            try:
                fresh = fetch_license(rec.get("server") or LICENSE_SERVER,
                                      rec.get("license_key", ""),
                                      rec.get("mobile", ""),
                                      rec.get("national_id") or nid,
                                      rec.get("system_code") or get_system_code())
                save_license(fresh, nid)
                rec = fresh
                if _lic_user_id(LICENSE_USER[0]) == nid:
                    LICENSE_RECORD[0] = fresh
                    _set_license_info(fresh)
            except LicenseError as exc:
                if exc.fatal:
                    reset_license(nid)
                    return {"ok": False, "has_license": True, "valid": False,
                            "error": str(exc), "license": dict(LICENSE_INFO)}
                # خطای شبکه یا سرور: با اطلاعات ذخیره‌شده ادامه بده و به کاربر بگو
                net_err = str(exc)
            except Exception:
                net_err = "ارتباط با سرور لایسنس برقرار نشد. اطلاعات ذخیره‌شده بررسی شد."
        if not found or not rec:
            return {"ok": False, "has_license": False, "code": "NO_LOCAL_LICENSE",
                    "error": "برای این کد ملی لایسنس ذخیره‌شده‌ای روی این کامپیوتر نیست. اول لایسنس را فعال کنید."}
        # offline expiry / lock state without touching the file
        try:
            license_local_check(rec)
        except LicenseError as exc:
            if exc.fatal:
                reset_license(nid)
                return {"ok": False, "has_license": True, "valid": False,
                        "error": str(exc), "license": dict(LICENSE_INFO)}
        locked = bool(offline_overdue(rec))
        left = days_left(rec)
        expired = left is not None and left < 0
        if expired:
            return {"ok": False, "has_license": True, "valid": False, "expired": True,
                    "error": "لایسنس این کد ملی تمام شده است.", "license": _license_public(rec, locked=False)}
        if locked:
            # keep the file; the loop will unlock on the first online check
            msg = "لایسنس هست ولی قفل آفلاین ۲۴ ساعته است. به اینترنت وصل شوید تا باز شود."
            if net_err:
                msg += " خطای سرور: " + net_err
            return {"ok": True, "has_license": True, "valid": False, "locked": True,
                    "license": _license_public(rec, error=net_err, offline=True, locked=True),
                    "message": msg}
        msg = "لایسنس فعال است."
        if net_err:
            msg = "لایسنس با اطلاعات ذخیره‌شده بررسی شد. ارتباط با سرور برقرار نشد: " + net_err
        return {"ok": True, "has_license": True, "valid": True,
                "license": _license_public(rec, error=net_err, offline=True),
                "message": msg}

    def _handle_license_activate(self):
        body = self._read_body()
        if not isinstance(body, dict):
            return {"ok": False, "error": "درخواست نامعتبر است."}
        server = LICENSE_SERVER  # آدرس سرور فقط از license_config.json می‌آید
        lic_key = str(body.get("license_key") or "").strip()
        mobile = _lic_digits(body.get("mobile") or "")
        nid = _lic_digits(body.get("national_id") or "")
        try:
            secure_server(server)
        except LicenseError as exc:
            return {"ok": False, "error": str(exc)}
        try:
            record = activate_license(server, lic_key, mobile, nid)
        except LicenseError as exc:
            if exc.fatal:
                reset_license()
            return {"ok": False, "error": str(exc), "code": exc.code}
        threading.Thread(target=silent_server_check, daemon=True).start()
        return {"ok": True, "license": dict(LICENSE_INFO),
                "message": "لایسنس فعال شد."}

    def _handle_login(self):
        body = self._read_body()
        if not isinstance(body, dict):
            self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
            return
        if not license_is_valid():
            self._json({"ok": False, "error": "لایسنس فعال نیست. ابتدا لایسنس را فعال کنید.",
                        "need_license": True, "purchase_url": purchase_url()}, 403)
            return
        national_code = licensed_national_id()
        if not national_code:
            self._json({"ok": False, "error": "ابتدا لایسنس را فعال کنید. کد ملی از لایسنس گرفته می‌شود."}, 403)
            return
        person_password = normalize_digits(body.get("person_password") or "").strip()
        otp_password = normalize_digits(body.get("otp_password") or "").strip()
        captcha_value = normalize_digits(body.get("captcha_value") or "").strip()
        captcha_id = str(body.get("captcha_id") or CAPTCHA_STATE.get("id") or "").strip()
        targets = body.get("targets")
        if not isinstance(targets, dict):
            targets = dict(TARGETS)
        targets = {key: bool(targets.get(key)) for key in SYSTEMS}
        persist = bool(body.get("save_targets", True))
        remember = bool(body.get("remember"))
        if not any(targets.values()):
            self._json({"ok": False, "error": "حداقل یک سامانه را تیک بزنید."})
            return
        if not national_code or not person_password:
            self._json({"ok": False, "error": "کد ملی و رمز شخصی لازم است."})
            return
        if not SESSION_LOCK.acquire(blocking=False):
            self._json({"ok": False, "error": "یک ورود در حال انجام است. کمی صبر کنید."})
            return
        try:
            res = login_targets(national_code, person_password, otp_password, targets,
                                persist=persist, captcha_value=captcha_value,
                                captcha_id=captcha_id)
        except Exception as exc:
            res = {"ok": False, "error": "خطای غیرمنتظره: %s" % exc}
        finally:
            SESSION_LOCK.release()
        LOGIN_STATE.update({"ok": bool(res.get("ok")),
                            "error": None if res.get("ok") else res.get("error"),
                            "at": persian_now_str()})
        if res.get("ok"):
            if remember:
                save_person_password(person_password)
            else:
                clear_saved_password()
        self._json({"ok": bool(res.get("ok")), "error": res.get("error"),
                    "remember": remember,
                    "message": res.get("message", ""),
                    "need_otp": res.get("need_otp", False),
                    "captcha": res.get("captcha", False),
                    "need_captcha": res.get("need_captcha", res.get("captcha", False)),
                    "captcha_image": res.get("captcha_image", ""),
                    "captcha_id": res.get("captcha_id", CAPTCHA_STATE.get("id", "")),
                    "targets": res.get("targets", {}),
                    "connected": {key: dict(val) for key, val in TARGET_STATE.items()}})

    def _handle_caselist_fetch(self):
        with STATE_LOCK:
            if CASELIST.busy:
                self._json({"ok": False, "error": "busy"}, 409)
                return
            CASELIST.busy = True
        try:
            body = self._read_body()
            if not isinstance(body, dict):
                self._json({"ok": False, "error": "درخواست نامعتبر است."}, 400)
                return
            from_date = normalize_digits(body.get("from") or "").strip().replace("-", "/")
            to_date = normalize_digits(body.get("to") or "").strip().replace("-", "/")
            mode = _caselist_mode(body.get("mode"))
            try:
                page_size = int(body.get("page_size") or 100)
                page_number = int(body.get("page_number") or 1)
            except (TypeError, ValueError):
                page_size, page_number = 100, 1
            page_size = max(1, min(page_size, 100))
            page_number = max(1, page_number)
            res = caselist_fetch(from_date, to_date, page_size, page_number, mode)
            if res.get("ok"):
                with STATE_LOCK:
                    CASELIST.records = res["data"]
                    CASELIST.total = res.get("total", len(res["data"]))
                    CASELIST.last_error = None
                    CASELIST.mode = res.get("mode", mode)
                    CASELIST.from_date = res.get("from", from_date)
                    CASELIST.to_date = res.get("to", to_date)
                    CASELIST.page_number = res.get("page_number", page_number)
                    CASELIST.page_size = res.get("page_size", page_size)
                DISK_CACHE["caselist"] = {"data": res["data"], "total": CASELIST.total,
                    "saved_at": time.time(), "saved_at_str": persian_now_str(),
                    "from": CASELIST.from_date, "to": CASELIST.to_date,
                    "mode": CASELIST.mode, "page_number": CASELIST.page_number,
                    "page_size": CASELIST.page_size}
                save_persistent_cache()
                self._json({"ok": True, "count": len(CASELIST.records),
                            "total": CASELIST.total, "from": CASELIST.from_date,
                            "to": CASELIST.to_date, "mode": CASELIST.mode,
                            "mode_label": CASELIST_MODE_LABELS.get(CASELIST.mode, ""),
                            "page_size": CASELIST.page_size,
                            "page_number": CASELIST.page_number,
                            "total_pages": res.get("total_pages", 1)})
            else:
                with STATE_LOCK:
                    CASELIST.last_error = res.get("error", "خطا")
                    err = CASELIST.last_error
                self._json({"ok": False, "error": err})
        except Exception as exc:
            with STATE_LOCK:
                CASELIST.last_error = str(exc)
            self._json({"ok": False, "error": str(exc)}, 500)
        finally:
            with STATE_LOCK:
                CASELIST.busy = False

    def log_message(self, *args):
        pass


# --------------------------------------------------------------------------- #
# Base CSS                                                                    #
# --------------------------------------------------------------------------- #
BASE_CSS = r"""
:root{
  --bg:#eef1f7; --surface:#ffffff; --surface-2:#f5f7fc; --surface-3:#eaeef7;
  --border:#dde2ec; --border-strong:#c3cadb;
  --text:#1a2340; --text-2:#4d5876; --text-3:#8891a9;
  --accent:#4c6ef5; --accent-2:#7950f2;
  --green:#0ca678; --gold:#b8860b; --red:#d92c2c; --cyan:#0c8599;
  --gold-bg:#fff7e0; --gold-border:#f0d68a; --gold-text:#7a5a00;
  --warn-bg:#fff4e0; --warn-border:#f0c584; --warn-text:#8a5a00;
  --radius:18px; --radius-sm:12px; --radius-xs:10px;
  --shadow:0 1px 2px rgba(20,30,60,.05),0 8px 24px rgba(20,30,60,.06);
  --shadow-lg:0 24px 60px rgba(15,23,42,.18);
}
[data-theme="dark"]{
  --bg:#0a0e1a; --surface:rgba(255,255,255,.045); --surface-2:rgba(255,255,255,.07); --surface-3:rgba(255,255,255,.1);
  --border:rgba(255,255,255,.09); --border-strong:rgba(255,255,255,.2);
  --text:#e9eefb; --text-2:#a3acc8; --text-3:#6b7595;
  --accent:#6c8cff; --accent-2:#9b6cff;
  --green:#38d9a9; --gold:#ffd43b; --red:#ff6b6b; --cyan:#22d3ee;
  --gold-bg:rgba(255,212,59,.08); --gold-border:rgba(255,212,59,.32); --gold-text:#ffe28a;
  --warn-bg:rgba(255,152,0,.1); --warn-border:rgba(255,152,0,.35); --warn-text:#ffcc80;
  --shadow:0 1px 2px rgba(0,0,0,.3),0 10px 28px rgba(0,0,0,.28);
}
*{box-sizing:border-box;margin:0;padding:0}
html{-webkit-text-size-adjust:100%}
body{font-family:'Vazirmatn',Tahoma,system-ui,sans-serif;font-size:15px;background:var(--bg);color:var(--text);line-height:1.8;min-height:100vh}
[data-theme="dark"] body{background:radial-gradient(1200px 600px at 85% -10%,#1b2a5e 0%,transparent 60%),radial-gradient(900px 500px at -10% 110%,#0e3b34 0%,transparent 55%),var(--bg)}
.wrap{max-width:1360px;margin:0 auto;padding:24px 22px 72px}
header{display:flex;align-items:center;gap:16px;flex-wrap:wrap;padding:18px 22px;border-radius:var(--radius);background:var(--surface);border:1px solid var(--border);box-shadow:var(--shadow)}
header .logo{width:56px;height:56px;border-radius:16px;display:grid;place-items:center;font-size:26px;background:linear-gradient(135deg,var(--accent),var(--accent-2));box-shadow:0 8px 22px rgba(76,110,245,.28);color:#fff;flex:none}
header .logo img{width:100%;height:100%;object-fit:cover;border-radius:16px}
header h1{font-size:20px;font-weight:900;letter-spacing:-.2px}
header p{color:var(--text-2);font-size:13px;margin-top:2px}
header .actions{margin-inline-start:auto;display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.mode-badge{display:inline-flex;align-items:center;gap:6px;font-size:12px;font-weight:800;border-radius:999px;padding:3px 11px;border:1px solid var(--border);background:var(--surface-2);color:var(--text-2);margin-bottom:4px}
.mode-badge.online{background:#e6f7f1;border-color:#8ddbc4;color:#065f46}
.mode-badge.offline{background:#fdeaea;border-color:#f2b1b1;color:#8a1c1c}
.mode-badge.locked{background:#fff4e0;border-color:#f0c584;color:#8a5a00}
[data-theme="dark"] .mode-badge.online{background:rgba(56,217,169,.12);border-color:rgba(56,217,169,.35);color:#8cebc9}
[data-theme="dark"] .mode-badge.offline{background:rgba(255,107,107,.12);border-color:rgba(255,107,107,.35);color:#ffb0b0}
[data-theme="dark"] .mode-badge.locked{background:rgba(255,152,0,.12);border-color:rgba(255,152,0,.35);color:#ffcc80}
.status-lights{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin-bottom:12px}
.slight{display:inline-flex;align-items:center;gap:7px;font-size:12px;font-weight:800;border-radius:999px;padding:5px 12px;border:1px solid var(--border);background:var(--surface);color:var(--text-2)}
.slight i{width:10px;height:10px;border-radius:50%;display:inline-block;background:#adb5bd;box-shadow:0 0 0 3px rgba(0,0,0,.05);flex:none}
.slight.ok{border-color:rgba(12,166,120,.35);color:#086b4e;background:rgba(12,166,120,.08)}
.slight.ok i{background:#12b886;box-shadow:0 0 0 3px rgba(18,184,134,.2)}
.slight.bad{border-color:rgba(217,44,44,.35);color:#a61e1e;background:rgba(217,44,44,.07)}
.slight.bad i{background:#e03131;box-shadow:0 0 0 3px rgba(224,49,49,.18)}
.slight.warn{border-color:var(--warn-border);color:var(--warn-text);background:var(--warn-bg)}
.slight.warn i{background:#f08c00;box-shadow:0 0 0 3px rgba(240,140,0,.2)}
[data-theme="dark"] .slight.ok{color:#8cebc9}
[data-theme="dark"] .slight.bad{color:#ffb0b0}
.status-check-btn{cursor:pointer;font-family:inherit;font-size:11.5px;font-weight:700;color:var(--text-2);background:var(--surface);border:1px solid var(--border);border-radius:999px;padding:4px 11px}
.status-check-btn:hover{border-color:var(--border-strong)}
.pager{display:flex;flex-wrap:wrap;gap:8px;align-items:center;justify-content:center;margin:14px 0 4px}
.pager button{cursor:pointer;font-family:inherit;font-size:12.5px;font-weight:800;color:var(--text);background:var(--surface);border:1px solid var(--border);border-radius:10px;padding:7px 14px}
.pager button:hover{border-color:rgba(76,110,245,.5)}
.pager button:disabled{opacity:.45;cursor:not-allowed}
.pager .pg-info{font-size:12.5px;color:var(--text-2);font-weight:700}
.ghost-btn{cursor:pointer;font-family:inherit;font-size:13px;font-weight:700;color:var(--text);background:var(--surface-2);border:1px solid var(--border);border-radius:var(--radius-sm);padding:9px 15px;transition:all .18s;text-decoration:none;display:inline-flex;align-items:center;gap:7px;line-height:1.4;white-space:nowrap}
.ghost-btn:hover{border-color:rgba(76,110,245,.5);background:var(--surface-3);transform:translateY(-1px)}
.ghost-btn.primary{background:linear-gradient(135deg,var(--accent),var(--accent-2));color:#fff;border-color:transparent;box-shadow:0 8px 20px rgba(76,110,245,.25)}
.ghost-btn.primary:hover{filter:brightness(1.06)}
.ghost-btn.exit-btn,.exit-btn{border-color:#f2b1b1!important;color:#8a1c1c!important}
.ghost-btn.exit-btn:hover,.exit-btn:hover{border-color:#d92c2c!important;background:#fdeaea!important}
[data-theme="dark"] .ghost-btn.exit-btn,[data-theme="dark"] .exit-btn{border-color:rgba(255,107,107,.45)!important;color:#ffb0b0!important}
.toolbar{display:flex;gap:10px;flex-wrap:wrap;align-items:center;margin-bottom:14px;padding:14px 16px;border-radius:var(--radius);background:var(--surface);border:1px solid var(--border);box-shadow:var(--shadow)}
.search{flex:1;min-width:220px;display:flex;align-items:center;gap:9px;background:var(--surface-2);border:1px solid var(--border);border-radius:var(--radius-sm);padding:0 14px;height:44px;transition:border-color .18s}
.search:focus-within{border-color:var(--accent);box-shadow:0 0 0 3px rgba(76,110,245,.12)}
.search input{flex:1;min-width:0;background:transparent;border:none;outline:none;color:var(--text);font-family:inherit;font-size:14px;height:100%}
select.mini{cursor:pointer;font-family:inherit;font-size:13.5px;font-weight:700;color:var(--text);background:var(--surface-2);border:1px solid var(--border);border-radius:var(--radius-sm);padding:0 12px;height:44px;outline:none}
select.mini:focus{border-color:var(--accent)}
.hidden{display:none!important}
.spinner{display:inline-block;width:14px;height:14px;border:2px solid rgba(76,110,245,.25);border-top-color:var(--accent);border-radius:50%;animation:spin .8s linear infinite;vertical-align:middle;margin-inline-end:6px}
@keyframes spin{to{transform:rotate(360deg)}}
footer{text-align:center;color:var(--text-3);font-size:12px;margin-top:34px;padding-top:16px;border-top:1px solid var(--border)}
.loading{text-align:center;color:var(--text-2);padding:48px 12px;font-size:14px}
.err-box{background:#fdeaea;border:1px solid #f2b1b1;color:#8a1c1c;border-radius:var(--radius-sm);padding:14px 16px;font-size:13.5px}
[data-theme="dark"] .err-box{background:rgba(255,107,107,.1);border-color:rgba(255,107,107,.35);color:#ffb0b0}
/* form fields (shared) */
.field{display:flex;flex-direction:column;gap:6px}
.field label{font-size:12px;color:var(--text-3)}
.field input{font-family:inherit;font-size:14px;color:var(--text);background:var(--surface);border:1px solid var(--border);border-radius:var(--radius-sm);padding:0 14px;height:44px;outline:none;min-width:150px;direction:ltr;text-align:left;transition:border-color .18s,box-shadow .18s}
.field input:focus{border-color:var(--accent);box-shadow:0 0 0 3px rgba(76,110,245,.12)}
.field .btn,.field .ghost-btn{height:44px;padding:0 20px}
/* close button (shared) */
.modal-close{cursor:pointer;width:36px;height:36px;flex:none;border-radius:var(--radius-xs);background:var(--surface-2);border:1px solid var(--border);color:var(--text);font-size:18px;font-family:inherit}
.modal-close:hover{background:rgba(217,44,44,.12);border-color:rgba(217,44,44,.4);color:var(--red)}
/* notice list rows (shared) */
.nbadge{display:inline-grid;place-items:center;min-width:20px;height:20px;padding:0 6px;border-radius:999px;background:var(--red);color:#fff;font-size:11px;font-weight:800;margin-inline-start:4px}
.nrow{display:flex;align-items:center;gap:12px;padding:13px 15px;border:1px solid var(--border);border-radius:var(--radius-sm);background:var(--surface);margin-bottom:9px;cursor:pointer;transition:all .2s}
.nrow:hover{border-color:rgba(76,110,245,.45);box-shadow:0 6px 20px rgba(20,30,60,.06)}
.nrow.is-new{border-color:rgba(217,44,44,.5);background:linear-gradient(90deg,rgba(217,44,44,.08),var(--surface) 55%)}
[data-theme="dark"] .nrow.is-new{background:linear-gradient(90deg,rgba(255,107,107,.16),var(--surface) 55%)}
.new-tag{display:inline-flex;align-items:center;font-size:10.5px;font-weight:900;color:#fff;background:var(--red);border-radius:999px;padding:2px 9px;white-space:nowrap;line-height:1.6}
.note-box{background:var(--warn-bg);border:1px solid var(--warn-border);color:var(--warn-text);border-radius:var(--radius-sm);padding:10px 14px;font-size:13px;font-weight:600;margin-bottom:12px;line-height:1.9}
.nrow-main{flex:1;min-width:0}
.nrow-t{font-size:14px;font-weight:800;display:flex;gap:8px;align-items:center;flex-wrap:wrap}
.nrow-s{font-size:12px;color:var(--text-2);margin-top:4px;display:flex;gap:12px;flex-wrap:wrap}
.nrow-d{font-size:12px;color:var(--text-3);white-space:nowrap;direction:ltr;text-align:left;flex:none}
.nnew{font-size:10.5px;font-weight:800;color:#fff;background:var(--red);border-radius:999px;padding:2px 8px}
.nempty{text-align:center;color:var(--text-2);padding:56px 12px;font-size:14px}
.nv-meta{display:flex;gap:8px;flex-wrap:wrap;margin-bottom:12px;font-size:12px;color:var(--text-2)}
.nv-meta span{background:var(--surface-2);border:1px solid var(--border);border-radius:999px;padding:4px 12px}
.ninf{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));grid-auto-flow:dense;gap:10px;margin-bottom:14px}
.ninf-c{background:var(--surface-2);border:1px solid var(--border);border-top:3px solid var(--border);border-radius:var(--radius-xs);padding:9px 12px;min-width:0}
.ninf-c.w1{grid-column:span 1}.ninf-c.w2{grid-column:span 2}.ninf-c.w3{grid-column:span 3}
.ninf-c .k{display:flex;align-items:center;gap:6px;font-size:11.5px;font-weight:700;color:var(--text-3);margin-bottom:4px}
.ninf-c .k i{font-style:normal;font-size:13px;flex:none;line-height:1}
.ninf-c .v{display:block;font-size:14px;font-weight:800;color:var(--text);overflow-wrap:anywhere;line-height:1.7}
.ninf-c .v.ltr{direction:ltr;text-align:right;font-family:monospace;letter-spacing:.3px}
.ninf-c.id{border-top-color:var(--accent)}
.ninf-c.subj{border-top-color:#0c8599;background:rgba(12,133,153,.07)}
.ninf-c.type{border-top-color:#7950f2}
.ninf-c.date{border-top-color:#f08c00}
.ninf-c.view{border-top-color:#2f9e44}
.ninf-c.unit{border-top-color:#868e96}
.ninf-c.hi{background:rgba(76,110,245,.08);border-color:rgba(76,110,245,.35);border-top-color:var(--accent)}
[data-theme="dark"] .ninf-c.hi{background:rgba(108,140,255,.14);border-color:rgba(108,140,255,.4)}
[data-theme="dark"] .ninf-c.subj{background:rgba(34,211,238,.09)}
.ninf-c.hi .v{color:var(--accent)}
@media(max-width:640px){.ninf{grid-template-columns:repeat(2,minmax(0,1fr))}.ninf-c.w2,.ninf-c.w3{grid-column:span 2}}
@media(max-width:430px){.ninf{grid-template-columns:minmax(0,1fr)}.ninf-c.w1,.ninf-c.w2,.ninf-c.w3{grid-column:span 1}}
/* branch icons (inline svg) */
.br-svg{width:1em;height:1em;display:block;stroke:currentColor;fill:none;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
/* branch accent colors (shared) */
.br-hoquqi{--br:#4c6ef5;--br-2:#3b5bdb}
.br-sulh{--br:#0ca678;--br-2:#087f5b}
.br-keifari{--br:#e03131;--br-2:#c92a2a}
.br-dadsara{--br:#f08c00;--br-2:#e8590c}
.br-tajdid{--br:#7950f2;--br-2:#6741d9}
.br-edalat{--br:#0c8599;--br-2:#0b7285}
.br-ali{--br:#a61e4d;--br-2:#862e9c}
.br-shora{--br:#2f9e44;--br-2:#2b8a3e}
.br-ejmad{--br:#868e96;--br-2:#495057}
.br-ejkey{--br:#343a40;--br-2:#212529}
/* case detail modal (shared) */
.modal-overlay{position:fixed;inset:0;z-index:1000;background:rgba(10,14,26,.6);backdrop-filter:blur(7px);display:flex;align-items:center;justify-content:center;padding:clamp(8px,1.6vw,24px);opacity:0;pointer-events:none;transition:opacity .25s}
.modal-overlay.show{opacity:1;pointer-events:auto}
.modal{width:min(1680px,97vw);max-width:none;height:min(94vh,1180px);max-height:94vh;background:var(--surface);border:1px solid var(--border-strong);border-radius:20px;box-shadow:var(--shadow-lg);display:flex;flex-direction:column;overflow:hidden;transform:translateY(12px) scale(.985);transition:transform .25s}
.modal-overlay.show .modal{transform:none}
.modal-head{display:flex;align-items:center;gap:12px;padding:14px 22px;background:linear-gradient(135deg,rgba(76,110,245,.1),rgba(121,80,242,.07));border-bottom:1px solid var(--border);flex-wrap:wrap}
[data-theme="dark"] .modal-head{background:linear-gradient(135deg,rgba(108,140,255,.18),rgba(155,108,255,.12))}
.modal-head .mh-icon{width:48px;height:48px;border-radius:12px;flex:none;display:grid;place-items:center;font-size:24px;background:linear-gradient(135deg,var(--br,var(--accent)),var(--br-2,var(--accent-2)));color:#fff}
.modal-head .mh-icon svg{width:26px;height:26px}
.modal-head .mh-text{flex:1;min-width:0}
.modal-head .mh-text h3{font-size:17px;font-weight:900;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.modal-head .mh-text p{font-size:13px;color:var(--text-2);margin-top:2px}
.modal-body{padding:22px 26px 26px;overflow-y:auto;flex:1;background:var(--bg)}
[data-theme="dark"] .modal{background:#0d1322}
[data-theme="dark"] .modal-body{background:#0a0e1a}
.mh-refresh{cursor:pointer;width:36px;height:36px;border-radius:10px;background:var(--surface-2);border:1px solid var(--border);color:var(--text);font-size:16px;font-family:inherit;display:grid;place-items:center}
.mh-refresh:hover{background:rgba(76,110,245,.12);border-color:rgba(76,110,245,.45);color:var(--accent)}
.mh-refresh.spinning svg{animation:spin 1s linear infinite}
.mh-refresh svg{width:17px;height:17px}
.mh-act{display:inline-flex;align-items:center;gap:6px;cursor:pointer;font-family:inherit;font-size:13px;font-weight:800;color:var(--text);background:var(--surface-2);border:1px solid var(--border);border-radius:10px;padding:9px 13px;white-space:nowrap}
.mh-act:hover{background:rgba(76,110,245,.12);border-color:rgba(76,110,245,.45);color:var(--accent)}
.mh-act.count{background:rgba(76,110,245,.1);border-color:rgba(76,110,245,.35);color:var(--accent)}
.nv-back{margin-bottom:10px}
/* Case notice detail: independent fullscreen modal above the flow modal */
.case-notice-modal-overlay{position:fixed;inset:0;z-index:99999;background:rgba(8,12,22,.72);backdrop-filter:blur(8px);display:flex;align-items:center;justify-content:center;padding:clamp(8px,2vw,24px)}
.case-notice-modal{width:min(1240px,97vw);height:min(92vh,900px);display:flex;flex-direction:column;background:var(--surface);color:var(--text);border:1px solid var(--border-strong);border-radius:18px;box-shadow:0 30px 90px rgba(0,0,0,.5);overflow:hidden}
.case-notice-modal-head{display:flex;align-items:center;gap:12px;padding:14px 18px;border-bottom:1px solid var(--border);background:var(--surface-2);flex:none}
.case-notice-modal-head h3{font-size:15px;font-weight:800;flex:1;min-width:0}
.case-notice-modal-body{overflow:auto;padding:clamp(12px,2vw,24px);flex:1;direction:rtl;text-align:right;line-height:2;font-size:14px;white-space:normal;overflow-wrap:anywhere}
.case-notice-text{background:var(--surface-2);border:1px solid var(--border);border-radius:12px;padding:16px;line-height:2.15;white-space:normal;overflow-wrap:anywhere;direction:rtl;text-align:right}
.case-notice-text *{max-width:100%!important;font-family:inherit!important}
.case-notice-text table{width:100%!important;border-collapse:collapse}
.case-notice-text img{max-width:100%!important;height:auto!important}
.case-notice-modal-body .detail-meta-grid{margin-bottom:14px}
.case-notice-modal-body .case-notice-extra{margin-top:12px}
@media(max-width:600px){.modal-head{padding:12px 14px;gap:8px;flex-wrap:wrap}.modal-head .mh-icon{width:38px;height:38px;font-size:19px;border-radius:10px}.modal-head .mh-text{flex:1 1 0;min-width:calc(100% - 58px)}.modal-head .mh-text h3,.modal-head .mh-text p{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.modal-body{padding:12px 10px}.case-notice-modal-overlay{padding:5px}.case-notice-modal{width:100%;height:96vh;border-radius:12px}.case-notice-modal-head{padding:11px 12px}.case-notice-modal-body{padding:12px;font-size:13px}}
@media(max-width:760px){
  .wrap{padding:14px 12px 56px}
  header{padding:14px;gap:12px}
  header .logo{width:46px;height:46px;border-radius:13px;font-size:21px}
  header h1{font-size:17px}
  header .actions{margin-inline-start:0;width:100%}
}
/* ===== Modern shared shell ===== */
.appbar{display:flex;align-items:center;gap:14px;flex-wrap:wrap;padding:12px 16px;border-radius:20px;background:linear-gradient(135deg,rgba(255,255,255,.97),rgba(244,247,255,.95));border:1px solid rgba(76,110,245,.16);box-shadow:0 10px 30px rgba(20,30,60,.08);position:sticky;top:10px;z-index:50;backdrop-filter:blur(14px);margin-bottom:18px}
[data-theme="dark"] .appbar{background:linear-gradient(135deg,rgba(18,26,48,.95),rgba(13,19,34,.93));border-color:rgba(255,255,255,.1)}
.appbar .brand{display:flex;align-items:center;gap:11px;text-decoration:none;color:inherit;min-width:0}
.appbar .brand .logo{width:46px;height:46px;border-radius:14px;overflow:hidden;flex:none;display:grid;place-items:center;background:linear-gradient(135deg,var(--accent),var(--accent-2));box-shadow:0 8px 20px rgba(76,110,245,.28);color:#fff;font-size:22px}
.appbar .brand .logo img{width:100%;height:100%;object-fit:cover;display:block}
.appbar .brand-title{display:block;font-size:16.5px;font-weight:900;letter-spacing:-.2px;line-height:1.45}
.appbar .brand-sub{display:block;font-size:11.5px;color:var(--text-3);font-weight:600;line-height:1.5}
.appbar .nav-pills{display:flex;align-items:center;gap:4px;flex-wrap:wrap;background:var(--surface-2);border:1px solid var(--border);border-radius:14px;padding:4px}
.appbar .nav-pill{display:inline-flex;align-items:center;gap:6px;text-decoration:none;color:var(--text-2);font-size:13px;font-weight:800;padding:8px 13px;border-radius:10px;transition:all .18s;white-space:nowrap}
.appbar .nav-pill:hover{color:var(--text);background:var(--surface)}
.appbar .nav-pill.active{color:#fff;background:linear-gradient(135deg,var(--accent),var(--accent-2));box-shadow:0 6px 16px rgba(76,110,245,.28)}
.appbar .app-actions{margin-inline-start:auto;display:flex;align-items:center;gap:7px;flex-wrap:wrap}
.appbar .mode-badge{margin-bottom:0}
.icon-btn{cursor:pointer;font-family:inherit;font-size:12.5px;font-weight:800;color:var(--text);background:var(--surface-2);border:1px solid var(--border);border-radius:11px;padding:8px 12px;display:inline-flex;align-items:center;gap:6px;line-height:1.4;transition:all .18s;text-decoration:none;white-space:nowrap}
.icon-btn:hover{border-color:rgba(76,110,245,.5);background:var(--surface-3);transform:translateY(-1px)}
.icon-btn.primary{color:#fff;background:linear-gradient(135deg,var(--accent),var(--accent-2));border-color:transparent}
.icon-btn.exit-btn,.icon-btn.danger{border-color:rgba(217,44,44,.35);color:var(--red)}
.icon-btn.exit-btn:hover,.icon-btn.danger:hover{background:rgba(217,44,44,.1);border-color:var(--red)}
/* license hero on home */
.lic-hero{position:relative;overflow:hidden;background:linear-gradient(135deg,#1f3b99 0%,#4c6ef5 55%,#7950f2 100%);color:#fff;border-radius:22px;padding:22px 24px;margin-bottom:18px;box-shadow:0 18px 44px rgba(40,70,180,.28);display:flex;gap:18px;align-items:center;flex-wrap:wrap}
.lic-hero::after{content:'';position:absolute;inset-inline-end:-70px;top:-70px;width:230px;height:230px;border-radius:50%;background:radial-gradient(circle,rgba(255,255,255,.22),transparent 65%);pointer-events:none}
.lic-hero .lh-main{display:flex;align-items:center;gap:14px;min-width:220px;flex:1;position:relative;z-index:1}
.lic-hero .lh-ic{width:58px;height:58px;border-radius:18px;display:grid;place-items:center;font-size:27px;background:rgba(255,255,255,.18);border:1px solid rgba(255,255,255,.25);flex:none}
.lic-hero .lh-title{font-size:16px;font-weight:900}
.lic-hero .lh-sub{font-size:12px;opacity:.85;margin-top:2px}
.lic-hero .lh-facts{display:flex;gap:10px;flex-wrap:wrap;position:relative;z-index:1}
.lic-hero .lh-fact{background:rgba(255,255,255,.13);border:1px solid rgba(255,255,255,.22);border-radius:14px;padding:9px 14px;min-width:118px;backdrop-filter:blur(4px)}
.lic-hero .lh-fact .k{font-size:10.5px;opacity:.8;font-weight:700;display:block}
.lic-hero .lh-fact .v{font-size:16px;font-weight:900;display:block;margin-top:2px;direction:ltr;text-align:right}
.lic-hero .lh-foot{display:flex;align-items:center;gap:8px;flex-wrap:wrap;width:100%;margin-top:2px;position:relative;z-index:1}
.lic-hero .lh-bar{flex:1;min-width:160px;height:7px;background:rgba(255,255,255,.2);border-radius:999px;overflow:hidden}
.lic-hero .lh-bar i{display:block;height:100%;background:linear-gradient(90deg,#ffe066,#63e6be);border-radius:999px}
.lic-hero .lh-btn{cursor:pointer;font-family:inherit;font-size:12px;font-weight:800;color:#1f3b99;background:#fff;border:none;border-radius:10px;padding:8px 13px;text-decoration:none;display:inline-flex;align-items:center;gap:6px}
.lic-hero .lh-btn.ghost{background:rgba(255,255,255,.15);color:#fff;border:1px solid rgba(255,255,255,.3)}
.lic-hero.is-warn{background:linear-gradient(135deg,#8a4b00,#c46a00 55%,#e08b00)}
.lic-hero.is-locked{background:linear-gradient(135deg,#5a1d1d,#8a1c1c)}
/* busy overlay */
.busy-overlay{position:fixed;inset:0;z-index:100000;background:rgba(10,14,26,.58);backdrop-filter:blur(8px);display:flex;align-items:center;justify-content:center;padding:20px}
.busy-card{width:min(390px,94vw);background:var(--surface);border:1px solid var(--border-strong);border-radius:22px;padding:26px 24px;text-align:center;box-shadow:0 30px 80px rgba(0,0,0,.35)}
.busy-card .logo{width:60px;height:60px;border-radius:16px;margin:0 auto 12px;overflow:hidden;display:grid;place-items:center;background:linear-gradient(135deg,var(--accent),var(--accent-2));box-shadow:0 10px 26px rgba(76,110,245,.3);color:#fff;font-size:26px}
.busy-card .logo img{width:100%;height:100%;object-fit:cover}
.busy-spin{width:30px;height:30px;border:3px solid rgba(76,110,245,.2);border-top-color:var(--accent);border-radius:50%;margin:0 auto 12px;animation:spin .8s linear infinite}
.busy-text{font-size:13.5px;font-weight:800;color:var(--text);line-height:1.9}
.busy-sub{font-size:11.5px;color:var(--text-3);margin-top:4px;transition:color .3s}
.busy-sub.warn{color:var(--warn-text);font-weight:700}
.busy-progress{height:6px;border-radius:999px;background:var(--surface-3);overflow:hidden;margin-top:14px}
.busy-progress i{display:block;height:100%;width:38%;background:linear-gradient(90deg,var(--accent),var(--accent-2));border-radius:999px;animation:busySlide 1.2s ease-in-out infinite}
@keyframes busySlide{0%{transform:translateX(120%)}100%{transform:translateX(-280%)}}
/* nice inline loaders */
.loading-card{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px;padding:44px 16px;color:var(--text-2);font-size:13.5px;font-weight:700;text-align:center}
.loading-card .spinner{width:28px;height:28px;border-width:3px;margin:0}
/* settings modal */
.settings-modal{width:min(780px,96vw);max-height:92vh;display:flex;flex-direction:column;background:var(--surface);border:1px solid var(--border-strong);border-radius:22px;box-shadow:var(--shadow-lg);overflow:hidden}
.settings-head{display:flex;align-items:center;gap:12px;padding:16px 20px;border-bottom:1px solid var(--border);background:linear-gradient(135deg,rgba(76,110,245,.1),rgba(121,80,242,.06));flex:none}
.settings-head .sh-logo{width:42px;height:42px;border-radius:12px;overflow:hidden;flex:none;background:linear-gradient(135deg,var(--accent),var(--accent-2));display:grid;place-items:center;color:#fff;font-size:20px}
.settings-head .sh-logo img{width:100%;height:100%;object-fit:cover}
.settings-head h3{flex:1;font-size:16px;font-weight:900}
.settings-body{padding:18px 20px 22px;overflow:auto;display:flex;flex-direction:column;gap:14px;background:var(--bg)}
.set-card{background:var(--surface);border:1px solid var(--border);border-radius:16px;padding:16px 18px}
.set-card h4{display:flex;align-items:center;gap:8px;font-size:14px;font-weight:900;margin-bottom:10px}
.set-card p.set-desc{font-size:12px;color:var(--text-2);line-height:1.9;margin-bottom:10px}
.set-license-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(160px,1fr));gap:9px}
.set-license-grid .sl{background:var(--surface-2);border:1px solid var(--border);border-radius:12px;padding:9px 12px;min-width:0}
.set-license-grid .sl .k{font-size:11px;color:var(--text-3);font-weight:700;display:block}
.set-license-grid .sl .v{font-size:13.5px;font-weight:800;display:block;margin-top:2px;overflow-wrap:anywhere;direction:ltr;text-align:right}
.set-license-grid .sl.rtl .v{direction:rtl}
.set-status{display:inline-flex;align-items:center;gap:6px;font-size:12px;font-weight:800;border-radius:999px;padding:4px 12px;border:1px solid var(--border)}
.set-status.ok{background:rgba(12,166,120,.12);color:#086b4e;border-color:rgba(12,166,120,.3)}
.set-status.warn{background:var(--warn-bg);color:var(--warn-text);border-color:var(--warn-border)}
.set-status.err{background:rgba(217,44,44,.1);color:var(--red);border-color:rgba(217,44,44,.3)}
[data-theme="dark"] .set-status.ok{color:#8cebc9}
.font-opts{display:flex;gap:8px;flex-wrap:wrap}
.font-opt{cursor:pointer;font-family:inherit;font-size:13px;font-weight:800;color:var(--text);background:var(--surface-2);border:1.5px solid var(--border);border-radius:12px;padding:10px 16px;display:inline-flex;align-items:center;gap:7px;transition:all .18s}
.font-opt:hover{border-color:rgba(76,110,245,.5)}
.font-opt.on{background:linear-gradient(135deg,var(--accent),var(--accent-2));color:#fff;border-color:transparent;box-shadow:0 8px 18px rgba(76,110,245,.25)}
.set-row{display:flex;gap:10px;flex-wrap:wrap;align-items:center}
.set-msg{font-size:12px;font-weight:700;color:var(--text-2);margin-top:8px;line-height:1.9}
/* terms modal */
.terms-modal{width:min(720px,96vw);max-height:92vh;display:flex;flex-direction:column;background:var(--surface);border:1px solid var(--border-strong);border-radius:22px;box-shadow:var(--shadow-lg);overflow:hidden}
.terms-head{display:flex;align-items:center;gap:12px;padding:16px 20px;border-bottom:1px solid var(--border);background:linear-gradient(135deg,rgba(76,110,245,.1),rgba(121,80,242,.06));flex:none}
.terms-head h3{flex:1;font-size:16px;font-weight:900}
.terms-body{padding:18px 22px;overflow:auto;line-height:2;font-size:13.5px;background:var(--bg)}
.terms-body .terms-meta{font-size:11.5px;color:var(--text-3);margin-bottom:12px;line-height:1.9}
.terms-sec{background:var(--surface);border:1px solid var(--border);border-radius:12px;padding:11px 14px;margin-bottom:9px}
.terms-sec b{display:block;font-size:13px;margin-bottom:4px;color:var(--accent)}
.terms-sec span{font-size:12.5px;color:var(--text-2)}
.terms-foot{display:flex;align-items:center;gap:10px;flex-wrap:wrap;padding:13px 20px;border-top:1px solid var(--border);background:var(--surface);flex:none}
.terms-note{font-size:11.5px;color:var(--text-3);flex:1;min-width:160px}
/* notice direction and alignment */
.nv-text,.case-notice-text,.att-html{direction:rtl!important;text-align:right!important;unicode-bidi:isolate;line-height:2.15;font-size:14.5px;white-space:normal;overflow-wrap:anywhere;word-break:normal}
.att-paper .att-html{background:#fff!important;color:#111827!important;border:0!important;padding:0!important}
.att-paper .att-html *{direction:rtl!important;text-align:right!important}
.nv-text p,.case-notice-text p,.att-html p,.nv-text div,.case-notice-text div,.att-html div,.nv-text li,.case-notice-text li,.att-html li,.nv-text td,.case-notice-text td,.att-html td,.nv-text th,.case-notice-text th,.att-html th,.nv-text h1,.nv-text h2,.nv-text h3,.nv-text h4,.case-notice-text h1,.case-notice-text h2,.case-notice-text h3,.case-notice-text h4,.att-html h1,.att-html h2,.att-html h3,.att-html h4{direction:rtl!important;text-align:right!important;max-width:100%!important;unicode-bidi:plaintext}
.nv-text p,.case-notice-text p,.att-html p{margin:0 0 10px}
.nv-text span,.case-notice-text span,.att-html span,.nv-text b,.case-notice-text b,.att-html b{unicode-bidi:isolate;max-width:100%!important}
.nv-text table,.case-notice-text table,.att-html table{width:100%!important;border-collapse:collapse;direction:rtl!important}
.nv-text td,.case-notice-text td,.att-html td,.nv-text th,.case-notice-text th,.att-html th{padding:6px 8px;border:1px solid #e5e7eb;text-align:right!important;vertical-align:top}
.nv-text img,.case-notice-text img,.att-html img{max-width:100%!important;height:auto!important}
.nv-text *,.case-notice-text *,.att-html *{max-width:100%!important;font-family:inherit!important}
/* attachment viewer */
.att-list{margin-top:14px;border-top:1px dashed var(--border);padding-top:12px}
.att-list h4{font-size:13px;font-weight:800;margin-bottom:8px}
.att-row{display:flex;align-items:center;gap:9px;flex-wrap:wrap;background:var(--surface-2);border:1px solid var(--border);border-radius:12px;padding:10px 13px;margin-bottom:8px}
.att-row .t{flex:1;min-width:140px;font-size:13px;font-weight:700;overflow-wrap:anywhere}
.att-row .hint{font-size:10.5px;font-weight:800;border-radius:999px;padding:2px 9px;background:var(--surface);border:1px solid var(--border);color:var(--text-2)}
.att-panel{margin:2px 0 14px}
.att-paper{background:#ffffff!important;color:#111827!important;border:1px solid var(--border-strong);border-radius:14px;padding:16px 18px;box-shadow:0 12px 30px rgba(20,30,60,.12);max-height:min(68vh,680px);overflow:auto}
.att-paper .att-frame{display:block;width:100%;height:min(66vh,640px);border:0;border-radius:10px;background:#ffffff}
.att-paper .att-img{display:block;max-width:100%;margin:0 auto;border-radius:10px;background:#ffffff}
.att-paper.att-html{background:#ffffff!important;color:#111827!important;padding:18px 20px}
.att-toolbar{display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin-bottom:8px;font-size:12px;color:var(--text-2)}
.att-toolbar .grow{flex:1}
.att-loading{display:flex;align-items:center;justify-content:center;gap:8px;padding:26px 12px;background:#fff;border:1px solid var(--border);border-radius:14px;color:#4d5876;font-size:13px;font-weight:700}
[data-theme="dark"] .att-loading{background:#fff;color:#4d5876}
/* ===== Enhanced design tokens & utilities ===== */
:root{
  --accent-glow:0 0 0 3px rgba(76,110,245,.15);
  --transition-fast:all .15s ease;
  --transition-normal:all .25s ease;
  --transition-slow:all .35s ease;
}
[data-theme="dark"]{
  --accent-glow:0 0 0 3px rgba(108,140,255,.2);
}
/* smooth focus rings */
button:focus-visible,a:focus-visible,input:focus-visible,select:focus-visible{
  outline:2px solid var(--accent);outline-offset:2px;border-radius:4px;
}
/* card hover lift */
.card-hover{transition:var(--transition-normal)}
.card-hover:hover{transform:translateY(-2px);box-shadow:0 12px 32px rgba(20,30,60,.1)}
[data-theme="dark"] .card-hover:hover{box-shadow:0 12px 32px rgba(0,0,0,.4)}
/* gradient text */
.gradient-text{background:linear-gradient(135deg,var(--accent),var(--accent-2));-webkit-background-clip:text;-webkit-text-fill-color:transparent;background-clip:text}
/* glass morphism */
.glass{background:rgba(255,255,255,.7);backdrop-filter:blur(12px);-webkit-backdrop-filter:blur(12px);border:1px solid rgba(255,255,255,.18)}
[data-theme="dark"] .glass{background:rgba(15,23,42,.7);border-color:rgba(255,255,255,.08)}
/* shimmer loading */
.shimmer{background:linear-gradient(90deg,var(--surface-2) 25%,var(--surface-3) 50%,var(--surface-2) 75%);background-size:200% 100%;animation:shimmer 1.5s infinite}
@keyframes shimmer{0%{background-position:200% 0}100%{background-position:-200% 0}}
/* fade in */
.fade-in{animation:fadeIn .3s ease}
@keyframes fadeIn{from{opacity:0;transform:translateY(8px)}to{opacity:1;transform:none}}
/* slide in */
.slide-in{animation:slideIn .25s ease}
@keyframes slideIn{from{opacity:0;transform:translateX(-12px)}to{opacity:1;transform:none}}
/* pulse dot */
.pulse-dot{position:relative}
.pulse-dot::after{content:'';position:absolute;inset:0;border-radius:50%;background:currentColor;opacity:.4;animation:pulse 2s infinite}
@keyframes pulse{0%,100%{transform:scale(1);opacity:.4}50%{transform:scale(1.8);opacity:0}}
/* better scrollbar */
::-webkit-scrollbar{width:8px;height:8px}
::-webkit-scrollbar-track{background:var(--surface-2);border-radius:4px}
::-webkit-scrollbar-thumb{background:var(--border-strong);border-radius:4px}
::-webkit-scrollbar-thumb:hover{background:var(--text-3)}
/* print styles */
@media print{
  .appbar,.nav-pills,.app-actions,.busy-overlay,.ui-overlay,.no-print{display:none!important}
  body{background:#fff!important;color:#000!important}
  .wrap{max-width:100%;padding:0}
  .card-hover:hover{transform:none;box-shadow:none}
}
"""


# --------------------------------------------------------------------------- #
# Shared UI blocks (busy overlay, settings, terms)                            #
# --------------------------------------------------------------------------- #
COMMON_UI_HTML = r"""
<style>
.ui-overlay{position:fixed;inset:0;z-index:99990;background:rgba(10,14,26,.58);backdrop-filter:blur(8px);display:flex;align-items:center;justify-content:center;padding:16px}
</style>
<div class="busy-overlay hidden" id="appBusy" role="status" aria-live="polite">
  <div class="busy-card">
    <div class="logo"><img src="/app-icon.png" alt="لوگو" onerror="this.parentNode.textContent='🗂️'"></div>
    <div class="busy-spin"></div>
    <div class="busy-text" id="appBusyText">در حال بارگذاری...</div>
    <div class="busy-sub" id="appBusySub">لطفاً صبر کنید</div>
    <div class="busy-progress"><i></i></div>
  </div>
</div>

<div class="ui-overlay hidden" id="settingsOverlay" role="dialog" aria-modal="true">
  <div class="settings-modal">
    <div class="settings-head">
      <div class="sh-logo"><img src="/app-icon.png" alt="لوگو" onerror="this.parentNode.textContent='⚙️'"></div>
      <h3>⚙️ تنظیمات</h3>
      <button class="modal-close" onclick="closeSettings()" title="بستن">✕</button>
    </div>
    <div class="settings-body">
      <section class="set-card">
        <h4>🔑 وضعیت لایسنس</h4>
        <div id="setLicenseBody"><div class="loading-card"><span class="spinner"></span>در حال بررسی لایسنس...</div></div>
      </section>
      <section class="set-card">
        <h4>🔎 اندازه فونت</h4>
        <p class="set-desc">اندازه متن برنامه را برای خواندن راحت‌تر تنظیم کنید. این انتخاب برای این کاربر روی همین کامپیوتر ذخیره می‌شود.</p>
        <div class="font-opts" id="fontOpts">
          <button type="button" class="font-opt" data-scale="0.95">کوچک</button>
          <button type="button" class="font-opt" data-scale="1">معمولی</button>
          <button type="button" class="font-opt" data-scale="1.12">بزرگ</button>
          <button type="button" class="font-opt" data-scale="1.25">خیلی بزرگ</button>
        </div>
        <div class="set-msg" id="fontMsg"></div>
      </section>
      <section class="set-card">
        <h4>📜 قوانین و مقررات</h4>
        <p class="set-desc">شرایط استفاده، محرمانگی و رفع مسئولیت برنامه. با اولین ورود باید آن را تایید کنید. می‌توانید هر زمان دوباره آن را ببینید.</p>
        <div class="set-row"><button class="ghost-btn" type="button" onclick="openTerms(false)">مشاهده قوانین و مقررات</button><span id="setTermsState" class="set-msg"></span></div>
      </section>
      <section class="set-card">
        <h4>🧹 داده‌های ذخیره‌شده روی این کامپیوتر</h4>
        <p class="set-desc">لیست پرونده‌ها، جزییات آن‌ها، ابلاغ‌های ذخیره‌شده، تقویم و رمز شخصی ذخیره‌شده برای این کاربر به‌صورت جداگانه و رمزگذاری‌شده در این کامپیوتر نگه داشته می‌شود. با پاک کردن، این اطلاعات حذف می‌شود؛ لایسنس شما پاک نمی‌شود.</p>
        <div class="set-row">
          <button class="ghost-btn" type="button" onclick="refreshCacheFromSettings()">🔄 بروزرسانی اطلاعات ذخیره‌شده</button>
          <button class="icon-btn danger" type="button" onclick="clearUserData()">🗑️ پاک کردن اطلاعات ذخیره‌شده کاربر</button>
        </div>
        <div class="set-msg" id="setDataMsg"></div>
      </section>
      <section class="set-card">
        <h4>ℹ️ درباره برنامه</h4>
        <p class="set-desc" style="margin-bottom:0">این برنامه برای نمایش سریع پرونده‌ها، ابلاغ‌ها و وقت‌های قضایی بدون باز کردن مرورگر ساخته شده است. منبع اطلاعات سامانه‌های رسمی عدل ایران است و برنامه جایگزین سامانه رسمی یا مشاور حقوقی نیست. اطلاعات هر کاربر رمزگذاری و جدا از سایر کاربران ذخیره می‌شود.</p>
      </section>
    </div>
  </div>
</div>

<div class="ui-overlay hidden" id="termsOverlay" role="dialog" aria-modal="true">
  <div class="terms-modal">
    <div class="terms-head">
      <h3>📜 قوانین و مقررات و رفع مسئولیت</h3>
      <button class="modal-close hidden" id="termsCloseBtn" onclick="closeTerms()" title="بستن">✕</button>
    </div>
    <div class="terms-body" id="termsBody">
      <div class="loading-card"><span class="spinner"></span>در حال دریافت قوانین...</div>
    </div>
    <div class="terms-foot">
      <div class="terms-note" id="termsNote">برای استفاده از برنامه باید قوانین را بخوانید و تایید کنید.</div>
      <button class="ghost-btn hidden" id="termsLaterBtn" onclick="closeTerms()">بستن</button>
      <button class="ghost-btn primary" id="termsAcceptBtn" onclick="acceptTerms()">✓ می‌پذیرم و ادامه می‌دهم</button>
    </div>
  </div>
</div>
"""

COMMON_JS = r"""
(function(){
  var SCALE_KEY = 'eblagh-font-scale';
  function cEsc(v){ return String(v==null?'':v).replace(/[&<>"]/g,function(c){return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c];}); }
  function cFa(v){ return String(v==null?'':v).replace(/[0-9]/g,function(d){return '۰۱۲۳۴۵۶۷۸۹'[d];}); }
  function clampScale(s){ s=Number(s); if(!isFinite(s)||s<=0) s=1; return Math.max(0.9, Math.min(1.5, Math.round(s*100)/100)); }
  window.cApplyScale = function(s){
    s = clampScale(s);
    try {
      document.body.style.zoom = (s === 1) ? '' : String(s);
      document.documentElement.style.setProperty('--ui-scale', String(s));
    } catch(e) {}
    try { localStorage.setItem(SCALE_KEY, String(s)); } catch(e) {}
    document.querySelectorAll('#fontOpts .font-opt').forEach(function(b){
      b.classList.toggle('on', Math.abs(Number(b.dataset.scale) - s) < 0.02);
    });
    window.__fontScale = s;
  };
  // اعمال سریع اندازه ذخیره‌شده قبل از پاسخ سرور
  try { window.cApplyScale(parseFloat(localStorage.getItem(SCALE_KEY) || '1')); } catch(e) {}

  var busyEl, busyText, busySub, busyTimer, busyStart;
  window.busyShow = function(text, sub){
    busyEl = busyEl || document.getElementById('appBusy');
    busyText = busyText || document.getElementById('appBusyText');
    busySub = busySub || document.getElementById('appBusySub');
    if (busyText) busyText.textContent = text || 'در حال بارگذاری...';
    if (busySub) busySub.textContent = sub || 'لطفاً صبر کنید';
    if (busyEl) busyEl.classList.remove('hidden');
    // نمایش elapsed time و هشدار برای عملیات طولانی
    busyStart = Date.now();
    if (busyTimer) clearInterval(busyTimer);
    var subEl = document.getElementById('appBusySub');
    busyTimer = setInterval(function(){
      var elapsed = Math.floor((Date.now() - busyStart) / 1000);
      if (elapsed >= 20 && subEl) {
        subEl.textContent = '⏳ عملیات طولانی شده است (' + elapsed + ' ثانیه). لطفاً اتصال اینترنت را بررسی کنید.';
        subEl.classList.add('warn');
      } else if (elapsed >= 5 && subEl) {
        subEl.textContent = 'در حال دریافت اطلاعات از سامانه... (' + elapsed + ' ثانیه)';
        subEl.classList.remove('warn');
      }
    }, 1000);
  };
  window.busyHide = function(){
    busyEl = busyEl || document.getElementById('appBusy');
    if (busyTimer) { clearInterval(busyTimer); busyTimer = null; }
    var subEl = document.getElementById('appBusySub');
    if (subEl) { subEl.classList.remove('warn'); subEl.textContent = 'لطفاً صبر کنید'; }
    if (busyEl) busyEl.classList.add('hidden');
  };
  window.logoutAccount = async function(btn){
    if (btn) btn.disabled = true;
    try {
      var r = await fetch('/api/auth/logout', {method:'POST', headers:{'Content-Type':'application/json'}, body:'{}'});
      var d = await r.json();
      if (!d.ok) throw new Error(d.error || 'خروج از حساب ناموفق بود.');
      window.location.href = '/';
    } catch(e) {
      alert('خروج از حساب ممکن نشد: ' + (e.message || e));
      if (btn) btn.disabled = false;
    }
  };
  window.cRefreshUserPrefs = async function(){
    try {
      var r = await fetch('/api/settings');
      var d = await r.json();
      if (d && d.ok && d.settings) cApplyScale(d.settings.font_scale);
      var t = document.getElementById('setTermsState');
      if (t && d && d.terms) t.textContent = d.terms.accepted ? ('✓ پذیرفته شده' + (d.terms.accepted_at ? ' — ' + d.terms.accepted_at : '')) : 'هنوز تایید نشده است';
    } catch(e) {}
  };

  window.renderSettingsLicense = function(lic){
    var box = document.getElementById('setLicenseBody');
    if (!box) return;
    lic = lic || {};
    if (!lic.valid) {
      box.innerHTML = '<div class="set-status err">لایسنس فعال نیست</div>' + (lic.error ? '<p class="set-msg">' + cEsc(lic.error) + '</p>' : '');
      return;
    }
    var status = lic.locked ? '<span class="set-status warn">🔒 قفل آفلاین موقت</span>' : (lic.warn ? '<span class="set-status warn">⚠️ نزدیک به پایان</span>' : '<span class="set-status ok">✓ لایسنس فعال است</span>');
    var items = [];
    if (lic.national_id) items.push(['کد ملی', lic.national_id, false]);
    if (lic.days_left != null) items.push(['اعتبار باقی‌مانده', cFa(lic.days_left) + ' روز', false]);
    if (lic.expires_at) items.push(['تاریخ انقضا', lic.expires_at, false]);
    if (lic.starts_at) items.push(['تاریخ شروع', lic.starts_at, false]);
    if (lic.plan) items.push(['دوره', lic.plan, true]);
    if (lic.product_name) items.push(['محصول', lic.product_name, true]);
    if (lic.license_key) items.push(['شناسه لایسنس', lic.license_key, false]);
    if (lic.mobile) items.push(['موبایل', lic.mobile, false]);
    if (lic.offline_deadline) items.push(['مهلت استفاده آفلاین', lic.offline_deadline + ' (تا ' + cFa(lic.offline_limit_hours || 24) + ' ساعت)', false]);
    var html = '<div class="set-row" style="margin-bottom:10px">' + status + '</div>';
    if (items.length) html += '<div class="set-license-grid">' + items.map(function(it){
      return '<div class="sl' + (it[2] ? ' rtl' : '') + '"><span class="k">' + cEsc(it[0]) + '</span><span class="v">' + cEsc(it[1]) + '</span></div>';
    }).join('') + '</div>';
    if (lic.error) html += '<p class="set-msg">ℹ️ ' + cEsc(lic.error) + '</p>';
    if (lic.locked) html += '<p class="set-msg">برای باز شدن قفل، به اینترنت وصل شوید تا لایسنس بررسی شود.</p>';
    if (lic.warn) html += '<p class="set-msg">⚠️ لایسنس شما به پایان نزدیک است. برای تمدید با پشتیبانی یا صفحه خرید تماس بگیرید.</p>';
    box.innerHTML = html;
  };

  window.openSettings = async function(){
    var ov = document.getElementById('settingsOverlay');
    if (!ov) return;
    ov.classList.remove('hidden');
    var box = document.getElementById('setLicenseBody');
    if (box) box.innerHTML = '<div class="loading-card"><span class="spinner"></span>در حال بررسی لایسنس...</div>';
    document.getElementById('setDataMsg').textContent = '';
    try {
      var s = await (await fetch('/api/status')).json();
      renderSettingsLicense(s.license || {});
    } catch(e) { if (box) box.innerHTML = '<div class="err-box">دریافت اطلاعات لایسنس ممکن نشد.</div>'; }
    await cRefreshUserPrefs();
  };
  window.closeSettings = function(){ var ov = document.getElementById('settingsOverlay'); if (ov) ov.classList.add('hidden'); };

  window.openTerms = async function(blocking){
    window.__termsBlocking = !!blocking;
    var ov = document.getElementById('termsOverlay');
    if (!ov) return;
    ov.classList.remove('hidden');
    document.getElementById('termsCloseBtn').classList.toggle('hidden', !!blocking);
    document.getElementById('termsLaterBtn').classList.toggle('hidden', !!blocking);
    document.getElementById('termsAcceptBtn').classList.remove('hidden');
    document.getElementById('termsNote').textContent = 'برای استفاده از برنامه باید قوانین را بخوانید و تایید کنید.';
    var body = document.getElementById('termsBody');
    body.innerHTML = '<div class="loading-card"><span class="spinner"></span>در حال دریافت قوانین...</div>';
    try {
      var d = await (await fetch('/api/terms')).json();
      var html = '<div class="terms-meta">نسخه ' + cEsc(d.version || '1.0') + (d.accepted ? ' · پذیرفته شده در ' + cEsc(d.accepted_at || '') : '') + '</div>';
      (d.sections || []).forEach(function(sec, i){
        html += '<div class="terms-sec"><b>' + cFa(i + 1) + '. ' + cEsc(sec.title) + '</b><span>' + cEsc(sec.body) + '</span></div>';
      });
      body.innerHTML = html || '<div class="nempty">متنی موجود نیست.</div>';
      if (d.accepted) {
        document.getElementById('termsNote').textContent = '✓ این قوانین قبلاً پذیرفته شده است.';
        if (blocking) { ov.classList.add('hidden'); window.__termsBlocking = false; }
        else { document.getElementById('termsAcceptBtn').classList.add('hidden'); }
      }
      var st = document.getElementById('setTermsState');
      if (st) st.textContent = d.accepted ? ('✓ پذیرفته شده' + (d.accepted_at ? ' — ' + cEsc(d.accepted_at) : '')) : 'هنوز تایید نشده است';
    } catch(e) {
      body.innerHTML = '<div class="err-box">دریافت قوانین ممکن نشد. دوباره تلاش کنید.</div>';
    }
  };
  window.closeTerms = function(){ if (window.__termsBlocking) return; var ov = document.getElementById('termsOverlay'); if (ov) ov.classList.add('hidden'); };
  window.acceptTerms = async function(){
    var btn = document.getElementById('termsAcceptBtn');
    if (btn) btn.disabled = true;
    busyShow('در حال ثبت پذیرش قوانین...', 'لطفاً صبر کنید');
    try {
      var r = await fetch('/api/terms/accept', {method:'POST', headers:{'Content-Type':'application/json'}, body:'{}'});
      var d = await r.json();
      if (d.ok) {
        window.__termsBlocking = false;
        var ov = document.getElementById('termsOverlay'); if (ov) ov.classList.add('hidden');
        var tn = document.getElementById('termsNote');
        if (tn) tn.textContent = '✓ قوانین و مقررات پذیرفته شد.';
        var st = document.getElementById('setTermsState');
        if (st) st.textContent = '✓ پذیرفته شده' + (d.accepted_at ? ' — ' + d.accepted_at : '');
      } else { alert(d.error || 'ثبت پذیرش ممکن نشد.'); }
    } catch(e) { alert('ثبت پذیرش ممکن نشد. اتصال را بررسی کنید.'); }
    busyHide();
    if (btn) btn.disabled = false;
  };
  window.checkTermsGate = async function(){
    try {
      var d = await (await fetch('/api/terms')).json();
      if (d && d.licensed && !d.accepted) await openTerms(true);
    } catch(e) {}
  };
  window.setFontScale = async function(scale){
    cApplyScale(scale);
    var msg = document.getElementById('fontMsg');
    if (msg) msg.textContent = 'در حال ذخیره...';
    try {
      var r = await fetch('/api/settings', {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({font_scale: window.__fontScale || 1})});
      var d = await r.json();
      if (d.ok && d.settings) { cApplyScale(d.settings.font_scale); if (msg) msg.textContent = '✓ اندازه فونت ذخیره شد.'; }
      else if (msg) msg.textContent = 'ذخیره نشد: ' + (d.error || '');
    } catch(e) { if (msg) msg.textContent = 'ذخیره نشد. اتصال را بررسی کنید.'; }
  };
  window.clearUserData = async function(){
    if (!confirm('اطلاعات ذخیره‌شده این کاربر (لیست پرونده‌ها، جزییات، ابلاغ‌ها، تقویم و رمز ذخیره‌شده) از این کامپیوتر پاک شود؟ لایسنس شما پاک نمی‌شود.')) return;
    busyShow('در حال پاک کردن اطلاعات ذخیره‌شده...', 'لطفاً صبر کنید');
    try {
      var r = await fetch('/api/user/clear_data', {method:'POST', headers:{'Content-Type':'application/json'}, body:'{}'});
      var d = await r.json();
      if (d.ok) {
        var msg = document.getElementById('setDataMsg');
        if (msg) msg.textContent = '✓ ' + (d.message || 'اطلاعات پاک شد.');
        busyHide();
        setTimeout(function(){ try { location.reload(); } catch(e) {} }, 800);
        return;
      }
      alert(d.error || 'پاک کردن ناموفق بود.');
    } catch(e) { alert('پاک کردن ناموفق بود.'); }
    busyHide();
  };
  window.refreshCacheFromSettings = async function(){
    var msg = document.getElementById('setDataMsg');
    busyShow('در حال بروزرسانی اطلاعات ذخیره‌شده...', 'دریافت از سامانه‌ها');
    try {
      var r = await fetch('/api/cache/refresh', {method:'POST', headers:{'Content-Type':'application/json'}, body:'{}'});
      var d = await r.json();
      if (msg) msg.textContent = d.ok ? '✓ اطلاعات ذخیره‌شده بروز شد.' : ('بروزرسانی نشد: ' + (d.error || ''));
    } catch(e) { if (msg) msg.textContent = 'بروزرسانی نشد.'; }
    busyHide();
  };
  document.querySelectorAll('#fontOpts .font-opt').forEach(function(b){
    b.addEventListener('click', function(){ setFontScale(parseFloat(b.dataset.scale)); });
  });
  document.addEventListener('keydown', function(e){
    if (e.key !== 'Escape') return;
    if (window.__termsBlocking) return;
    var t = document.getElementById('termsOverlay');
    if (t && !t.classList.contains('hidden')) { closeTerms(); return; }
    var s = document.getElementById('settingsOverlay');
    if (s && !s.classList.contains('hidden')) closeSettings();
  });
  ['settingsOverlay','termsOverlay'].forEach(function(id){
    var ov = document.getElementById(id);
    if (!ov) return;
    ov.addEventListener('click', function(e){
      if (e.target !== ov) return;
      if (id === 'termsOverlay') closeTerms(); else closeSettings();
    });
  });
  window.cRenderStatusLights = function(s){
    var el = document.getElementById('statusLights'); if (!el) return;
    s = s || {};
    var lic = s.license || {};
    var conn = s.connected || {};
    var items = [];
    var licCls = 'bad', licTxt = 'غیرفعال';
    if (lic.valid && !lic.locked && !s.locked) { licCls = lic.warn ? 'warn' : 'ok'; licTxt = lic.warn ? 'نزدیک پایان' : 'فعال'; }
    else if ((lic.valid && lic.locked) || s.locked) { licCls = 'warn'; licTxt = 'قفل آفلاین'; }
    items.push({cls:licCls, label:'لایسنس', text:licTxt, title:(lic.error||'')});
    var c1 = conn.caselist || {};
    items.push({cls:(c1.ok?'ok':'bad'), label:'اتصال به سامانه لیست پرونده‌ها', text:(c1.ok?'برقرار است':'برقرار نیست'), title:(c1.error||'')});
    var c2 = conn.enotice || {};
    items.push({cls:(c2.ok?'ok':'bad'), label:'اتصال به سامانه ابلاغ‌ها', text:(c2.ok?'برقرار است':'برقرار نیست'), title:(c2.error||'')});
    el.innerHTML = items.map(function(it){
      return '<span class="slight '+it.cls+'" title="'+cEsc(it.title||'')+'"><i></i>'+cEsc(it.label)+': '+cEsc(it.text)+'</span>';
    }).join('') + '<button type="button" class="status-check-btn" onclick="cCheckConnections()">🔄 بررسی دوباره</button>';
  };
  window.cCheckConnections = async function(){
    try {
      var d = await (await fetch('/api/connection/check')).json();
      var s = await (await fetch('/api/status')).json();
      if (d && d.connected) s.connected = d.connected;
      cRenderStatusLights(s);
      if (window.renderModeBadge) try { renderModeBadge(s); } catch(e) {}
    } catch(e) {
      try { var s2 = await (await fetch('/api/status')).json(); cRenderStatusLights(s2); } catch(e2) {}
    }
  };
  window.cRefreshStatusLights = async function(){
    try { var s = await (await fetch('/api/status')).json(); cRenderStatusLights(s); } catch(e) {}
  };
  // تنظیمات و قوانین در اولین فرصت بارگذاری می‌شوند
  setTimeout(function(){ cRefreshUserPrefs(); checkTermsGate(); if (document.getElementById('statusLights')) { cRefreshStatusLights(); setInterval(cRefreshStatusLights, 60000); } }, 300);
})();
"""


# --------------------------------------------------------------------------- #
# Index HTML                                                                  #
# --------------------------------------------------------------------------- #
INDEX_HTML = r"""
<!DOCTYPE html>
<html lang="fa" dir="rtl">
<head>
<meta charset="utf-8">
<title>پیگیری پرونده‌ها — ورود خودکار</title>
<link rel="icon" type="image/png" href="/app-icon.png">
<link rel="shortcut icon" type="image/x-icon" href="/favicon.ico">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/gh/rastikerdar/vazirmatn@v33.003/Vazirmatn-font-face.css">
<style>
__BASE_CSS__
.step{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);padding:22px 24px;margin-bottom:16px;box-shadow:var(--shadow)}
.step-num{display:inline-grid;place-items:center;width:30px;height:30px;border-radius:50%;background:linear-gradient(135deg,var(--accent),var(--accent-2));color:#fff;font-weight:800;margin-inline-end:10px}
.step h2{font-size:17px;font-weight:900;margin-bottom:10px;display:flex;align-items:center;gap:10px}
.step p{color:var(--text-2);font-size:13.5px;margin-bottom:10px}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;cursor:pointer;font-family:inherit;font-size:14px;font-weight:800;color:#fff;background:linear-gradient(135deg,var(--accent),var(--accent-2));border:none;border-radius:var(--radius-sm);padding:11px 22px;box-shadow:0 10px 26px rgba(76,110,245,.25);transition:all .2s}
.btn:hover{filter:brightness(1.06);transform:translateY(-1px)}
.btn:disabled{opacity:.5;cursor:not-allowed;transform:none;filter:none}
.btn.green{background:linear-gradient(135deg,var(--green),#0a9e72)}
.btn.secondary{background:var(--surface-2);border:1px solid var(--border);box-shadow:none;color:var(--text)}
.form-row{display:flex;gap:12px;flex-wrap:wrap;align-items:flex-end;margin-top:12px}
.chk{display:inline-flex;align-items:center;gap:8px;cursor:pointer;font-size:13.5px;font-weight:600;background:var(--surface-2);border:1px solid var(--border);border-radius:12px;padding:10px 16px}
.chk input{width:17px;height:17px;accent-color:var(--accent);cursor:pointer}
.chk.on{border-color:rgba(76,110,245,.5);background:rgba(76,110,245,.08)}
.tg-grid{display:grid;gap:10px;grid-template-columns:repeat(auto-fit,minmax(260px,1fr));margin-bottom:10px}
.tg-card{display:flex;align-items:center;gap:10px;flex-wrap:wrap;background:var(--surface-2);border:1px solid var(--border);border-radius:12px;padding:10px 12px}
.tg-card.on{border-color:rgba(76,110,245,.5)}
.tg-pill{font-size:11.5px;font-weight:800;border-radius:999px;padding:3px 10px;border:1px solid var(--border);color:var(--text-2)}
.tg-pill.ok{background:#e6f7f1;border-color:#8ddbc4;color:#065f46}
.tg-pill.err{background:#fdeaea;border-color:#f2b1b1;color:#8a1c1c}
[data-theme="dark"] .tg-pill.ok{background:rgba(56,217,169,.12);border-color:rgba(56,217,169,.35);color:#8cebc9}
[data-theme="dark"] .tg-pill.err{background:rgba(255,107,107,.12);border-color:rgba(255,107,107,.35);color:#ffb0b0}
.retry-btn{cursor:pointer;font-family:inherit;font-size:12px;font-weight:700;color:var(--text);background:var(--surface);border:1px solid var(--border);border-radius:9px;padding:5px 10px}
.retry-btn:hover{border-color:rgba(76,110,245,.5)}
.status{padding:14px 18px;border-radius:12px;font-size:13.5px;border:1px solid var(--border);margin-top:14px}
.status.wait{background:#fff8e6;border-color:#f0d68a;color:#7a5a00}
.status.ok{background:#e6f7f1;border-color:#8ddbc4;color:#065f46}
.status.err{background:#fdeaea;border-color:#f2b1b1;color:#8a1c1c}
.status.busy{background:#eaf0ff;border-color:#b3c3f0;color:#2a3f8a}
[data-theme="dark"] .status.wait{background:rgba(255,212,59,.1);border-color:rgba(255,212,59,.35);color:#ffe28a}
[data-theme="dark"] .status.ok{background:rgba(56,217,169,.1);border-color:rgba(56,217,169,.35);color:#8cebc9}
[data-theme="dark"] .status.err{background:rgba(255,107,107,.1);border-color:rgba(255,107,107,.35);color:#ffb0b0}
[data-theme="dark"] .status.busy{background:rgba(108,140,255,.1);border-color:rgba(108,140,255,.35);color:#b9c7ff}
.tabbar{display:flex;gap:8px;margin:18px 0 16px;flex-wrap:wrap}
.tabbar a{padding:10px 18px;border-radius:var(--radius-sm);background:var(--surface);border:1px solid var(--border);color:var(--text);text-decoration:none;font-weight:700;font-size:13.5px;transition:all .18s}
.tabbar a:hover{border-color:rgba(76,110,245,.5)}
.tabbar a.active{background:linear-gradient(135deg,var(--accent),var(--accent-2));color:#fff;border-color:transparent;box-shadow:0 8px 20px rgba(76,110,245,.25)}
.lic-box{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);padding:18px 20px;margin-bottom:16px;box-shadow:var(--shadow)}
.lic-box>div:first-child{gap:10px}
.lic-box p{max-width:940px;font-size:12.5px;line-height:2;color:var(--text-3)}
.lic-grid{display:flex;flex-wrap:wrap;gap:8px}
.lic-grid span{font-size:12.5px;color:var(--text-2);background:var(--surface-2);border:1px solid var(--border);border-radius:999px;padding:4px 12px}
.lic-grid span b{color:var(--text);font-weight:800}
</style>
</head>
<body>
<div class="wrap">
  <header class="appbar">
    <a class="brand" href="/">
      <span class="logo"><img src="/app-icon.png" alt="لوگو" onerror="this.parentNode.textContent='🗂️'"></span>
      <span><span class="brand-title">پیگیری پرونده‌ها</span><span class="brand-sub">پرونده‌ها، ابلاغ‌ها و تقویم در یک میزکار</span></span>
    </a>
    <nav class="nav-pills">
      <a class="nav-pill active" href="/">🏠 خانه</a>
      <a class="nav-pill" href="/caselist">🗂️ پرونده‌ها</a>
      <a class="nav-pill" href="/enotice">📨 ابلاغ‌ها</a>
      <a class="nav-pill" href="/calendar">📅 تقویم</a>
    </nav>
    <div class="app-actions">
      <span class="mode-badge" id="modeBadgeIdx">⏳ در حال بررسی…</span>
      <button class="icon-btn" type="button" onclick="openSettings()">⚙️ تنظیمات</button>
      <button class="icon-btn" type="button" onclick="openTerms(false)">📜 قوانین</button>
      <a class="icon-btn" id="buyBtn" href="#" target="_blank" rel="noopener">🛒 خرید</a>
      <button class="icon-btn" type="button" onclick="logoutAccount(this)">↩️ خروج از حساب</button>
      <button class="icon-btn exit-btn" onclick="closeApp()">✖ بستن</button>
    </div>
  </header>

  <div class="status-lights" id="statusLights"><span class="slight"><i></i>در حال بررسی وضعیت...</span></div>

  <div class="lic-hero hidden" id="licHero">
    <div class="lh-main">
      <div class="lh-ic"><img src="/app-icon.png" alt="لوگو" style="width:40px;height:40px;border-radius:12px;object-fit:cover" onerror="this.parentNode.textContent='🔑'"></div>
      <div>
        <div class="lh-title" id="lhTitle">لایسنس فعال است</div>
        <div class="lh-sub" id="lhSub">وضعیت اشتراک و اعتبار شما</div>
      </div>
    </div>
    <div class="lh-facts">
      <div class="lh-fact"><span class="k">کد ملی</span><span class="v" id="lhNid">—</span></div>
      <div class="lh-fact"><span class="k">اعتبار باقی‌مانده</span><span class="v" id="lhDays">—</span></div>
      <div class="lh-fact"><span class="k">تاریخ انقضا</span><span class="v" id="lhExp">—</span></div>
    </div>
    <div class="lh-foot">
      <div class="lh-bar"><i id="lhBar" style="width:100%"></i></div>
      <button class="lh-btn" type="button" onclick="openSettings()">⚙️ جزییات لایسنس در تنظیمات</button>
      <button class="lh-btn ghost" type="button" onclick="refreshCacheNow()">🔄 بروزرسانی داده‌ها</button>
      <a class="lh-btn ghost" id="buyBtn2" href="#" target="_blank" rel="noopener">🛒 خرید / تمدید</a>
    </div>
  </div>

  <div class="status err hidden" id="licWarn"></div>
  <div class="lic-box" id="licBox">
    <div style="display:flex;gap:10px;flex-wrap:wrap;align-items:center">
      <b>🔑 فعال‌سازی لایسنس</b>
      <span id="licState" class="tg-pill">لایسنس فعال نیست</span>
      <button class="retry-btn" id="cacheRefreshBtn" onclick="refreshCacheNow()">🔄 بروزرسانی اطلاعات ذخیره‌شده</button>
    </div>
    <div class="lic-grid" id="licInfo" style="margin-top:10px"></div>
    <div class="form-row" id="licStep1" style="margin-top:12px">
      <div class="field"><label>کد ملی</label><input id="licNidTop" inputmode="numeric" autocomplete="username" style="width:200px" placeholder="فقط کد ملی"></div>
      <div class="field"><button class="btn" id="licCheckBtn" onclick="checkLicenseStep()">ادامه ←</button></div>
    </div>
    <div class="form-row hidden" id="licForm" style="margin-top:12px">
      <div class="field"><label>شناسه لایسنس</label><input id="licKey" style="width:260px" placeholder="LIC-XXXXX-XXXXX-XXXXX-XXXXX"></div>
      <div class="field"><label>شماره موبایل</label><input id="licMobile" inputmode="tel" style="width:180px"></div>
      <div class="field"><button class="btn" id="licBtn" onclick="activateLicense()">فعال‌سازی لایسنس</button></div>
      <div class="field"><button class="ghost-btn" onclick="backToNidStep()">← برگشت به کد ملی</button></div>
    </div>
    <div class="status wait hidden" id="licStatus"></div>
    <p style="margin-top:8px;font-size:12px;color:var(--text-3)">اول فقط کد ملی را وارد کنید. اگر لایسنس فعالی برای آن کد ملی روی این کامپیوتر باشد، برنامه به مرحله بعد می‌رود و رمز شخصی و رمز موقت نشان داده می‌شود. اگر لایسنس نباشد، فرم فعال‌سازی لایسنس نشان داده می‌شود. کد ملی ورود به عدل ایران از همین لایسنس می‌آید. اطلاعات پرونده‌ها و ابلاغ‌ها برای هر کاربر جداگانه و رمزگذاری‌شده روی همین کامپیوتر ذخیره می‌شود؛ هر یک ساعت و با دکمه بالا بروز می‌شود.</p>
  </div>

  <div class="step hidden" id="loginStep">
    <h2><span class="step-num">1</span>ورود بدون مرورگر</h2>
    <p>کد ملی، رمز شخصی و رمز موقت پیامکی را وارد کنید. برنامه خودش درخواست ورود را به سامانه می‌فرستد؛ هیچ پنجره یا تبی برای سایت باز نمی‌شود.</p>
    <div class="tg-grid">
      <div class="tg-card" id="cardCaselist">
        <label class="chk" id="chkCaselist"><input type="checkbox" id="tgCaselist" checked> 🗂️ سامانه لیست پرونده‌ها</label>
        <span class="tg-pill" id="stateCaselist">وارد نشده</span>
        <button class="retry-btn" id="retryCaselist" onclick="retryLogin('caselist')">🔄 دوباره تلاش</button>
      </div>
      <div class="tg-card" id="cardEnotice">
        <label class="chk" id="chkEnotice"><input type="checkbox" id="tgEnotice"> 📨 سامانه ابلاغ</label>
        <span class="tg-pill" id="stateEnotice">وارد نشده</span>
        <button class="retry-btn" id="retryEnotice" onclick="retryLogin('enotice')">🔄 دوباره تلاش</button>
      </div>
    </div>
    <div class="form-row">
      <div class="field"><label>کد ملی (از لایسنس)</label><input id="natCode" inputmode="numeric" autocomplete="username" style="width:200px" readonly disabled title="کد ملی از لایسنس می‌آید و قابل تغییر نیست"></div>
      <div class="field"><label>رمز شخصی</label><input id="personPw" type="password" autocomplete="current-password" style="width:200px"></div>
      <div class="field"><label>رمز موقت پیامکی</label><input id="otpPw" type="password" autocomplete="one-time-code" style="width:200px"></div>
    </div>
    <div class="form-row">
      <label class="chk" id="savePwWrap"><input type="checkbox" id="savePwChk" onchange="toggleSavePw()"> 💾 رمز شخصی را در این کامپیوتر ذخیره کن</label>
      <span id="savePwHint" style="font-size:12px;color:var(--text-3);align-self:center">اختیاری. رمز فقط روی همین کامپیوتر ذخیره می‌شود.</span>
    </div>
    <div class="form-row hidden" id="captchaBox">
      <div class="field"><label>کد امنیتی (کپچا)</label><input id="captchaVal" inputmode="numeric" autocomplete="off" style="width:200px" placeholder="عدد روی تصویر"></div>
      <div class="field"><label>تصویر کپچا</label><img id="captchaImg" alt="کپچا" style="height:44px;width:auto;max-width:190px;object-fit:contain;border:1px solid var(--border);border-radius:10px;background:#fff"></div>
      <div class="field"><button class="retry-btn" onclick="refreshCaptcha()">🔄 تصویر تازه</button></div>
    </div>
    <div class="form-row">
      <button class="btn" id="loginBtn" onclick="doLogin()">🔐 ورود</button>
      <button class="ghost-btn exit-btn" onclick="closeApp()">✖ بستن برنامه</button>
    </div>
    <div class="status wait" id="loginStatus">⏳ وارد نشده‌اید.</div>
    <p id="loginDetail" style="margin-top:10px;font-size:12.5px;color:var(--text-2)"></p>
    <p style="margin-top:6px;font-size:12px;color:var(--text-3)">اگر هر دو سامانه را تیک بزنید، برنامه به هر دو وصل می‌شود. اگر سامانه دوم رمز پیامکی تازه بخواهد، رمز جدید را در کادر بالا بگذارید و دکمه «دوباره تلاش» همان سامانه را بزنید. اگر کپچا فعال شود، تصویر کپچا نشان داده می‌شود؛ عدد روی تصویر را وارد کنید و دوباره ورود بزنید.</p>
  </div>

  <div class="step hidden" id="fetchStep">
    <h2><span class="step-num">2</span>دریافت لیست پرونده‌ها</h2>
    <p>ورود به سامانه لیست پرونده‌ها انجام شد. در اولین اجرا، پرونده‌های <b>مختومه نشده</b> ۲ سال اخیر به‌طور خودکار دریافت می‌شود. حالت پیش‌فرض «مختومه نشده‌ها» است. بعد می‌توانید مختومه شده‌ها یا کل پرونده‌ها را انتخاب کنید و دوباره دریافت را اجرا کنید. هر صفحه حداکثر ۱۰۰ پرونده دارد و صفحه‌های بعدی را در صفحه «لیست پرونده‌ها» ببینید.</p>
    <p>ℹ️ تذکر: در صورت باز شدن جزییات هر پرونده، اطلاعات آن (وقت نظارت و وقت رسیدگی) در تقویم ثبت می‌شود.</p>
    <div class="form-row">
      <div class="field"><label>نوع پرونده</label><select class="mini" id="clMode" style="width:190px">
        <option value="active" selected>مختومه نشده‌ها</option>
        <option value="archived">مختومه شده‌ها</option>
        <option value="both">کل پرونده‌ها</option>
      </select></div>
      <div class="field"><label>از تاریخ</label><input id="clFrom"></div>
      <div class="field"><label>تا تاریخ</label><input id="clTo"></div>
      <div class="field"><label>تعداد هر صفحه (حداکثر ۱۰۰)</label><input id="clPageSize" type="number" value="100" min="1" max="100" style="width:110px"></div>
    </div>
    <div class="form-row">
      <button class="btn green" id="clFetchBtn" onclick="runCaseListFetch()">🚀 اجرای دریافت</button>
      <a class="btn secondary hidden" id="caselistBtn" href="/caselist">🗂️ مشاهده لیست</a>
    </div>
    <div class="status wait" id="clStatus">⏳ آماده اجرا.</div>
  </div>
</div>

__COMMON_UI__
<script>
__COMMON_JS__
</script>
<script>
function normalizeDigits(s){
  return String(s || '').replace(/[۰-۹٠-٩]/g, ch => {
    const idx = '۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩'.indexOf(ch);
    return idx >= 0 ? String(idx % 10) : ch;
  });
}
function readTargets(){
  return { caselist: document.getElementById('tgCaselist').checked,
           enotice: document.getElementById('tgEnotice').checked };
}
function saveTargets(t){
  try { localStorage.setItem('eblagh-targets', JSON.stringify(t)); } catch(e) {}
  document.getElementById('chkCaselist').classList.toggle('on', !!t.caselist);
  document.getElementById('chkEnotice').classList.toggle('on', !!t.enotice);
  const cardC = document.getElementById('cardCaselist'), cardE = document.getElementById('cardEnotice');
  if (cardC) cardC.classList.toggle('on', !!t.caselist);
  if (cardE) cardE.classList.toggle('on', !!t.enotice);
  renderConnected((window.__conn || {}), t);
}
['tgCaselist','tgEnotice'].forEach(id=>{
  const el=document.getElementById(id);
  if(el) el.addEventListener('change',()=>saveTargets(readTargets()));
});
function capName(key){ return key === 'caselist' ? 'Caselist' : 'Enotice'; }
function renderConnected(conn, targets){
  conn = conn || {}; targets = targets || readTargets();
  const parts = [];
  ['caselist','enotice'].forEach(key => {
    const info = conn[key] || {};
    const on = !!targets[key];
    const pill = document.getElementById('state' + capName(key));
    const card = document.getElementById('card' + capName(key));
    const retry = document.getElementById('retry' + capName(key));
    if (!on) {
      pill.className = 'tg-pill';
      pill.textContent = 'تیک نخورده';
      if (retry) retry.classList.add('hidden');
    } else if (info.ok) {
      pill.className = 'tg-pill ok';
      pill.textContent = '✓ وصل شده';
      if (retry) retry.classList.add('hidden');
      parts.push(key);
    } else {
      pill.className = 'tg-pill err';
      pill.textContent = 'وصل نشده';
      if (retry) retry.classList.remove('hidden');
    }
    if (pill && info.error && on && !info.ok) pill.title = info.error;
    if (card) card.classList.toggle('on', on);
  });
  updateFetchStep(conn);
  return parts;
}
function updateFetchStep(conn){
  const step = document.getElementById('fetchStep');
  if (!step) return;
  const ok = !!(conn && conn.caselist && conn.caselist.ok);
  step.classList.toggle('hidden', !ok);
}
let __captchaId='';
function showCaptcha(imgUrl,cid){
  const box=document.getElementById('captchaBox'); if(!box) return;
  if(cid) __captchaId=cid;
  const im=document.getElementById('captchaImg');
  if(im){
    // تصویر و شناسه کپچا همیشه با هم از سرور برنامه می‌آیند.
    im.src='/api/captcha/image?t='+Date.now();
    const val=document.getElementById('captchaVal');
    if(val) val.value='';
  }
  box.classList.remove('hidden');
}
async function loadSavedPassword(){
  try{
    const r=await fetch('/api/login/saved');
    const d=await r.json();
    const chk=document.getElementById('savePwChk');
    const pw=document.getElementById('personPw');
    if(d&&d.has&&d.person_password){
      if(chk) chk.checked=true;
      if(pw&&!pw.value) pw.value=d.person_password;
    }
  }catch(e){}
}
function toggleSavePw(){
  const chk=document.getElementById('savePwChk');
  const hint=document.getElementById('savePwHint');
  if(hint) hint.textContent=chk&&chk.checked?'رمز پس از ورود موفق روی همین کامپیوتر ذخیره می‌شود.':'اختیاری. رمز فقط روی همین کامپیوتر ذخیره می‌شود.';
  if(!chk||chk.checked) return;
  fetch('/api/login/forget',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'}).catch(function(){});
}
async function refreshCaptcha(){
  try{
    const r=await fetch('/api/captcha/fetch',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'});
    const d=await r.json();
    if(d.ok){ __captchaId=d.captcha_id||__captchaId; showCaptcha(d.image_url,d.captcha_id); }
    else { const st=document.getElementById('loginStatus'); if(st){ st.className='status err'; st.textContent='❌ '+(d.error||'تصویر کپچا دریافت نشد.'); } }
  }catch(e){}
}
function captchaVisible(){
  const box=document.getElementById('captchaBox');
  return !!(box && !box.classList.contains('hidden'));
}
async function closeApp(){ exitAppNow(); }
function exitAppNow(){
  try{ window.open('','_self'); window.close(); }catch(e){}
  try{ document.body.innerHTML='<div style="display:grid;place-items:center;min-height:100vh;font-family:Vazirmatn,Tahoma,sans-serif;text-align:center"><div><div style="font-size:42px">🗂️</div><p style="margin-top:8px;color:#888">برنامه بسته شد...</p></div></div>'; }catch(e){}
  fetch('/api/app/exit',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'}).catch(function(){});
  setTimeout(function(){ try{ window.open('','_self'); window.close(); }catch(e){} },150);
  setTimeout(function(){ try{ window.location.href='about:blank'; }catch(e){} },700);
  setTimeout(function(){ try{ window.open('','_self'); window.close(); }catch(e){} },1000);
}
function closeAppPage(){ exitAppNow(); }
function closeAppNotice(){ exitAppNow(); }
function renderModeBadge(d){
  const el=document.getElementById('modeBadgeIdx'); if(!el) return;
  const lic=(d&&d.license)||{}; const locked=!!(d&&d.locked)||!!lic.locked;
  if(locked){ el.className='mode-badge locked'; el.textContent='🔒 آفلاین — قفل مهلت ۲۴ ساعته (در انتظار اتصال)؛ اطلاعات ذخیره‌شده روی کامپیوتر نشان داده می‌شود'; return; }
  if(d&&d.online){ el.className='mode-badge online'; el.textContent='🟢 آنلاین'; return; }
  if(lic.valid){ el.className='mode-badge offline'; el.textContent='🟠 آفلاین — از اطلاعات ذخیره‌شده روی کامپیوتر استفاده می‌شود'; return; }
  el.className='mode-badge offline'; el.textContent='⚪ بدون لایسنس فعال';
}
async function doLogin(singleKey){
  const status = document.getElementById('loginStatus');
  const btn = document.getElementById('loginBtn');
  const detail = document.getElementById('loginDetail');
  const code = normalizeDigits((window.__lic && window.__lic.national_id) || document.getElementById('natCode').value.trim());
  const pw = normalizeDigits(document.getElementById('personPw').value.trim());
  const otp = normalizeDigits(document.getElementById('otpPw').value.trim());
  const capVal = captchaVisible() ? normalizeDigits((document.getElementById('captchaVal')||{}).value.trim()) : '';
  const remember = !!(document.getElementById('savePwChk')||{}).checked;
  const targets = singleKey ? { caselist: singleKey === 'caselist', enotice: singleKey === 'enotice' }
                            : readTargets();
  if (!singleKey) saveTargets(targets);
  const label = singleKey ? ('سامانه ' + (singleKey === 'caselist' ? 'لیست پرونده‌ها' : 'ابلاغ‌ها')) : 'سامانه‌های تیک‌خورده';
  if (!targets.caselist && !targets.enotice) { status.className = 'status err'; status.textContent = 'حداقل یک سامانه را تیک بزنید.'; return; }
  if (!window.__lic || !window.__lic.valid) { status.className = 'status err'; status.textContent = 'ابتدا لایسنس را فعال کنید.'; return; }
  if (!code || !pw) { status.className = 'status err'; status.textContent = 'رمز شخصی را وارد کنید.'; return; }
  btn.disabled = true;
  detail.textContent = '';
  status.className = 'status busy';
  status.innerHTML = '<span class="spinner"></span>در حال ورود به ' + label + '...';
  busyShow('در حال ورود به ' + label + '...', 'ارسال درخواست ورود به سامانه');
  try {
    const r = await fetch('/api/login', { method: 'POST', headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ national_code: code, person_password: pw, otp_password: otp,
                             captcha_value: capVal, captcha_id: __captchaId,
                             remember, targets, save_targets: !singleKey }) });
    const d = await r.json();
    window.__conn = d.connected || {};
    const okParts = renderConnected(window.__conn, targets);
    if (window.cRefreshStatusLights) cRefreshStatusLights();
    if (d.need_captcha || d.captcha) { showCaptcha(d.captcha_image, d.captcha_id); }
    if (d.ok) {
      status.className = 'status ok'; status.textContent = '✓ ' + (d.message || 'ورود انجام شد.');
      document.getElementById('captchaBox')?.classList.add('hidden');
      if (d.connected && d.connected.caselist && d.connected.caselist.ok) {
        await autoFirstCaseList();
      }
    }
    else {
      status.className = 'status err';
      status.textContent = '❌ ' + (d.error || 'ورود ناموفق بود.');
      const names = { caselist: 'لیست پرونده‌ها', enotice: 'ابلاغ‌ها' };
      detail.textContent = okParts.length ? ('وصل شده: ' + okParts.map(k => names[k]).join(' و ')) : 'هنوز به هیچ سامانه‌ای وصل نیستید.';
    }
  } catch (e) {
    status.className = 'status err';
    status.textContent = '❌ ' + e;
  } finally { busyHide(); btn.disabled = false; }
}
function retryLogin(key){ doLogin(key); }
function faNum(v){ return String(v==null?'':v).replace(/[0-9]/g, d=>'۰۱۲۳۴۵۶۷۸۹'[d]); }
function esc(v){ return String(v==null?'':v).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c])); }
function renderLicense(lic){
  try{ renderModeBadge({license:lic, online: !!(lic&&lic.valid&&!lic.locked&& !(lic.offline_deadline&&lic.locked)), locked: !!(lic&&lic.locked)}); }catch(e){}
  window.__lic = lic || {valid:false};
  const state=document.getElementById('licState');
  const info=document.getElementById('licInfo');
  const warn=document.getElementById('licWarn');
  const form=document.getElementById('licForm');
  const step1=document.getElementById('licStep1');
  const loginStep=document.getElementById('loginStep');
  const buy=document.getElementById('buyBtn'), buy2=document.getElementById('buyBtn2');
  const url=(lic&&lic.purchase_url)||'#';
  if(buy) buy.href=url; if(buy2) buy2.href=url;
  const nat=document.getElementById('natCode');
  const hero=document.getElementById('licHero');
  if (lic && lic.valid){
    if(hero){
      hero.classList.remove('hidden');
      hero.classList.toggle('is-warn', !!lic.warn && !lic.locked);
      hero.classList.toggle('is-locked', !!lic.locked);
      const nid=document.getElementById('lhNid'), days=document.getElementById('lhDays'), exp=document.getElementById('lhExp');
      const title=document.getElementById('lhTitle'), sub=document.getElementById('lhSub'), bar=document.getElementById('lhBar');
      if(nid) nid.textContent=lic.national_id ? faNum(lic.national_id) : '—';
      if(days) days.textContent=(lic.days_left!=null ? faNum(lic.days_left)+' روز' : '—');
      if(exp) exp.textContent=lic.expires_at || '—';
      if(title) title.textContent = lic.locked ? 'لایسنس موقتاً قفل آفلاین است' : (lic.warn ? 'لایسنس فعال است — نزدیک به پایان' : 'لایسنس فعال است');
      if(sub) sub.textContent = lic.locked ? 'برای باز شدن قفل به اینترنت وصل شوید' : (lic.plan ? ('دوره ' + lic.plan) : 'وضعیت اشتراک و اعتبار شما');
      if(bar) bar.style.width = Math.max(6, Math.min(100, Math.round((Number(lic.days_left!=null?lic.days_left:30)/30)*100))) + '%';
    }
    if(document.getElementById('licBox')) document.getElementById('licBox').classList.add('hidden');
    state.className='tg-pill ok'; state.textContent='✓ لایسنس فعال است';
    if(nat){ nat.value=lic.national_id||''; nat.readOnly=true; nat.disabled=true; }
    const rows=[];
    if(lic.product_name) rows.push(['محصول',lic.product_name]);
    if(lic.plan) rows.push(['دوره',lic.plan]);
    if(lic.license_key) rows.push(['شناسه لایسنس',lic.license_key]);
    if(lic.mobile) rows.push(['موبایل',lic.mobile]);
    if(lic.national_id) rows.push(['کد ملی',lic.national_id]);
    if(lic.starts_at) rows.push(['شروع',lic.starts_at]);
    if(lic.expires_at) rows.push(['انقضا',lic.expires_at]);
    if(lic.days_left!=null) rows.push(['روزهای مانده',faNum(lic.days_left)]);
    if(lic.offline_deadline) rows.push(['آخرین مهلت آفلاین',lic.offline_deadline+' (تا '+faNum(lic.offline_limit_hours||24)+' ساعت بعد از آخرین چک)']);
    info.innerHTML=rows.map(r=>'<span>'+r[0]+': <b>'+esc(r[1])+'</b></span>').join('');
    if(form) form.classList.add('hidden');
    if(step1) step1.classList.add('hidden');
    if(loginStep) loginStep.classList.remove('hidden');
    if(lic.warn && warn){
      warn.classList.remove('hidden');
      warn.innerHTML='⚠️ لایسنس تا '+faNum(lic.days_left)+' روز دیگر تمام می‌شود ('+esc(lic.expires_at)+'). <a href="'+esc(url)+'" target="_blank" rel="noopener">تمدید لایسنس</a>';
    } else if(lic.error && warn){
      warn.classList.remove('hidden');
      warn.innerHTML='⚠️ '+esc(lic.error)+' لایسنس با اطلاعات ذخیره‌شده بررسی شد.';
    } else if(warn){ warn.classList.add('hidden'); warn.innerHTML=''; }
    if(window.renderSettingsLicense) try{ renderSettingsLicense(lic); }catch(e){}
    if(window.cRefreshUserPrefs) try{ cRefreshUserPrefs(); }catch(e){}
    if(window.checkTermsGate) try{ checkTermsGate(); }catch(e){}
  } else {
    if(hero) hero.classList.add('hidden');
    if(document.getElementById('licBox')) document.getElementById('licBox').classList.remove('hidden');
    state.className='tg-pill err'; state.textContent='لایسنس فعال نیست';
    if(nat){ nat.value=''; nat.readOnly=true; nat.disabled=true; }
    info.innerHTML = lic&&lic.error ? '<span>'+esc(lic.error)+'</span>' : '';
    if(form) form.classList.add('hidden');
    if(step1) step1.classList.remove('hidden');
    if(loginStep) loginStep.classList.add('hidden');
    if(warn){ warn.classList.add('hidden'); warn.innerHTML=''; }
  }
}
function backToNidStep(){
  const form=document.getElementById('licForm'); const step1=document.getElementById('licStep1');
  if(form) form.classList.add('hidden'); if(step1) step1.classList.remove('hidden');
  const t=document.getElementById('licNidTop'); if(t) t.focus();
}
async function checkLicenseStep(){
  const st=document.getElementById('licStatus'); const btn=document.getElementById('licCheckBtn');
  const nid=normalizeDigits((document.getElementById('licNidTop')||{}).value.trim());
  if(nid.length!==10){ st.className='status err'; st.textContent='کد ملی ۱۰ رقمی را وارد کنید.'; st.classList.remove('hidden'); return; }
  if(btn) btn.disabled=true;
  st.className='status busy'; st.innerHTML='<span class="spinner"></span>در حال بررسی لایسنس...'; st.classList.remove('hidden');
  busyShow('در حال بررسی لایسنس...', 'اتصال امن به سرور لایسنس');
  try{
    const r=await fetch('/api/license/check',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({national_id:nid})});
    const d=await r.json();
    if(d.has_license && d.valid!==false || (d.has_license && d.locked)){
      // select user server-side so passwords step is for this person
      const r2=await fetch('/api/license/select',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({national_id:nid})});
      const d2=await r2.json();
      if(d2.ok){ renderLicense(d2.license||d.license); st.className='status ok'; st.textContent='✓ '+(d.message||'لایسنس فعال است. رمز شخصی و رمز موقت را وارد کنید.'); }
      else { st.className='status err'; st.textContent='❌ '+(d2.error||d.error||'خطا'); if(d.license) renderLicense(d.license); }
    } else if(d.has_license){
      // expired etc: show license info, then offer renewal/activation form
      if(d.license) renderLicense(d.license);
      const form=document.getElementById('licForm'); const step1=document.getElementById('licStep1');
      if(form) form.classList.remove('hidden'); if(step1) step1.classList.add('hidden');
      st.className='status err'; st.textContent='❌ '+(d.error||'لایسنس معتبر نیست.');
    } else {
      const form=document.getElementById('licForm'); const step1=document.getElementById('licStep1');
      if(form) form.classList.remove('hidden'); if(step1) step1.classList.add('hidden');
      st.className='status wait'; st.textContent='برای این کد ملی لایسنس ذخیره‌شده‌ای نیست. شناسه لایسنس و موبایل را وارد کنید تا فعال شود.';
    }
  }catch(e){ st.className='status err'; st.textContent='❌ '+e; }
  finally{ busyHide(); if(btn) btn.disabled=false; }
}
async function activateLicense(){
  const st=document.getElementById('licStatus'); const btn=document.getElementById('licBtn');
  const key=document.getElementById('licKey').value.trim();
  const mobile=normalizeDigits(document.getElementById('licMobile').value.trim());
  const nid=normalizeDigits(((document.getElementById('licNidTop')||{}).value||'').trim() || ((window.__lic||{}).national_id||''));
  if(!key||!mobile||!nid){ st.className='status err'; st.textContent='شناسه لایسنس، موبایل و کد ملی را وارد کنید.'; st.classList.remove('hidden'); return; }
  btn.disabled=true; st.className='status busy'; st.innerHTML='<span class="spinner"></span>در حال بررسی لایسنس...'; st.classList.remove('hidden');
  busyShow('در حال فعال‌سازی لایسنس...', 'اتصال امن به سرور لایسنس');
  try{
    const r=await fetch('/api/license/activate',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({license_key:key,mobile:mobile,national_id:nid})});
    const d=await r.json();
    if(d.ok){ renderLicense(d.license); st.className='status ok'; st.textContent='✓ لایسنس فعال شد.'; }
    else { st.className='status err'; st.textContent='❌ '+(d.error||'فعال‌سازی ناموفق بود.'); const s=await fetch('/api/status').then(x=>x.json()).catch(()=>null); if(s) renderLicense(s.license); }
  }catch(e){ st.className='status err'; st.textContent='❌ '+e; }
  finally{ busyHide(); btn.disabled=false; }
}
async function refreshCacheNow(){
  const btn=document.getElementById('cacheRefreshBtn'); if(btn) btn.disabled=true;
  busyShow('در حال بروزرسانی اطلاعات ذخیره‌شده...', 'دریافت از سامانه‌ها');
  try{ const r=await fetch('/api/cache/refresh',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'}); const d=await r.json(); alert(d.ok?'اطلاعات ذخیره‌شده بروز شد.':'بروزرسانی انجام نشد: '+(d.error||'')); }
  catch(e){ alert('خطا: '+e); }
  finally{ busyHide(); if(btn) btn.disabled=false; }
}
async function loadDefaults(){
  try{
    const s = await fetch('/api/status').then(x => x.json());
    renderLicense(s.license || {valid:false});
    renderModeBadge(s);
    window.__cacheInfo = s.cache || {};
    let saved = null;
    try { saved = JSON.parse(localStorage.getItem('eblagh-targets') || 'null'); } catch(e) {}
    const t = saved || s.targets || { caselist: true, enotice: false };
    document.getElementById('tgCaselist').checked = !!t.caselist;
    document.getElementById('tgEnotice').checked = !!t.enotice;
    saveTargets(readTargets());
    const d = s.defaults || {};
    const clFrom = document.getElementById('clFrom');
    const clTo = document.getElementById('clTo');
    if (!clFrom.value && d.cl_from) clFrom.value = d.cl_from;
    if (!clTo.value && d.cl_to) clTo.value = d.cl_to;
    const conn = s.connected || {};
    window.__conn = conn;
    const okParts = renderConnected(conn, t);
    if (okParts.length) {
      const names = { caselist: 'لیست پرونده‌ها', enotice: 'ابلاغ‌ها' };
      const el = document.getElementById('loginStatus');
      el.className = 'status ok';
      el.textContent = '✓ وصل شده‌اید به: ' + okParts.map(k => names[k]).join(' و ');
    } else {
      renderConnected(conn, t);
    }
  } catch(e) {}
}
loadDefaults();
loadSavedPassword();
setInterval(async function(){
  try{
    const s=await fetch('/api/status').then(x=>x.json());
    const lic=s.license||{};
    const sig=JSON.stringify([lic.valid,lic.locked,lic.error,lic.expires_at,lic.days_left]);
    if(window.__licSig && window.__licSig!==sig){ renderLicense(lic); }
    window.__licSig=sig;
    renderModeBadge(s);
  }catch(e){}
},60000);
async function autoFirstCaseList(){
  const st=document.getElementById('clStatus');
  const btn=document.getElementById('clFetchBtn');
  const clBtn=document.getElementById('caselistBtn');
  if(!st) return;
  st.className='status busy';
  st.innerHTML='<span class="spinner"></span>در حال دریافت خودکار پرونده‌های مختومه نشده ۲ سال اخیر...';
  if(btn) btn.disabled=true;
  busyShow('در حال دریافت پرونده‌های مختومه نشده ۲ سال اخیر...', 'این کار فقط بار اول انجام می‌شود');
  try{
    const r=await fetch('/api/caselist/auto',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({mode:'active'})});
    const d=await r.json();
    if(d.ok){
      st.className='status ok';
      st.textContent = d.skipped
        ? ('✓ ' + (d.count||0) + ' پرونده ذخیره‌شده موجود است (کل: ' + (d.total||0) + ').')
        : ('✓ ' + (d.count||0) + ' پرونده مختومه نشده ۲ سال اخیر به‌طور خودکار دریافت شد (کل: ' + (d.total||0) + (d.total_pages>1?('، ' + d.total_pages + ' صفحه'):'') + ').');
      if(clBtn) clBtn.classList.remove('hidden');
    } else if(d.busy){
      st.className='status wait'; st.textContent='دریافت لیست در حال انجام است. کمی بعد نتیجه را ببینید.';
    } else {
      st.className='status wait';
      st.textContent='دریافت خودکار انجام نشد: ' + (d.error||'خطا') + ' بازه را بررسی کنید و دکمه اجرا را بزنید.';
    }
  }catch(e){
    st.className='status err'; st.textContent='❌ خطا در دریافت خودکار: ' + e;
  }finally{
    busyHide();
    if(btn) btn.disabled=false;
    if(window.cRefreshStatusLights) cRefreshStatusLights();
    updateFetchStep(window.__conn||{});
  }
}
async function runCaseListFetch(){
  const from = normalizeDigits(document.getElementById('clFrom').value.trim());
  const to = normalizeDigits(document.getElementById('clTo').value.trim());
  const pageSize = Math.min(100, parseInt(document.getElementById('clPageSize').value) || 100);
  const mode = (document.getElementById('clMode')||{}).value || 'active';
  const status = document.getElementById('clStatus');
  const btn = document.getElementById('clFetchBtn');
  const clBtn = document.getElementById('caselistBtn');
  if (!/^\d{4}[/\-]\d{1,2}[/\-]\d{1,2}$/.test(from) || !/^\d{4}[/\-]\d{1,2}[/\-]\d{1,2}$/.test(to)) {
    status.className = 'status err'; status.textContent = 'تاریخ‌ها نامعتبر.'; return;
  }
  btn.disabled = true; clBtn.classList.add('hidden');
  status.className = 'status busy'; status.innerHTML = '<span class="spinner"></span>در حال دریافت لیست پرونده‌ها...';
  busyShow('در حال دریافت لیست پرونده‌ها...', 'دریافت ' + from + ' تا ' + to);
  try {
    const r = await fetch('/api/caselist/fetch', { method:'POST', headers:{'Content-Type':'application/json'},
      body: JSON.stringify({ from, to, mode, page_size: pageSize, page_number: 1 }) });
    const d = await r.json();
    if (d.ok) {
      status.className = 'status ok';
      status.textContent = '✓ ' + d.count + ' پرونده ' + (d.mode_label||'') + ' دریافت شد (کل: ' + d.total + (d.total_pages>1?('، ' + d.total_pages + ' صفحه'):'') + ').';
      clBtn.classList.remove('hidden');
      if(window.cRefreshStatusLights) cRefreshStatusLights();
    }
    else { status.className = 'status err'; status.textContent = '❌ ' + (d.error||'خطا'); }
  } catch(e) { status.className = 'status err'; status.textContent = '❌ ' + e; }
  finally { busyHide(); btn.disabled = false; }
}
try { const t = localStorage.getItem('eblagh-theme'); if (t) document.body.dataset.theme = t; } catch(e) {}
</script>
</body>
</html>
""".replace("__BASE_CSS__", BASE_CSS).replace("__COMMON_UI__", COMMON_UI_HTML).replace("__COMMON_JS__", COMMON_JS)


# --------------------------------------------------------------------------- #
# CaseList HTML                                                               #
# --------------------------------------------------------------------------- #
CASELIST_HTML = r"""
<!DOCTYPE html>
<html lang="fa" dir="rtl">
<head>
<meta charset="utf-8">
<title>لیست پرونده‌ها</title>
<link rel="icon" type="image/png" href="/app-icon.png">
<link rel="shortcut icon" type="image/x-icon" href="/favicon.ico">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/gh/rastikerdar/vazirmatn@v33.003/Vazirmatn-font-face.css">
<style>
__BASE_CSS__
.toolbar-row{display:flex;gap:10px;flex-wrap:wrap;align-items:center;margin-bottom:12px}
.card{background:var(--surface);border:1px solid var(--border);border-inline-start:5px solid var(--br,transparent);border-radius:var(--radius);padding:13px 16px;margin-bottom:10px;display:grid;grid-template-columns:auto minmax(0,1fr) auto;gap:14px;align-items:center;transition:box-shadow .2s,border-color .2s,transform .2s;cursor:pointer;box-shadow:0 1px 2px rgba(20,30,60,.04)}
.card:hover{border-color:rgba(76,110,245,.45);box-shadow:var(--shadow);transform:translateY(-1px)}
.card .ic{width:52px;height:52px;border-radius:14px;display:grid;place-items:center;font-size:23px;background:linear-gradient(135deg,var(--br,var(--accent)),var(--br-2,var(--accent-2)));color:#fff;flex:none}
.card .ic svg{width:26px;height:26px}
.card.br-other{border-inline-start-color:var(--border-strong)}
.branch-mark{display:inline-flex;align-items:center;gap:7px;font-size:12px;font-weight:800;color:var(--text-2);margin-top:5px}
.branch-mark .bm-dot{width:10px;height:10px;border-radius:50%;background:var(--br,var(--border-strong));flex:none;box-shadow:0 0 0 3px var(--surface-2);display:inline-block}
.branch-mark .bm-ic{display:inline-flex;align-items:center;color:var(--text-2)}
.branch-mark .bm-ic svg{width:15px;height:15px}
.card .info{flex:1;min-width:0}
.card .row1{display:flex;gap:12px;align-items:center;flex-wrap:wrap}
.card .case-no{font-family:monospace;font-size:15.5px;font-weight:800;color:var(--accent);direction:ltr;letter-spacing:.3px}
.card .sub{font-size:11.5px;font-weight:600;padding:3px 9px;border-radius:999px;background:var(--surface-2);border:1px solid var(--border);color:var(--text-2);white-space:nowrap}
.card .unit{font-size:14px;color:var(--text);margin-top:3px;font-weight:700;line-height:1.65;overflow-wrap:anywhere}
.card .row2{display:flex;gap:14px;flex-wrap:wrap;color:var(--text-3);font-size:12px;margin-top:2px}
.empty{text-align:center;color:var(--text-2);padding:70px 16px;font-size:15px;background:var(--surface);border:1px dashed var(--border-strong);border-radius:var(--radius)}
.case-list{max-width:1240px;margin-inline:auto}
@media(max-width:1300px){.case-list{max-width:none}}
@media(max-width:640px){.card{grid-template-columns:auto minmax(0,1fr);padding:14px}.card .ic{width:44px;height:44px;font-size:19px}.card>.ghost-btn{grid-column:1/-1;justify-content:center}}



.cache-bar{display:flex;flex-wrap:wrap;gap:8px;align-items:center;background:var(--surface-2);border:1px solid var(--border);border-radius:10px;padding:10px 14px;margin-bottom:14px;font-size:12.5px}
.cache-bar .pill{display:inline-flex;align-items:center;gap:6px;padding:4px 12px;border-radius:999px;background:var(--surface);border:1px solid var(--border);color:var(--text-2)}
.cache-bar .pill.ok{background:rgba(12,166,120,.1);border-color:rgba(12,166,120,.3);color:#086b4e}
.cache-bar .pill.stale{background:var(--warn-bg);border-color:var(--warn-border);color:var(--warn-text)}
[data-theme="dark"] .cache-bar .pill.ok{background:rgba(56,217,169,.1);border-color:rgba(56,217,169,.3);color:#8cebc9}
.cache-bar .refresh-btn{cursor:pointer;font-family:inherit;font-size:13px;color:#fff;background:linear-gradient(135deg,var(--accent),var(--accent-2));border:none;padding:7px 14px;border-radius:10px;font-weight:700;display:inline-flex;align-items:center;gap:6px}
.cache-bar .refresh-btn:hover{filter:brightness(1.08)}
.cache-bar .refresh-btn.spinning svg{animation:spin 1s linear infinite}
.cache-bar .refresh-btn svg{width:16px;height:16px}

.hero-card{
  background:linear-gradient(135deg,rgba(76,110,245,.12),rgba(121,80,242,.08));
  border:1px solid var(--border);
  border-radius:14px;
  padding:14px 18px;
  margin-bottom:14px;
}
[data-theme="dark"] .hero-card{background:linear-gradient(135deg,rgba(108,140,255,.16),rgba(155,108,255,.1))}
.hero-card .unit-title{font-size:15.5px;font-weight:800;color:var(--text);margin-bottom:6px}
.hero-card .unit-meta{display:flex;flex-wrap:wrap;gap:8px;color:var(--text-2);font-size:12.5px}
.hero-card .unit-meta .mk{background:var(--surface);border:1px solid var(--border);padding:3px 10px;border-radius:999px}
.hero-card .unit-meta .mk b{color:var(--text);font-weight:800}

.session-warning{
  border-radius:14px;
  padding:16px 20px;
  margin-bottom:16px;
  background:linear-gradient(135deg,rgba(255,152,0,.18),rgba(255,212,59,.14));
  border:2px solid var(--warn-border);
  color:var(--warn-text);
  display:flex;align-items:center;gap:14px;
  animation:pulse 2.4s ease-in-out infinite;
}
@keyframes pulse{0%,100%{box-shadow:0 0 0 0 rgba(255,152,0,.0)}50%{box-shadow:0 0 0 6px rgba(255,152,0,.15)}}
[data-theme="dark"] .session-warning{background:linear-gradient(135deg,rgba(255,152,0,.22),rgba(255,212,59,.14))}
.session-warning .sw-icon{width:52px;height:52px;border-radius:14px;display:grid;place-items:center;font-size:26px;background:rgba(255,255,255,.4);flex:none}
[data-theme="dark"] .session-warning .sw-icon{background:rgba(0,0,0,.25)}
.session-warning .sw-text{flex:1}
.session-warning .sw-title{font-weight:800;font-size:14px;margin-bottom:2px}
.session-warning .sw-date{font-size:20px;font-weight:900;letter-spacing:.5px;direction:ltr;display:inline-block}
.session-warning .sw-time{font-size:15px;font-weight:800;margin-inline-start:10px;display:inline-block}
.session-warning .sw-sub{font-size:12px;opacity:.9;margin-top:2px}

.supervision-card{
  border-radius:14px;
  padding:14px 18px;
  margin-bottom:16px;
  background:linear-gradient(135deg,rgba(12,166,120,.12),rgba(56,217,169,.08));
  border:1px solid rgba(12,166,120,.3);
  color:#086b4e;
  display:flex;align-items:center;gap:14px;
}
[data-theme="dark"] .supervision-card{background:linear-gradient(135deg,rgba(56,217,169,.12),rgba(56,217,169,.06));border-color:rgba(56,217,169,.3);color:#8cebc9}
.supervision-card .sc-icon{width:44px;height:44px;border-radius:12px;display:grid;place-items:center;font-size:22px;background:rgba(255,255,255,.35);flex:none}
[data-theme="dark"] .supervision-card .sc-icon{background:rgba(0,0,0,.2)}
.supervision-card .sc-text{flex:1}
.supervision-card .sc-title{font-weight:700;font-size:12.5px;opacity:.85}
.supervision-card .sc-date{font-size:18px;font-weight:900;letter-spacing:.4px;direction:ltr;display:inline-block;margin-top:2px}

.archive-card{
  display:inline-flex;align-items:center;gap:10px;
  background:linear-gradient(135deg,rgba(121,80,242,.12),rgba(76,110,245,.08));
  border:1px solid rgba(121,80,242,.3);
  border-radius:12px;
  padding:10px 16px;
  margin-bottom:14px;
  color:#5a32c2;
}
[data-theme="dark"] .archive-card{background:linear-gradient(135deg,rgba(155,108,255,.15),rgba(108,140,255,.1));border-color:rgba(155,108,255,.35);color:#cdb2ff}
.archive-card .ac-icon{font-size:18px}
.archive-card .ac-label{font-size:11.5px;opacity:.8}
.archive-card .ac-value{font-family:monospace;font-size:16px;font-weight:800;letter-spacing:.5px;direction:ltr}

.bills-section{margin-top:16px}
.bills-section .bs-title{font-size:13px;font-weight:800;color:var(--accent);margin-bottom:10px;display:flex;align-items:center;gap:6px}
.bills-list{display:flex;flex-direction:column;gap:8px}
.bill-item{
  background:var(--surface-2);border:1px solid var(--border);
  border-radius:10px;padding:10px 14px;
  display:flex;flex-wrap:wrap;gap:6px 16px;align-items:center;
  font-size:12.5px;
}
.bill-item .bi-no{font-family:monospace;font-weight:800;color:var(--accent);direction:ltr}
.bill-item .bi-sender{font-weight:700;color:var(--text)}
.bill-item .bi-subject{color:var(--text-2)}
.bill-item .bi-date{color:var(--text-3);font-size:11.5px}

.detail-meta-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(205px,1fr));gap:12px;margin-bottom:18px}
.meta-card{background:var(--surface-2);border:1px solid var(--border);border-radius:10px;padding:9px 13px}
.meta-card .mk{color:var(--text-3);font-size:11px}
.meta-card .mv{font-size:13px;font-weight:700;margin-top:3px;word-break:break-word;direction:ltr}
.meta-card .mv.rtl{direction:rtl}
.detail-section{margin-top:14px}
.detail-section-title{font-size:13px;font-weight:800;color:var(--accent);margin-bottom:8px}
.detail-text{background:var(--surface-2);border:1px solid var(--border);border-radius:10px;padding:14px 16px;font-size:13.5px;line-height:2;white-space:pre-line}
/* ---- Case flow (redesigned timeline) ---- */
.kind-register{--kc:#4263eb;--kc-soft:rgba(66,99,235,.12)}
.kind-referral{--kc:#6741d9;--kc-soft:rgba(103,65,217,.12)}
.kind-exec{--kc:#495057;--kc-soft:rgba(73,80,87,.12)}
.kind-supervision{--kc:#0ca678;--kc-soft:rgba(12,166,120,.12)}
.kind-hearing{--kc:#f08c00;--kc-soft:rgba(240,140,0,.14)}
.kind-order{--kc:#e8590c;--kc-soft:rgba(232,89,12,.12)}
.kind-ruling{--kc:#c2255c;--kc-soft:rgba(194,37,92,.12)}
.kind-notice{--kc:#0b7285;--kc-soft:rgba(11,114,133,.12)}
.kind-brief{--kc:#5c7cfa;--kc-soft:rgba(92,124,250,.12)}
.kind-other{--kc:#868e96;--kc-soft:rgba(134,142,150,.12)}
[data-theme="dark"] .kind-register{--kc:#91a7ff;--kc-soft:rgba(145,167,255,.14)}
[data-theme="dark"] .kind-referral{--kc:#b197fc;--kc-soft:rgba(177,151,252,.14)}
[data-theme="dark"] .kind-exec{--kc:#ced4da;--kc-soft:rgba(206,212,218,.12)}
[data-theme="dark"] .kind-supervision{--kc:#63e6be;--kc-soft:rgba(99,230,190,.14)}
[data-theme="dark"] .kind-hearing{--kc:#ffc078;--kc-soft:rgba(255,192,120,.14)}
[data-theme="dark"] .kind-order{--kc:#ffa46b;--kc-soft:rgba(255,164,107,.14)}
[data-theme="dark"] .kind-ruling{--kc:#f783ac;--kc-soft:rgba(247,131,172,.14)}
[data-theme="dark"] .kind-notice{--kc:#66d9e8;--kc-soft:rgba(102,217,232,.14)}
[data-theme="dark"] .kind-brief{--kc:#a5b4fc;--kc-soft:rgba(165,180,252,.14)}
[data-theme="dark"] .kind-other{--kc:#adb5bd;--kc-soft:rgba(173,181,189,.12)}

.flow-stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(148px,1fr));gap:10px;margin-bottom:16px}
.fstat{background:var(--surface-2);border:1px solid var(--border);border-radius:12px;padding:11px 13px;position:relative;overflow:hidden}
.fstat::before{content:'';position:absolute;inset-inline-start:0;top:0;bottom:0;width:3px;background:var(--kc,var(--accent))}
.fstat .fs-k{font-size:12.5px;color:var(--text-2);font-weight:800}
.fstat .fs-v{font-size:19px;font-weight:900;color:var(--text);margin-top:6px;direction:ltr;text-align:right;font-family:monospace;letter-spacing:.4px;line-height:1.5}
.fstat .fs-h{font-size:12px;color:var(--text-3);margin-top:4px}
.fstat.is-warn{background:var(--warn-bg);border-color:var(--warn-border)}
.fstat.is-warn .fs-v,.fstat.is-warn .fs-h{color:var(--warn-text)}

.case-card{background:var(--surface-2);border:1px solid var(--border);border-radius:14px;padding:16px 18px;margin-bottom:14px}
.cc-unit{display:flex;align-items:center;gap:9px;font-size:17px;font-weight:900;color:var(--text);line-height:1.8;margin-bottom:12px;overflow-wrap:anywhere}
.cc-ic{display:inline-flex;align-items:center;color:var(--br,var(--accent));flex:none}
.cc-ic svg{width:24px;height:24px}
.cc-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(170px,1fr));gap:10px}
.cc-cell{background:var(--surface);border:1px solid var(--border);border-radius:10px;padding:10px 14px;min-width:0}
.cc-k{display:block;font-size:12px;color:var(--text-3);margin-bottom:4px}
.cc-v{display:block;font-size:17px;font-weight:900;color:var(--text);font-family:monospace;letter-spacing:.4px;overflow-wrap:anywhere;line-height:1.6}

.cnt{font-size:11px;font-weight:700;color:var(--text-3);background:var(--surface-2);border:1px solid var(--border);border-radius:999px;padding:1px 8px;margin-inline-start:4px}
.legend{display:flex;flex-wrap:wrap;gap:7px;margin-bottom:14px}
.legend span{display:inline-flex;align-items:center;gap:6px;font-size:11.5px;font-weight:700;color:var(--text-2);background:var(--surface);border:1px solid var(--border);border-radius:999px;padding:4px 11px}
.legend i{width:9px;height:9px;border-radius:50%;display:inline-block;flex:none}
.related-box{background:linear-gradient(135deg,rgba(76,110,245,.07),rgba(121,80,242,.05));border:1px solid rgba(76,110,245,.3);border-radius:var(--radius);padding:14px 16px;margin-bottom:16px}
.rb-title{font-size:13px;font-weight:900;color:var(--text);margin-bottom:10px;display:flex;align-items:center;gap:8px;flex-wrap:wrap}
.rb-list{display:flex;flex-direction:column;gap:8px}
.rb-item{display:flex;width:100%;align-items:center;gap:11px;text-align:right;font-family:inherit;cursor:pointer;background:var(--surface);border:1px solid var(--border);border-radius:var(--radius-sm);padding:10px 14px;transition:all .18s}
.rb-item:hover{border-color:var(--accent);box-shadow:0 6px 18px rgba(76,110,245,.16);transform:translateY(-1px)}
.rb-item .rbi-ic{width:34px;height:34px;border-radius:var(--radius-xs);display:grid;place-items:center;font-size:17px;color:var(--accent);background:var(--surface-2);flex:none}
.rb-item .rbi-ic svg{width:18px;height:18px}
.rb-item .rbi-body{flex:1;min-width:0;display:flex;align-items:center;gap:16px}
.rb-item .rbi-u{font-size:13px;font-weight:800;color:var(--text);overflow-wrap:anywhere;line-height:1.7}
.rb-item .rbi-m{font-size:11.5px;color:var(--text-3);display:flex;gap:10px;flex-wrap:wrap;margin-inline-start:auto;justify-content:flex-end}
.rb-item .rbi-m b{color:var(--text-2);font-family:monospace;direction:ltr}

.tbl-wrap{overflow-x:auto;border:1px solid var(--border);border-radius:12px;background:var(--surface-2)}
.data-tbl{width:100%;border-collapse:collapse;font-size:13.5px;min-width:560px}
.data-tbl th{font-size:11px;font-weight:800;color:var(--text-3);text-align:right;padding:9px 12px;background:var(--surface);border-bottom:1px solid var(--border);white-space:nowrap}
.data-tbl td{padding:9px 12px;border-bottom:1px solid var(--border);color:var(--text);vertical-align:top;line-height:1.85}
.data-tbl tr:last-child td{border-bottom:0}
.data-tbl td.mono{font-family:monospace;direction:ltr;text-align:right;color:var(--text-2);white-space:nowrap}
.data-tbl td.who{font-weight:700;min-width:120px}
.data-tbl td.subj{color:var(--text-2)}

.expert-list{display:flex;flex-direction:column;gap:8px}
.expert-card{display:flex;gap:11px;align-items:flex-start;background:var(--surface-2);border:1px solid var(--border);border-inline-start:3px solid #6741d9;border-radius:12px;padding:11px 14px}
.expert-card .ex-ic{width:38px;height:38px;border-radius:10px;display:grid;place-items:center;font-size:18px;background:rgba(103,65,217,.12);flex:none}
.expert-card .ex-body{flex:1;min-width:0}
.ex-name{font-size:15px;font-weight:900;color:var(--text)}
.ex-meta{display:flex;flex-wrap:wrap;gap:4px 14px;margin-top:5px;font-size:12.5px;color:var(--text-2)}
.ex-meta b{font-family:monospace;direction:ltr;color:var(--text)}

.flow-lines{border:1px solid var(--border);border-radius:12px;background:var(--surface-2);overflow:hidden}
.fl-row{display:flex;gap:10px;padding:10px 14px;border-bottom:1px solid var(--border);font-size:14px;line-height:2}
.fl-row:last-child{border-bottom:0}
.fl-row:nth-child(even){background:var(--surface)}
.fl-no{flex:none;min-width:24px;height:22px;padding:0 4px;border-radius:7px;background:var(--kc-soft,rgba(0,0,0,.05));color:var(--kc,var(--accent));font-size:11px;font-weight:800;display:grid;place-items:center;margin-top:2px}
.fl-text{flex:1;min-width:0;color:var(--text);overflow-wrap:anywhere}
.mode-bar{display:flex;flex-wrap:wrap;gap:8px;align-items:center;background:var(--surface);border:1px solid var(--border);border-radius:12px;padding:10px 14px;margin-bottom:12px}
.mode-bar label{font-size:12.5px;font-weight:800;color:var(--text-2)}
.cal-note{display:flex;gap:8px;align-items:center;font-size:12.5px;color:var(--text-2);background:var(--surface-2);border:1px solid var(--border);border-radius:10px;padding:8px 12px;margin-bottom:12px}
</style>
</head>
<body data-theme="light">
<div class="wrap">
  <header class="appbar">
    <a class="brand" href="/">
      <span class="logo"><img src="/app-icon.png" alt="لوگو" onerror="this.parentNode.textContent='🗂️'"></span>
      <span><span class="brand-title">لیست پرونده‌ها</span><span class="brand-sub">تعداد <b id="totalCount">0</b> پرونده <span id="rangeInfo"></span></span></span>
    </a>
    <nav class="nav-pills">
      <a class="nav-pill" href="/">🏠 خانه</a>
      <a class="nav-pill active" href="/caselist">🗂️ پرونده‌ها</a>
      <a class="nav-pill" href="/enotice">📨 ابلاغ‌ها</a>
      <a class="nav-pill" href="/calendar">📅 تقویم</a>
    </nav>
    <div class="app-actions">
      <span class="mode-badge" id="modeBadgeCase">⏳ در حال بررسی…</span>
      <button class="icon-btn" type="button" id="refreshBtn">🔄 بروزرسانی</button>
      <button class="icon-btn" type="button" id="themeBtn">🌙 تم</button>
      <button class="icon-btn" type="button" onclick="openSettings()">⚙️ تنظیمات</button>
      <button class="icon-btn" type="button" onclick="openTerms(false)">📜 قوانین</button>
      <button class="icon-btn" type="button" onclick="logoutAccount(this)">↩️ خروج از حساب</button>
      <button class="icon-btn exit-btn" onclick="closeAppPage()">✖ بستن</button>
    </div>
  </header>
  <div class="status-lights" id="statusLights"><span class="slight"><i></i>در حال بررسی وضعیت...</span></div>

  <div class="mode-bar">
    <label for="modeSel">نوع پرونده:</label>
    <select class="mini" id="modeSel" title="نوع پرونده">
      <option value="active">مختومه نشده‌ها</option>
      <option value="archived">مختومه شده‌ها</option>
      <option value="both">کل پرونده‌ها</option>
    </select>
    <span class="hint" id="rangeHint"></span>
  </div>
  <div class="cal-note">ℹ️ تذکر: در صورت باز شدن جزییات هر پرونده، اطلاعات آن (وقت نظارت و وقت رسیدگی) در تقویم ثبت می‌شود.</div>

  <div class="toolbar">
    <div class="search"><span>🔎</span><input id="q" placeholder="جستجو در شماره پرونده، شماره بایگانی، شعبه یا نوع دادگاه…"></div>
    <select class="mini" id="sortSel" title="ترتیب نمایش">
      <option value="case-asc">🔢 شماره پرونده ↑</option>
      <option value="case-desc">🔢 شماره پرونده ↓</option>
      <option value="branch-asc">🏛️ نوع دادگاه ↑</option>
      <option value="branch-desc">🏛️ نوع دادگاه ↓</option>
      <option value="unit-asc">🏢 شعبه (الفبا)</option>
      <option value="unit-desc">🏢 شعبه (نزولی)</option>
      <option value="sub-asc">#️⃣ ردیف فرعی</option>
    </select>
    <select class="mini" id="branchFilter" title="فیلتر نوع دادگاه">
      <option value="">🏛️ همه دادگاه‌ها</option>
    </select>
  </div>

  <div class="legend" id="legend"></div>
  <div id="list" class="case-list"><div class="loading-card"><span class="spinner"></span>در حال دریافت لیست پرونده‌ها...</div></div>
  <div class="pager" id="pager"></div>
  <div class="empty hidden" id="empty">🔍 موردی یافت نشد.</div>
  <footer>پیگیری پرونده‌ها و ابلاغ‌ها</footer>
</div>

<div class="modal-overlay" id="modalOverlay">
  <div class="modal" role="dialog" aria-modal="true">
    <div class="modal-head">
      <div class="mh-icon">🗂️</div>
      <div class="mh-text">
        <h3 id="modalTitle">روند پرونده</h3>
        <p id="modalSubtitle">—</p>
      </div>
      <button class="mh-act hidden" id="flowNoticeBtn" onclick="openCaseNotices()" title="جستجوی ابلاغ‌های این پرونده">📨 <span>مشاهده ابلاغ‌ها</span></button>
      <button class="mh-act" id="refreshFlowBtn" onclick="forceRefresh()" title="بروزرسانی روند پرونده">
        <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"><path d="M23 4v6h-6"/><path d="M1 20v-6h6"/><path d="M3.51 9a9 9 0 0 1 14.85-3.36L23 10"/><path d="M20.49 15A9 9 0 0 1 5.64 18.36L1 14"/></svg>
        <span>بروزرسانی</span>
      </button>
      <button class="modal-close" onclick="closeModal()">✕</button>
    </div>
    <div class="modal-body" id="modalBody"><div class="loading-card"><span class="spinner"></span>در حال بارگذاری...</div></div>
  </div>
</div>

<div class="case-notice-modal-overlay hidden" id="noticeOverlay">
  <div class="case-notice-modal">
    <div class="case-notice-modal-head">
      <h3 id="noticeTitle">📨 ابلاغ‌ها</h3>
      <button class="ghost-btn hidden" id="noticeBackBtn" onclick="noticeBack()">بازگشت</button>
      <button class="ghost-btn hidden" id="casePrintBtn" onclick="casePrintNotice(false)" title="باز کردن نسخه چاپی رسمی ابلاغ">🖨️ نسخه چاپی</button>
      <button class="ghost-btn hidden" id="caseDownloadBtn" onclick="casePrintNotice(true)" title="ذخیره فایل نسخه چاپی ابلاغ">⬇️ دانلود چاپی</button>
      <button class="modal-close" onclick="closeNotices()">✕</button>
    </div>
    <div class="case-notice-modal-body" id="noticeBody"></div>
  </div>
</div>

__COMMON_UI__
<script>
__COMMON_JS__
</script>
<script>
const state={data:[],query:'',sort:'case-asc',branch:'',total:0,currentFlow:null,currentMeta:null,mode:'active',from:'',to:'',page:1,pageSize:100,totalPages:1,busy:false};
function esc(s){return String(s??'').replace(/[&<>"']/g,m=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[m]))}
function faNum(n){try{return Number(n).toLocaleString('fa-IR')}catch(e){return String(n)}}

function branchRank(d){ const r=BRANCH_ORDER.indexOf(branchInfo(d.UnitName).label); return r<0?99:r; }
function sortItems(items){
  const c=[...items];
  switch(state.sort){
    case 'branch-asc': c.sort((a,b)=>branchRank(a)-branchRank(b)||String(a.UnitName||'').localeCompare(String(b.UnitName||''),'fa')||(a.SubNo||0)-(b.SubNo||0)); break;
    case 'branch-desc': c.sort((a,b)=>branchRank(b)-branchRank(a)||String(a.UnitName||'').localeCompare(String(b.UnitName||''),'fa')); break;
    case 'case-asc': c.sort((a,b)=>String(a.CaseNo||'').localeCompare(String(b.CaseNo||''),'en')); break;
    case 'case-desc': c.sort((a,b)=>String(b.CaseNo||'').localeCompare(String(a.CaseNo||''),'en')); break;
    case 'unit-asc': c.sort((a,b)=>String(a.UnitName||'').localeCompare(String(b.UnitName||''),'fa')); break;
    case 'unit-desc': c.sort((a,b)=>String(b.UnitName||'').localeCompare(String(a.UnitName||''),'fa')); break;
    case 'sub-asc': c.sort((a,b)=>(a.SubNo||0)-(b.SubNo||0)); break;
  }
  return c;
}
const BRANCH_ORDER=['دادگاه حقوقی','دادگاه صلح','دادگاه کیفری','دادسرا','دادگاه تجدیدنظر','دیوان عدالت اداری','دیوان عالی کشور','شورای حل اختلاف','اجرای احکام مدنی','اجرای احکام کیفری','سایر مراجع'];
function faNorm(v){
  return String(v??'')
    .replace(/[يى]/g,'ی').replace(/[ك]/g,'ک')
    .replace(/[\u200c\u200d\u200e\u200f]/g,' ')
    .replace(/[۰-۹]/g,d=>String('۰۱۲۳۴۵۶۷۸۹'.indexOf(d)))
    .replace(/[٠-٩]/g,d=>String('٠١٢٣٤٥٦٧٨٩'.indexOf(d)))
    .replace(/ي/g,'ی').replace(/\s+/g,' ')
    .trim()
    .toLowerCase();
}
/* آیکون‌ها به صورت SVG هستند تا روی همه ویندوزها نمایش داده شوند */
const BR_ICON={
  hoquqi:`<svg class="br-svg" viewBox="0 0 32 32" aria-hidden="true"><path d="M7 4h12l6 6v18H7z"/><path d="M19 4v7h6M11 16h10M11 20h6"/><path d="m15 25 8-8 3 3-8 8-4 1 1-4Z"/></svg>`,
  sulh:`<svg class="br-svg" viewBox="0 0 32 32" aria-hidden="true"><path d="m4 13 5-5 6 1 2 2 2-2 6-1 5 5-4 4-4-2-4 4-3-2-2 2-5-4-4-2Z"/><path d="m9 8 4-3h6l4 3M12 17l3 3m0-5 4 4m0-6 4 3"/><path d="M16 11 13 14m3-3 3 3"/></svg>`,
  keifari:`<svg class="br-svg" viewBox="0 0 32 32" aria-hidden="true"><path d="M16 4 27 8v7c0 7-4.5 11-11 14C9.5 26 5 22 5 15V8l11-4Z"/><path d="m12 12 8 8m-2-10 3 3-7 7-3-3 7-7Z"/></svg>`,
  dadsara:`<svg class="br-svg" viewBox="0 0 32 32" aria-hidden="true"><path d="M4 13h18M6 13v12m5-12v12m5-12v5m5-5v4M4 27h16M13 6l9 5H4l9-5Z"/><circle cx="23" cy="21" r="4"/><path d="m26 24 3 3m-7-6h2m-1-1v2"/></svg>`,
  tajdid:`<svg class="br-svg" viewBox="0 0 32 32" aria-hidden="true"><path d="M16 7v17M11 25h10M8 11h16M16 7l-2-2m2 2 2-2"/><path d="m9 11-4 7h8l-4-7Zm14 0-4 7h8l-4-7ZM5 18c.7 2 6.3 2 8 0m6 0c.7 2 6.3 2 8 0"/><path d="M25 5a11 11 0 0 1 3 3m0-3v3h-3"/></svg>`,
  edalat:`<svg class="br-svg" viewBox="0 0 32 32" aria-hidden="true"><path d="M3 12h17M5 12v13m5-13v13m5-13v7m5-7v5M3 27h17M11.5 5l8.5 5h-17l8.5-5Z"/><path d="m24 14 5 2v4c0 3-2 5-5 7-3-2-5-4-5-7v-4l5-2Z"/><path d="m22 20 1.5 1.5L26.5 18"/></svg>`,
  ali:`<svg class="br-svg" viewBox="0 0 32 32" aria-hidden="true"><path d="M4 14h24M6 14v11m5-11v11m10-11v11m5-11v11M4 27h24M16 5l2 4 4 .6-3 3 .7 4.2-3.7-2-3.7 2L13 12.6l-3-3 4-.6 2-4Z"/></svg>`,
  shora:`<svg class="br-svg" viewBox="0 0 32 32" aria-hidden="true"><path d="M4 7h15a4 4 0 0 1 4 4v5a4 4 0 0 1-4 4h-7l-5 4v-4h-3a4 4 0 0 1-4-4v-5a4 4 0 0 1 4-4Z"/><path d="M17 15h8a4 4 0 0 1 4 4v4a4 4 0 0 1-4 4h-2v2l-4-3"/><path d="m8 14 3 3 5-6m6 7 2 2 3-3"/></svg>`,
  ejmad:`<svg class="br-svg" viewBox="0 0 24 24" aria-hidden="true"><path d="M6 3h9l4 4v14H6z"/><path d="M14 3v5h5"/><path d="M9 14l2.5 2.5L16 12"/></svg>`,
  ejkey:`<svg class="br-svg" viewBox="0 0 24 24" aria-hidden="true"><rect x="4" y="10" width="16" height="11" rx="2"/><path d="M8 10V7a4 4 0 0 1 8 0v3"/></svg>`,
  other:`<svg class="br-svg" viewBox="0 0 24 24" aria-hidden="true"><path d="M3 21h18"/><path d="M5 21V9l7-5 7 5v12"/><path d="M10 21v-6h4v6"/></svg>`
};
function branchInfo(unit){
  const u=faNorm(unit);
  if(/اجرای احکام کیفری|اجرای کیفری/.test(u)) return {cls:'br-ejkey',label:'اجرای احکام کیفری',icon:BR_ICON.ejkey};
  if(/اجرای احکام مدنی|اجرای حکم/.test(u)) return {cls:'br-ejmad',label:'اجرای احکام مدنی',icon:BR_ICON.ejmad};
  if(/شورای حل اختلاف/.test(u)) return {cls:'br-shora',label:'شورای حل اختلاف',icon:BR_ICON.shora};
  if(/دیوان عالی/.test(u)) return {cls:'br-ali',label:'دیوان عالی کشور',icon:BR_ICON.ali};
  if(/دیوان عدالت/.test(u)) return {cls:'br-edalat',label:'دیوان عدالت اداری',icon:BR_ICON.edalat};
  if(/تجدید نظر|تجدیدنظر/.test(u)) return {cls:'br-tajdid',label:'دادگاه تجدیدنظر',icon:BR_ICON.tajdid};
  if(/دادسرا/.test(u)) return {cls:'br-dadsara',label:'دادسرا',icon:BR_ICON.dadsara};
  if(/صلح/.test(u)) return {cls:'br-sulh',label:'دادگاه صلح',icon:BR_ICON.sulh};
  if(/کیفری|جزایی/.test(u)) return {cls:'br-keifari',label:'دادگاه کیفری',icon:BR_ICON.keifari};
  if(/حقوقی|عمومی حقوقی|civil/i.test(u)) return {cls:'br-hoquqi',label:'دادگاه حقوقی',icon:BR_ICON.hoquqi};
  if(/دادگاه|شعبه|مجتمع|محکمه/.test(u)) return {cls:'br-hoquqi',label:'دادگاه حقوقی',icon:BR_ICON.hoquqi};
  return {cls:'br-other',label:'سایر مراجع',icon:BR_ICON.other};
}
function exitAppNow(){
  try{ window.open('','_self'); window.close(); }catch(e){}
  try{ document.body.innerHTML='<div style="display:grid;place-items:center;min-height:100vh;font-family:Vazirmatn,Tahoma,sans-serif;text-align:center"><div><div style="font-size:42px">🗂️</div><p style="margin-top:8px;color:#888">برنامه بسته شد...</p></div></div>'; }catch(e){}
  fetch('/api/app/exit',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'}).catch(function(){});
  setTimeout(function(){ try{ window.open('','_self'); window.close(); }catch(e){} },150);
  setTimeout(function(){ try{ window.location.href='about:blank'; }catch(e){} },700);
}
function closeAppPage(){ exitAppNow(); }
function closeAppNotice(){ exitAppNow(); }
async function renderModeBadgeCase(){
  const el=document.getElementById('modeBadgeCase'); if(!el||!el.textContent.startsWith('⏳')) {}
  try{
    const s=await (await fetch('/api/status')).json();
    const lic=s.license||{};
    if(s.locked||lic.locked){ el.className='mode-badge locked'; el.textContent='🔒 آفلاین — قفل مهلت ۲۴ ساعته (در انتظار اتصال)؛ اطلاعات ذخیره‌شده روی کامپیوتر نشان داده می‌شود'; }
    else if(s.online){ el.className='mode-badge online'; el.textContent='🟢 آنلاین'; }
    else if(lic.valid){ el.className='mode-badge offline'; el.textContent='🟠 آفلاین — از اطلاعات ذخیره‌شده روی کامپیوتر استفاده می‌شود'; }
    else { el.className='mode-badge offline'; el.textContent='⚪ بدون لایسنس فعال'; }
  }catch(e){ if(el){ el.className='mode-badge offline'; el.textContent='🟠 آفلاین'; } }
}
function applyFilter(d){
  const bf=state.branch||'';
  if (bf && branchInfo(d.UnitName).label!==bf) return false;
  if (!state.query) return true;
  const q = faNorm(state.query);
  const hay = faNorm([d.CaseNo, d.UnitName, d.PersonPassword, d.SubNo, d.CaseArchiveNo, branchInfo(d.UnitName).label].join(' '));
  return hay.includes(q);
}
function render(){
  const items = sortItems(state.data.filter(applyFilter));
  const list = document.getElementById('list');
  const empty = document.getElementById('empty');
  document.getElementById('totalCount').textContent = faNum(state.total || state.data.length);
  renderLegend();
  if (!items.length) { list.innerHTML=''; empty.classList.remove('hidden'); return; }
  empty.classList.add('hidden');
  list.innerHTML = items.map(d=>{ const bi=branchInfo(d.UnitName); return `
    <div class="card ${bi.cls}" title="${esc(bi.label)}" onclick="openFlow('${esc(d.CaseNo)}','${esc(d.SubNo)}','${esc(d.PersonPassword)}','${esc(d.UnitName)}','${esc(d.CaseArchiveNo||'')}')">
      <div class="ic" title="${esc(bi.label)}">${bi.icon}</div>
      <div class="info">
        <div class="row1">
          <span class="case-no">${esc(d.CaseNo||'—')}</span>
          <span class="sub">ردیف ${esc(d.SubNo??'—')}</span>
          ${d.CaseArchiveNo?`<span class="sub">بایگانی ${esc(d.CaseArchiveNo)}</span>`:''}
        </div>
        <div class="unit">${esc(d.UnitName||'—')}</div>
        <div class="branch-mark"><span class="bm-dot"></span><span class="bm-ic">${bi.icon}</span><span>${esc(bi.label)}</span></div>
        <div class="row2">${d.CreateDateTime?`<span>📅 ${esc(d.CreateDateTime)}</span>`:''}</div>
      </div>
      <button class="ghost-btn primary" onclick="event.stopPropagation();openFlow('${esc(d.CaseNo)}','${esc(d.SubNo)}','${esc(d.PersonPassword)}','${esc(d.UnitName)}','${esc(d.CaseArchiveNo||'')}')">📋 روند</button>
    </div>`; }).join('');
}
function renderLegend(){
  const counts={};
  state.data.forEach(d=>{ const l=branchInfo(d.UnitName).label; counts[l]=(counts[l]||0)+1; });
  const order=BRANCH_ORDER.filter(l=>counts[l]);
  const el=document.getElementById('legend'); if(!el) return;
  const sel=document.getElementById('branchFilter');
  if(sel){
    const keep=state.branch||'';
    sel.innerHTML='<option value="">🏛️ همه دادگاه‌ها ('+faNum(state.data.length)+')</option>'+
      order.map(l=>`<option value="${esc(l)}">${esc(l)} (${faNum(counts[l])})</option>`).join('');
    sel.value=keep;
  }
  const COLORS={ 'دادگاه حقوقی':'#4c6ef5','دادگاه صلح':'#0ca678','دادگاه کیفری':'#e03131','دادسرا':'#f08c00','دادگاه تجدیدنظر':'#7950f2','دیوان عدالت اداری':'#0c8599','دیوان عالی کشور':'#a61e4d','شورای حل اختلاف':'#2f9e44','اجرای احکام مدنی':'#868e96','اجرای احکام کیفری':'#343a40','سایر مراجع':'#adb5bd' };
  el.innerHTML=order.map(l=>`<span><i style="background:${COLORS[l]||'#adb5bd'}"></i>${esc(l)} <b style="color:var(--text)">${faNum(counts[l])}</b></span>`).join('');
}
function relatedCases(meta){
  if(!meta||!meta.caseNo) return [];
  const cn=faNorm(meta.caseNo).replace(/\s+/g,'');
  const seen={};
  return state.data.filter(d=>{
    if(faNorm(d.CaseNo).replace(/\s+/g,'')!==cn) return false;
    const same = faNorm(d.UnitName)===faNorm(meta.unitName) && String(d.SubNo??'')===String(meta.subNo??'');
    if(same) return false;
    const k=[faNorm(d.UnitName),d.SubNo,d.CaseArchiveNo].join('|');
    if(seen[k]) return false; seen[k]=1; return true;
  });
}
function relatedHtml(){
  const arr=relatedCases(state.currentMeta);
  if(!arr.length) return '';
  return `<div class="related-box">
    <div class="rb-title">🔗 همین شماره پرونده در شعبه‌های دیگر <span class="cnt">${faNum(arr.length)}</span>
      <span style="font-size:11.5px;font-weight:600;color:var(--text-2)">برای دیدن جزییات، روی هر مورد کلیک کنید</span></div>
    <div class="rb-list">${arr.map(d=>{ const bi=branchInfo(d.UnitName); return `
      <button type="button" class="rb-item" data-cn="${esc(d.CaseNo||'')}" data-sub="${esc(d.SubNo??'')}" data-pw="${esc(d.PersonPassword||'')}" data-un="${esc(d.UnitName||'')}" data-ar="${esc(d.CaseArchiveNo||'')}">
        <span class="rbi-ic">${bi.icon}</span>
        <span class="rbi-body">
          <span class="rbi-u">${esc(d.UnitName||'—')}</span>
          <span class="rbi-m"><span>ردیف <b>${esc(d.SubNo??'—')}</b></span>${d.CaseArchiveNo?`<span>بایگانی <b>${esc(d.CaseArchiveNo)}</b></span>`:''}<span>${esc(bi.label)}</span></span>
        </span>
      </button>`; }).join('')}</div>
  </div>`;
}
function setFlowBody(html){
  const body=document.getElementById('modalBody');
  body.innerHTML = relatedHtml() + html;
  body.querySelectorAll('.rb-item').forEach(btn=>{
    btn.onclick=()=>openFlow(btn.dataset.cn, btn.dataset.sub, btn.dataset.pw, btn.dataset.un, btn.dataset.ar);
  });
}
function openModal(){document.getElementById('modalOverlay').classList.add('show');document.body.style.overflow='hidden'}
function closeModal(){document.getElementById('modalOverlay').classList.remove('show');document.body.style.overflow=''}
document.getElementById('modalOverlay').addEventListener('click',e=>{if(e.target.id==='modalOverlay')closeModal()});
document.addEventListener('keydown',e=>{if(e.key==='Escape'){closeNotices();closeModal()}});

/* ---------- E-Notice (سامانه ابلاغ) ---------- */
const NOTICES={items:[],count:0,newCount:0,byId:{},on:false,wanted:false,busy:false,
               lastList:null,backLabel:'ابلاغ‌ها'};
function nBadge(n){
  const b=document.getElementById('noticeBadge');
  if(!b) return;
  b.textContent=faNum(n||0);
  b.classList.toggle('hidden', !n);
}
function noticeIndex(){
  NOTICES.byId={};
  NOTICES.items.forEach(d=>{ NOTICES.byId[d.object_id]=d; });
}
async function refreshNotices(force){
  if(NOTICES.busy) return;
  NOTICES.busy=true;
  try{
    const r=await fetch('/api/enotice/list'+(force?'?force=1':''));
    const d=await r.json();
    if(d.ok){
      NOTICES.items=d.items||[]; NOTICES.count=d.count||0;
      NOTICES.newCount=d.new_count||0;
      noticeIndex(); nBadge(NOTICES.newCount); NOTICES.on=true;
      document.getElementById('noticesBtn')?.classList.remove('hidden');
    } else {
      NOTICES.error=d.error||'خطا';
    }
  }catch(e){ NOTICES.error=String(e); }
  NOTICES.busy=false;
}
function noticeHtml(raw){
  try{
    const doc=new DOMParser().parseFromString(String(raw||''),'text/html');
    doc.querySelectorAll('script,style,link,meta,title,noscript').forEach(el=>el.remove());
    const baseUrl='https://eblagh1.adliran.ir/';
    doc.querySelectorAll('img[src],a[href]').forEach(el=>{
      const isImg=el.tagName.toLowerCase()==='img';
      const attr=isImg?'src':'href';
      const v=(el.getAttribute(attr)||'').trim();
      if(v && !/^(https?:|data:|mailto:|tel:|#)/i.test(v)){
        el.setAttribute(attr, v.charAt(0)==='/' ? baseUrl+v.slice(1) : baseUrl+v);
      }
    });
    doc.querySelectorAll('*').forEach(el=>{
      el.removeAttribute('dir'); el.removeAttribute('align');
      const st=el.getAttribute('style');
      if(st){
        const s2=st.replace(/(^|;)\s*(direction|text-align)\s*:[^;]*/gi,'$1').trim();
        if(s2) el.setAttribute('style',s2); else el.removeAttribute('style');
      }
    });
    return doc.body.innerHTML||esc(raw||'');
  }catch(e){ return esc(raw||''); }
}
function noticeRow(d,showCase){
  return `<div class="nrow${d.is_new?' is-new':''}" onclick="showNotice(${Number(d.object_id)||0})">
    <div class="nrow-main">
      <div class="nrow-t">${d.is_new?'<span class="new-tag">جدید</span>':''}${esc(d.subject||'ابلاغیه')}</div>
      <div class="nrow-s">
        ${showCase&&d.case_no?`<span dir="ltr">کلاسه ${esc(d.case_no)}</span>`:''}
        ${d.unit?`<span>${esc(d.unit)}</span>`:''}
      </div>
    </div>
    <div class="nrow-d">${esc(d.web_date||d.issue_date||'')}</div>
  </div>`;
}
function renderNoticeList(items,title,showCase,back,range){
  NOTICES.lastList={items,title,showCase,back:!!back,range:range||null};
  NOTICES.byId={};
  items.forEach(d=>{ NOTICES.byId[d.object_id]=d; });
  document.getElementById('noticeTitle').textContent=title;
  document.getElementById('noticeBackBtn').classList.toggle('hidden', !back);
  const body=document.getElementById('noticeBody');
  if(!items.length){ body.innerHTML='<div class="nempty">ابلاغیه‌ای پیدا نشد.</div>'; showNotices(); return; }
  let html='<div class="nv-meta">';
  html+='<span>📄 '+faNum(items.length)+' ابلاغ</span>';
  const nNew=items.filter(x=>x.is_new).length;
  if(nNew) html+='<span style="color:var(--red);font-weight:800">🔴 '+faNum(nNew)+' ابلاغ جدید</span>';
  if(range&&range.from) html+='<span>بازه جستجو: '+esc(range.from)+' تا '+esc(range.to||'')+'</span>';
  html+='</div>';
  html+=items.map(d=>noticeRow(d,showCase)).join('');
  body.innerHTML=html;
  showNotices();
}
async function markNoticesSeen(items){
  const ids=(items||[]).filter(x=>x&&x.is_new).map(x=>x.object_id);
  if(!ids.length) return;
  (items||[]).forEach(x=>{ if(x) x.is_new=false; });
  try{
    await fetch('/api/enotice/seen',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({ids})});
  }catch(e){}
  NOTICES.newCount=0; nBadge(0);
}
function fmtDT(v){
  const s=String(v||'').trim();
  if(!s) return '';
  const m=s.match(/^(\d{4}\/\d{1,2}\/\d{1,2})[\-T ](\d{1,2}:\d{2})/);
  if(m) return m[1]+' · '+m[2];
  return s;
}
function noticeInfo(n){
  const rows=[
    ['شماره ابلاغ', n.doc_no, 'id w2 hi', '🔢'],
    ['کلاسه پرونده', n.case_no, 'id w2 hi', '🗂️'],
    ['نوع سند', n.doc_type, 'type w1', '📄'],
    ['موضوع ابلاغ', n.subject, 'subj w3', '📨'],
    ['تعداد بازدید', n.views?faNum(n.views)+' بار':'—', 'view w1', '👁️'],
    ['تاریخ صدور', fmtDT(n.issue_date), 'date w1', '📅'],
    ['زمان درج در سامانه', fmtDT(n.web_date), 'date w1', '🕒'],
    ['زمان اولین مشاهده', fmtDT(n.first_view)||'هنوز مشاهده نشده', 'date w2', '👁️'],
    ['شعبه صادرکننده', n.unit, 'unit w2', '🏛️'],
    ['اداره کل صادرکننده', n.head_unit, 'unit w2', '🏢']
  ].filter(r=>r[1]);
  return '<div class="ninf">'+rows.map(r=>{
    const ltr=/^[\dA-Za-z]/.test(String(r[1]));
    return `<div class="ninf-c ${r[2]||''}"><span class="k"><i>${r[3]||''}</i>${esc(r[0])}</span><span class="v${ltr?' ltr':''}">${esc(r[1])}</span></div>`;
  }).join('')+'</div>';
}
async function openNotices(){
  renderNoticeList(NOTICES.items.slice(),'📨 ابلاغ‌های من',true,false);
  await refreshNotices(true);
  if(document.getElementById('noticeTitle').textContent.indexOf('ابلاغ‌های من')>=0)
    renderNoticeList(NOTICES.items.slice(),'📨 ابلاغ‌های من',true,false);
}
async function openCaseNotices(){
  const meta=state.currentMeta||{};
  const caseNo=meta.caseNo||'';
  document.getElementById('noticeTitle').textContent='📨 ابلاغ‌های پرونده '+caseNo;
  document.getElementById('noticeBody').innerHTML='<div class="loading-card"><span class="spinner"></span>در حال جستجوی ابلاغ‌های پرونده...</div>';
  document.getElementById('noticeBackBtn').classList.add('hidden');
  showNotices();
  try{
    const r=await fetch('/api/enotice/case?case_no='+encodeURIComponent(caseNo));
    const d=await r.json();
    if(!d.ok){ document.getElementById('noticeBody').innerHTML=`<div class="err-box">❌ ${esc(d.error||'خطا')}</div>`; return; }
    if(d.ok && d.note && document.getElementById('noticeBody')){
      // یادداشت آفلاین کنار فهرست نشان داده می‌شود
      window.__caseNoticeNote=d.note;
    } else { window.__caseNoticeNote=''; }
    const items=(d.items||[]).map(x=>Object.assign({},x,{is_new:false}));
    renderNoticeList(items,'📨 ابلاغ‌های پرونده '+caseNo,false,false,d.range);
    if(window.__caseNoticeNote){
      const note=document.createElement('div'); note.className='note-box'; note.textContent='ℹ️ '+window.__caseNoticeNote;
      document.getElementById('noticeBody').insertBefore(note, document.getElementById('noticeBody').firstChild);
    }
  }catch(e){ document.getElementById('noticeBody').innerHTML=`<div class="err-box">❌ ${esc(String(e))}</div>`; }
}
function showNotices(){document.getElementById('noticeOverlay').classList.remove('hidden');document.body.style.overflow='hidden'}
function closeNotices(){document.getElementById('noticeOverlay').classList.add('hidden');document.body.style.overflow=''}
function noticeBack(){
  const l=NOTICES.lastList;
  if(l) renderNoticeList(l.items,l.title,l.showCase,l.back,l.range);
}
const CASE_ATT={items:[],data:{},current:null};
function casePrintNotice(dl){
  const c=CASE_ATT.current;
  if(!c){ alert('اول یک ابلاغ را باز کنید.'); return; }
  const p=new URLSearchParams({object_id:c.object_id,doc_id:c.doc_id||'',signed:c.signed||''});
  if(dl) p.set('download','1');
  window.open('/api/enotice/print?'+p.toString(),'_blank');
}
async function caseFetchAtt(i){
  const r=await fetch('/api/enotice/attachment',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({attachment:CASE_ATT.items[i]})});
  const d=await r.json();
  if(!d.ok) throw new Error(d.error||'پیوست دریافت نشد.');
  return d;
}
async function caseOpenAtt(i){
  const box=document.getElementById('caseAtt'+i);
  if(!box) return;
  box.innerHTML='<div class="att-loading"><span class="spinner"></span>در حال دریافت پیوست...</div>';
  try{
    const d=await caseFetchAtt(i);
    const type=String(d.type||'html').toLowerCase();
    const title=String((CASE_ATT.items[i]||{}).title||d.title||'پیوست');
    const badge=type==='pdf'?'PDF':(type==='jpg'?'تصویر':(type==='html'?'متن HTML':'فایل'));
    let inner='';
    if(type==='pdf') inner='<iframe class="att-frame" title="'+esc(title)+'" src="data:application/pdf;base64,'+d.data+'"></iframe>';
    else if(type==='jpg') inner='<img class="att-img" src="data:image/png;base64,'+d.data+'" alt="'+esc(title)+'">';
    else inner='<div class="att-html">'+noticeHtml(d.data)+'</div>';
    box.innerHTML='<div class="att-panel"><div class="att-toolbar"><span class="att-type">'+badge+'</span><span class="grow">'+esc(title)+'</span><button class="ghost-btn" type="button" onclick="caseDownloadAtt('+i+')">⬇️ دانلود</button></div><div class="att-paper'+(type==='html'?' att-html':'')+'">'+inner+'</div></div>';
  }catch(e){ box.innerHTML='<div class="err-box">❌ '+esc(String(e.message||e))+'</div>'; }
}
async function caseDownloadAtt(i){
  try{
    const d=await caseFetchAtt(i);
    let href,ext;
    if(d.type==='pdf'){ href='data:application/pdf;base64,'+d.data; ext='pdf'; }
    else if(d.type==='jpg'){ href='data:image/png;base64,'+d.data; ext='png'; }
    else { href='data:text/html;charset=utf-8,'+encodeURIComponent(d.data); ext='html'; }
    const name=String(CASE_ATT.items[i].title||'attachment').replace(/\.(pdf|html?)$/i,'').replace(/[\\/:*?"<>|]/g,' ').trim()+'.'+ext;
    const a=document.createElement('a'); a.href=href; a.download=name;
    document.body.appendChild(a); a.click(); a.remove();
  }catch(e){ alert(String(e.message||e)); }
}
async function showNotice(objectId){
  const d=NOTICES.byId[objectId];
  if(!d) return;
  const body=document.getElementById('noticeBody');
  const back=NOTICES.lastList;
  body.innerHTML='<div class="loading-card"><span class="spinner"></span>در حال دریافت متن ابلاغ...</div>';
  document.getElementById('noticeBackBtn').classList.remove('hidden');
  try{
    const r=await fetch('/api/enotice/open',{method:'POST',headers:{'Content-Type':'application/json'},
      body:JSON.stringify({object_id:d.object_id,doc_id:d.doc_id,signed:d.signed})});
    const j=await r.json();
    if(!j.ok){ body.innerHTML=`<div class="err-box">❌ ${esc(j.error||'خطا')}</div>`; return; }
    const n=j.notice||{};
    CASE_ATT.current={object_id:d.object_id,doc_id:d.doc_id,signed:d.signed};
    document.getElementById('casePrintBtn')?.classList.remove('hidden');
    document.getElementById('caseDownloadBtn')?.classList.remove('hidden');
    document.getElementById('noticeTitle').textContent=n.subject||'ابلاغیه';
    CASE_ATT.items=n.attachment_items||[]; CASE_ATT.data={};
    let attHtml='';
    if(CASE_ATT.items.length){
      attHtml='<div class="att-list"><h4>📎 پیوست‌ها ('+faNum(CASE_ATT.items.length)+')</h4>';
      CASE_ATT.items.forEach((a,i)=>{
        attHtml+=`<div class="att-row"><span class="t">${esc(a.title||'پیوست')}</span>
          <span class="hint">📎 پیوست</span>
          <button class="ghost-btn" onclick="caseOpenAtt(${i})">👁️ مشاهده</button>
          <button class="ghost-btn" onclick="caseDownloadAtt(${i})">⬇️ دانلود</button>
        </div><div id="caseAtt${i}"></div>`;
      });
      attHtml+='</div>';
    }
    body.innerHTML=(j.message?'<div class="note-box">ℹ️ '+esc(j.message)+'</div>':'')+noticeInfo(n)+`<div class="case-notice-text">${noticeHtml(n.html)}</div>`+attHtml;
    await refreshNotices(true);
    if(back) NOTICES.lastList=back;
  }catch(e){ body.innerHTML=`<div class="err-box">❌ ${esc(String(e))}</div>`; }
}
async function initNotices(){
  try{
    const s=await (await fetch('/api/status')).json();
    const want=!!(s.targets&&s.targets.enotice);
    NOTICES.wanted=want;
    if(!want) return;
    document.getElementById('noticesBtn')?.classList.remove('hidden');
    if(s.connected&&s.connected.enotice&&s.connected.enotice.ok) NOTICES.on=true;
    if(NOTICES.on) refreshNotices(true);
  }catch(e){}
}
initNotices();
renderModeBadgeCase();
setInterval(renderModeBadgeCase, 60000);
async function updateFlowNoticeBtn(){
  const btn=document.getElementById('flowNoticeBtn'); if(!btn) return;
  try{
    const s=await (await fetch('/api/status')).json();
    if(s.connected&&s.connected.enotice&&s.connected.enotice.ok) NOTICES.on=true;
  }catch(e){}
  btn.classList.toggle('hidden', !NOTICES.on);
}

/* ---------- Case flow: structured timeline ---------- */
function jalaliTodayString(){
  const d=new Date(); let gy=d.getFullYear(), gm=d.getMonth()+1, gd=d.getDate();
  const leap=((gy%4===0&&gy%100!==0)||gy%400===0);
  gy-=1600; gm-=1; gd-=1;
  const gdm=[0,31,59,90,120,151,181,212,243,273,304,334];
  let gDayNo=365*gy+Math.floor((gy+3)/4)-Math.floor((gy+99)/100)+Math.floor((gy+399)/400)+gdm[gm]+gd;
  if(gm>1&&leap) gDayNo++;
  let jDayNo=gDayNo-79, jNp=Math.floor(jDayNo/12053); jDayNo%=12053;
  let jy=979+33*jNp+4*Math.floor(jDayNo/1461); jDayNo%=1461;
  if(jDayNo>=366){jy+=Math.floor((jDayNo-1)/365);jDayNo=(jDayNo-1)%365;}
  const jm=jDayNo<186?1+Math.floor(jDayNo/31):7+Math.floor((jDayNo-186)/30);
  const jd=1+(jDayNo<186?jDayNo%31:(jDayNo-186)%30);
  const p2=n=>String(n).padStart(2,'0');
  return jy+'/'+p2(jm)+'/'+p2(jd);
}
/* Rough fallback only. The server sends exact day counts (days_ago). */
function parsePersianToDate(s){
  const m=String(s||'').match(/^(\d{4})\/(\d{2})\/(\d{2})$/);
  if(!m) return null;
  const d=new Date(Number(m[1])+621, Number(m[2])-1, Number(m[3]));
  return isNaN(d.getTime())?null:d;
}
function roughDaysPast(dateStr){
  const d=parsePersianToDate(dateStr);
  if(!d) return null;
  const t=new Date(); t.setHours(0,0,0,0);
  return -Math.round((d.getTime()-t.getTime())/86400000);
}
/* back: days in the past (positive = past, negative = future, 0 = today) */
function ageFromDays(back){
  if(back===null||back===undefined) return '';
  if(back===0) return 'همین امروز';
  if(back===1) return 'دیروز';
  if(back>1&&back<31) return faNum(back)+' روز پیش';
  const months=Math.max(1,Math.round(Math.abs(back)/30.44));
  const y=Math.floor(months/12), rem=months%12;
  const span=faNum(y)+' سال'+(rem?' و '+faNum(rem)+' ماه':'');
  if(months<12) return back>0?faNum(months)+' ماه پیش':faNum(months)+' ماه آینده';
  return back>0?span+' پیش':'در '+span+' آینده';
}
function daysPastOf(dateStr, known){
  if(known!==undefined&&known!==null) return known;
  return roughDaysPast(dateStr);
}
function jalaliAge(dateStr, known){return ageFromDays(daysPastOf(dateStr, known))}
function ageText(sec){
  if(sec==null) return '';
  if(sec<60) return 'چند لحظه پیش';
  if(sec<3600) return Math.floor(sec/60)+' دقیقه پیش';
  if(sec<86400) return Math.floor(sec/3600)+' ساعت پیش';
  return Math.floor(sec/86400)+' روز پیش';
}
function flowKindClass(kind){return 'kind-'+String(kind||'other')}
function renderFlowEmpty(text,hero){
  return normalizeFa(hero+`
    <div class="detail-section">
      <div class="detail-section-title">📝 روند پرونده</div>
      <div class="detail-text">${esc(text||'متن روند خالی است.')}</div>
    </div>`);
}
function futureCard(kind,title,ev,emptyHint){
  const has=!!(ev&&ev.date);
  const bits=[];
  if(has){
    if(ev.time) bits.push('ساعت '+esc(ev.time));
    const d=ev.days_ago;
    if(d!==null&&d!==undefined) bits.push(d===0?'همین امروز':(d<0?faNum(Math.abs(d))+' روز آینده':faNum(d)+' روز پیش'));
  }
  const hint=has?(bits.join(' · ')||emptyHint):emptyHint;
  return `<div class="fstat ${kind}${has?' is-warn':''}">
    <div class="fs-k">${title}</div>
    <div class="fs-v" dir="ltr">${has?esc(ev.date):'—'}</div>
    <div class="fs-h">${esc(hint)}</div>
  </div>`;
}
function renderFlow(payload){
  const st=payload.structured||null;
  const text=payload.text||'';

  const ci=(st&&st.case)||{};
  const unitName=ci.unit_name||payload.unit_name||'شعبه نامشخص';
  const caseNo=ci.case_no||payload.case_no||'';
  const subNo=ci.sub_no||payload.sub_no||'';
  const archiveNo=ci.archive_no||payload.archive_no||'';

  const hero=`
    <div class="case-card ${branchInfo(unitName).cls}">
      <div class="cc-unit"><span class="cc-ic">${branchInfo(unitName).icon}</span> ${esc(unitName)}</div>
      <div class="cc-grid">
        <div class="cc-cell"><span class="cc-k">شماره پرونده (کلاسه)</span><span class="cc-v" dir="ltr">${esc(caseNo||'—')}</span></div>
        <div class="cc-cell"><span class="cc-k">شماره بایگانی شعبه</span><span class="cc-v" dir="ltr">${esc(archiveNo||'—')}</span></div>
        <div class="cc-cell"><span class="cc-k">ردیف فرعی</span><span class="cc-v">${esc(subNo||'—')}</span></div>
      </div>
    </div>`;

  if(!st||!st.items||!st.items.length){
    return renderFlowEmpty(text,hero);
  }

  const items=st.items;
  const header=st.header||{};
  const lastDate=header.last_change_date||(st.latest&&st.latest.date)||'';
  const lastTime=header.last_change_time||'';
  const lastAge=jalaliAge(lastDate,header.last_change_days_ago);

  const stats=`
    <div class="flow-stats">
      <div class="fstat kind-register">
        <div class="fs-k">⏱ آخرین تغییر</div>
        <div class="fs-v" dir="ltr">${esc(lastDate||'—')}</div>
        <div class="fs-h">${lastTime?('ساعت '+esc(lastTime)+' · '):''}${esc(lastAge||'زمان ثبت نشده')}</div>
      </div>
      ${futureCard('kind-supervision','📅 وقت نظارت آینده',st.supervision,'وقت نظارت در آینده ثبت نشده است')}
      ${futureCard('kind-hearing','⚖️ وقت رسیدگی آینده',st.hearing,'وقت رسیدگی در آینده ثبت نشده است')}
    </div>`;

  const briefs=st.briefs||[];
  const briefsHtml=briefs.length?`
    <div class="detail-section">
      <div class="detail-section-title">📬 لایحه‌های پرونده <span class="cnt">${faNum(briefs.length)}</span></div>
      <div class="tbl-wrap">
        <table class="data-tbl">
          <thead><tr><th>#</th><th>شماره لایحه</th><th>تاریخ</th><th>ارسال‌کننده</th><th>موضوع</th></tr></thead>
          <tbody>
            ${briefs.map((b,i)=>`<tr>
              <td>${faNum(i+1)}</td>
              <td class="mono" dir="ltr">${esc(b.no)}</td>
              <td class="mono" dir="ltr">${esc(b.date)}</td>
              <td class="who">${esc(b.sender||'—')}</td>
              <td class="subj">${esc(b.subject||'—')}</td>
            </tr>`).join('')}
          </tbody>
        </table>
      </div>
    </div>`:'';

  const experts=st.experts||[];
  const expertsHtml=experts.length?`
    <div class="detail-section">
      <div class="detail-section-title">🧑‍⚖️ کارشناس پرونده <span class="cnt">${faNum(experts.length)}</span></div>
      <div class="expert-list">
        ${experts.map(e=>`<div class="expert-card">
          <div class="ex-ic">🧑‍⚖️</div>
          <div class="ex-body">
            <div class="ex-name">${esc(e.name||'نام کارشناس ثبت نشده')}</div>
            <div class="ex-meta">
              <span>📅 تاریخ انتخاب: <b dir="ltr">${esc(e.date||'—')}</b></span>
              ${e.fee?`<span>💰 حق‌الزحمه: <b dir="ltr">${esc(e.fee)}</b> ریال</span>`:''}
              ${e.deadline?`<span>⏳ مهلت نظر: <b>${esc(e.deadline)}</b> روز</span>`:''}
              ${e.no?`<span>🔢 شماره قرار: <b dir="ltr">${esc(e.no)}</b></span>`:''}
            </div>
          </div>
        </div>`).join('')}
      </div>
    </div>`:'';

  const linesHtml=`
    <div class="detail-section">
      <div class="detail-section-title">📄 روند پرونده <span class="cnt">${faNum(items.length)} مورد</span></div>
      <div class="flow-lines">
        ${items.map(it=>`<div class="fl-row ${flowKindClass(it.kind)}">
          <span class="fl-no">${faNum(it.no)}</span>
          <span class="fl-text">${esc(it.text)}</span>
        </div>`).join('')}
      </div>
    </div>`;

  return normalizeFa(hero+stats+briefsHtml+expertsHtml+linesHtml);
}

function setFlowSubtitle(data){
  const el=document.getElementById('modalSubtitle');
  if(!el) return;
  const ci=(data.structured&&data.structured.case)||{};
  const meta=state.currentMeta||{};
  const caseNo=ci.case_no||data.case_no||meta.caseNo||'';
  const subNo=ci.sub_no||data.sub_no||meta.subNo||'—';
  const sub=(caseNo?caseNo+' ':'')+'(ردیف '+subNo+')';
  const bits=[];
  if(data.saved_at_str) bits.push('آخرین دریافت: '+data.saved_at_str);
  if(data.age_seconds!=null) bits.push(ageText(data.age_seconds)+' دریافت شده');
  el.textContent=bits.length?sub+' · '+bits.join(' · '):sub;
}
function normalizeFa(value){return String(value??'').replace(/[يى]/g,'ی').replace(/ك/g,'ک');}
async function fetchFlow(caseNo, subNo, pwd, unitName, archiveNo, force){
  const url = `/api/case_flow?case_no=${encodeURIComponent(caseNo)}&sub_no=${encodeURIComponent(subNo)}&person_password=${encodeURIComponent(pwd)}&unit_name=${encodeURIComponent(unitName||'')}&archive_no=${encodeURIComponent(archiveNo||'')}${force?'&force=1':''}`;
  const r = await fetch(url);
  return await r.json();
}

async function openFlow(caseNo, subNo, personPassword, unitName, archiveNo){
  const bi=branchInfo(unitName);
  const head=document.querySelector('.modal-head');
  if(head){ head.className='modal-head '+(bi.cls==='br-other'?'':bi.cls); head.title=bi.label; }
  const icon=document.querySelector('.modal-head .mh-icon');
  if(icon) icon.innerHTML=bi.icon;
  document.getElementById('modalTitle').textContent = unitName || 'روند پرونده';
  document.getElementById('modalSubtitle').textContent = caseNo + ' (ردیف ' + (subNo||'—') + ')';
  document.getElementById('modalBody').innerHTML = '<div class="loading-card"><span class="spinner"></span>در حال دریافت روند...</div>';
  state.currentMeta = { caseNo, subNo, personPassword, unitName, archiveNo };
  updateFlowNoticeBtn();
  openModal();
  try {
    const data = await fetchFlow(caseNo, subNo, personPassword, unitName, archiveNo, false);
    if (!data.ok) { setFlowBody(`<div class="err-box">❌ ${esc(data.error||'خطا')}</div>`); return; }
    if (data.age_seconds > 60*60) {
      const fresh = await fetchFlow(caseNo, subNo, personPassword, unitName, archiveNo, true);
      if (fresh.ok) {
        state.currentFlow = fresh;
        setFlowBody(renderFlow(fresh));
        setFlowSubtitle(fresh);
        return;
      }
    }
    state.currentFlow = data;
    setFlowBody(renderFlow(data));
    setFlowSubtitle(data);
  } catch(e) {
    document.getElementById('modalBody').innerHTML = `<div class="err-box">❌ خطا: ${esc(String(e))}</div>`;
  }
}

async function forceRefresh(){
  const m = state.currentMeta;
  if (!m) return;
  const btn = document.getElementById('refreshFlowBtn');
  if (btn && btn.disabled) return;
  const label = btn ? btn.querySelector('span') : null;
  const oldLabel = label ? label.textContent : '';
  if (btn) {
    btn.disabled = true;
    btn.classList.add('spinning');
    btn.setAttribute('aria-busy', 'true');
  }
  if (label) label.textContent = 'در حال بروزرسانی...';
  try {
    const data = await fetchFlow(m.caseNo, m.subNo, m.personPassword, m.unitName, m.archiveNo, true);
    if (!data.ok) { setFlowBody(`<div class="err-box">❌ ${esc(data.error||'خطا')}</div>`); return; }
    state.currentFlow = data;
    setFlowBody(renderFlow(data));
    setFlowSubtitle(data);
  } catch(e) {
    document.getElementById('modalBody').innerHTML = `<div class="err-box">❌ خطا: ${esc(String(e))}</div>`;
  } finally {
    if (btn) {
      btn.disabled = false;
      btn.classList.remove('spinning');
      btn.removeAttribute('aria-busy');
    }
    if (label) label.textContent = oldLabel || 'بروزرسانی';
  }
}

document.getElementById('q').addEventListener('input',e=>{state.query=e.target.value.trim();render()});
document.getElementById('sortSel').onchange=e=>{state.sort=e.target.value;render()};
document.getElementById('branchFilter').onchange=e=>{state.branch=e.target.value;render()};
function applyRecords(d){
  state.data=d.records||[];
  state.total=d.total||state.data.length;
  state.mode=d.mode||state.mode||'active';
  state.from=d.from||state.from||'';
  state.to=d.to||state.to||'';
  state.page=d.page_number||1;
  state.pageSize=d.page_size||state.pageSize||100;
  state.totalPages=d.total_pages||1;
  const ms=document.getElementById('modeSel'); if(ms) ms.value=state.mode;
  const rh=document.getElementById('rangeHint');
  if(rh) rh.textContent=(state.from&&state.to)?('بازه: '+state.from+' تا '+state.to):'';
  render(); renderPager();
}
async function fetchRecords(){ const r=await fetch('/api/caselist/records'); return await r.json(); }
function renderPager(){
  const el=document.getElementById('pager'); if(!el) return;
  const tp=Math.max(1,state.totalPages||1), p=state.page||1;
  if(!state.data.length){ el.innerHTML=''; return; }
  el.innerHTML = `<button type="button" ${p<=1?'disabled':''} onclick="fetchCases(${p-1}, state.mode)">‹ صفحه قبل</button>
    <span class="pg-info">صفحه ${faNum(p)} از ${faNum(tp)} · ${faNum(state.total||state.data.length)} پرونده</span>
    <button type="button" ${p>=tp?'disabled':''} onclick="fetchCases(${p+1}, state.mode)">صفحه بعد ›</button>`;
}
async function fetchCases(page, mode, silent){
  if(state.busy) return;
  state.busy=true;
  const listEl=document.getElementById('list');
  if(listEl) listEl.innerHTML='<div class="loading-card"><span class="spinner"></span>در حال دریافت لیست پرونده‌ها...</div>';
  if(!silent) busyShow('در حال دریافت لیست پرونده‌ها...', 'صفحه ' + (page||1));
  try{
    if(!state.from || !state.to){
      try{ const s=await fetch('/api/status').then(x=>x.json()); const df=s.defaults||{}; state.from=state.from||df.cl_from||''; state.to=state.to||df.cl_to||''; }catch(e){}
    }
    const r=await fetch('/api/caselist/fetch',{method:'POST',headers:{'Content-Type':'application/json'},
      body:JSON.stringify({from:state.from,to:state.to,mode:mode||state.mode,page_size:state.pageSize||100,page_number:page||1})});
    const d=await r.json();
    if(!d.ok){ if(listEl) listEl.innerHTML='<div class="err-box">❌ '+esc(d.error||'خطا')+'</div>'; state.data=[]; renderPager(); return; }
    applyRecords(await fetchRecords());
    if(window.cRefreshStatusLights) cRefreshStatusLights();
  }catch(e){
    if(listEl) listEl.innerHTML='<div class="err-box">❌ دریافت لیست پرونده‌ها ممکن نشد.</div>';
  }finally{ state.busy=false; busyHide(); }
}
document.getElementById('modeSel').addEventListener('change',e=>{ fetchCases(1,e.target.value); });
document.getElementById('refreshBtn').onclick=async()=>{
  const btn=document.getElementById('refreshBtn');
  if(btn && btn.disabled) return;
  const original=btn ? btn.textContent : '';
  if(btn){ btn.disabled=true; btn.textContent='⏳ در حال بروزرسانی...'; }
  busyShow('در حال بروزرسانی لیست پرونده‌ها...', 'دریافت دوباره از سامانه یا اطلاعات ذخیره‌شده');
  try { if(state.from&&state.to) await fetchCases(state.page||1,state.mode,true); else await load(); } finally { busyHide(); if(btn){ btn.disabled=false; btn.textContent=original || '🔄 بروزرسانی'; } }
};
document.getElementById('themeBtn').onclick=()=>{const c=document.body.dataset.theme;const n=c==='dark'?'light':'dark';document.body.dataset.theme=n;document.getElementById('themeBtn').textContent=n==='dark'?'🌙 تم':'☀️ تم';try{localStorage.setItem('eblagh-theme',n)}catch(e){}};
try{const s=localStorage.getItem('eblagh-theme');if(s){document.body.dataset.theme=s;document.getElementById('themeBtn').textContent=s==='dark'?'🌙 تم':'☀️ تم'}}catch(e){}
async function load(){
  const listEl=document.getElementById('list');
  if(!state.data.length && listEl) listEl.innerHTML='<div class="loading-card"><span class="spinner"></span>در حال دریافت لیست پرونده‌ها...</div>';
  try{
    let data=await fetchRecords();
    let records=data.records||[];
    if(!records.length){
      busyShow('در حال دریافت پرونده‌های مختومه نشده ۲ سال اخیر...', 'این کار فقط بار اول انجام می‌شود');
      try{
        const ar=await fetch('/api/caselist/auto',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({mode:'active'})});
        const ad=await ar.json();
        if(ad.ok && ad.count){ data=await fetchRecords(); records=data.records||[]; }
      }catch(e){}
      busyHide();
    }
    applyRecords(data);
    if(window.cRefreshStatusLights) cRefreshStatusLights();
  }catch(e){
    if(listEl) listEl.innerHTML='<div class="err-box">❌ دریافت لیست پرونده‌ها ممکن نشد.</div>';
  }
}
load();
</script>
</body>
</html>
""".replace("__BASE_CSS__", BASE_CSS).replace("__COMMON_UI__", COMMON_UI_HTML).replace("__COMMON_JS__", COMMON_JS)


# --------------------------------------------------------------------------- #
# E-Notice HTML                                                               #
# --------------------------------------------------------------------------- #
ENOTICE_HTML = r"""
<!DOCTYPE html>
<html lang="fa" dir="rtl">
<head>
<meta charset="utf-8">
<title>ابلاغ‌ها</title>
<link rel="icon" type="image/png" href="/app-icon.png">
<link rel="shortcut icon" type="image/x-icon" href="/favicon.ico">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/gh/rastikerdar/vazirmatn@v33.003/Vazirmatn-font-face.css">
<style>
__BASE_CSS__
.toolbar{align-items:flex-end}
.toolbar .ghost-btn{height:44px}
.search input.mini{max-width:150px}
.tabs{display:flex;gap:6px;flex-wrap:wrap}
.tabs button{cursor:pointer;font-family:inherit;font-size:13px;font-weight:700;color:var(--text);background:var(--surface-2);border:1px solid var(--border);border-radius:10px;padding:8px 14px}
.tabs button.on{background:linear-gradient(135deg,var(--accent),var(--accent-2));color:#fff;border-color:transparent}
.badge{display:inline-grid;place-items:center;min-width:20px;height:20px;padding:0 6px;border-radius:999px;background:#d92c2c;color:#fff;font-size:11px;font-weight:800}
.overlay{position:fixed;inset:0;z-index:1000;background:rgba(10,14,26,.55);backdrop-filter:blur(6px);display:flex;align-items:center;justify-content:center;padding:20px}
.sheet{width:min(1320px,97vw);height:min(92vh,1000px);display:flex;flex-direction:column;background:var(--surface);border:1px solid var(--border-strong);border-radius:20px;overflow:hidden;box-shadow:var(--shadow-lg)}
.sheet-head{display:flex;align-items:center;gap:12px;padding:14px 18px;border-bottom:1px solid var(--border);background:var(--surface-2)}
.sheet-head h3{flex:1;min-width:0;font-size:14.5px;font-weight:800;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.sheet-body{flex:1;overflow:auto;padding:20px 24px;line-height:2.05;font-size:14.5px;background:var(--bg)}
.nv-text{background:var(--surface-2);border:1px solid var(--border);border-radius:12px;padding:16px;direction:rtl;text-align:right;overflow-wrap:anywhere}
.nv-text *{max-width:100%!important;font-family:inherit!important}
.nv-text table{width:100%!important;border-collapse:collapse}
.nv-text img{max-width:100%!important;height:auto!important}
.hint{font-size:12px;color:var(--text-3)}
.hint.err{flex-basis:100%;text-align:right;margin-top:2px;color:#c92a2a;font-weight:700}
.att-list{margin-top:14px;border-top:1px dashed var(--border);padding-top:12px}
.att-list h4{font-size:13px;font-weight:800;margin-bottom:8px}
.att-row{display:flex;align-items:center;gap:10px;flex-wrap:wrap;background:var(--surface-2);border:1px solid var(--border);border-radius:10px;padding:9px 12px;margin-bottom:8px}
.att-row .t{flex:1;min-width:0;font-size:13px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.att-frame{width:100%;height:min(60vh,560px);border:1px solid var(--border);border-radius:12px;background:#fff}
.att-img{max-width:100%;border:1px solid var(--border);border-radius:12px;background:#fff}
.new-box{background:linear-gradient(135deg,rgba(217,44,44,.07),rgba(240,140,0,.05));border:1px solid rgba(217,44,44,.28);border-radius:14px;padding:12px 16px;margin-bottom:14px}
.new-head{display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin-bottom:8px}
.new-head b{font-size:14px;font-weight:900;color:var(--text)}
.new-count{display:inline-grid;place-items:center;min-width:22px;height:22px;padding:0 7px;border-radius:999px;background:#d92c2c;color:#fff;font-size:11.5px;font-weight:800}
.new-head .hint{margin-inline-start:auto}
.new-list{display:flex;flex-direction:column;gap:7px}
.new-empty{font-size:12.5px;color:var(--text-3);padding:4px 0}
</style>
</head>
<body data-theme="light">
<div class="wrap">
  <header class="appbar">
    <a class="brand" href="/">
      <span class="logo"><img src="/app-icon.png" alt="لوگو" onerror="this.parentNode.textContent='📨'"></span>
      <span><span class="brand-title">ابلاغ‌ها</span><span class="brand-sub">کل: <b id="allCount">0</b> · <span style="color:var(--red);font-weight:800">جدید: <b id="newCount">0</b></span></span></span>
    </a>
    <nav class="nav-pills">
      <a class="nav-pill" href="/">🏠 خانه</a>
      <a class="nav-pill" href="/caselist">🗂️ پرونده‌ها</a>
      <a class="nav-pill active" href="/enotice">📨 ابلاغ‌ها</a>
      <a class="nav-pill" href="/calendar">📅 تقویم</a>
    </nav>
    <div class="app-actions">
      <span class="mode-badge" id="modeBadgeNotice">⏳ در حال بررسی…</span>
      <button class="icon-btn" type="button" onclick="openSettings()">⚙️ تنظیمات</button>
      <button class="icon-btn" type="button" onclick="openTerms(false)">📜 قوانین</button>
      <button class="icon-btn" type="button" onclick="logoutAccount(this)">↩️ خروج از حساب</button>
      <button class="icon-btn" type="button" onclick="closeAppNotice()">✖ بستن</button>
    </div>
  </header>
  <div class="status-lights" id="statusLights"><span class="slight"><i></i>در حال بررسی وضعیت...</span></div>

  <div class="toolbar">
    <div class="field"><label>از تاریخ (ابلاغ مشاهده‌شده)</label><input id="vFrom" inputmode="numeric" placeholder="1405/08/22"></div>
    <div class="field"><label>تا تاریخ</label><input id="vTo" inputmode="numeric" placeholder="1405/09/22"></div>
    <button class="ghost-btn primary" id="applyRange">اعمال تاریخ</button>
    <button class="ghost-btn" id="prevMonth">‹ ماه قبل</button>
    <button class="ghost-btn" id="nextMonth">ماه بعد ›</button>
    <button class="ghost-btn" id="quickMonth">یک ماه اخیر</button>
    <span class="hint" id="rangeMsg">فاصله دو تاریخ حداکثر یک ماه است.</span>
  </div>

  <div class="toolbar">
    <div class="search">
      <span>🔎</span>
      <input id="fDocNo" class="mini" placeholder="شماره ابلاغ">
      <input id="fCaseNo" class="mini" placeholder="شماره پرونده">
      <input id="fSubject" class="mini" placeholder="موضوع">
      <input id="fUnit" class="mini" placeholder="شعبه">
    </div>
    <button class="ghost-btn primary" id="searchBtn">جستجو</button>
    <button class="ghost-btn" id="clearSearch">پاک کردن</button>
  </div>

  <div class="toolbar">
    <div class="tabs">
      <button data-tab="all" class="on">همه</button>
      <button data-tab="new" id="tabNew">🔴 جدید <span class="badge hidden" id="newBadge">0</span></button>
    </div>
    <div class="search" style="max-width:280px"><span>🔎</span><input id="q" placeholder="فیلتر سریع در نتیجه…"></div>
    <button class="ghost-btn" id="refreshBtn">🔄 بروزرسانی</button>
  </div>

  <div class="new-box" id="newBox">
    <div class="new-head">
      <b>🔴 ابلاغ‌های جدید</b>
      <span class="new-count" id="newBoxCount">۰</span>
      <span class="hint" id="newBoxRange"></span>
      <button class="ghost-btn" id="newRefreshBtn" type="button" style="font-size:12px;padding:5px 11px">🔄 بروزرسانی جدیدها</button>
    </div>
    <div id="newList"><div class="new-empty">در حال دریافت ابلاغ‌های جدید...</div></div>
  </div>

  <div id="offlineNote" class="note-box hidden"></div>
  <div id="list"><div class="loading-card"><span class="spinner"></span>در حال دریافت ابلاغ‌ها...</div></div>
  <footer>پیگیری پرونده‌ها و ابلاغ‌ها</footer>
</div>

<div class="overlay hidden" id="viewer">
  <div class="sheet">
    <div class="sheet-head">
      <h3 id="viewerTitle">ابلاغیه</h3>
      <button class="ghost-btn hidden" id="printNoticeBtn" onclick="printCurrentNotice(false)" title="باز کردن نسخه چاپی رسمی ابلاغ">🖨️ نسخه چاپی</button>
      <button class="ghost-btn hidden" id="downloadNoticeBtn" onclick="printCurrentNotice(true)" title="ذخیره فایل نسخه چاپی ابلاغ">⬇️ دانلود چاپی</button>
      <button class="ghost-btn" onclick="closeViewer()">بستن</button>
    </div>
    <div class="sheet-body" id="viewerBody"></div>
  </div>
</div>

__COMMON_UI__
<script>
__COMMON_JS__
</script>
<script>
const S={items:[],tab:'all',q:'',busy:false,vfrom:'',vto:'',search:{},att:[],attData:{},current:null,loadedOnce:false,newItems:[],newPage:1,newTotalPages:1,newTotal:0,newBusy:false};
function esc(s){return String(s??'').replace(/[&<>"']/g,m=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[m]))}
function digits(s){return String(s||'').replace(/[۰-۹٠-٩]/g,ch=>'۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩'.indexOf(ch)%10)}
function rangeMsg(text,bad){
  const el=document.getElementById('rangeMsg');
  el.textContent=text||'فاصله دو تاریخ حداکثر یک ماه است.';
  el.classList.toggle('err',!!bad);
}
function faNum(n){try{return Number(n).toLocaleString('fa-IR')}catch(e){return String(n)}}
function noticeHtml(raw){
  try{
    const doc=new DOMParser().parseFromString(String(raw||''),'text/html');
    doc.querySelectorAll('script,style,link,meta,title,noscript').forEach(el=>el.remove());
    const baseUrl='https://eblagh1.adliran.ir/';
    doc.querySelectorAll('img[src],a[href]').forEach(el=>{
      const isImg=el.tagName.toLowerCase()==='img';
      const attr=isImg?'src':'href';
      const v=(el.getAttribute(attr)||'').trim();
      if(v && !/^(https?:|data:|mailto:|tel:|#)/i.test(v)){
        el.setAttribute(attr, v.charAt(0)==='/' ? baseUrl+v.slice(1) : baseUrl+v);
      }
    });
    doc.querySelectorAll('*').forEach(el=>{
      el.removeAttribute('dir'); el.removeAttribute('align');
      const st=el.getAttribute('style');
      if(st){
        const s2=st.replace(/(^|;)\s*(direction|text-align)\s*:[^;]*/gi,'$1').trim();
        if(s2) el.setAttribute('style',s2); else el.removeAttribute('style');
      }
    });
    return doc.body.innerHTML||esc(raw||'');
  }catch(e){ return esc(raw||''); }
}
function fmtDT(v){
  const s=String(v||'').trim();
  if(!s) return '';
  const m=s.match(/^(\d{4}\/\d{1,2}\/\d{1,2})[\-T ](\d{1,2}:\d{2})/);
  if(m) return m[1]+' · '+m[2];
  return s;
}
function noticeInfo(n){
  const rows=[
    ['شماره ابلاغ', n.doc_no, 'id w2 hi', '🔢'],
    ['کلاسه پرونده', n.case_no, 'id w2 hi', '🗂️'],
    ['نوع سند', n.doc_type, 'type w1', '📄'],
    ['موضوع ابلاغ', n.subject, 'subj w3', '📨'],
    ['تعداد بازدید', n.views?faNum(n.views)+' بار':'—', 'view w1', '👁️'],
    ['تاریخ صدور', fmtDT(n.issue_date), 'date w1', '📅'],
    ['زمان درج در سامانه', fmtDT(n.web_date), 'date w1', '🕒'],
    ['زمان اولین مشاهده', fmtDT(n.first_view)||'هنوز مشاهده نشده', 'date w2', '👁️'],
    ['شعبه صادرکننده', n.unit, 'unit w2', '🏛️'],
    ['اداره کل صادرکننده', n.head_unit, 'unit w2', '🏢']
  ].filter(r=>r[1]);
  return '<div class="ninf">'+rows.map(r=>{
    const ltr=/^[\dA-Za-z]/.test(String(r[1]));
    return `<div class="ninf-c ${r[2]||''}"><span class="k"><i>${r[3]||''}</i>${esc(r[0])}</span><span class="v${ltr?' ltr':''}">${esc(r[1])}</span></div>`;
  }).join('')+'</div>';
}
async function renderModeBadgeNotice(){
  const el=document.getElementById('modeBadgeNotice'); if(!el) return;
  try{
    const st=await (await fetch('/api/status')).json(); const lic=st.license||{};
    if(st.locked||lic.locked){ el.className='mode-badge locked'; el.textContent='🔒 آفلاین — قفل مهلت ۲۴ ساعته (در انتظار اتصال)؛ اطلاعات ذخیره‌شده روی کامپیوتر نشان داده می‌شود'; }
    else if(st.online){ el.className='mode-badge online'; el.textContent='🟢 آنلاین'; }
    else if(lic.valid){ el.className='mode-badge offline'; el.textContent='🟠 آفلاین — از اطلاعات ذخیره‌شده روی کامپیوتر استفاده می‌شود'; }
    else { el.className='mode-badge offline'; el.textContent='⚪ بدون لایسنس فعال'; }
  }catch(e){ el.className='mode-badge offline'; el.textContent='🟠 آفلاین'; }
}
function exitAppNow(){
  try{ window.open('','_self'); window.close(); }catch(e){}
  try{ document.body.innerHTML='<div style="display:grid;place-items:center;min-height:100vh;font-family:Vazirmatn,Tahoma,sans-serif;text-align:center"><div><div style="font-size:42px">🗂️</div><p style="margin-top:8px;color:#888">برنامه بسته شد...</p></div></div>'; }catch(e){}
  fetch('/api/app/exit',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'}).catch(function(){});
  setTimeout(function(){ try{ window.open('','_self'); window.close(); }catch(e){} },150);
  setTimeout(function(){ try{ window.location.href='about:blank'; }catch(e){} },700);
}
function closeAppPage(){ exitAppNow(); }
function closeAppNotice(){ exitAppNow(); }
async function load(force){
  const list=document.getElementById('list');
  if(S.busy) return;
  S.busy=true;
  if(force && S.loadedOnce) busyShow('در حال دریافت ابلاغ‌ها...', 'بروزرسانی از سامانه ابلاغ');
  if(!S.items.length) list.innerHTML='<div class="loading-card"><span class="spinner"></span>در حال دریافت ابلاغ‌ها...</div>';
  const p=new URLSearchParams();
  if(force) p.set('force','1');
  if(S.vfrom) p.set('vfrom',S.vfrom);
  if(S.vto) p.set('vto',S.vto);
  Object.keys(S.search).forEach(k=>{ if(S.search[k]) p.set(k,S.search[k]); });
  try{
    const r=await fetch('/api/enotice/list?'+p.toString());
    const d=await r.json();
    if(!d.ok){ list.innerHTML='<div class="err-box">❌ '+esc(d.error||'خطا')+'</div>'; rangeMsg(d.error||'خطا',true); S.busy=false; return; }
    S.items=d.items||[];
    if(d.range){ S.vfrom=d.range.from||''; S.vto=d.range.to||''; }
    document.getElementById('vFrom').value=S.vfrom;
    document.getElementById('vTo').value=S.vto;
    document.getElementById('allCount').textContent=faNum(S.items.length);
    const nc=d.new_count||0;
    document.getElementById('newCount').textContent=faNum(nc);
    const nb=document.getElementById('newBadge');
    nb.textContent=faNum(nc); nb.classList.toggle('hidden',!nc);
    const noteEl=document.getElementById('offlineNote');
    if(d.ok && d.error){ noteEl.textContent='ℹ️ '+d.error; noteEl.classList.remove('hidden'); }
    else { noteEl.classList.add('hidden'); noteEl.textContent=''; }
    rangeMsg((S.vfrom&&S.vto)?('مشاهده‌شده از '+S.vfrom+' تا '+S.vto):'',false);
  }catch(e){ list.innerHTML='<div class="err-box">❌ '+esc(String(e))+'</div>'; }
  S.busy=false; S.loadedOnce=true;
  busyHide();
  render();
  if(window.cRefreshStatusLights) cRefreshStatusLights();
}
async function loadNew(page){
  if(S.newBusy) return;
  S.newBusy=true;
  const box=document.getElementById('newList');
  if(!box){ S.newBusy=false; return; }
  try{
    const p=new URLSearchParams();
    if(page&&page>1) p.set('page',String(page));
    const r=await fetch('/api/enotice/new'+(p.toString()?'?'+p.toString():''));
    const d=await r.json();
    if(!d.ok){ box.innerHTML='<div class="err-box">❌ '+esc(d.error||'خطا')+'</div>'; S.newBusy=false; return; }
    S.newItems=d.items||[];
    S.newPage=d.page||1;
    S.newTotalPages=d.total_pages||1;
    S.newTotal=d.total||S.newItems.length;
    document.getElementById('newBoxCount').textContent=faNum(d.count||0);
    document.getElementById('newBoxRange').textContent=(d.range&&d.range.from)?('از '+d.range.from+' تا '+(d.range.to||'')):'';
    const nc=document.getElementById('newCount'); if(nc && d.count!=null) nc.textContent=faNum(d.count);
    if(!S.newItems.length){ box.innerHTML='<div class="new-empty">ابلاغ جدیدی وجود ندارد.</div>'; S.newBusy=false; return; }
    let html='<div class="new-list">'+S.newItems.map(dd=>`
      <div class="nrow is-new" data-nid="${Number(dd.object_id)||0}">
        <div class="nrow-main">
          <div class="nrow-t"><span class="new-tag">جدید</span>${esc(dd.subject||'ابلاغیه')}</div>
          <div class="nrow-s">
            ${dd.case_no?`<span dir="ltr">کلاسه ${esc(dd.case_no)}</span>`:''}
            ${dd.doc_no?`<span dir="ltr">شماره ${esc(dd.doc_no)}</span>`:''}
            ${dd.unit?`<span>${esc(dd.unit)}</span>`:''}
          </div>
        </div>
        <div class="nrow-d">${esc(dd.web_date||dd.issue_date||'')}</div>
      </div>`).join('')+'</div>';
    if(S.newTotalPages>1){
      html+=`<div class="pager" style="margin-top:8px">
        <button class="ghost-btn" type="button" ${S.newPage<=1?'disabled':''} onclick="loadNew(${S.newPage-1})">‹ قبلی</button>
        <span class="hint">صفحه ${faNum(S.newPage)} از ${faNum(S.newTotalPages)} · ${faNum(S.newTotal)} ابلاغ جدید</span>
        <button class="ghost-btn" type="button" ${S.newPage>=S.newTotalPages?'disabled':''} onclick="loadNew(${S.newPage+1})">بعدی ›</button>
      </div>`;
    }
    box.innerHTML=html;
    box.querySelectorAll('.nrow').forEach(el=>el.addEventListener('click',()=>openNotice(Number(el.dataset.nid), true)));
  }catch(e){ box.innerHTML='<div class="err-box">❌ دریافت ابلاغ‌های جدید ممکن نشد.</div>'; }
  S.newBusy=false;
}
async function markSeenIds(ids){
  if(!ids||!ids.length) return;
  try{ await fetch('/api/enotice/seen',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({ids})}); }catch(e){}
}
function render(){
  let items=S.items;
  if(S.tab==='new') items=items.filter(x=>x.is_new);
  if(S.q){
    const q=S.q.toLowerCase();
    items=items.filter(x=>[x.subject,x.case_no,x.unit,x.doc_no].join(' ').toLowerCase().includes(q));
  }
  const list=document.getElementById('list');
  if(!items.length){ list.innerHTML='<div class="nempty">'+(S.tab==='new'?'ابلاغ جدیدی نیست.':'ابلاغیه‌ای پیدا نشد.')+'</div>'; return; }
  list.innerHTML=items.map(d=>`
    <div class="nrow${d.is_new?' is-new':''}" data-id="${Number(d.object_id)||0}">
      <div class="nrow-main">
        <div class="nrow-t">${d.is_new?'<span class="new-tag">جدید</span>':''}${esc(d.subject||'ابلاغیه')}</div>
        <div class="nrow-s">
          ${d.case_no?`<span dir="ltr">کلاسه ${esc(d.case_no)}</span>`:''}
          ${d.doc_no?`<span dir="ltr">شماره ${esc(d.doc_no)}</span>`:''}
          ${d.unit?`<span>${esc(d.unit)}</span>`:''}
        </div>
      </div>
      <div class="nrow-d">${esc(d.web_date||d.issue_date||'')}</div>
    </div>`).join('');
  list.querySelectorAll('.nrow').forEach(el=>el.addEventListener('click',()=>openNotice(Number(el.dataset.id))));
}
async function openNotice(id, fromNew){
  const d=S.items.find(x=>Number(x.object_id)===id) || S.newItems.find(x=>Number(x.object_id)===id);
  if(!d) return;
  const body=document.getElementById('viewerBody');
  document.getElementById('viewerTitle').textContent=d.subject||'ابلاغیه';
  body.innerHTML='<div class="loading-card"><span class="spinner"></span>در حال دریافت متن ابلاغ...</div>';
  document.getElementById('viewer').classList.remove('hidden');
  try{
    const r=await fetch('/api/enotice/open',{method:'POST',headers:{'Content-Type':'application/json'},
      body:JSON.stringify({object_id:d.object_id,doc_id:d.doc_id,signed:d.signed})});
    const j=await r.json();
    if(!j.ok){ body.innerHTML='<div class="err-box">❌ '+esc(j.error||'خطا')+'</div>'; return; }
    const n=j.notice||{};
    S.current={object_id:d.object_id,doc_id:d.doc_id,signed:d.signed};
    document.getElementById('printNoticeBtn').classList.remove('hidden');
    document.getElementById('downloadNoticeBtn').classList.remove('hidden');
    document.getElementById('viewerTitle').textContent=n.subject||'ابلاغیه';
    S.att=n.attachment_items||[]; S.attData={};
    let attHtml='';
    if(S.att.length){
      attHtml='<div class="att-list"><h4>📎 پیوست‌ها ('+faNum(S.att.length)+')</h4>';
      S.att.forEach((a,i)=>{
        attHtml+=`<div class="att-row">
          <span class="t">${esc(a.title||'پیوست')}</span>
          <span class="hint">📎 پیوست</span>
          <button class="ghost-btn" onclick="openAttachment(${i})">👁️ مشاهده</button>
          <button class="ghost-btn" onclick="downloadAttachment(${i})">⬇️ دانلود</button>
        </div><div id="attView${i}"></div>`;
      });
      attHtml+='</div>';
    }
    body.innerHTML=(j.message?'<div class="note-box">ℹ️ '+esc(j.message)+'</div>':'')+noticeInfo(n)+`<div class="nv-text">${noticeHtml(n.html)}</div>`+attHtml;
    markSeenIds([d.object_id]);
    await load(true);
    await loadNew(S.newPage);
  }catch(e){ body.innerHTML='<div class="err-box">❌ '+esc(String(e))+'</div>'; }
}
function printCurrentNotice(dl){
  const c=S.current;
  if(!c){ alert('اول یک ابلاغ را باز کنید.'); return; }
  const p=new URLSearchParams({object_id:c.object_id,doc_id:c.doc_id||'',signed:c.signed||''});
  if(dl) p.set('download','1');
  window.open('/api/enotice/print?'+p.toString(),'_blank');
}
async function fetchAttachment(i){
  const r=await fetch('/api/enotice/attachment',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({attachment:S.att[i]})});
  const d=await r.json();
  if(!d.ok) throw new Error(d.error||'پیوست دریافت نشد.');
  return d;
}
async function openAttachment(i){
  const box=document.getElementById('attView'+i);
  if(!box) return;
  box.innerHTML='<div class="att-loading"><span class="spinner"></span>در حال دریافت پیوست...</div>';
  try{
    const d=await fetchAttachment(i); S.attData[i]=d;
    const type=String(d.type||'html').toLowerCase();
    const title=String((S.att[i]||{}).title||d.title||'پیوست');
    const badge=type==='pdf'?'PDF':(type==='jpg'?'تصویر':(type==='html'?'متن HTML':'فایل'));
    let inner='';
    if(type==='pdf') inner='<iframe class="att-frame" title="'+esc(title)+'" src="data:application/pdf;base64,'+d.data+'"></iframe>';
    else if(type==='jpg') inner='<img class="att-img" src="data:image/png;base64,'+d.data+'" alt="'+esc(title)+'">';
    else inner='<div class="att-html">'+noticeHtml(d.data)+'</div>';
    box.innerHTML='<div class="att-panel"><div class="att-toolbar"><span class="att-type">'+badge+'</span><span class="grow">'+esc(title)+'</span><button class="ghost-btn" type="button" onclick="downloadAttachment('+i+')">⬇️ دانلود</button></div><div class="att-paper'+(type==='html'?' att-html':'')+'">'+inner+'</div></div>';
  }catch(e){ box.innerHTML='<div class="err-box">❌ '+esc(String(e.message||e))+'</div>'; }
}
async function downloadAttachment(i){
  try{
    const d=await fetchAttachment(i);
    let href,ext;
    if(d.type==='pdf'){ href='data:application/pdf;base64,'+d.data; ext='pdf'; }
    else if(d.type==='jpg'){ href='data:image/png;base64,'+d.data; ext='png'; }
    else { href='data:text/html;charset=utf-8,'+encodeURIComponent(d.data); ext='html'; }
    const name=String(S.att[i].title||'attachment').replace(/\.(pdf|html?)$/i,'').replace(/[\\/:*?"<>|]/g,' ').trim()+'.'+ext;
    const a=document.createElement('a'); a.href=href; a.download=name;
    document.body.appendChild(a); a.click(); a.remove();
  }catch(e){ alert(String(e.message||e)); }
}
function closeViewer(){document.getElementById('viewer').classList.add('hidden')}
function setTab(tab){
  S.tab=tab;
  document.querySelectorAll('.tabs button').forEach(b=>b.classList.toggle('on', b.dataset.tab===tab));
  render();
}
document.querySelectorAll('.tabs button').forEach(b=>b.addEventListener('click',()=>setTab(b.dataset.tab)));
document.getElementById('q').addEventListener('input',e=>{S.q=e.target.value.trim();render()});
document.getElementById('refreshBtn').addEventListener('click',()=>{ load(true); loadNew(S.newPage); });
document.getElementById('newRefreshBtn').addEventListener('click',()=>loadNew(1));
function readRange(){
  const from=digits(document.getElementById('vFrom').value.trim()).replace(/-/g,'/');
  const to=digits(document.getElementById('vTo').value.trim()).replace(/-/g,'/');
  if(!from||!to){ rangeMsg('تاريخ شروع و پايان را وارد كنيد.',true); return false; }
  S.vfrom=from; S.vto=to; return true;
}
document.getElementById('applyRange').addEventListener('click',()=>{ if(readRange()) load(true); });
document.getElementById('searchBtn').addEventListener('click',()=>{
  S.search={doc_no:digits(document.getElementById('fDocNo').value.trim()),
            case_no:digits(document.getElementById('fCaseNo').value.trim()),
            subject:document.getElementById('fSubject').value.trim(),
            unit:document.getElementById('fUnit').value.trim()};
  load(true);
});
document.getElementById('clearSearch').addEventListener('click',()=>{
  ['fDocNo','fCaseNo','fSubject','fUnit'].forEach(id=>document.getElementById(id).value='');
  S.search={}; load(true);
});
async function shiftRange(months){
  if(!readRange()) return;
  try{
    const r=await fetch('/api/enotice/month?from='+encodeURIComponent(S.vfrom)+'&month='+months);
    const d=await r.json();
    if(!d.ok){ rangeMsg(d.error||'تاریخ نامعتبر است.',true); return; }
    S.vfrom=d.from; S.vto=d.to;
    document.getElementById('vFrom').value=S.vfrom;
    document.getElementById('vTo').value=S.vto;
    load(true);
  }catch(e){ rangeMsg(String(e),true); }
}
document.getElementById('prevMonth').addEventListener('click',()=>shiftRange(-1));
document.getElementById('nextMonth').addEventListener('click',()=>shiftRange(1));
document.getElementById('quickMonth').addEventListener('click',()=>{
  S.vfrom=''; S.vto='';
  document.getElementById('vFrom').value='';
  document.getElementById('vTo').value='';
  load(true);
});
document.getElementById('viewer').addEventListener('click',e=>{if(e.target.id==='viewer')closeViewer()});
document.addEventListener('keydown',e=>{if(e.key==='Escape')closeViewer()});
try { const t = localStorage.getItem('eblagh-theme'); if (t) document.body.dataset.theme = t; } catch(e) {}
renderModeBadgeNotice();
setInterval(renderModeBadgeNotice, 60000);
load(true);
loadNew(1);
</script>
</body>
</html>
""".replace("__BASE_CSS__", BASE_CSS).replace("__COMMON_UI__", COMMON_UI_HTML).replace("__COMMON_JS__", COMMON_JS)


# --------------------------------------------------------------------------- #
# GUI status window                                                           #
# --------------------------------------------------------------------------- #
def show_status_window(message):
    try:
        import tkinter as tk
        from tkinter import messagebox
        root = tk.Tk(); root.withdraw()
        messagebox.showerror("Eblagh Viewer", message)
        root.destroy()
    except Exception:
        pass


# --------------------------------------------------------------------------- #
# Calendar HTML                                                              #
# --------------------------------------------------------------------------- #
CALENDAR_HTML = r"""
<!DOCTYPE html>
<html lang="fa" dir="rtl">
<head>
<meta charset="utf-8">
<title>تقویم وقت‌ها</title>
<link rel="icon" type="image/png" href="/app-icon.png">
<link rel="shortcut icon" type="image/x-icon" href="/favicon.ico">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/gh/rastikerdar/vazirmatn@v33.003/Vazirmatn-font-face.css">
<style>
__BASE_CSS__
.cal-top{display:flex;gap:12px;flex-wrap:wrap;align-items:center;justify-content:space-between;background:linear-gradient(135deg,rgba(76,110,245,.12),rgba(121,80,242,.08));border:1px solid var(--border);border-radius:var(--radius);padding:14px 18px;margin-bottom:14px;box-shadow:var(--shadow)}
[data-theme="dark"] .cal-top{background:linear-gradient(135deg,rgba(108,140,255,.16),rgba(155,108,255,.1))}
.cal-nav{display:flex;align-items:center;gap:8px;flex-wrap:wrap}
.cal-month{font-size:21px;font-weight:900;min-width:170px;text-align:center;letter-spacing:-.3px}
.cal-month span{display:block;font-size:11.5px;font-weight:700;color:var(--text-3);letter-spacing:0}
.cal-round{cursor:pointer;width:38px;height:38px;border-radius:12px;display:grid;place-items:center;font-family:inherit;font-size:17px;font-weight:800;color:var(--text);background:var(--surface);border:1px solid var(--border)}
.cal-round:hover{border-color:rgba(76,110,245,.5);color:var(--accent)}
.cal-chips{display:flex;gap:7px;flex-wrap:wrap}
.cal-chip{cursor:pointer;font-family:inherit;font-size:13px;font-weight:800;color:var(--text-2);background:var(--surface);border:1px solid var(--border);border-radius:999px;padding:8px 15px;display:inline-flex;align-items:center;gap:7px}
.cal-chip .dot{width:8px;height:8px;border-radius:50%;background:var(--text-3)}
.cal-chip[data-f="all"].on{background:linear-gradient(135deg,var(--accent),var(--accent-2));color:#fff;border-color:transparent}
.cal-chip[data-f="sup"].on{background:rgba(12,133,153,.14);border-color:rgba(12,133,153,.5);color:#0b7285}
.cal-chip[data-f="hea"].on{background:rgba(240,140,0,.16);border-color:rgba(240,140,0,.5);color:#a35200}
[data-theme="dark"] .cal-chip[data-f="sup"].on{color:#66d9e8}
[data-theme="dark"] .cal-chip[data-f="hea"].on{color:#ffc078}
.cal-chip[data-f="sup"] .dot{background:#0c8599}
.cal-chip[data-f="hea"] .dot{background:#f08c00}
.cal-card{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);box-shadow:var(--shadow);overflow:hidden}
.cal-wd{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));background:var(--surface-2);border-bottom:1px solid var(--border)}
.cal-wd div{text-align:center;font-size:12px;font-weight:800;color:var(--text-2);padding:10px 2px}
.cal-wd div.we{color:var(--red)}
.cal-grid{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));gap:1px;background:var(--border)}
.cal-day{background:var(--surface);min-height:124px;padding:7px 8px 9px;display:flex;flex-direction:column;gap:4px;cursor:default;position:relative;min-width:0;overflow:hidden;transition:background .15s}
.cal-day.out{background:var(--surface-2);opacity:.55}
.cal-day.has{cursor:pointer}
.cal-day.has:hover{background:#f1f4ff}
.cal-day.today{box-shadow:inset 0 0 0 2px var(--accent)}
.cal-day.hol{background:#fdf7f7}
[data-theme="dark"] .cal-day.hol{background:#1a1218}
[data-theme="dark"] .cal-day.has:hover{background:#18203a}
.cal-day.friday .dn{color:var(--red)}
.cal-day .dh{display:flex;align-items:center;gap:6px;justify-content:space-between}
.cal-day .dn{font-size:15px;font-weight:800;color:var(--text);line-height:1.5}
.cal-day .dtag{font-size:9.5px;font-weight:800;color:var(--red);background:rgba(217,44,44,.12);border-radius:999px;padding:1px 7px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:70%}
.cal-ev{display:flex;flex-direction:column;align-items:flex-start;gap:0;font-size:11px;font-weight:700;border-radius:7px;padding:3px 6px;line-height:1.45;cursor:pointer;border:1px solid transparent;overflow:hidden;min-width:0;max-width:100%;flex:none}
.cal-ev span{display:block;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.cal-ev .ev-u{font-size:9.5px;font-weight:600;opacity:.85}
.cal-ev.sup{background:rgba(12,133,153,.12);color:#0b7285;border-color:rgba(12,133,153,.25)}
.cal-ev.hea{background:rgba(240,140,0,.14);color:#a35200;border-color:rgba(240,140,0,.28)}
[data-theme="dark"] .cal-ev.sup{background:rgba(34,211,238,.14);color:#8ce7f5;border-color:rgba(34,211,238,.3)}
[data-theme="dark"] .cal-ev.hea{background:rgba(255,152,0,.16);color:#ffcc80;border-color:rgba(255,152,0,.32)}
.cal-more{font-size:10.5px;font-weight:800;color:var(--text-3);padding-inline-start:3px}
.cal-foot{display:flex;gap:12px;flex-wrap:wrap;justify-content:space-between;align-items:center;padding:12px 16px;border-top:1px solid var(--border);background:var(--surface-2);font-size:12px;color:var(--text-2)}
.cal-legend{display:flex;gap:12px;flex-wrap:wrap;align-items:center}
.cal-legend i{display:inline-block;width:10px;height:10px;border-radius:3px;margin-inline-end:4px;vertical-align:-1px}
.cal-legend .lg-sup{background:#0c8599}
.cal-legend .lg-hea{background:#f08c00}
.cal-legend .lg-hol{background:var(--red)}
.cal-sheet-wrap{position:fixed;inset:0;z-index:900;background:rgba(10,14,26,.55);backdrop-filter:blur(5px);display:flex;align-items:center;justify-content:center;padding:16px}
.cal-sheet{width:min(640px,96vw);max-height:86vh;display:flex;flex-direction:column;background:var(--surface);border:1px solid var(--border-strong);border-radius:18px;box-shadow:var(--shadow-lg);overflow:hidden}
.cal-sheet-head{display:flex;align-items:center;gap:10px;padding:14px 18px;border-bottom:1px solid var(--border);background:linear-gradient(135deg,rgba(76,110,245,.1),rgba(121,80,242,.06))}
.cal-sheet-head h3{font-size:16px;font-weight:900;flex:1;min-width:0}
.cal-sheet-body{padding:14px 16px 18px;overflow:auto;flex:1}
.cal-row{display:flex;gap:11px;align-items:flex-start;background:var(--surface-2);border:1px solid var(--border);border-radius:12px;padding:11px 13px;margin-bottom:9px;border-inline-start:3px solid var(--accent)}
.cal-row.sup{border-inline-start-color:#0c8599}
.cal-row.hea{border-inline-start-color:#f08c00}
.cal-row .ic{width:34px;height:34px;border-radius:10px;display:grid;place-items:center;font-size:16px;background:rgba(76,110,245,.12);flex:none}
.cal-row.sup .ic{background:rgba(12,133,153,.14)}
.cal-row.hea .ic{background:rgba(240,140,0,.16)}
.cal-row .bd{flex:1;min-width:0}
.cal-row .t1{font-size:13.5px;font-weight:900;display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.cal-row .t2{font-size:12px;color:var(--text-2);margin-top:3px;display:flex;gap:10px;flex-wrap:wrap}
.cal-row b{font-family:monospace;direction:ltr}
@media(max-width:780px){
  .cal-day{min-height:106px;padding:5px 4px 6px;gap:3px}
  .cal-day .dtag{display:none}
  .cal-ev{font-size:9.5px;padding:2px 4px;line-height:1.4}
  .cal-ev .ev-u{font-size:8.5px}
  .cal-day .dn{font-size:13px}
  .cal-wd div{font-size:10.5px;padding:8px 1px}
  .cal-month{font-size:17px;min-width:130px}
}
@media(max-width:430px){
  .cal-day{min-height:98px}
  .cal-ev{font-size:9px}
  .cal-ev .ev-u{font-size:8px}
}
</style>
</head>
<body data-theme="light">
<div class="wrap">
  <header class="appbar">
    <a class="brand" href="/">
      <span class="logo"><img src="/app-icon.png" alt="لوگو" onerror="this.parentNode.textContent='📅'"></span>
      <span><span class="brand-title">تقویم وقت‌ها</span><span class="brand-sub"><b id="evCount">0</b> وقت برای <b id="caseCount">0</b> پرونده</span></span>
    </a>
    <nav class="nav-pills">
      <a class="nav-pill" href="/">🏠 خانه</a>
      <a class="nav-pill" href="/caselist">🗂️ پرونده‌ها</a>
      <a class="nav-pill" href="/enotice">📨 ابلاغ‌ها</a>
      <a class="nav-pill active" href="/calendar">📅 تقویم</a>
    </nav>
    <div class="app-actions">
      <span class="mode-badge" id="modeBadgeCal">⏳ در حال بررسی…</span>
      <button class="icon-btn" type="button" id="reloadBtn">🔄 بروزرسانی</button>
      <button class="icon-btn" type="button" id="themeBtn">🌙 تم</button>
      <button class="icon-btn" type="button" onclick="openSettings()">⚙️ تنظیمات</button>
      <button class="icon-btn" type="button" onclick="openTerms(false)">📜 قوانین</button>
      <button class="icon-btn" type="button" onclick="logoutAccount(this)">↩️ خروج از حساب</button>
      <button class="icon-btn exit-btn" onclick="exitAppNow()">✖ بستن</button>
    </div>
  </header>
  <div class="status-lights" id="statusLights"></div>

  <div class="cal-top">
    <div class="cal-nav">
      <button class="cal-round" onclick="shiftMonth(-1)" title="ماه قبل">‹</button>
      <div class="cal-month" id="monthTitle">—<span id="yearTitle"></span></div>
      <button class="cal-round" onclick="shiftMonth(1)" title="ماه بعد">›</button>
      <button class="ghost-btn" onclick="goToday()">امروز</button>
    </div>
    <div class="cal-chips">
      <button class="cal-chip on" data-f="all" onclick="setFilter('all')">همه</button>
      <button class="cal-chip" data-f="sup" onclick="setFilter('sup')"><span class="dot"></span>فقط وقت نظارت</button>
      <button class="cal-chip" data-f="hea" onclick="setFilter('hea')"><span class="dot"></span>فقط وقت رسیدگی</button>
    </div>
    <div class="search" style="max-width:260px;flex:1">
      <span>🔎</span><input id="q" placeholder="شماره پرونده یا شعبه…">
    </div>
  </div>

  <div class="cal-card">
    <div class="cal-wd">
      <div>شنبه</div><div>یکشنبه</div><div>دوشنبه</div><div>سه‌شنبه</div><div>چهارشنبه</div><div>پنجشنبه</div><div class="we">جمعه</div>
    </div>
    <div class="cal-grid" id="grid"></div>
    <div class="cal-foot">
      <div class="cal-legend">
        <span><i class="lg-sup"></i>وقت نظارت</span>
        <span><i class="lg-hea"></i>وقت رسیدگی</span>
        <span><i class="lg-hol"></i>تعطیل رسمی و جمعه</span>
      </div>
      <span id="calNote">وقت‌ها از آخرین دریافت روند هر پرونده ساخته می‌شود.</span>
    </div>
  </div>

  <footer>پیگیری پرونده‌ها و ابلاغ‌ها</footer>
</div>

<div class="cal-sheet-wrap hidden" id="sheetWrap">
  <div class="cal-sheet">
    <div class="cal-sheet-head">
      <h3 id="sheetTitle">وقت‌های روز</h3>
      <button class="modal-close" onclick="closeSheet()">✕</button>
    </div>
    <div class="cal-sheet-body" id="sheetBody"></div>
  </div>
</div>

__COMMON_UI__
<script>
__COMMON_JS__
</script>
<script>
const MONTHS=['فروردین','اردیبهشت','خرداد','تیر','مرداد','شهریور','مهر','آبان','آذر','دی','بهمن','اسفند'];
const WEEKDAYS=['شنبه','یکشنبه','دوشنبه','سه‌شنبه','چهارشنبه','پنجشنبه','جمعه'];
const HOL={
  '1405':{'01-01':'نوروز و عید فطر','01-02':'عید نوروز','01-03':'عید نوروز','01-04':'عید نوروز',
    '01-12':'روز جمهوری اسلامی','01-13':'روز طبیعت','01-24':'تعطیل رسمی',
    '03-03':'تعطیل رسمی','03-06':'عید قربان','03-14':'رحلت امام خمینی و عید غدیر',
    '03-15':'قیام ۱۵ خرداد','04-03':'تاسوعا','04-04':'عاشورا','04-13':'تعطیل استانی',
    '04-14':'تعطیل رسمی','04-15':'تعطیل سراسری','04-16':'تعطیل استانی',
    '05-13':'اربعین','05-21':'رحلت پیامبر و شهادت امام حسن','05-22':'شهادت امام رضا',
    '05-30':'شهادت امام حسن عسکری','06-08':'میلاد پیامبر و امام صادق',
    '08-22':'شهادت حضرت فاطمه','10-02':'ولادت امام علی','10-16':'مبعث',
    '11-04':'ولادت امام زمان','11-22':'پیروزی انقلاب','12-09':'تعطیل رسمی',
    '12-19':'عید فطر','12-20':'تعطیل عید فطر','12-29':'ملی شدن صنعت نفت'},
  '1406':{'01-01':'نوروز','01-02':'عید نوروز','01-03':'عید نوروز','01-04':'عید نوروز',
    '01-12':'روز جمهوری اسلامی','01-13':'روز طبیعت','01-14':'تعطیل رسمی',
    '02-24':'تعطیل رسمی','02-27':'عید قربان','03-04':'عید غدیر','03-14':'رحلت امام خمینی',
    '03-15':'قیام ۱۵ خرداد','03-24':'تاسوعا','03-25':'عاشورا','05-03':'اربعین',
    '05-11':'رحلت پیامبر و شهادت امام حسن','05-12':'شهادت امام رضا',
    '05-20':'شهادت امام حسن عسکری','05-29':'میلاد پیامبر','08-12':'شهادت حضرت فاطمه',
    '09-21':'ولادت امام علی','10-05':'مبعث','10-23':'ولادت امام زمان',
    '11-22':'پیروزی انقلاب','11-28':'تعطیل رسمی','12-08':'عید فطر',
    '12-09':'تعطیل عید فطر','12-29':'ملی شدن صنعت نفت'}
};
const SOLAR={'01-01':'نوروز','01-02':'عید نوروز','01-03':'عید نوروز','01-04':'عید نوروز',
  '01-12':'روز جمهوری اسلامی','01-13':'روز طبیعت','03-14':'رحلت امام خمینی',
  '03-15':'قیام ۱۵ خرداد','11-22':'پیروزی انقلاب','12-29':'ملی شدن صنعت نفت'};

function div(a,b){return ~~(a/b);}
function mod(a,b){return a-~~(a/b)*b;}
function jalCal(jy){
  const breaks=[-61,9,38,199,426,686,756,818,1111,1181,1210,1635,2060,2097,2192,2262,2324,2394,2456,3178];
  const bl=breaks.length; let gy=jy+621, leapJ=-14, jp=breaks[0], jm, jump=0, n, i;
  for(i=1;i<bl;i++){ jm=breaks[i]; jump=jm-jp; if(jy<jm) break; leapJ+=div(jump,33)*8+div(mod(jump,33),4); jp=jm; }
  n=jy-jp;
  leapJ+=div(n,33)*8+div(mod(n,33)+3,4);
  if(mod(jump,33)===4&&jump-n===4) leapJ+=1;
  const leapG=div(gy,4)-div((div(gy,100)+1)*3,4)-150;
  const march=20+leapJ-leapG;
  if(jump-n<6) n=n-jump+div(jump+4,33)*33;
  let leap=mod(mod(n+1,33)-1,4);
  if(leap===-1) leap=4;
  return {leap:leap, gy:gy, march:march};
}
function g2d(gy,gm,gd){
  let d=div((gy+div(gm-8,6)+100100)*1461,4)+div(153*mod(gm+9,12)+2,5)+gd-34840408;
  d=d-div(div(gy+100100+div(gm-8,6),100)*3,4)+752;
  return d;
}
function d2g(jdn){
  let j=4*jdn+139361631;
  j=j+div(div(4*jdn+183187720,146097)*3,4)*4-3908;
  const i=div(mod(j,1461),4)*5+308;
  const gd=div(mod(i,153),5)+1;
  const gm=mod(div(i,153),12)+1;
  const gy=div(j,1461)-100100+div(8-gm,6);
  return {gy:gy,gm:gm,gd:gd};
}
function j2d(jy,jm,jd){ const r=jalCal(jy); return g2d(r.gy,3,r.march)+(jm-1)*31-div(jm,7)*(jm-7)+jd-1; }
function d2j(jdn){
  const gy=d2g(jdn).gy; let jy=gy-621; const r=jalCal(jy);
  const jdn1f=g2d(gy,3,r.march); let k=jdn-jdn1f, jm, jd;
  if(k>=0){
    if(k<=185){ jm=1+div(k,31); jd=mod(k,31)+1; return {jy:jy,jm:jm,jd:jd}; }
    k-=186;
  } else {
    jy-=1; k+=179; if(r.leap===1) k+=1;
  }
  jm=7+div(k,30); jd=mod(k,30)+1;
  if(jm>12){ jd+=1; jm-=12; }
  return {jy:jy,jm:jm,jd:jd};
}
function isLeapJ(jy){ return jalCal(jy).leap===0; }
function daysInMonth(jy,jm){ if(jm<=6) return 31; if(jm<=11) return 30; return isLeapJ(jy)?30:29; }
function persianIndex(jdn){ return mod(mod(jdn+1,7)+1,7); }
function pad2(n){ return (n<10?'0':'')+n; }
function key(jy,jm,jd){ return jy+'/'+pad2(jm)+'/'+pad2(jd); }
function todayJalali(){
  const now=new Date();
  return d2j(g2d(now.getFullYear(),now.getMonth()+1,now.getDate()));
}
function faNum(v){ return String(v==null?'':v).replace(/[0-9]/g,d=>'۰۱۲۳۴۵۶۷۸۹'[d]); }
function normFa(v){ return String(v==null?'':v).replace(/[يى]/g,'ی').replace(/ك/g,'ک').replace(/[\u200c\u200d]/g,' ').replace(/\s+/g,' ').trim().toLowerCase(); }
function esc(v){ return String(v==null?'':v).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c])); }

const S={year:0,month:0,filter:'all',events:[],byDay:{},q:''};

function renderModeBadgeCal(){
  const el=document.getElementById('modeBadgeCal'); if(!el) return;
  fetch('/api/status').then(r=>r.json()).then(st=>{
    const lic=st.license||{};
    if(st.locked||lic.locked){ el.className='mode-badge locked'; el.textContent='🔒 آفلاین — قفل مهلت ۲۴ ساعته'; }
    else if(st.online){ el.className='mode-badge online'; el.textContent='🟢 آنلاین'; }
    else if(lic.valid){ el.className='mode-badge offline'; el.textContent='🟠 آفلاین — از اطلاعات ذخیره‌شده استفاده می‌شود'; }
    else { el.className='mode-badge offline'; el.textContent='⚪ بدون لایسنس فعال'; }
  }).catch(()=>{ el.className='mode-badge offline'; el.textContent='🟠 آفلاین'; });
}
function currentMonthEvents(){
  const from=key(S.year,S.month,1), to=key(S.year,S.month,daysInMonth(S.year,S.month));
  return (S.events||[]).filter(e=>e.date>=from&&e.date<=to&&passes(e));
}
function passes(e){
  if(S.filter==='sup'&&e.kind!=='supervision') return false;
  if(S.filter==='hea'&&e.kind!=='hearing') return false;
  if(S.q){
    const q=normFa(S.q);
    const blob=normFa(e.case_no+' '+(e.unit_name||'')+' '+(e.archive_no||'')+' '+(e.sub_no||''));
    if(blob.indexOf(q)<0) return false;
  }
  return true;
}
function holidayName(jy,jm,jd){
  const mm=pad2(jm)+'-'+pad2(jd);
  const table=HOL[String(jy)]||{};
  return table[mm]||SOLAR[mm]||'';
}
function render(){
  const title=document.getElementById('monthTitle');
  title.firstChild.nodeValue=MONTHS[S.month-1];
  document.getElementById('yearTitle').textContent=faNum(S.year);
  const grid=document.getElementById('grid');
  const first=j2d(S.year,S.month,1);
  const lead=persianIndex(first);
  const total=daysInMonth(S.year,S.month);
  const today=todayJalali();
  const evs=currentMonthEvents();
  const byDay={};
  evs.forEach(e=>{ (byDay[e.date]=byDay[e.date]||[]).push(e); });
  const cells=[];
  for(let i=0;i<lead;i++){
    const prevTotal=daysInMonth(S.year,S.month===1?12:S.month-1);
    const d=prevTotal-lead+i+1;
    cells.push('<div class="cal-day out"><div class="dh"><span class="dn">'+faNum(d)+'</span></div></div>');
  }
  for(let d=1;d<=total;d++){
    const jdn=first+d-1, wd=persianIndex(jdn);
    const dayKey=key(S.year,S.month,d);
    const hol=holidayName(S.year,S.month,d);
    const isFriday=wd===6;
    const list=byDay[dayKey]||[];
    const cls='cal-day'+(isFriday?' friday':'')+((hol||isFriday)?' hol':'')+(list.length?' has':'')+
      (today.jy===S.year&&today.jm===S.month&&today.jd===d?' today':'');
    let inner='<div class="dh"><span class="dn">'+faNum(d)+'</span>'+
      (hol?'<span class="dtag">'+esc(hol)+'</span>':'')+'</div>';
    list.slice(0,2).forEach(e=>{
      const k=e.kind==='hearing'?'hea':'sup';
      inner+='<div class="cal-ev '+k+'" title="'+esc((e.time?e.time+' ':'')+e.label+' — پرونده '+e.case_no+(e.unit_name?' — '+e.unit_name:''))+'"><span class="ev-t">'+
        (e.time?faNum(e.time)+' ':'')+esc(e.label)+'</span>'+
        (e.unit_name?'<span class="ev-u">'+esc(e.unit_name)+'</span>':'')+'</div>';
    });
    if(list.length>2) inner+='<div class="cal-more">+'+faNum(list.length-2)+' مورد</div>';
    cells.push('<div class="'+cls+'" data-d="'+dayKey+'">'+inner+'</div>');
  }
  const fill=(7-((lead+total)%7))%7;
  for(let i=1;i<=fill;i++) cells.push('<div class="cal-day out"><div class="dh"><span class="dn">'+faNum(i)+'</span></div></div>');
  grid.innerHTML=cells.join('');
  grid.querySelectorAll('.cal-day.has').forEach(el=>{
    el.onclick=()=>openSheet(el.getAttribute('data-d'));
  });
  document.getElementById('evCount').textContent=faNum(evs.length);
  const cases={}; evs.forEach(e=>{ cases[e.case_no]=1; });
  document.getElementById('caseCount').textContent=faNum(Object.keys(cases).length);
}
function shiftMonth(step){
  S.month+=step;
  if(S.month<1){ S.month=12; S.year-=1; }
  if(S.month>12){ S.month=1; S.year+=1; }
  render();
}
function goToday(){
  const t=todayJalali(); S.year=t.jy; S.month=t.jm; render();
}
function setFilter(f){
  S.filter=f;
  document.querySelectorAll('.cal-chip').forEach(b=>{ b.classList.toggle('on', b.getAttribute('data-f')===f); });
  render();
}
function openSheet(dayKey){
  const list=(S.events||[]).filter(e=>e.date===dayKey&&passes(e));
  if(!list.length) return;
  const parts=dayKey.split('/');
  const jdn=j2d(+parts[0],+parts[1],+parts[2]);
  const wd=WEEKDAYS[persianIndex(jdn)];
  const hol=holidayName(+parts[0],+parts[1],+parts[2]);
  document.getElementById('sheetTitle').textContent=
    wd+' '+faNum(+parts[2])+' '+MONTHS[+parts[1]-1]+' '+faNum(+parts[0])+(hol?' — '+hol:'');
  document.getElementById('sheetBody').innerHTML=list.map(e=>{
    const k=e.kind==='hearing'?'hea':'sup';
    return '<div class="cal-row '+k+'">'+
      '<div class="ic">'+(k==='hea'?'⚖️':'📅')+'</div>'+
      '<div class="bd"><div class="t1">'+esc(e.label)+' '+
        (e.time?'<b>ساعت '+faNum(e.time)+'</b>':'<span style="color:var(--text-3)">ساعت ثبت نشده</span>')+'</div>'+
      '<div class="t2"><span>پرونده <b>'+esc(e.case_no)+'</b></span>'+
        (e.sub_no?'<span>ردیف '+faNum(e.sub_no)+'</span>':'')+
        (e.archive_no?'<span>بایگانی <b>'+esc(e.archive_no)+'</b></span>':'')+'</div>'+
      (e.unit_name?'<div class="t2"><span>🏛️ '+esc(e.unit_name)+'</span></div>':'')+
      '</div></div>';
  }).join('');
  document.getElementById('sheetWrap').classList.remove('hidden');
}
function closeSheet(){ document.getElementById('sheetWrap').classList.add('hidden'); }
document.getElementById('sheetWrap').addEventListener('click',ev=>{ if(ev.target.id==='sheetWrap') closeSheet(); });
document.addEventListener('keydown',ev=>{ if(ev.key==='Escape') closeSheet(); });

async function loadEvents(){
  const btn=document.getElementById('reloadBtn');
  if(btn) btn.disabled=true;
  busyShow('در حال دریافت وقت‌های پرونده‌ها...', 'از اطلاعات ذخیره‌شده روی کامپیوتر');
  try{
    const r=await fetch('/api/calendar/events');
    const d=await r.json();
    if(!d.ok) throw new Error(d.error||'خطا');
    S.events=d.events||[];
    const note=document.getElementById('calNote');
    if(note) note.textContent='آخرین بروزرسانی: '+(d.at||'—')+' · وقت‌ها با هر بار باز کردن جزییات پرونده بروز می‌شود.';
  }catch(e){
    S.events=[];
    const note=document.getElementById('calNote');
    if(note) note.textContent='دریافت وقت‌ها ناموفق بود: '+e;
  }finally{ busyHide(); if(btn) btn.disabled=false; }
  render();
}
function exitAppNow(){
  try{ window.open('','_self'); window.close(); }catch(e){}
  fetch('/api/app/exit',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'}).catch(function(){});
}
(function init(){
  const t=todayJalali(); S.year=t.jy; S.month=t.jm;
  const saved=localStorage.getItem('eblagh-theme');
  if(saved==='dark'){ document.body.dataset.theme='dark'; document.getElementById('themeBtn').textContent='☀️ تم'; }
  document.getElementById('themeBtn').onclick=function(){
    const dark=document.body.dataset.theme!=='dark';
    document.body.dataset.theme=dark?'dark':'light';
    localStorage.setItem('eblagh-theme',dark?'dark':'light');
    this.textContent=dark?'☀️ تم':'🌙 تم';
  };
  document.getElementById('reloadBtn').onclick=loadEvents;
  document.getElementById('q').oninput=function(){ S.q=this.value.trim(); render(); };
  renderModeBadgeCal();
  setInterval(renderModeBadgeCal, 60000);
  render();
  loadEvents();
})();
</script>
</body>
</html>
""".replace("__BASE_CSS__", BASE_CSS).replace("__COMMON_UI__", COMMON_UI_HTML).replace("__COMMON_JS__", COMMON_JS)


# --------------------------------------------------------------------------- #
# Main                                                                        #
# --------------------------------------------------------------------------- #
def main():
    if jdatetime is None:
        show_status_window("پیش‌نیازها نصب نیستند.\n\npip install jdatetime")
        return

    ACCOUNT_SWITCH[0] = False
    # active user first, then his cache/targets (multi-user safe)
    try:
        _active = _active_user_id()
        if _active:
            select_license_user(_active)
        else:
            ensure_license()
    except Exception:
        try:
            ensure_license()
        except Exception:
            pass
    try:
        load_targets()
    except Exception:
        pass
    if LICENSE_RECORD[0]:
        threading.Thread(target=silent_server_check, daemon=True).start()
    threading.Thread(target=_license_check_loop, daemon=True).start()
    threading.Thread(target=_cache_auto_loop, daemon=True).start()

    APP_SERVER[0] = None
    try:
        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        APP_SERVER[0] = server
    except Exception as exc:
        show_status_window("راه‌اندازی سرور ناموفق بود:\n%s" % exc)
        return

    port = server.server_address[1]
    STATE_PORT[0] = port
    threading.Thread(target=server.serve_forever, daemon=True).start()

    local_url = "http://127.0.0.1:%d/" % port
    print("[INFO] Running at %s" % local_url)
    print("[INFO] Login is done by HTTP requests; no site window is opened.")
    try:
        webbrowser.open(local_url)
    except Exception:
        pass
    try:
        threading.Event().wait()
    except KeyboardInterrupt:
        pass
    finally:
        server.shutdown()


if __name__ == "__main__":
    main()
