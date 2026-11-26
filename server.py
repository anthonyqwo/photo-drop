#!/usr/bin/env python3
"""
Photo Drop：手機選照片／影片，電腦全螢幕投影。

只用 Python 標準函式庫，裝好 Python 3.9+ 就能跑：
    python server.py

（選用）pip install qrcode   → 投影頁會顯示 QR Code 讓手機掃描
"""
import json
import mimetypes
import os
import queue
import secrets
import shutil
import socket
import threading
import time
import urllib.parse
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

BASE = Path(__file__).resolve().parent
STATIC = BASE / "static"
MEDIA = BASE / "media"
LIB_FILE = MEDIA / "library.json"
KEY_FILE = MEDIA / "pin.txt"
TOKEN_FILE = MEDIA / "token.txt"
PORT = int(os.environ.get("PORT", "8000"))

# 單一檔案上限（MB），可用環境變數 PD_MAX_MB 調整
MAX_UPLOAD = int(os.environ.get("PD_MAX_MB", "4096")) * 1024 * 1024
DISK_RESERVE = 500 * 1024 * 1024          # 硬碟至少留 500 MB，不讓上傳把它塞滿
MAX_CHUNK = 16 * 1024 * 1024              # 一個請求最多收 16 MB（手機每段 4 MB）

# 只收照片和影片。其他檔案（例如 .html）一律拒絕，避免被當成網頁在電腦上執行
IMAGE_EXT = {".jpg", ".jpeg", ".png", ".gif", ".webp", ".heic", ".heif", ".avif", ".bmp"}
VIDEO_EXT = {".mp4", ".mov", ".m4v", ".webm"}
CTYPE_EXT = {"image/jpeg": ".jpg", "image/png": ".png", "image/gif": ".gif",
             "image/webp": ".webp", "image/heic": ".heic", "image/heif": ".heif",
             "image/avif": ".avif", "image/bmp": ".bmp", "video/mp4": ".mp4",
             "video/quicktime": ".mov", "video/x-m4v": ".m4v", "video/webm": ".webm"}

# 猜錯 PIN：同一個來源 5 分鐘內錯 20 次就鎖 5 分鐘（4 位數 PIN 要猜好幾天）
FAIL_LIMIT, FAIL_WINDOW, LOCK_SECS = 20, 300, 300

MEDIA.mkdir(exist_ok=True)


def disable_windows_quick_edit():
    """Windows 終端機的「快速編輯模式」：在視窗裡點一下（例如想複製網址）
    整個程式就會被凍結，直到按 Esc。上傳會卡在同一個 %，所以啟動時把它關掉。"""
    if os.name != "nt":
        return
    try:
        import ctypes
        k32 = ctypes.windll.kernel32
        handle = k32.GetStdHandle(-10)  # STD_INPUT_HANDLE
        mode = ctypes.c_uint32()
        if k32.GetConsoleMode(handle, ctypes.byref(mode)):
            # 拿掉 ENABLE_QUICK_EDIT_MODE(0x40)，加上 ENABLE_EXTENDED_FLAGS(0x80)
            k32.SetConsoleMode(handle, (mode.value & ~0x40) | 0x80)
    except Exception:
        pass


mimetypes.add_type("image/webp", ".webp")
mimetypes.add_type("image/heic", ".heic")
mimetypes.add_type("image/heif", ".heif")
mimetypes.add_type("image/avif", ".avif")
mimetypes.add_type("video/quicktime", ".mov")
mimetypes.add_type("video/mp4", ".m4v")


def write_atomic(path, text):
    """先寫到暫存檔再整個換掉，寫到一半當機也不會把原本的檔案弄壞"""
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text, "utf-8")
    for i in range(5):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:   # Windows 防毒軟體剛好在讀這個檔案
            time.sleep(0.1 * (i + 1))
    os.replace(tmp, path)


# ---------- PIN 與 QR 密鑰（存在檔案裡，重開伺服器手機書籤還能用） ----------
# PIN：4 位數，給人手動輸入。密鑰：很長的隨機字串，放在 QR Code／網址裡，猜不到。
if os.environ.get("PD_PIN"):
    PIN = os.environ["PD_PIN"]
elif KEY_FILE.exists():
    PIN = KEY_FILE.read_text().strip()
else:
    PIN = f"{secrets.randbelow(10000):04d}"
    KEY_FILE.write_text(PIN)

if os.environ.get("PD_TOKEN"):
    TOKEN = os.environ["PD_TOKEN"]
elif TOKEN_FILE.exists() and TOKEN_FILE.read_text().strip():
    TOKEN = TOKEN_FILE.read_text().strip()
else:
    TOKEN = secrets.token_urlsafe(16)
    TOKEN_FILE.write_text(TOKEN)

# ---------- 狀態 ----------
lock = threading.Lock()
library = []          # [{id, name, file, kind, added, owner, codec?, poster?}]
current = {"id": None}
muted = {"value": False}
show_lock = {"value": False}   # True = 只有電腦（主持人）能投影，手機只能上傳
screen_caps = {"hevc": None}   # 投影頁的瀏覽器能不能播 HEVC（投影頁連上後會回報）
listeners = []        # 每個 SSE 連線一個 (queue, 裝置 ID)；裝置 ID 是 None 代表電腦本機（看得到全部）
finished_uploads = {}  # upload id → item，處理「最後一段的回應掉了」的重傳
upload_locks = {}      # upload id → Lock，同一個檔案同時只讓一條連線寫入
fails = {}            # 來源 IP → [錯誤次數, 第一次錯的時間, 鎖到什麼時候]

for stale in MEDIA.glob("up_*.part"):   # 上次沒傳完的殘檔
    stale.unlink(missing_ok=True)


def load_library():
    for f in (LIB_FILE, LIB_FILE.with_name(LIB_FILE.name + ".tmp")):
        if not f.exists():
            continue
        try:
            return [x for x in json.loads(f.read_text("utf-8")) if (MEDIA / x["file"]).exists()]
        except Exception:
            print(f"[警告] {f.name} 讀不了，改試備份")
    return []


library = load_library()


def save_library():
    write_atomic(LIB_FILE, json.dumps(library, ensure_ascii=False, indent=1))


def find(item_id):
    return next((x for x in library if x["id"] == item_id), None)


def visible(item, dev):
    """dev 是 None = 電腦本機，看得到全部；否則只看得到自己這支手機傳的"""
    return item is not None and (dev is None or item.get("owner") == dev)


def snapshot(dev=None):
    cur = find(current["id"]) if current["id"] else None
    if cur is None or visible(cur, dev):
        cur_id = cur["id"] if cur else None
    else:
        cur_id = "other"   # 正在投影別人的東西：手機只知道「有東西在投影」，不知道是什麼
    return {"type": "state", "library": [x for x in library if visible(x, dev)],
            "current": cur_id, "muted": muted["value"], "locked": show_lock["value"],
            "admin": dev is None, "screenHevc": screen_caps["hevc"]}


def send_state():
    """每個連線各自送一份它看得到的清單"""
    for q, dev in list(listeners):
        q.put(json.dumps(snapshot(dev), ensure_ascii=False))


def broadcast(msg, owner=False):
    """投影指令只送給電腦本機；有給 owner 的話，那支手機也會收到（例如播放失敗的提醒）"""
    data = json.dumps(msg, ensure_ascii=False)
    for q, dev in list(listeners):
        if dev is None or (owner is not False and dev == owner):
            q.put(data)


def pick_ext(name, ctype):
    """決定存檔的副檔名；不是照片或影片就回傳 None（拒收）"""
    ext = Path(name).suffix.lower()
    if ext in IMAGE_EXT or ext in VIDEO_EXT:
        return ext
    return CTYPE_EXT.get(ctype)


def video_codec(path):
    """看 MP4／MOV 的 moov 區塊，判斷影片是 HEVC 還是 H.264（不用另外裝 ffmpeg）"""
    try:
        size = path.stat().st_size
        with open(path, "rb") as f:
            pos = 0
            while pos + 8 <= size:
                f.seek(pos)
                hdr = f.read(8)
                box, kind, head = int.from_bytes(hdr[:4], "big"), hdr[4:8], 8
                if box == 1:
                    box, head = int.from_bytes(f.read(8), "big"), 16
                elif box == 0:
                    box = size - pos
                if box < head:
                    return None
                if kind == b"moov":
                    if box > 64 * 1024 * 1024:
                        return None
                    f.seek(pos)
                    data = f.read(box)
                    if b"hvc1" in data or b"hev1" in data:
                        return "hevc"
                    if b"avc1" in data or b"avc3" in data:
                        return "h264"
                    return None
                pos += box
    except OSError:
        pass
    return None


def lan_ips():
    ips = []
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))
        ips.append(s.getsockname()[0])
        s.close()
    except Exception:
        pass
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ip = info[4][0]
            if ip not in ips and not ip.startswith("127."):
                ips.append(ip)
    except Exception:
        pass
    return ips or ["127.0.0.1"]


# 電腦自己的位址：用 localhost 或用自己的區網 IP 開，都算「電腦本機」
LOCAL_IPS = {"127.0.0.1", "::1", "::ffff:127.0.0.1"} | set(lan_ips())


def phone_url(ip=None):
    return f"http://{ip or lan_ips()[0]}:{PORT}/?k={TOKEN}"


def qr_svg(text):
    try:
        import qrcode
        import qrcode.image.svg
    except ImportError:
        return None
    try:
        img = qrcode.make(text, image_factory=qrcode.image.svg.SvgPathFillImage,
                          box_size=12, border=2)
        svg = img.to_string()
        return svg.decode("utf-8") if isinstance(svg, bytes) else svg
    except Exception:
        return None


def housekeeping():
    """每分鐘整理一次：更新電腦的 IP、清掉放太久的半成品、清掉過期的猜錯紀錄"""
    global LOCAL_IPS
    while True:
        time.sleep(60)
        try:
            LOCAL_IPS = {"127.0.0.1", "::1", "::ffff:127.0.0.1"} | set(lan_ips())
            now = time.time()
            for part in MEDIA.glob("up_*.part"):
                try:
                    if now - part.stat().st_mtime > 2 * 3600:   # 兩小時沒動 = 放棄的上傳
                        uid = part.stem[3:]
                        with lock:
                            ul = upload_locks.get(uid)
                            if ul is None or not ul.locked():
                                part.unlink(missing_ok=True)
                                upload_locks.pop(uid, None)
                except OSError:
                    pass
            with lock:
                for uid, item in list(finished_uploads.items()):
                    if now - item.get("added", now) > 24 * 3600:
                        finished_uploads.pop(uid, None)
                for ip, (n, first, until) in list(fails.items()):
                    if until < now and now - first > FAIL_WINDOW:
                        fails.pop(ip, None)
        except Exception as e:
            print(f"[整理時出錯] {e}")


# ---------- HTTP ----------
class Handler(BaseHTTPRequestHandler):
    server_version = "PhotoDrop/1.0"
    # 手機斷 Wi-Fi 時連線不一定會正常關閉，沒有逾時的話這條執行緒會永遠卡在讀資料
    timeout = 30

    def log_message(self, fmt, *args):
        pass  # 安靜一點

    # 工具
    def is_local(self):
        return self.client_address[0] in LOCAL_IPS

    def query(self):
        return urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)

    def authed(self):
        """檢查 PIN 或 QR 密鑰。猜錯太多次的來源會被暫時鎖住（self.deny_code = 429）"""
        self.deny_code = 403
        if self.is_local():
            return True
        ip, now = self.client_address[0], time.time()
        with lock:
            rec = fails.get(ip)
            if rec and rec[2] > now:
                self.deny_code = 429
                return False
        k = (self.headers.get("X-Pin") or self.query().get("k", [""])[0]).encode("utf-8", "replace")
        ok = secrets.compare_digest(k, PIN.encode()) or secrets.compare_digest(k, TOKEN.encode())
        with lock:
            if ok:
                fails.pop(ip, None)
                return True
            rec = fails.get(ip)
            if not rec or now - rec[1] > FAIL_WINDOW:
                rec = fails[ip] = [0, now, 0]
            rec[0] += 1
            if rec[0] >= FAIL_LIMIT:
                rec[2] = now + LOCK_SECS
                self.deny_code = 429
                print(f"[警告] {ip} 猜錯 PIN 太多次，先鎖 {LOCK_SECS // 60} 分鐘")
        return False

    def deny(self, as_json=True):
        if as_json:
            return self.send_json({"error": "locked" if self.deny_code == 429 else "pin"}, self.deny_code)
        return self.send_error(self.deny_code)

    def device(self):
        """這個請求來自哪支手機。電腦本機回傳 None（看得到全部）；
        手機沒帶合法的裝置 ID 回傳空字串（什麼都看不到）。"""
        if self.is_local():
            return None
        d = (self.headers.get("X-Device") or self.query().get("d", [""])[0]).lower()
        return d if d.isalnum() and 16 <= len(d) <= 64 else ""

    def drain(self, n):
        """把用不到的請求內容讀掉（太大的就不讀，直接關連線）"""
        if 0 < n <= MAX_CHUNK:
            self.rfile.read(n)
        elif n > MAX_CHUNK:
            self.close_connection = True

    def send_json(self, obj, code=200):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Connection", "close")   # 明講連線要關，Safari 才不會一直等
        self.close_connection = True
        self.end_headers()
        self.wfile.write(body)

    def send_file(self, path, ctype=None, cache=False):
        if not path.is_file():
            return self.send_error(404)
        ctype = ctype or mimetypes.guess_type(path.name)[0] or "application/octet-stream"
        size = path.stat().st_size
        start, end = 0, size - 1
        rng = self.headers.get("Range")
        if rng and rng.startswith("bytes="):
            a, _, b = rng[6:].split(",")[0].partition("-")
            try:
                if a:
                    start = int(a)
                    end = int(b) if b else size - 1
                else:
                    start = max(0, size - int(b))
                # 一次最多回 8 MB，瀏覽器會自己再要下一段，避免一條連線被大影片佔住很久
                end = min(end, size - 1, start + 8 * 1024 * 1024 - 1)
                if start > end:
                    raise ValueError
            except ValueError:
                self.send_response(416)
                self.send_header("Content-Range", f"bytes */{size}")
                self.end_headers()
                return
            self.send_response(206)
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        else:
            self.send_response(200)
        length = end - start + 1
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(length))
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "max-age=86400" if cache else "no-cache")
        self.end_headers()
        if self.command == "HEAD":
            return
        with open(path, "rb") as f:
            f.seek(start)
            left = length
            try:
                while left > 0:
                    chunk = f.read(min(1 << 16, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
            except OSError:
                # 瀏覽器讀影片時常會中途取消（跳到別的位置、改要另一段），不是錯誤
                pass

    def read_json(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n > 64 * 1024:
            self.drain(n)
            return {}
        try:
            return json.loads(self.rfile.read(n) or b"{}")
        except Exception:
            return {}

    # GET
    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        p = urllib.parse.urlparse(self.path).path
        if p in ("/", "/phone"):
            return self.send_file(STATIC / "phone.html", "text/html; charset=utf-8")
        if p == "/screen":
            return self.send_file(STATIC / "screen.html", "text/html; charset=utf-8")
        if p == "/events":
            if not self.authed():
                return self.deny(as_json=False)
            return self.sse()
        if p == "/api/state":
            if not self.authed():
                return self.deny()
            with lock:
                return self.send_json(snapshot(self.device()))
        if p == "/api/upload":
            # 手機斷線後問「收到哪裡了」
            if not self.authed():
                return self.deny()
            uid = (self.query().get("id", [""])[0]).lower()
            if not uid.isalnum() or not 8 <= len(uid) <= 40:
                return self.send_json({"error": "bad upload id"}, 400)
            if uid in finished_uploads:
                done = finished_uploads[uid]
                if not visible(done, self.device()):
                    return self.send_json({"error": "not found"}, 404)
                return self.send_json({"done": True, "item": done})
            part = MEDIA / f"up_{uid}.part"
            cur = part.stat().st_size if part.exists() else 0
            return self.send_json({"offset": cur})
        if p == "/api/connect":
            # 只給電腦本機看：手機網址與 QR Code（裡面有密鑰）
            if not self.is_local():
                return self.send_error(403)
            ips = lan_ips()
            return self.send_json({"urls": [phone_url(ip) for ip in ips], "pin": PIN,
                                   "qr": qr_svg(phone_url(ips[0]))})
        if p.startswith("/media/"):
            if not self.authed():
                return self.deny(as_json=False)
            name = Path(urllib.parse.unquote(p[7:])).name
            dev = self.device()
            with lock:
                ok = any(visible(x, dev) and name in (x["file"], x.get("poster"))
                         for x in library)
            if not ok:   # 只送清單裡的檔案，而且手機只拿得到自己傳的
                return self.send_error(404)
            return self.send_file(MEDIA / name, cache=True)
        self.send_error(404)

    def sse(self):
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream")
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Accel-Buffering", "no")
        self.end_headers()
        q = queue.Queue()
        dev = self.device()
        entry = (q, dev)
        with lock:
            listeners.append(entry)
            q.put(json.dumps(snapshot(dev), ensure_ascii=False))
        try:
            while True:
                try:
                    data = q.get(timeout=15)
                    self.wfile.write(f"data: {data}\n\n".encode())
                except queue.Empty:
                    self.wfile.write(b": ping\n\n")
                self.wfile.flush()
        except (BrokenPipeError, ConnectionResetError, OSError):
            pass
        finally:
            with lock:
                if entry in listeners:
                    listeners.remove(entry)

    def upload_chunk(self):
        """分段上傳：每段帶 X-Upload-Id / X-Offset / X-Total。
        斷線後手機從伺服器回報的 offset 接著傳，不用整支影片重來。"""
        h = self.headers
        uid = (h.get("X-Upload-Id") or "").lower()
        try:
            offset = int(h.get("X-Offset") or 0)
            total = int(h.get("X-Total") or 0)
            n = int(h.get("Content-Length") or 0)
        except ValueError:
            self.close_connection = True
            return self.send_json({"error": "bad header"}, 400)
        if not uid.isalnum() or not 8 <= len(uid) <= 40 or n > MAX_CHUNK or offset < 0:
            self.drain(n)
            return self.send_json({"error": "bad request"}, 400)
        if self.device() == "":
            self.drain(n)
            return self.send_json({"error": "請重新整理手機頁"}, 400)
        if uid in finished_uploads:
            # 最後一段其實收到了，只是回應在路上掉了 → 直接告訴手機完成
            self.drain(n)
            return self.send_json({"done": True, "item": finished_uploads[uid]})
        name = urllib.parse.unquote(h.get("X-Filename") or "file")
        ctype = (h.get("X-Type") or h.get("Content-Type") or "").split(";")[0].strip().lower()
        if not pick_ext(name, ctype):
            self.drain(n)
            return self.send_json({"error": "bad_type"}, 415)
        if total <= 0 or total > MAX_UPLOAD or offset + n > total:
            self.drain(n)
            return self.send_json({"error": "too_big", "max_mb": MAX_UPLOAD // 1048576}, 413)
        if offset == 0 and shutil.disk_usage(MEDIA).free - total < DISK_RESERVE:
            self.drain(n)
            print(f"[空間不足] 收不下 {name}（{total / 1048576:.0f} MB），電腦硬碟快滿了")
            return self.send_json({"error": "disk_full"}, 507)
        with lock:
            ulock = upload_locks.setdefault(uid, threading.Lock())
        if not ulock.acquire(timeout=self.timeout + 5):
            # 前一條斷掉的連線還沒逾時放手 → 請手機等一下再試
            self.close_connection = True
            return self.send_json({"busy": True}, 503)
        try:
            return self._write_chunk(uid, offset, total, n, name, ctype)
        finally:
            ulock.release()

    def _write_chunk(self, uid, offset, total, n, name, ctype):
        if uid in finished_uploads:
            self.drain(n)
            return self.send_json({"done": True, "item": finished_uploads[uid]})
        part = MEDIA / f"up_{uid}.part"
        cur = part.stat().st_size if part.exists() else 0

        if offset != cur:
            # 位置對不上（例如上一段其實有收到）→ 丟掉這段，告訴手機從哪裡接
            self.drain(n)
            return self.send_json({"offset": cur}, 409)

        got = 0
        try:
            with open(part, "ab") as f:
                while got < n:
                    chunk = self.rfile.read(min(1 << 16, n - got))
                    if not chunk:
                        break
                    f.write(chunk)
                    got += len(chunk)
        except (TimeoutError, OSError):
            pass
        cur += got
        if got < n:
            print(f"[上傳中斷] 收到 {cur}/{total} bytes，等手機重傳")
            self.close_connection = True
            try:
                return self.send_json({"offset": cur}, 400)
            except OSError:
                return
        if cur < total:
            return self.send_json({"offset": cur})

        # 收完了
        ext = pick_ext(name, ctype)
        kind = "video" if ext in VIDEO_EXT else "image"
        item_id = uuid.uuid4().hex[:10]
        fname = item_id + ext
        part.replace(MEDIA / fname)
        item = {"id": item_id, "name": name, "file": fname, "kind": kind,
                "added": time.time(), "owner": self.device()}
        if kind == "video":
            codec = video_codec(MEDIA / fname)
            if codec:
                item["codec"] = codec
        print(f"[上傳完成] {name}（{total / 1048576:.1f} MB）")
        if item.get("codec") == "hevc" and screen_caps["hevc"] is False:
            print(f"[注意] {name} 是 HEVC 影片，投影頁的瀏覽器目前放不出畫面。"
                  "請在 Chrome「設定 → 系統」打開「可用時使用圖形加速功能」並重新啟動 Chrome")
        with lock:
            library.append(item)
            finished_uploads[uid] = item
            upload_locks.pop(uid, None)
            save_library()
            send_state()
        return self.send_json({"done": True, "item": item})

    # POST
    def do_POST(self):
        p = urllib.parse.urlparse(self.path).path
        if not self.authed():
            self.drain(int(self.headers.get("Content-Length") or 0))
            return self.deny()

        if p == "/api/upload":
            return self.upload_chunk()

        if p == "/api/poster":
            # 影片縮圖（手機在本機截第一格），之後手機頁只載這張小圖，不載整支影片
            n = int(self.headers.get("Content-Length") or 0)
            data = self.rfile.read(n) if 0 < n <= 5 * 1024 * 1024 else b""
            if not data:
                self.drain(n)
            with lock:
                item = find(self.headers.get("X-Id") or "")
                if not visible(item, self.device()) or not data or data[:3] != b"\xff\xd8\xff":
                    return self.send_json({"error": "bad poster"}, 400)
                pname = item["id"] + "_poster.jpg"
                (MEDIA / pname).write_bytes(data)
                item["poster"] = pname
                save_library()
                send_state()
            return self.send_json({"ok": True})

        body = self.read_json()
        dev = self.device()
        if show_lock["value"] and dev is not None and p in ("/api/show", "/api/blank", "/api/video"):
            # 主持人鎖定投影：手機只能上傳，不能改大螢幕
            return self.send_json({"error": "show_locked"}, 423)
        with lock:
            if p == "/api/show":
                item = find(body.get("id"))
                if not visible(item, dev):
                    return self.send_json({"error": "not found"}, 404)
                current["id"] = item["id"]
                broadcast({"type": "show", "item": item})
            elif p == "/api/report":
                # 投影頁回報「這個檔案播不了」，轉告手機
                if dev is not None:
                    return self.send_json({"error": "screen only"}, 403)
                item = find(body.get("id"))
                name = item["name"] if item else "?"
                if body.get("error") == "nopicture":
                    print(f"[播放失敗] {name}：電腦只放得出聲音、沒有畫面。通常是 iPhone 的 HEVC 影片，"
                          "請在 Chrome「設定 → 系統」打開「可用時使用圖形加速功能」並重新啟動 Chrome")
                else:
                    print(f"[播放失敗] {name}：{body.get('error')}")
                broadcast({"type": "error", "id": body.get("id"), "name": name,
                           "kind": item["kind"] if item else "", "error": body.get("error")},
                          owner=item.get("owner") if item else False)
                return self.send_json({"ok": True})
            elif p == "/api/caps":
                # 投影頁回報瀏覽器能力（目前只看 HEVC）
                if dev is not None:
                    return self.send_json({"error": "screen only"}, 403)
                hevc = bool(body.get("hevc"))
                if screen_caps["hevc"] is not hevc:
                    screen_caps["hevc"] = hevc
                    if not hevc:
                        print("[注意] 投影頁的瀏覽器播不了 HEVC（iPhone 錄的影片常是這種）。"
                              "請在 Chrome「設定 → 系統」打開「可用時使用圖形加速功能」並重新啟動 Chrome")
            elif p == "/api/lock":
                # 只有電腦（主持人）能鎖定／解除
                if dev is not None:
                    return self.send_json({"error": "screen only"}, 403)
                show_lock["value"] = bool(body.get("on"))
                print("[投影鎖定] " + ("開啟：手機只能上傳，由主持人投影" if show_lock["value"] else "關閉：手機可以自己投影"))
            elif p == "/api/blank":
                current["id"] = None
                broadcast({"type": "blank"})
            elif p == "/api/video":
                action = body.get("action")
                if action in ("mute", "unmute"):
                    muted["value"] = action == "mute"
                broadcast({"type": "video", "action": action})
            elif p == "/api/delete":
                item = find(body.get("id"))
                if visible(item, dev):
                    library.remove(item)
                    (MEDIA / item["file"]).unlink(missing_ok=True)
                    if item.get("poster"):
                        (MEDIA / item["poster"]).unlink(missing_ok=True)
                    save_library()
                    if current["id"] == item["id"]:
                        current["id"] = None
                        broadcast({"type": "blank"})
            else:
                return self.send_json({"error": "unknown"}, 404)
            send_state()
            return self.send_json({"ok": True})


def main():
    disable_windows_quick_edit()
    server = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    server.daemon_threads = True
    threading.Thread(target=housekeeping, daemon=True).start()
    ips = lan_ips()
    line = "=" * 52
    print(line)
    print("  Photo Drop 已啟動")
    print(f"  電腦投影頁：http://localhost:{PORT}/screen")
    print(f"  電腦管理頁（看得到所有人傳的）：http://localhost:{PORT}/")
    print("  手機控制頁（手機要連同一個 Wi-Fi／熱點，網址裡含密鑰別外流）：")
    for ip in ips:
        print(f"     {phone_url(ip)}")
    print(f"  手動輸入用 PIN：{PIN}")
    print("  按 Ctrl+C 結束")
    print(line)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n掰掰！")


if __name__ == "__main__":
    main()
