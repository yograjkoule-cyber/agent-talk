"""
Desktop chat app written in Python (Tkinter).

1. Start the server first:   python server.py
2. Then start this app:      python client.py
   (run it twice, in two terminals, to chat between two accounts on one PC)

To also enable voice messages, additionally install:
    pip install sounddevice numpy
If these aren't installed, the microphone button is simply hidden and
everything else still works.
"""
import base64
import hashlib
import json
import math
import os
import queue
import re
import sys
import tempfile
import threading
import time
import traceback
import wave
import tkinter as tk
from tkinter import filedialog, simpledialog, messagebox

import requests
import websocket  # from the "websocket-client" package

import chatcrypto as cc

try:
    import sounddevice as sd
    import numpy as np
    VOICE_AVAILABLE = True
except Exception:
    VOICE_AVAILABLE = False  # the mic button is hidden if "sounddevice" isn't installed

APP_NAME = "Agent Talk"  # <- change this to your app name
SERVER = os.environ.get("CHAT_SERVER", "http://localhost:5000")  # <- address of your server

GREEN, DARK, LIGHT = "#00a884", "#075e54", "#25d366"
FONT = "Segoe UI"
FILE_MAX_BYTES = 4 * 1024 * 1024 * 1024  # 4 GB; the server enforces the same limit
DOWNLOAD_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "received_files")
VOICE_SAMPLE_RATE = 16000  # 16 kHz mono is plenty for speech and keeps files small
THEME_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "theme_prefs.json")

# Chat colors someone can type on the login screen. Not a security feature -
# purely a look-and-feel choice, saved locally per username on this PC.
THEMES = {
    "green": "#00a884", "blue": "#1877f2", "red": "#e53935", "purple": "#8e44ad",
    "pink": "#e91e8c", "orange": "#f57c00", "teal": "#00897b", "yellow": "#f2b705",
    "indigo": "#3f51b5", "maroon": "#7b241c", "black": "#333333", "gray": "#607d8b",
    "grey": "#607d8b", "brown": "#6d4c41", "cyan": "#00acc1", "navy": "#1a237e",
    "lime": "#7cb342",
}


LIGHT_PALETTE = {
    "side_bg": "white", "header_bg": "#f0f2f5", "chat_bg": "#efeae2",
    "bubble_them": "#ffffff", "text_fg": "#111111",
    "entry_bg": "white", "entry_fg": "black",
}
DARK_PALETTE = {
    "side_bg": "#202c33", "header_bg": "#202c33", "chat_bg": "#0b141a",
    "bubble_them": "#202c33", "text_fg": "#e9edef",
    "entry_bg": "#2a3942", "entry_fg": "#e9edef",
}


def human_size(n):
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024


def blend(hex_color, toward, amount):
    """Mix hex_color with 'toward' (also hex) by `amount` (0=hex_color, 1=toward)."""
    a = [int(hex_color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(toward[i:i + 2], 16) for i in (1, 3, 5)]
    mixed = [round(a[i] + (b[i] - a[i]) * amount) for i in range(3)]
    return "#%02x%02x%02x" % tuple(mixed)


def resolve_color(name):
    """A typed color name or a #hex code -> a hex color, or None if not recognized."""
    name = (name or "").strip().lower()
    if not name:
        return None
    if name in THEMES:
        return THEMES[name]
    if re.fullmatch(r"#[0-9a-f]{6}", name):
        return name
    return None


def load_theme_prefs():
    try:
        with open(THEME_FILE) as f:
            return json.load(f)
    except Exception:
        return {}


def save_theme_pref(username, accent):
    prefs = load_theme_prefs()
    prefs[username] = accent
    try:
        with open(THEME_FILE, "w") as f:
            json.dump(prefs, f)
    except Exception:
        pass  # saving the color preference failing is not worth interrupting login over


APP_LOCK_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "app_lock.json")


def load_app_lock():
    try:
        with open(APP_LOCK_FILE) as f:
            return json.load(f)
    except Exception:
        return None


def save_app_lock(pin):
    salt = os.urandom(16).hex()
    h = hashlib.sha256((salt + pin).encode()).hexdigest()
    with open(APP_LOCK_FILE, "w") as f:
        json.dump({"salt": salt, "hash": h}, f)


def check_app_lock(pin):
    data = load_app_lock()
    return bool(data) and hashlib.sha256((data["salt"] + pin).encode()).hexdigest() == data["hash"]


def clear_app_lock():
    try:
        os.remove(APP_LOCK_FILE)
    except OSError:
        pass


class ClockLogo(tk.Canvas):
    """The app logo: a clock that shows the real time, in the chosen chat color."""

    def __init__(self, parent, size=90, bg="white", accent=None):
        super().__init__(parent, width=size, height=size, bg=bg, highlightthickness=0)
        self.size = size
        self.accent = accent or GREEN
        self.dark = blend(self.accent, "#000000", 0.35)
        self.light = blend(self.accent, "#ffffff", 0.35)
        self.tick()

    def tick(self):
        if not self.winfo_exists():
            return
        s, c = self.size, self.size / 2
        self.delete("all")
        self.create_oval(2, 2, s - 2, s - 2, fill=self.accent, outline=self.accent)
        self.create_oval(s * 0.1, s * 0.1, s * 0.9, s * 0.9, fill="white", outline="white")
        for k in range(12):
            a = math.radians(k * 30)
            r1, r2 = c * 0.72, c * 0.82
            self.create_line(c + r1 * math.sin(a), c - r1 * math.cos(a),
                             c + r2 * math.sin(a), c - r2 * math.cos(a), fill=self.accent, width=2)
        t = time.localtime()
        hands = [((t.tm_hour % 12 + t.tm_min / 60) * 30, 0.45, 4, self.dark),
                 (t.tm_min * 6, 0.65, 3, self.dark),
                 (t.tm_sec * 6, 0.72, 1, self.light)]
        for deg, length, width, color in hands:
            a = math.radians(deg)
            self.create_line(c, c, c + c * length * math.sin(a), c - c * length * math.cos(a),
                             fill=color, width=width, capstyle="round")
        self.create_oval(c - 3, c - 3, c + 3, c + 3, fill=self.dark, outline=self.dark)
        self.after(1000, self.tick)


class App:
    def __init__(self, root):
        self.root = root
        root.title(APP_NAME)
        root.geometry("900x620")
        root.minsize(720, 460)
        self.q = queue.Queue()  # messages from background threads to the screen
        self.reset_state()
        if load_app_lock():
            self.build_pin_screen()
        else:
            self.build_login()

    def build_pin_screen(self):
        self.root.configure(bg="#d1d7db")
        card = tk.Frame(self.root, bg="white", padx=36, pady=28)
        card.place(relx=0.5, rely=0.5, anchor="center")
        ClockLogo(card, 70).pack()
        tk.Label(card, text="Enter app PIN", font=(FONT, 16, "bold"), bg="white").pack(pady=(12, 10))
        pin_entry = tk.Entry(card, width=18, show="*", font=(FONT, 14), justify="center")
        pin_entry.pack(pady=4, ipady=5)
        err = tk.Label(card, text="", fg="#c0392b", bg="white")
        err.pack(pady=(4, 0))

        def unlock():
            if check_app_lock(pin_entry.get()):
                card.destroy()
                self.build_login()
            else:
                err.config(text="Wrong PIN")
                pin_entry.delete(0, "end")

        tk.Button(card, text="Unlock", command=unlock, bg=GREEN, fg="white", relief="flat",
                  padx=20, pady=6).pack(pady=(14, 0))
        pin_entry.bind("<Return>", lambda e: unlock())
        pin_entry.focus()

    def reset_state(self):
        self.mode = "login"
        self.token = self.me = self.priv = self.my_pub = self.ws = self.peer = None
        self.users, self.online, self.rows, self.unread, self.keys = {}, set(), [], {}, {}
        self.groups, self.group_keys, self.group_raw_keys = {}, {}, {}  # gid -> info, gid -> AESGCM, gid -> raw bytes
        self.files = {}  # transfer_id -> info dict, for files sent/received
        self.msg_info = {}  # msg_id -> {"text", "mine", "row"}, for delete/forward
        self.recording = None
        self.accent, self.bubble = GREEN, "#d9fdd3"
        self.chat_cache = {}  # row -> ordered list of rendered item dicts, for search
        self.last_seen = {}  # username -> unix timestamp or None
        self.dark_mode = False
        self.base_sub, self.last_typing = "", 0

    # ------------------------------------------------------------ server calls
    def api(self, method, path, body=None):
        headers = {"Authorization": "Bearer " + self.token} if self.token else {}
        try:
            r = requests.request(method, SERVER + path, json=body, headers=headers, timeout=10)
        except requests.RequestException:
            raise RuntimeError("Cannot reach the server. Is server.py running?")
        try:
            data = r.json()
        except ValueError:
            data = {}
        if not r.ok:
            raise RuntimeError(data.get("error", "Request failed"))
        return data

    # ------------------------------------------------------------ login screen
    def build_login(self):
        self.root.configure(bg="#d1d7db")
        card = tk.Frame(self.root, bg="white", padx=36, pady=28)
        card.place(relx=0.5, rely=0.5, anchor="center")
        self.login_frame = card
        ClockLogo(card, 90).pack()
        tk.Label(card, text=APP_NAME, font=(FONT, 20, "bold"), fg=GREEN, bg="white").pack(pady=(6, 0))
        tk.Label(card, text="Private. End-to-end encrypted.", fg="#667781", bg="white").pack(pady=(0, 12))
        self.u = tk.Entry(card, width=30, font=(FONT, 11))
        self.u.pack(pady=4, ipady=5)
        self.p = tk.Entry(card, width=30, show="*", font=(FONT, 11))
        self.p.pack(pady=4, ipady=5)
        tk.Label(card, text="Username: a-z, 0-9, _ (3-20)   Password: 10+ characters",
                 fg="#8696a0", bg="white", font=(FONT, 8)).pack()
        self.color_entry = tk.Entry(card, width=30, font=(FONT, 11))
        self.color_entry.pack(pady=(10, 2), ipady=5)
        tk.Label(card, text="Chat color (optional): blue, red, purple, pink, orange, teal...",
                 fg="#8696a0", bg="white", font=(FONT, 8)).pack()
        self.go_btn = tk.Button(card, text="Log in", command=self.submit, bg=GREEN, fg="white",
                                relief="flat", padx=20, pady=6, font=(FONT, 11, "bold"))
        self.go_btn.pack(pady=(12, 4))
        self.msg = tk.Label(card, text="", fg="#c0392b", bg="white", wraplength=280)
        self.msg.pack()
        self.switch_btn = tk.Label(card, text="New here? Create an account", fg=GREEN, bg="white", cursor="hand2")
        self.switch_btn.pack(pady=(6, 0))
        self.switch_btn.bind("<Button-1>", lambda e: self.toggle_mode())
        self.p.bind("<Return>", lambda e: self.submit())
        pin_label = "\U0001F512 Remove app PIN" if load_app_lock() else "\U0001F512 Set an app PIN"
        pin_link = tk.Label(card, text=pin_label, fg="#8696a0", bg="white", font=(FONT, 8), cursor="hand2")
        pin_link.pack(pady=(10, 0))
        pin_link.bind("<Button-1>", lambda e: self.open_pin_settings())
        self.u.focus()

    def open_pin_settings(self):
        win = tk.Toplevel(self.root)
        win.title("App PIN")
        win.geometry("260x220")
        if load_app_lock():
            tk.Label(win, text="An app PIN is set.").pack(pady=(16, 6))

            def remove():
                clear_app_lock()
                win.destroy()
                self.login_frame.destroy()
                self.build_login()

            tk.Button(win, text="Remove PIN", command=remove, fg="#c0392b", relief="flat").pack(pady=10)
        else:
            tk.Label(win, text="Choose a PIN (4+ digits).\nYou'll need it every time you open this app.",
                     wraplength=230, justify="center").pack(pady=(14, 6))
            p1 = tk.Entry(win, show="*", justify="center"); p1.pack(pady=4)
            p2 = tk.Entry(win, show="*", justify="center"); p2.pack(pady=4)
            err = tk.Label(win, text="", fg="#c0392b"); err.pack()

            def save():
                a, b = p1.get(), p2.get()
                if len(a) < 4 or not a.isdigit():
                    return err.config(text="PIN must be 4+ digits")
                if a != b:
                    return err.config(text="PINs don't match")
                save_app_lock(a)
                win.destroy()
                self.login_frame.destroy()
                self.build_login()

            tk.Button(win, text="Set PIN", command=save, bg=GREEN, fg="white", relief="flat").pack(pady=10)

    def say(self, text, color="#c0392b"):
        self.msg.config(text=text, fg=color)

    def toggle_mode(self):
        self.mode = "register" if self.mode == "login" else "login"
        login = self.mode == "login"
        self.go_btn.config(text="Log in" if login else "Create account")
        self.switch_btn.config(text="New here? Create an account" if login else "Already have an account? Log in")
        self.say("")

    def submit(self):
        username, password = self.u.get().strip().lower(), self.p.get()
        color_text = self.color_entry.get().strip()
        if not re.fullmatch(r"[a-z0-9_]{3,20}", username):
            return self.say("Username: 3-20 letters, numbers or _")
        if len(password) < 10:
            return self.say("Password must be at least 10 characters")
        color_hex = None
        if color_text:
            color_hex = resolve_color(color_text)
            if not color_hex:
                return self.say(f"Unknown color \u201c{color_text}\u201d \u2014 try blue, red, purple, pink...")
        self.say("Please wait...", "#667781")
        self.go_btn.config(state="disabled")
        threading.Thread(target=self.auth_worker, args=(username, password, color_hex), daemon=True).start()

    def auth_worker(self, username, password, color_hex):
        """Runs in a background thread so the window does not freeze."""
        try:
            wrap_key, auth = cc.derive_secrets(username, password)
            if self.mode == "register":
                priv = cc.new_private_key()
                pub = cc.public_jwk(priv.public_key())
                r = self.api("POST", "/api/register", {
                    "username": username, "auth": auth, "public_key": json.dumps(pub),
                    "wrapped_key": cc.lock_private_key(priv, wrap_key)})
            else:
                r = self.api("POST", "/api/login", {"username": username, "auth": auth})
                try:
                    priv = cc.unlock_private_key(r["wrapped_key"], wrap_key)
                except Exception:
                    raise RuntimeError("Could not unlock your keys")
                pub = json.loads(r["public_key"])
            accent = color_hex or load_theme_prefs().get(username) or GREEN
            save_theme_pref(username, accent)
            self.q.put(("authed", username, r["token"], priv, pub, accent))
        except Exception as e:
            self.q.put(("autherr", str(e)))

    def apply_theme(self, accent):
        self.accent = accent
        self.bubble = blend(accent, "#ffffff", 0.84)

    # ------------------------------------------------------------ chat screen
    def build_chat(self):
        self.login_frame.destroy()
        self.root.configure(bg="white")
        self.side_frame = tk.Frame(self.root, width=270, bg="white")
        self.side_frame.pack(side="left", fill="y")
        self.side_frame.pack_propagate(False)
        self.top_bar = tk.Frame(self.side_frame, bg="#f0f2f5")
        self.top_bar.pack(fill="x")
        ClockLogo(self.top_bar, 38, bg="#f0f2f5", accent=self.accent).pack(side="left", padx=8, pady=8)
        self.me_label = tk.Label(self.top_bar, text=f"{APP_NAME}\n@{self.me}", justify="left", bg="#f0f2f5",
                                 font=(FONT, 10, "bold"))
        self.me_label.pack(side="left")
        tk.Button(self.top_bar, text="Log out", command=self.logout, relief="flat",
                  bg="#f0f2f5").pack(side="right", padx=4)
        self.dark_btn = tk.Button(self.top_bar, text="\U0001F319", command=self.toggle_dark_mode,
                                  relief="flat", bg="#f0f2f5")
        self.dark_btn.pack(side="right", padx=4)

        self.toolbar = tk.Frame(self.side_frame, bg="white")
        self.toolbar.pack(fill="x")
        tk.Button(self.toolbar, text="+ New Group", command=self.open_new_group, relief="flat",
                  bg="white", fg=self.accent).pack(side="left", padx=6, pady=4)

        self.listbox = tk.Listbox(self.side_frame, font=(FONT, 12), activestyle="none", borderwidth=0,
                                  highlightthickness=0, selectbackground="#e9edef", selectforeground="black")
        self.listbox.pack(fill="both", expand=True)
        self.listbox.bind("<<ListboxSelect>>", self.on_pick)

        self.main_frame = tk.Frame(self.root, bg="#efeae2")
        self.main_frame.pack(side="left", fill="both", expand=True)
        self.head_frame = tk.Frame(self.main_frame, bg="#f0f2f5")
        self.head_frame.pack(fill="x")
        head_top = tk.Frame(self.head_frame, bg="#f0f2f5")
        head_top.pack(fill="x", padx=12, pady=(8, 0))
        self.peer_label = tk.Label(head_top, text="Select a chat", font=(FONT, 12, "bold"), bg="#f0f2f5", anchor="w")
        self.peer_label.pack(side="left", fill="x", expand=True)
        self.manage_btn = tk.Button(head_top, text="\u2699 Manage", command=self.open_group_manage,
                                    relief="flat", bg="#f0f2f5", fg=self.accent)
        self.search_btn = tk.Button(head_top, text="\U0001F50D", command=self.toggle_search,
                                    relief="flat", bg="#f0f2f5")
        self.search_btn.pack(side="right", padx=2)
        self.sub = tk.Label(self.head_frame, text="", font=(FONT, 9), fg="#667781", bg="#f0f2f5", anchor="w")
        self.sub.pack(fill="x", padx=12, pady=(0, 8))
        self.search_bar = tk.Frame(self.head_frame, bg="#f0f2f5")
        self.search_entry = tk.Entry(self.search_bar, font=(FONT, 10))
        self.search_entry.pack(side="left", fill="x", expand=True, padx=(12, 6), pady=(0, 8))
        self.search_entry.bind("<KeyRelease>", lambda e: self.run_search())
        tk.Button(self.search_bar, text="\u2715", command=self.toggle_search, relief="flat",
                  bg="#f0f2f5").pack(side="right", padx=(0, 12), pady=(0, 8))

        self.bar_frame = tk.Frame(self.main_frame, bg="#f0f2f5")
        self.bar_frame.pack(side="bottom", fill="x")
        tk.Button(self.bar_frame, text="\U0001F4CE", command=self.attach_file, relief="flat",
                  bg="#f0f2f5", font=(FONT, 12)).pack(side="left", padx=(10, 0), pady=10)
        if VOICE_AVAILABLE:
            self.mic_btn = tk.Button(self.bar_frame, text="\U0001F3A4", command=self.toggle_recording, relief="flat",
                                     bg="#f0f2f5", font=(FONT, 12))
            self.mic_btn.pack(side="left", pady=10)
        self.entry = tk.Entry(self.bar_frame, font=(FONT, 12))
        self.entry.pack(side="left", fill="x", expand=True, padx=10, pady=10, ipady=6)
        tk.Button(self.bar_frame, text="Send", command=self.send, bg=self.accent, fg="white", relief="flat",
                  padx=16, pady=4).pack(side="right", padx=10)
        self.entry.bind("<Return>", lambda e: self.send())
        self.entry.bind("<Key>", self.on_key)

        self.text = tk.Text(self.main_frame, state="disabled", wrap="word", bg="#efeae2", borderwidth=0,
                            highlightthickness=0, font=(FONT, 11), padx=10, pady=8)
        self.text.pack(fill="both", expand=True)
        self.text.tag_configure("me", justify="right", background=self.bubble, rmargin=12, spacing1=8)
        self.text.tag_configure("them", justify="left", background="#ffffff", lmargin1=12, lmargin2=12, spacing1=8)
        self.text.tag_configure("time_me", justify="right", foreground="#667781", font=(FONT, 8), rmargin=12)
        self.text.tag_configure("time_them", justify="left", foreground="#667781", font=(FONT, 8), lmargin1=12)

    def toggle_search(self):
        if self.search_bar.winfo_ismapped():
            self.search_bar.pack_forget()
            self.search_entry.delete(0, "end")
            self.run_search()
        else:
            self.search_bar.pack(fill="x")
            self.search_entry.focus()

    def run_search(self):
        if not self.peer:
            return
        self.render_chat_items(self.peer, self.chat_cache.get(self.peer, []), self.search_entry.get())

    def toggle_dark_mode(self):
        self.dark_mode = not self.dark_mode
        p = DARK_PALETTE if self.dark_mode else LIGHT_PALETTE
        self.dark_btn.config(text="\u2600" if self.dark_mode else "\U0001F319")
        self.root.configure(bg=p["side_bg"])
        for w in (self.side_frame, self.top_bar, self.toolbar):
            w.configure(bg=p["side_bg"] if w is not self.top_bar else p["header_bg"])
        self.me_label.configure(bg=p["header_bg"], fg=p["text_fg"])
        self.dark_btn.configure(bg=p["header_bg"], fg=p["text_fg"])
        self.listbox.configure(bg=p["side_bg"], fg=p["text_fg"])
        self.main_frame.configure(bg=p["chat_bg"])
        self.head_frame.configure(bg=p["header_bg"])
        for w in self.head_frame.winfo_children():
            w.configure(bg=p["header_bg"])
            for w2 in w.winfo_children():
                try:
                    w2.configure(bg=p["header_bg"])
                except Exception:
                    pass
        self.peer_label.configure(fg=p["text_fg"])
        self.bar_frame.configure(bg=p["header_bg"])
        for w in self.bar_frame.winfo_children():
            if w is not self.entry:
                w.configure(bg=p["header_bg"])
        self.entry.configure(bg=p["entry_bg"], fg=p["entry_fg"], insertbackground=p["entry_fg"])
        self.search_entry.configure(bg=p["entry_bg"], fg=p["entry_fg"], insertbackground=p["entry_fg"])
        self.text.configure(bg=p["chat_bg"])
        self.text.tag_configure("them", background=p["bubble_them"])
        self.refresh_list()
        if self.peer:
            self.render_chat_items(self.peer, self.chat_cache.get(self.peer, []))

    def load_users_sync(self):
        r = self.api("GET", "/api/users")
        for u in r["users"]:
            self.users[u["username"]] = json.loads(u["public_key"])
            self.last_seen[u["username"]] = u.get("last_seen")
        self.online = set(r["online"])
        self.load_groups_sync()  # also refreshes the list

    def last_seen_text(self, username):
        ts = self.last_seen.get(username)
        if not ts:
            return "offline"
        dt = time.localtime(ts)
        today = time.localtime()
        if dt.tm_yday == today.tm_yday and dt.tm_year == today.tm_year:
            return "last seen today at " + time.strftime("%H:%M", dt)
        return "last seen " + time.strftime("%d %b, %H:%M", dt)

    def load_groups_sync(self):
        r = self.api("GET", "/api/groups")
        self.groups = {g["id"]: g for g in r["groups"]}
        self.refresh_list()

    def group_key_bytes(self, gid):
        if gid not in self.group_raw_keys:
            g = self.groups[gid]
            # the creator's private key was used to lock this key, so their public key unlocks it
            self.group_raw_keys[gid] = cc.unwrap_group_key(g["wrapped_key"], self.priv, self.users[g["creator"]])
        return self.group_raw_keys[gid]

    def group_key(self, gid):
        if gid not in self.group_keys:
            self.group_keys[gid] = cc.group_aead(self.group_key_bytes(gid))
        return self.group_keys[gid]

    def refresh_list(self):
        people = sorted(n for n in self.users if n != self.me)
        groups = sorted(self.groups.values(), key=lambda g: g["name"])
        self.rows = [("group", g["id"]) for g in groups] + [("dm", n) for n in people]
        self.listbox.delete(0, "end")
        for i, row in enumerate(self.rows):
            if row[0] == "group":
                g = self.groups[row[1]]
                badge = f"   ({self.unread.get(row,0)} new)" if self.unread.get(row) else ""
                self.listbox.insert("end", f" \U0001F465  {g['name']}{badge}")
                self.listbox.itemconfig(i, fg="#111111")
            else:
                n = row[1]
                dot = "\u25CF" if n in self.online else "\u25CB"
                badge = f"   ({self.unread.get(row,0)} new)" if self.unread.get(row) else ""
                self.listbox.insert("end", f" {dot}  {n}{badge}")
                self.listbox.itemconfig(i, fg="#111111" if n in self.online else "#8696a0")
        if self.peer in self.rows:
            self.listbox.selection_set(self.rows.index(self.peer))

    def on_pick(self, _event):
        sel = self.listbox.curselection()
        if not sel:
            return
        row = self.rows[sel[0]]
        if row[0] == "dm":
            self.open_dm(row[1])
        else:
            self.open_group(row[1])

    def key_for(self, peer):
        if peer not in self.keys:
            self.keys[peer] = cc.chat_key(self.priv, self.users[peer])
        return self.keys[peer]

    def clear_chat_view(self):
        self.text.config(state="normal")
        self.text.delete("1.0", "end")
        self.text.config(state="disabled")

    def open_dm(self, name):
        self.peer = ("dm", name)
        self.unread[self.peer] = 0
        self.chat_cache[self.peer] = []
        self.peer_label.config(text=name)
        self.manage_btn.pack_forget()
        self.search_bar.pack_forget()
        self.search_entry.delete(0, "end")
        self.clear_chat_view()
        try:
            status = "online" if name in self.online else self.last_seen_text(name)
            self.base_sub = f"End-to-end encrypted  |  {status}  |  Safety code: " + cc.safety_code(self.my_pub, self.users[name])
            self.sub.config(text=self.base_sub)
            for item in self.api("GET", "/api/history/" + name)["items"]:
                self.show_history_item(self.peer, item)
        except Exception as e:
            self.sub.config(text="Error: " + str(e))
        self.refresh_list()
        self.entry.focus()

    def open_group(self, gid):
        self.peer = ("group", gid)
        self.unread[self.peer] = 0
        self.chat_cache[self.peer] = []
        g = self.groups[gid]
        self.peer_label.config(text="\U0001F465 " + g["name"])
        if g["creator"] == self.me:
            self.manage_btn.pack(side="right")
        else:
            self.manage_btn.pack_forget()
        self.search_bar.pack_forget()
        self.search_entry.delete(0, "end")
        self.clear_chat_view()
        try:
            self.group_key(gid)  # unlock now so any error shows up right away
            self.base_sub = "End-to-end encrypted group  |  Members: " + ", ".join(g["members"])
            self.sub.config(text=self.base_sub)
            for item in self.api("GET", f"/api/group/{gid}/history")["items"]:
                self.show_history_item(self.peer, item)
        except Exception as e:
            self.sub.config(text="Error: " + str(e))
        self.refresh_list()
        self.entry.focus()

    def show_history_item(self, row, item):
        if item["msgkind"] == "text":
            self.show_text(row, item)
        else:
            self.files[item["transfer_id"]] = {**item, "row": row, "downloaded_path": None, "downloading": False}
            name = "Voice message" if item.get("category") == "voice" else item["name"]
            self.cache_item(row, {"kind": "file", "text": name, "mine": item["sender"] == self.me,
                                  "ts": item["ts"], "transfer_id": item["transfer_id"]})
            self.render_file_line(row, item["transfer_id"])

    def cache_item(self, row, item):
        self.chat_cache.setdefault(row, []).append(item)

    def render_chat_items(self, row, items, filter_query=""):
        self.clear_chat_view()
        q = (filter_query or "").strip().lower()
        for it in items:
            if q and q not in it["text"].lower():
                continue
            if it["kind"] == "text":
                self.render_text(it["text"], it["mine"], it["ts"], it.get("id"), row, it.get("read"))
            else:
                self.render_file_line(row, it["transfer_id"])

    # ---- plain text messages ----
    def render_text(self, text, mine, ts, msg_id=None, row=None, read=None):
        side = "me" if mine else "them"
        tag = f"msg_{msg_id}" if msg_id is not None else None
        tags = (side, tag) if tag else (side,)
        display = text
        if mine and read is not None:
            display = text + ("  \u2713\u2713" if read else "  \u2713")
        self.text.config(state="normal")
        self.text.insert("end", f" {display} ", tags)
        self.text.insert("end", "\n", tags)
        self.text.insert("end", time.strftime("%H:%M", time.localtime(ts)), ("time_" + side,) + ((tag,) if tag else ()))
        self.text.insert("end", "\n", tags)
        self.text.config(state="disabled")
        self.text.see("end")
        if tag:
            self.msg_info[msg_id] = {"text": text, "mine": mine, "row": row}
            self.text.tag_bind(tag, "<Button-3>", lambda e, mid=msg_id: self.show_msg_menu(e, mid))

    def update_message_ticks(self, msg_id, text, side):
        tag = f"msg_{msg_id}"
        ranges = self.text.tag_ranges(tag)
        if not ranges:
            return  # that chat isn't open right now; it will show correctly next time it's opened
        start = ranges[0]
        try:
            original = f" {text}  \u2713 "
            cut = self.text.index(f"{start} + {len(original) + 1} chars")
            self.text.config(state="normal")
            self.text.delete(start, cut)
            self.text.insert(start, f" {text}  \u2713\u2713 \n", (side, tag))
            self.text.config(state="disabled")
        except Exception:
            pass  # cosmetic only; the correct tick still shows next time this chat is reopened

    def mark_read_in_cache(self, msg_id):
        for row, items in self.chat_cache.items():
            for it in items:
                if it.get("kind") == "text" and it.get("id") == msg_id:
                    it["read"] = True
                    if row == self.peer:
                        self.update_message_ticks(msg_id, it["text"], "me")
                    return

    def show_text(self, row, m):
        mine = m["sender"] == self.me
        read = bool(m.get("read_ts")) if (row[0] == "dm" and mine) else None
        if m.get("deleted"):
            text = "\U0001F6AB This message was deleted"
            self.cache_item(row, {"kind": "text", "text": text, "mine": mine, "ts": m["ts"], "id": None})
            self.render_text(text, mine, m["ts"])
            return
        what, who = row
        key = self.key_for(who) if what == "dm" else self.group_key(who)
        try:
            text = cc.decrypt(key, m["iv"], m["ct"])
        except Exception:
            text = "(!) Could not decrypt this message"
        self.cache_item(row, {"kind": "text", "text": text, "mine": mine, "ts": m["ts"],
                              "id": m.get("id"), "read": read})
        self.render_text(text, mine, m["ts"], m.get("id"), row, read)
        if what == "dm" and not mine and m.get("id") is not None and self.ws:
            try:
                self.ws.send(json.dumps({"type": "read", "id": m["id"]}))
            except Exception:
                pass

    def show_dm(self, m):
        self.show_text(("dm", m["receiver"] if m["sender"] == self.me else m["sender"]), m)

    def show_group(self, gid, m):
        self.show_text(("group", gid), m)

    def send_text_to(self, row, text):
        what, who = row
        try:
            if what == "dm":
                iv, ct = cc.encrypt(self.key_for(who), text)
                self.ws.send(json.dumps({"type": "msg", "to": who, "iv": iv, "ct": ct}))
            else:
                iv, ct = cc.encrypt(self.group_key(who), text)
                self.ws.send(json.dumps({"type": "gmsg", "group_id": who, "iv": iv, "ct": ct}))
        except Exception as e:
            messagebox.showerror(APP_NAME, f"Could not send: {e}")

    def send(self):
        text = self.entry.get().strip()
        if not text or not self.peer or not self.ws:
            return
        self.send_text_to(self.peer, text)
        self.entry.delete(0, "end")

    # ---- delete and forward, via right-click on a message ----
    def show_msg_menu(self, event, msg_id):
        info = self.msg_info.get(msg_id)
        if not info:
            return
        menu = tk.Menu(self.root, tearoff=0)
        menu.add_command(label="Forward", command=lambda: self.open_forward_dialog(info["text"]))
        if info["mine"]:
            menu.add_command(label="Delete", command=lambda: self.delete_message(msg_id, info["row"]))
        menu.tk_popup(event.x_root, event.y_root)

    def delete_message(self, msg_id, row):
        what, who = row
        path = f"/api/messages/{msg_id}/delete" if what == "dm" else f"/api/group-messages/{msg_id}/delete"
        try:
            self.api("POST", path)
        except Exception as e:
            return messagebox.showerror(APP_NAME, str(e))
        self.replace_message_text(msg_id, "\U0001F6AB This message was deleted")

    def replace_message_text(self, msg_id, new_text):
        tag = f"msg_{msg_id}"
        ranges = self.text.tag_ranges(tag)
        if not ranges:
            return  # that chat isn't open right now; it will show correctly next time it's opened
        start, end = ranges[0], ranges[-1]
        self.text.config(state="normal")
        self.text.delete(start, end)
        self.text.insert(start, f" {new_text} \n", tag)
        self.text.config(state="disabled")

    def open_forward_dialog(self, text):
        if not self.users and not self.groups:
            return messagebox.showinfo(APP_NAME, "No one to forward to yet.")
        win = tk.Toplevel(self.root)
        win.title("Forward message")
        win.geometry("280x360")
        tk.Label(win, text="Forward to:").pack(pady=(10, 4))
        box = tk.Listbox(win)
        box.pack(fill="both", expand=True, padx=10)
        targets = [("dm", n) for n in sorted(x for x in self.users if x != self.me)]
        targets += [("group", gid) for gid in self.groups]
        for kind, who in targets:
            box.insert("end", who if kind == "dm" else "\U0001F465 " + self.groups[who]["name"])

        def do_forward():
            sel = box.curselection()
            if not sel:
                return
            self.send_text_to(targets[sel[0]], text)
            win.destroy()

        tk.Button(win, text="Forward", command=do_forward, bg=self.accent, fg="white",
                  relief="flat").pack(pady=10)

    # ---- files, sent and received in small encrypted pieces ----
    def render_file_line(self, row, transfer_id):
        info = self.files[transfer_id]
        mine = info["sender"] == self.me
        side = "me" if mine else "them"
        if info.get("category") == "voice":
            icon, kind_word = "\U0001F3A4 Voice message", "play"
        else:
            icon, kind_word = f"\U0001F4CE {info['name']}", "download"
        label = f" {icon}  ({human_size(info['size'])})"
        label += "  \u2014 sent" if mine else f"  \u2014 click to {kind_word}"
        tag = f"file_{transfer_id}"
        self.text.config(state="normal")
        self.text.insert("end", label, (side, tag))
        self.text.insert("end", "\n")
        self.text.insert("end", time.strftime("%H:%M", time.localtime(info["ts"])), "time_" + side)
        self.text.insert("end", "\n")
        self.text.config(state="disabled")
        self.text.see("end")
        if not mine:
            self.text.tag_configure(tag, underline=1)
            self.text.tag_bind(tag, "<Enter>", lambda e: self.text.config(cursor="hand2"))
            self.text.tag_bind(tag, "<Leave>", lambda e: self.text.config(cursor=""))
            self.text.tag_bind(tag, "<Button-1>", lambda e, t=transfer_id: self.on_file_click(t))

    def append_note(self, row, text):
        if row == self.peer:
            self.text.config(state="normal")
            self.text.insert("end", f" {text} \n", "them")
            self.text.config(state="disabled")
            self.text.see("end")

    def attach_file(self):
        if not self.peer:
            return messagebox.showinfo(APP_NAME, "Open a chat first.")
        path = filedialog.askopenfilename(title="Choose a file to send")
        if not path:
            return
        try:
            size = os.path.getsize(path)
        except OSError as e:
            return messagebox.showerror(APP_NAME, f"Could not read that file: {e}")
        if size > FILE_MAX_BYTES:
            return messagebox.showerror(APP_NAME, "That file is over the 4 GB limit.")
        self.start_sending(path, os.path.basename(path), size, "file")

    def toggle_recording(self):
        if self.recording is not None:
            self.stop_recording()
            return
        if not self.peer:
            return messagebox.showinfo(APP_NAME, "Open a chat first.")
        frames = []

        def callback(indata, frame_count, time_info, status):
            frames.append(indata.copy())

        try:
            stream = sd.InputStream(samplerate=VOICE_SAMPLE_RATE, channels=1, dtype="int16", callback=callback)
            stream.start()
        except Exception as e:
            return messagebox.showerror(APP_NAME, f"Could not access the microphone: {e}")
        self.recording = {"stream": stream, "frames": frames, "row": self.peer, "started": time.time()}
        self.mic_btn.config(text="\u23F9", fg="#c0392b")

    def stop_recording(self):
        rec, self.recording = self.recording, None
        self.mic_btn.config(text="\U0001F3A4", fg="black")
        try:
            rec["stream"].stop()
            rec["stream"].close()
        except Exception:
            pass
        duration = time.time() - rec["started"]
        if duration < 0.4 or not rec["frames"]:
            return  # too short to be a real message; quietly drop it
        audio = np.concatenate(rec["frames"], axis=0)
        path = os.path.join(tempfile.gettempdir(), f"voice_{int(time.time())}.wav")
        with wave.open(path, "wb") as wf:
            wf.setnchannels(1)
            wf.setsampwidth(2)  # 16-bit samples
            wf.setframerate(VOICE_SAMPLE_RATE)
            wf.writeframes(audio.tobytes())
        size = os.path.getsize(path)
        mins, secs = divmod(int(duration), 60)
        name = f"Voice message ({mins}:{secs:02d}).wav"
        self.start_sending(path, name, size, "voice", row=rec["row"])

    def start_sending(self, path, name, size, category, row=None):
        """Registers a transfer with the server, then uploads the file in the background."""
        row = row or self.peer
        try:
            what, who = row
            body = {"kind": what, "name": name, "size": size, "category": category}
            body["to" if what == "dm" else "group_id"] = who
            r = self.api("POST", "/api/files", body)
        except Exception as e:
            return messagebox.showerror(APP_NAME, f"Could not start sending: {e}")
        key = self.key_for(who) if what == "dm" else self.group_key(who)
        threading.Thread(
            target=self.upload_worker,
            args=(row, path, r["transfer_id"], r["chunk_size"], r["total_chunks"], key, name, size, category),
            daemon=True,
        ).start()

    def upload_worker(self, row, path, transfer_id, chunk_size, total_chunks, key, name, size, category):
        """Runs in a background thread: reads, encrypts and uploads the file piece by piece."""
        try:
            with open(path, "rb") as f:
                for idx in range(total_chunks):
                    piece = f.read(chunk_size)
                    b64 = base64.b64encode(piece).decode()
                    iv, ct = cc.encrypt(key, b64)
                    self.api("POST", f"/api/files/{transfer_id}/chunk/{idx}", {"iv": iv, "ct": ct})
            self.q.put(("upload_done", row, transfer_id, name, size, category))
        except Exception as e:
            self.q.put(("upload_error", row, name, str(e)))

    def fetch_file_meta(self, transfer_id):
        try:
            meta = self.api("GET", f"/api/files/{transfer_id}")
            self.q.put(("file_meta", transfer_id, meta))
        except Exception:
            pass  # the file will still show up next time this chat's history is loaded

    def make_download_path(self, name):
        os.makedirs(DOWNLOAD_DIR, exist_ok=True)
        safe = re.sub(r"[^A-Za-z0-9 ._-]", "_", name)[:120] or "file"
        path = os.path.join(DOWNLOAD_DIR, safe)
        base, ext = os.path.splitext(path)
        n = 1
        while os.path.exists(path):
            path = f"{base} ({n}){ext}"
            n += 1
        return path

    def on_file_click(self, transfer_id):
        info = self.files.get(transfer_id)
        if not info:
            return
        if info["downloaded_path"]:
            return messagebox.showinfo(APP_NAME, f"Already saved to:\n{info['downloaded_path']}")
        if info["downloading"]:
            return messagebox.showinfo(APP_NAME, "Already downloading...")
        info["downloading"] = True
        what, who = info["row"]
        # a file is only clickable when someone else sent it, so info["sender"] is always the other party
        key = self.key_for(info["sender"]) if what == "dm" else self.group_key(who)
        dest = self.make_download_path(info["name"])
        threading.Thread(
            target=self.download_worker,
            args=(transfer_id, dest, info["total_chunks"], key),
            daemon=True,
        ).start()

    def download_worker(self, transfer_id, dest, total_chunks, key):
        try:
            with open(dest, "wb") as f:
                for idx in range(total_chunks):
                    c = self.api("GET", f"/api/files/{transfer_id}/chunk/{idx}")
                    plain = cc.decrypt(key, c["iv"], c["ct"])
                    f.write(base64.b64decode(plain))
            self.q.put(("download_done", transfer_id, dest))
        except Exception as e:
            try:
                os.remove(dest)
            except OSError:
                pass
            self.q.put(("download_error", transfer_id, str(e)))

    def on_key(self, event):
        if not self.peer or not self.ws or event.keysym == "Return" or time.time() - self.last_typing <= 1.5:
            return
        self.last_typing = time.time()
        what, who = self.peer
        try:
            if what == "dm":
                self.ws.send(json.dumps({"type": "typing", "to": who}))
            else:
                self.ws.send(json.dumps({"type": "gtyping", "group_id": who}))
        except Exception:
            pass

    def open_new_group(self):
        others = sorted(n for n in self.users if n != self.me)
        if len(others) < 1:
            return messagebox.showinfo(APP_NAME, "No other users to add yet.")
        win = tk.Toplevel(self.root)
        win.title("New group")
        win.geometry("280x380")
        tk.Label(win, text="Group name").pack(pady=(10, 0))
        name_entry = tk.Entry(win)
        name_entry.pack(fill="x", padx=10)
        tk.Label(win, text="Members").pack(pady=(10, 0))
        box = tk.Listbox(win, selectmode="multiple")
        for n in others:
            box.insert("end", n)
        box.pack(fill="both", expand=True, padx=10, pady=(0, 10))

        def create():
            name = name_entry.get().strip()
            picked = [others[i] for i in box.curselection()]
            if not name or not picked:
                return messagebox.showerror(APP_NAME, "Give the group a name and pick at least one member.")
            try:
                raw = cc.group_key_bytes()
                members = picked + [self.me]
                wrapped_keys = {m: cc.wrap_group_key(raw, self.priv, self.users[m]) for m in members}
                self.api("POST", "/api/groups", {"name": name, "wrapped_keys": wrapped_keys})
                win.destroy()
                self.load_groups_sync()
            except Exception as e:
                messagebox.showerror(APP_NAME, str(e))

        tk.Button(win, text="Create", command=create, bg=self.accent, fg="white", relief="flat").pack(pady=(0, 10))

    def open_group_manage(self):
        if not self.peer or self.peer[0] != "group":
            return
        gid = self.peer[1]
        g = self.groups[gid]
        win = tk.Toplevel(self.root)
        win.title(g["name"] + " - Manage group")
        win.geometry("300x400")
        tk.Label(win, text="Members (you are the admin)", font=(FONT, 10, "bold")).pack(pady=(10, 4))
        members_frame = tk.Frame(win)
        members_frame.pack(fill="both", expand=True, padx=10)

        def remove(username):
            try:
                self.api("POST", f"/api/group/{gid}/remove", {"username": username})
                win.destroy()
                self.load_groups_sync()
            except Exception as e:
                messagebox.showerror(APP_NAME, str(e))

        for m in g["members"]:
            row = tk.Frame(members_frame)
            row.pack(fill="x", pady=2)
            label = m + ("  (admin)" if m == g["creator"] else "")
            tk.Label(row, text=label, anchor="w").pack(side="left", fill="x", expand=True)
            if m != self.me:
                tk.Button(row, text="Remove", fg="#c0392b", relief="flat",
                          command=lambda u=m: remove(u)).pack(side="right")

        tk.Label(win, text="Add a member").pack(pady=(14, 2))
        add_row = tk.Frame(win)
        add_row.pack(fill="x", padx=10)
        others = sorted(n for n in self.users if n not in g["members"])
        chosen = tk.StringVar(value=others[0] if others else "")
        if others:
            tk.OptionMenu(add_row, chosen, *others).pack(side="left", fill="x", expand=True)
        else:
            tk.Label(add_row, text="(everyone is already in this group)").pack(side="left")

        def add():
            username = chosen.get()
            if not username:
                return
            try:
                wrapped_key = cc.wrap_group_key(self.group_key_bytes(gid), self.priv, self.users[username])
                self.api("POST", f"/api/group/{gid}/add", {"username": username, "wrapped_key": wrapped_key})
                win.destroy()
                self.load_groups_sync()
            except Exception as e:
                messagebox.showerror(APP_NAME, str(e))

        if others:
            tk.Button(win, text="Add to group", command=add, bg=self.accent, fg="white",
                      relief="flat").pack(pady=10)

    def logout(self):
        self.token = None
        if self.ws:
            try:
                self.ws.close()
            except Exception:
                pass
        for w in self.root.winfo_children():
            w.destroy()
        self.reset_state()
        self.build_login()

    # ------------------------------------------------------------ live connection
    def ws_loop(self, token):
        url = SERVER.replace("http", "ws", 1) + "/ws"  # http -> ws, https -> wss
        while self.token == token:
            def on_open(ws):
                ws.send(json.dumps({"type": "auth", "token": token}))

            def on_message(ws, raw):
                try:
                    self.q.put(("ws", json.loads(raw)))
                except ValueError:
                    pass

            self.ws = websocket.WebSocketApp(url, on_open=on_open, on_message=on_message)
            self.ws.run_forever(ping_interval=20, ping_timeout=10)
            time.sleep(2)  # connection lost: wait, then reconnect

    def pump(self):
        """Runs every 100 ms on the screen thread and handles events from background threads."""
        try:
            while True:
                try:
                    self.handle(self.q.get_nowait())
                except queue.Empty:
                    break
                except Exception:
                    traceback.print_exc()
        finally:
            self.root.after(100, self.pump)

    def handle(self, ev):
        kind = ev[0]
        if kind == "authed":
            _, self.me, self.token, self.priv, self.my_pub, accent = ev
            self.apply_theme(accent)
            self.build_chat()
            try:
                self.load_users_sync()
            except Exception as e:
                self.sub.config(text=str(e))
            threading.Thread(target=self.ws_loop, args=(self.token,), daemon=True).start()
        elif kind == "autherr":
            self.say(ev[1])
            self.go_btn.config(state="normal")
        elif kind == "ws" and self.token:
            m, t = ev[1], ev[1].get("type")
            if t == "presence":
                self.online = set(m["online"])
                if any(n not in self.users for n in self.online):
                    self.load_users_sync()
                self.refresh_list()
            elif t == "msg":
                peer = m["receiver"] if m["sender"] == self.me else m["sender"]
                if peer not in self.users:
                    self.load_users_sync()
                row = ("dm", peer)
                if row == self.peer:
                    self.show_dm(m)
                elif m["sender"] != self.me:
                    self.unread[row] = self.unread.get(row, 0) + 1
                    self.refresh_list()
            elif t == "gmsg":
                gid, row = m["group_id"], ("group", m["group_id"])
                if gid not in self.groups:
                    self.load_groups_sync()
                if row == self.peer:
                    self.show_group(gid, m)
                elif m["sender"] != self.me:
                    self.unread[row] = self.unread.get(row, 0) + 1
                    self.refresh_list()
            elif t == "new_group":
                self.load_groups_sync()
            elif t == "group_updated":
                gid = m.get("group_id")
                if m.get("removed") and self.peer == ("group", gid):
                    messagebox.showinfo(APP_NAME, "You were removed from this group.")
                    self.peer = None
                    self.peer_label.config(text="Select a chat")
                    self.manage_btn.pack_forget()
                    self.clear_chat_view()
                self.group_keys.pop(gid, None)
                self.group_raw_keys.pop(gid, None)
                self.load_groups_sync()
            elif t == "new_file":
                threading.Thread(target=self.fetch_file_meta, args=(m["transfer_id"],), daemon=True).start()
            elif t == "typing" and self.peer == ("dm", m.get("from")):
                self.sub.config(text="typing...   " + self.base_sub)
                self.root.after(1500, lambda: self.sub.config(text=self.base_sub))
            elif t == "gtyping" and self.peer == ("group", m.get("group_id")):
                self.sub.config(text=m.get("from", "") + " is typing...   " + self.base_sub)
                self.root.after(1500, lambda: self.sub.config(text=self.base_sub))
            elif t == "deleted":
                self.replace_message_text(m["id"], "\U0001F6AB This message was deleted")
            elif t == "read":
                self.mark_read_in_cache(m["id"])
        elif kind == "file_meta":
            _, transfer_id, meta = ev
            row = ("dm", meta["sender"]) if meta["kind"] == "dm" else ("group", int(meta["target"]))
            self.files[transfer_id] = {**meta, "row": row, "downloaded_path": None, "downloading": False}
            if row == self.peer:
                self.render_file_line(row, transfer_id)
            else:
                self.unread[row] = self.unread.get(row, 0) + 1
                self.refresh_list()
        elif kind == "upload_done":
            _, row, transfer_id, name, size, category = ev
            self.files[transfer_id] = {
                "transfer_id": transfer_id, "sender": self.me, "name": name, "size": size,
                "category": category, "ts": time.time(), "row": row,
                "downloaded_path": None, "downloading": False,
            }
            if row == self.peer:
                self.render_file_line(row, transfer_id)
        elif kind == "upload_error":
            _, row, name, err = ev
            self.append_note(row, f"\u26A0 Could not send {name}: {err}")
        elif kind == "download_done":
            _, transfer_id, path = ev
            info = self.files.get(transfer_id)
            if info:
                info["downloaded_path"], info["downloading"] = path, False
                if info.get("category") == "voice":
                    self.append_note(info["row"], "\u2705 Voice message ready")
                    try:
                        os.startfile(path)  # Windows: opens with the default audio player
                    except Exception:
                        self.append_note(info["row"], f"(saved to {path} \u2014 open it to listen)")
                else:
                    self.append_note(info["row"], f"\u2705 Saved \u201c{info['name']}\u201d to {path}")
        elif kind == "download_error":
            _, transfer_id, err = ev
            info = self.files.get(transfer_id)
            if info:
                info["downloading"] = False
            messagebox.showerror(APP_NAME, f"Could not download the file: {err}")


def resource_path(name):
    """Finds a file next to this script, or inside the bundled .exe if PyInstaller made one."""
    base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    return os.path.join(base, name)


def main():
    root = tk.Tk()
    try:
        root.iconbitmap(resource_path("icon.ico"))  # the clock icon; only works on Windows
    except Exception:
        pass  # no icon file next to the script, or not on Windows - the app still works fine
    app = App(root)
    app.pump()
    root.mainloop()


if __name__ == "__main__":
    main()
