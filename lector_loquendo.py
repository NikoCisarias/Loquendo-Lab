"""
LOQUENDO LAB  -  lector de voces SAPI5 (Loquendo Jorge, Esperanza y todas las que tengas instaladas)
con un personajito que dice cada palabra en un escenario de estética retro "bloques".

Funciona con Python de 32 o 64 bits, sin librerías externas.
Las voces Loquendo son de 32 bits: el audio se genera con el PowerShell de 32 bits de Windows.

Uso:  python loquendo_lab.py
Escribí en la barra de chat y apretá Enter (Shift+Enter = salto de línea).
"""
import os
import sys
import math
import time
import wave
import queue
import bisect
import tempfile
import threading
import subprocess
from array import array
import tkinter as tk
from tkinter import ttk, filedialog, messagebox

try:
    import winsound
except ImportError:  # fuera de Windows (solo para pruebas de lógica)
    winsound = None

CREATE_NO_WINDOW = 0x08000000

# Cuadros del personaje (PNG en base64): c1 = sombrero negro, c2 = gorra amarilla
SPRITES = {'c1_closed': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABUElEQVR42u2Z2xKEMAhDpdP//2X2VV2nQkmKjvC80+aUpBd326qqvl1CGldXzSuLhcM1CFO86j+PiEC1UACuhBtBhAHgsoVF/A2IIAE03BZ/NzgAIyEDX5thdmO4ABrDFiORVlhqB9AiIhnohsHUYpfAznO1aIKkPXRhLyJiLQOMINulrFxEYTx+U2bIZyG8abxVSoYRb4iHO9LVRJagWiHPmYNYCHGg3UF5OgAFAHndtdg9KsQLdP59dDvtW3INgEyt6qiJs6plTYy62DVPgJ9YPUs8yoLtjb73AOiTxaeGeCkA8vqAfs11RBg9otBWhJzEmfloGW1fCbBU+cxCtazwrbRQhnKBdwB5Acs4yIRtp9kxQ18liF8ghAXguqFOnuDC7ADzmp3+F9MMXHh+9qOevmWxr9P6VoBlh8U3HjQFUAAFUAAFUAAFUAAF8Mz6ARdXfIZfCmZHAAAAAElFTkSuQmCC', 'c1_mid': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABWklEQVR42u2ZwRLDIAhExfH/f5le29QqyK4mUzh3dJ8sRGkpGRn/HUJaV3ftK5uFwzUIU7zqN4+IQLVQAHrCjSDCAHDZwiJ+AiJIAA2nxZ8NDsBIyMDXZpi3NVwAlWGLkUgrLDUDaBGRGmiGxdRil0Dn6R2aIGk/svAuImItA4wg06WsuojCePymzCJfhfBW41QpGUa8RTzsSL2NLIVqhbzWHMRCiA/aDMqTASgAyOuuw25RIV6g6++j7bSVwzEAMqWqoTY+FfXUxqiLXfUU8B2jnRKPsmB9ou89AHpn8ZQ22itMJjz0SfmrqzBfcJV58jsgYACzLLFsVBGnOxPJrAHzm3hHF1oZcFWUx+98FzqhXChFzJis7epCwrbT6pqhqQRxAiEsANcNdXEAIMwMMK/Zx/9iWoEL789+1NNbFvtNrE8F2PaxODaVSIAESIAESIAESIAESIAEKC9Ue4Z/p6jP+wAAAABJRU5ErkJggg==', 'c1_open': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABYElEQVR42u2ZyxbDIAhEg8f//2W6TVOjIDOatrDO0bky4CPHkZHx3yGkcXXVvLJYOFyDMMWrfvKICFQLBaAl3AgiDACXLSziByCCBNBwWvzZ4AD0hHR8bYY5jeECKAxb9ERaYakZQIuI1EA1DKYWuwQ6T2vRBEn7loWziIi1DDCCTJey6iIK4/GbMot8FsJbjUOlZBjxFnG3I7UmshSqFfJacxALITa0EZQnA1AAkNddi12jQrxA1++j7bQem6MDZEpVRU28K8quiVEHu+Ip4CdGRYtvrWrLbigLFqTv7yzBPH4X6+rPimdDFFRBkjexZ1wpf6qNJoAHgHyJpwIIskainSxkodHgI3GsRmABMC/LncgJ8YL+UFes5szzYpkBZRT17JihVwniC4SwAFwn1MkHAGFmgHlH2P6LaQYuPD/7Uk/fwtlnIf1WgGWHpzxOJ0ACJEACJEACJEACJMC+eAFQ0Ix7UDNI6wAAAABJRU5ErkJggg==', 'c2_closed': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABXElEQVR42u2ZPQ6DMAyFeShde5zef+5xunZwh6pSBZTGznMchD0xhOR98U8cmKa0tHMbnOaVXuuis3C6BniKfz5uq0GX652qxQVgS3glCDwAVGFRI/4PiApidojpyRNYSyushRSeoHqgi/gWm41xehgABGgSugcCvCCsJFYdUuRkrtIJxq54wNSeD2C7lg2zAFnpLRbxIu9HAKZcYUKqQ+gjfnMy2IvWN5Sm4aMCVO2YHXLzxdIqRAu0HF8BtDugTMG2A1TlqsJaeOheyOUyDjQlvRZgjO02hpD0iP0uITRK3JuulCOKD03irgCj7j7FA9pSyCid1JNYRFSi2N7EaEmsbSWGutRbwmuOit2eSRyhHHQPMBuwiDIK73Cyztn0VYJRmX4IhxeAqkM1fgCApwc82+zwX0wWuOb1vS/17iXLu52WowJ0OyzOcaFJgARIgARIgARIgARIgDHtBQTsaXwN14xsAAAAAElFTkSuQmCC', 'c2_mid': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABaUlEQVR42u2ZOxLCMAxEs5nQchzuX3McWgpTMMww+SHJu3YySBWFsfdZH8vOMKSl/bdBNG9ptS4aC6drgFL883FbDLpc71QtEoA14UYQKABcYWER/wPEBTEKYnpQAntpC2shhyeoHmgivsbGYJyeBgAdNBW6Bzp4obCS2HVIkZPZpBOMXVHAWM8HsF3LhpmBLPROEfGlvH8CCOUKE9IdQh/xq5MhXrS+oTwNHxXAtGNxyNU/TrVCvEDz8Qag3QHT0Nl2gEyumlgLH7oXklzGgaqk9wIcY7uDIVRaxH6TEDpK3IeulEcU3zWJW+aAa/fXKovSe1QPbJVFRrmUA/wSqYIYGeIsYaIKI+qlfkukVXzES66nRXUpnQGAFUI9nlYgSWJWA9ajCkFdUaJzVr1KMHJiQzhUAK4ONfgAAKUHlG12909MEbjq9dWXennJUrfT5awAzQ6L019oEiABEiABEiABEiABEuDE9gJxcXJ5E5KjxQAAAABJRU5ErkJggg==', 'c2_open': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABZElEQVR42u2ZvZLCMAyEvZ7Q8ji8f32Pcy2Fr7hhhgmBSPKuTUCqKIy9n34iOSklLe27DaJ926hzMVg4XQOU4q+/l4dFp/MPVYsEYEu4EQQKAFdaWMTvgLggqiCnixLYS9tYBzkiQY3AEPE9VoN5ehgATNDU6BGYEIXGKmJXkyIXs0knGF5RwFj7A9ihZcOsQB70LhHxrf3/BBCqFSakO4Vu4jc3Q/yhdQ/lGfioACaPxSE3/7j0CvECrdcbgF4uWMpkewFkCtXCOvitZyHJZRzoKnovwHu4O5hCbUTuKwFch26lhbJezFfKqPjeBjesiPdEqiAqI3Ws4hQQtRzcvgNAWYQfdamPOKoyNrc+5xX9wAIAhjineEiKeG8AeyZS2YnDbyXYolaOgQJAAvEkojIA14QafAEAVQqpx+zpn5gicN3nqy/18kaonoXaUQGGjSA5TidAAiRAAiRAAiRAAiTAPPsD93Z4dRYHkPcAAAAASUVORK5CYII='}

PS_SCRIPT = r'''
param($Action, $Voice, $Rate, $Volume, $TextFile, $OutFile)
[Console]::OutputEncoding = [System.Text.Encoding]::UTF8
$v = New-Object -ComObject SAPI.SpVoice
$voices = $v.GetVoices()
if ($Action -eq 'list') {
    foreach ($x in $voices) { $x.GetDescription() }
    exit 0
}
foreach ($x in $voices) {
    if ($x.GetDescription() -eq $Voice) { $v.Voice = $x }
}
$v.Rate = [int]$Rate
$v.Volume = [int]$Volume
$text = Get-Content -Raw -Encoding UTF8 $TextFile
$fs = New-Object -ComObject SAPI.SpFileStream
try { $fs.Format.Type = 22 } catch {}
$fs.Open($OutFile, 3)
$v.AudioOutputStream = $fs
$v.Speak($text, 0) | Out-Null
$fs.Close()
'''

FEMALE_HINTS = ("esperanza", "francisca", "soledad", "marisol", "angelica", "paulina",
                "monica", "helena", "sabina", "laura", "lucia", "maria", "carmen")

# ---------- paleta retro ----------
C_HEADER = "#2e5fae"
C_HEADER_DK = "#1d3f78"
C_PANEL = "#c9ccd1"
C_PANEL_DK = "#8d9097"
C_BAR = "#20252d"
C_BLUE = "#2f6fd6"
C_GREEN = "#3aa629"
C_RED = "#d03a2f"
C_ORANGE = "#e08a1e"
FONT = ("Arial", 10, "bold")


# ---------- utilidades de audio / sincronía ----------
def powershell_path(bits):
    root = os.environ.get("SystemRoot", r"C:\Windows")
    py64 = sys.maxsize > 2**32
    tail = os.path.join("WindowsPowerShell", "v1.0", "powershell.exe")
    if bits == 32:
        candidates = [os.path.join(root, "SysWOW64", tail)]
    elif py64:
        candidates = [os.path.join(root, "System32", tail)]
    else:
        candidates = [os.path.join(root, "Sysnative", tail), os.path.join(root, "System32", tail)]
    for c in candidates:
        if os.path.exists(c):
            return c
    return "powershell"


def read_envelope(path, step=0.04):
    """Devuelve (envolvente 0..1 cada `step` s, duración total, inicio_voz, fin_voz)."""
    try:
        with wave.open(path, "rb") as w:
            rate, nch, width, n = w.getframerate(), w.getnchannels(), w.getsampwidth(), w.getnframes()
            raw = w.readframes(n)
        dur = n / float(rate)
        if width != 2:
            return None, dur, 0.0, dur
        data = array("h")
        data.frombytes(raw)
        win = max(1, int(rate * step)) * nch
        env = []
        for i in range(0, len(data), win):
            chunk = data[i:i + win:4]
            env.append(sum(abs(s) for s in chunk) / max(1, len(chunk)))
        peak = max(env) if env else 0
        if peak <= 0:
            return None, dur, 0.0, dur
        env = [e / peak for e in env]
        idx = [i for i, e in enumerate(env) if e > 0.06]
        start = (idx[0] * step) if idx else 0.0
        end = ((idx[-1] + 1) * step) if idx else dur
        return env, dur, start, end
    except Exception:
        return None, 0.0, 0.0, 0.0


def word_schedule(words, t_start, t_end):
    """Reparte el tiempo de voz entre las palabras según largo y puntuación."""
    weights = []
    for w in words:
        wt = len(w) + 2.0
        if w[-1] in ",;":
            wt += 3
        elif w[-1] in ".!?:…":
            wt += 6
        weights.append(wt)
    total = sum(weights) or 1.0
    span = max(0.2, t_end - t_start)
    starts, acc = [], 0.0
    for wt in weights:
        starts.append(t_start + span * acc / total)
        acc += wt
    return starts


# ---------- aplicación ----------
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("LOQUENDO LAB")
        self.geometry("980x680")
        self.minsize(900, 640)
        self.configure(bg=C_PANEL_DK)

        self.tmp = tempfile.mkdtemp(prefix="loquendo_lab_")
        self.script_path = os.path.join(self.tmp, "tts.ps1")
        self.text_path = os.path.join(self.tmp, "texto.txt")
        with open(self.script_path, "w", encoding="utf-8-sig") as f:
            f.write(PS_SCRIPT)

        self.names = []
        self.job = 0
        self.results = queue.Queue()
        self.playing = False
        self.tick_id = None
        self.photos = {}
        self.cur_char = "c1"
        self.talk = None

        self._load_sprites()
        self._build_ui()
        self.set_idle("¡Escribí algo abajo y apretá Enter!")
        self.after(200, self.load_voices)
        self.protocol("WM_DELETE_WINDOW", self.on_close)

    # ---------- recursos ----------
    def _load_sprites(self):
        for key, b64 in SPRITES.items():
            self.photos[key] = tk.PhotoImage(data=b64).zoom(4)

    # ---------- interfaz ----------
    def btn(self, parent, text, color, cmd, width=12):
        b = tk.Button(parent, text=text, command=cmd, bg=color, fg="white", font=FONT,
                      activebackground="#ffffff", activeforeground="#000000",
                      relief="raised", bd=3, width=width, cursor="hand2")
        return b

    def panel_title(self, parent, text):
        f = tk.Frame(parent, bg=C_HEADER, bd=2, relief="raised")
        tk.Label(f, text=text, bg=C_HEADER, fg="white", font=FONT, anchor="w").pack(fill="x", padx=6, pady=2)
        return f

    def _build_ui(self):
        # barra superior
        head = tk.Canvas(self, height=54, bg=C_HEADER, highlightthickness=0)
        head.grid(row=0, column=0, columnspan=2, sticky="ew")
        for i in range(0, 1400, 28):
            head.create_rectangle(i, 44, i + 22, 52, fill=C_HEADER_DK, outline="")
        head.create_text(22, 24, text="LOQUENDO LAB", anchor="w", fill="#0d2147",
                         font=("Arial Black", 22, "bold"))
        head.create_text(20, 22, text="LOQUENDO LAB", anchor="w", fill="white",
                         font=("Arial Black", 22, "bold"))
        head.create_text(960, 26, text="voces SAPI5 · modo bloques", anchor="e", fill="#cfe0ff",
                         font=("Arial", 10, "bold"))

        # escenario
        left = tk.Frame(self, bg=C_PANEL, bd=4, relief="ridge")
        left.grid(row=1, column=0, sticky="nsew", padx=(8, 4), pady=8)
        self.stage = tk.Canvas(left, width=600, height=460, highlightthickness=0, bg="#78b8f4")
        self.stage.pack(padx=4, pady=4)
        self._draw_stage()

        # panel lateral
        side = tk.Frame(self, bg=C_PANEL, bd=4, relief="ridge")
        side.grid(row=1, column=1, sticky="nsew", padx=(4, 8), pady=8)

        self.panel_title(side, "▣ EXPLORADOR DE VOCES").pack(fill="x")
        lf = tk.Frame(side, bg=C_PANEL)
        lf.pack(fill="both", expand=True, padx=6, pady=6)
        sb = tk.Scrollbar(lf)
        sb.pack(side="right", fill="y")
        self.listbox = tk.Listbox(lf, yscrollcommand=sb.set, font=("Arial", 10, "bold"),
                                  bg="white", fg="#102040", selectbackground=C_BLUE,
                                  selectforeground="white", activestyle="none",
                                  exportselection=False, bd=2, relief="sunken", height=10)
        self.listbox.pack(side="left", fill="both", expand=True)
        sb.config(command=self.listbox.yview)
        self.listbox.bind("<<ListboxSelect>>", lambda e: self.on_voice_change())

        opts = tk.Frame(side, bg=C_PANEL)
        opts.pack(fill="x", padx=6)
        tk.Label(opts, text="Motor:", bg=C_PANEL, font=FONT).grid(row=0, column=0, sticky="w", pady=2)
        self.bits_var = tk.StringVar(value="32 bits (Loquendo)")
        bits = ttk.Combobox(opts, textvariable=self.bits_var, state="readonly", width=20,
                            values=["32 bits (Loquendo)", "64 bits"])
        bits.grid(row=0, column=1, sticky="ew", pady=2)
        bits.bind("<<ComboboxSelected>>", lambda e: self.load_voices())

        tk.Label(opts, text="Personaje:", bg=C_PANEL, font=FONT).grid(row=1, column=0, sticky="w", pady=2)
        self.char_var = tk.StringVar(value="Automático")
        ch = ttk.Combobox(opts, textvariable=self.char_var, state="readonly", width=20,
                          values=["Automático", "Sombrero negro", "Gorra amarilla"])
        ch.grid(row=1, column=1, sticky="ew", pady=2)
        ch.bind("<<ComboboxSelected>>", lambda e: self.on_voice_change())

        tk.Label(opts, text="Velocidad:", bg=C_PANEL, font=FONT).grid(row=2, column=0, sticky="w")
        self.rate = tk.IntVar(value=0)
        tk.Scale(opts, from_=-10, to=10, orient="horizontal", variable=self.rate, bg=C_PANEL,
                 highlightthickness=0, troughcolor="#9fb8e8", length=150).grid(row=2, column=1, sticky="ew")
        tk.Label(opts, text="Volumen:", bg=C_PANEL, font=FONT).grid(row=3, column=0, sticky="w")
        self.volume = tk.IntVar(value=100)
        tk.Scale(opts, from_=0, to=100, orient="horizontal", variable=self.volume, bg=C_PANEL,
                 highlightthickness=0, troughcolor="#9fb8e8", length=150).grid(row=3, column=1, sticky="ew")
        opts.columnconfigure(1, weight=1)

        self.btn(side, "↻ Recargar voces", C_ORANGE, self.load_voices, 18).pack(pady=8)

        # barra de chat
        bar = tk.Frame(self, bg=C_BAR, bd=3, relief="ridge")
        bar.grid(row=2, column=0, columnspan=2, sticky="ew", padx=8)
        tk.Label(bar, text="Chat:", bg=C_BAR, fg="#9fd0ff", font=FONT).pack(side="left", padx=(8, 4))
        self.entry = tk.Text(bar, height=3, wrap="word", font=("Arial", 12), bg="#f4f7ff",
                             fg="#0b1b3a", bd=2, relief="sunken", insertbackground="#0b1b3a")
        self.entry.pack(side="left", fill="x", expand=True, padx=4, pady=6)
        self.entry.insert("1.0", "Hola, soy un personajito y digo cada palabra que escribas.")
        self.entry.bind("<Return>", self.on_enter)
        self.entry.focus_set()

        bf = tk.Frame(bar, bg=C_BAR)
        bf.pack(side="left", padx=6)
        self.btn(bf, "▶ DECIR", C_GREEN, self.say, 12).grid(row=0, column=0, padx=2, pady=2)
        self.btn(bf, "■ PARAR", C_RED, self.stop, 12).grid(row=0, column=1, padx=2, pady=2)
        self.btn(bf, "💾 Guardar WAV", C_BLUE, self.save_wav, 12).grid(row=1, column=0, padx=2, pady=2)
        self.btn(bf, "📂 Abrir TXT", C_BLUE, self.open_txt, 12).grid(row=1, column=1, padx=2, pady=2)

        self.status = tk.StringVar(value="")
        tk.Label(self, textvariable=self.status, bg=C_PANEL_DK, fg="white", anchor="w",
                 font=("Arial", 9, "bold")).grid(row=3, column=0, columnspan=2, sticky="ew", padx=10, pady=(2, 4))

        self.columnconfigure(0, weight=3)
        self.columnconfigure(1, weight=1)
        self.rowconfigure(1, weight=1)

    # ---------- escenario ----------
    def _rrect(self, x0, y0, x1, y1, r, **kw):
        pts = [x0 + r, y0, x1 - r, y0, x1, y0, x1, y0 + r, x1, y1 - r, x1, y1, x1 - r, y1,
               x0 + r, y1, x0, y1, x0, y1 - r, x0, y0 + r, x0, y0]
        return self.stage.create_polygon(pts, smooth=True, **kw)

    def _draw_stage(self):
        c = self.stage
        W, H = 600, 460
        # cielo en bandas
        for i in range(24):
            t = i / 23.0
            r = int(86 + (200 - 86) * t)
            g = int(158 + (230 - 158) * t)
            b = int(238 + (255 - 238) * t)
            c.create_rectangle(0, i * 12, W, i * 12 + 13, fill="#%02x%02x%02x" % (r, g, b), outline="")
        # nubes cuadradas
        for (x, y, w) in ((60, 50, 90), (400, 80, 110), (250, 30, 70)):
            c.create_rectangle(x, y, x + w, y + 22, fill="white", outline="")
            c.create_rectangle(x + 14, y - 14, x + w - 20, y, fill="white", outline="")
        # base verde con tachuelas
        c.create_polygon(0, 330, W, 330, W, H, 0, H, fill="#4c9a2a", outline="")
        c.create_rectangle(0, 330, W, 338, fill="#7bc455", outline="")
        c.create_rectangle(0, H - 12, W, H, fill="#2f6a18", outline="")
        row, y = 0, 348
        while y < H - 18:
            size = 5 + row * 1.6
            gap = 34 + row * 12
            off = (gap / 2) if row % 2 else 0
            x = off
            while x < W + gap:
                c.create_oval(x - size, y - size / 2, x + size, y + size / 2, fill="#62b83c", outline="#3c7e20")
                x += gap
            y += 16 + row * 5
            row += 1

        self.sprite = c.create_image(300, 375, image=self.photos["c1_closed"], anchor="s")
        # globo de chat
        self.bubble = self._rrect(60, 14, 540, 130, 16, fill="white", outline="#2f6fd6", width=3)
        self.tail = c.create_polygon(285, 130, 315, 130, 300, 152, fill="white", outline="#2f6fd6", width=3)
        self.tail_cover = c.create_line(289, 130, 311, 130, fill="white", width=4)
        self.bubble_text = c.create_text(300, 72, text="", width=440, fill="#10264d",
                                         font=("Comic Sans MS", 14, "bold"), justify="center")
        # palabra actual
        self.word_shadow = c.create_text(302, 424, text="", fill="#1d3f78", font=("Arial Black", 26, "bold"))
        self.word_text = c.create_text(300, 422, text="", fill="white", font=("Arial Black", 26, "bold"))

    def pick_char(self):
        mode = self.char_var.get()
        if mode == "Sombrero negro":
            return "c1"
        if mode == "Gorra amarilla":
            return "c2"
        name = (self.voice_name() or "").lower()
        return "c2" if any(h in name for h in FEMALE_HINTS) else "c1"

    def set_frame(self, kind, dy=0):
        self.stage.itemconfig(self.sprite, image=self.photos[f"{self.cur_char}_{kind}"])
        self.stage.coords(self.sprite, 300, 375 + dy)

    def set_idle(self, msg=None):
        self.cur_char = self.pick_char()
        self.set_frame("closed")
        self.stage.itemconfig(self.word_text, text="")
        self.stage.itemconfig(self.word_shadow, text="")
        if msg is not None:
            self.stage.itemconfig(self.bubble_text, text=msg)

    def on_voice_change(self):
        if not self.playing:
            self.set_idle()

    # ---------- voces ----------
    def bits(self):
        return 32 if self.bits_var.get().startswith("32") else 64

    def voice_name(self):
        sel = self.listbox.curselection()
        return self.listbox.get(sel[0]) if sel else ""

    def cmd(self, action, out_file="x", voice=None):
        return [powershell_path(self.bits()), "-NoProfile", "-ExecutionPolicy", "Bypass",
                "-File", self.script_path, "-Action", action,
                "-Voice", voice if voice is not None else self.voice_name(),
                "-Rate", str(self.rate.get()), "-Volume", str(self.volume.get()),
                "-TextFile", self.text_path, "-OutFile", out_file]

    def load_voices(self):
        self.stop()
        self.status.set("Buscando voces instaladas…")
        self.update_idletasks()
        try:
            r = subprocess.run(self.cmd("list", voice=""), capture_output=True, timeout=40,
                               creationflags=CREATE_NO_WINDOW)
            out = r.stdout.decode("utf-8", errors="ignore")
            names = [l.strip() for l in out.splitlines() if l.strip()]
        except Exception as e:
            names = []
            self.status.set(f"Error al listar voces: {e}")

        def rank(n):
            low = n.lower()
            return (0 if "loquendo" in low else 1 if ("jorge" in low or "esperanza" in low) else 2, low)

        self.names = sorted(set(names), key=rank)
        self.listbox.delete(0, "end")
        for n in self.names:
            self.listbox.insert("end", n)
        if self.names:
            self.listbox.selection_set(0)
            self.status.set(f"{len(self.names)} voces encontradas en el motor de {self.bits()} bits.")
        else:
            self.status.set(f"No hay voces en el motor de {self.bits()} bits.")
        self.set_idle()

    # ---------- hablar ----------
    def on_enter(self, event):
        if event.state & 0x0001:  # Shift+Enter = salto de línea
            return None
        self.say()
        return "break"

    def get_text(self):
        return self.entry.get("1.0", "end").strip()

    def prepare(self):
        txt = self.get_text()
        if not txt:
            self.status.set("Escribí algo primero.")
            return None
        if not self.voice_name():
            self.status.set("Elegí una voz de la lista.")
            return None
        with open(self.text_path, "w", encoding="utf-8") as f:
            f.write(txt)
        return txt

    def render_async(self, out_path, play):
        self.job += 1
        job = self.job
        cmd = self.cmd("save", out_path)

        def work():
            try:
                subprocess.run(cmd, capture_output=True, timeout=600, creationflags=CREATE_NO_WINDOW)
                ok = os.path.exists(out_path) and os.path.getsize(out_path) > 100
            except Exception:
                ok = False
            self.results.put((job, ok, out_path, play))

        threading.Thread(target=work, daemon=True).start()
        self.after(120, self._poll)

    def _poll(self):
        try:
            while True:
                job, ok, path, play = self.results.get_nowait()
                if job != self.job:
                    continue
                if not ok:
                    self.status.set("No se pudo generar el audio con esa voz.")
                    self.set_idle("Uy, esa voz no funcionó…")
                elif play:
                    self.start_playback(path)
                else:
                    self.status.set("Audio guardado.")
                    messagebox.showinfo("Listo", f"Audio guardado en:\n{path}")
                    self.set_idle("¡Audio guardado!")
                return
        except queue.Empty:
            pass
        if self.job and not self.playing:
            self.after(120, self._poll)

    def say(self):
        txt = self.prepare()
        if txt is None:
            return
        self.stop(keep_job=False)
        self.cur_char = self.pick_char()
        self.set_frame("closed")
        self.stage.itemconfig(self.bubble_text, text="…")
        self.status.set("Generando voz…")
        self.render_async(os.path.join(self.tmp, f"voz{self.job + 1}.wav"), True)

    def save_wav(self):
        if self.prepare() is None:
            return
        path = filedialog.asksaveasfilename(defaultextension=".wav", filetypes=[("Audio WAV", "*.wav")])
        if not path:
            return
        self.stop(keep_job=False)
        self.status.set("Generando audio para guardar…")
        self.render_async(path, False)

    def start_playback(self, path):
        words = self.get_text().split()
        env, dur, t_start, t_end = read_envelope(path)
        if not words:
            return
        if env is None:
            t_start, t_end = 0.0, max(dur, 0.5 * len(words))
        self.words = words
        self.env = env
        self.step = 0.04
        self.starts = word_schedule(words, t_start, t_end)
        self.total = max(dur, t_end) + 0.15
        self.last_word = -1
        self.playing = True
        self.status.set("Hablando…")
        if winsound:
            winsound.PlaySound(path, winsound.SND_FILENAME | winsound.SND_ASYNC)
        self.t0 = time.perf_counter()
        self._tick()

    def _tick(self):
        if not self.playing:
            return
        t = time.perf_counter() - self.t0
        if t >= self.total:
            self.playing = False
            self.status.set("Listo.")
            self.set_idle()
            return
        # boca
        if self.env:
            i = min(len(self.env) - 1, int(t / self.step))
            lvl = max(self.env[i], 0.6 * self.env[min(len(self.env) - 1, i + 1)])
            kind = "closed" if lvl < 0.10 else "mid" if lvl < 0.32 else "open"
        else:
            kind = ("closed", "mid", "open", "mid")[int(t / 0.12) % 4]
        dy = -abs(math.sin(t * 11.0)) * (7 if kind == "open" else 3 if kind == "mid" else 0)
        self.set_frame(kind, dy)
        # palabra actual
        idx = bisect.bisect_right(self.starts, t) - 1
        if idx != self.last_word and idx >= 0:
            self.last_word = idx
            shown = " ".join(self.words[max(0, idx - 13): idx + 1])
            self.stage.itemconfig(self.bubble_text, text=shown)
            w = self.words[idx].strip("\"'()[]")
            self.stage.itemconfig(self.word_text, text=w)
            self.stage.itemconfig(self.word_shadow, text=w)
        self.tick_id = self.after(40, self._tick)

    def stop(self, keep_job=True):
        self.job += 1  # invalida cualquier generación pendiente
        self.playing = False
        if self.tick_id:
            try:
                self.after_cancel(self.tick_id)
            except Exception:
                pass
            self.tick_id = None
        if winsound:
            try:
                winsound.PlaySound(None, winsound.SND_PURGE)
            except Exception:
                pass
        if keep_job:
            self.set_idle()
            self.status.set("Detenido.")

    def open_txt(self):
        path = filedialog.askopenfilename(filetypes=[("Texto", "*.txt")])
        if path:
            with open(path, "r", encoding="utf-8", errors="ignore") as f:
                self.entry.delete("1.0", "end")
                self.entry.insert("1.0", f.read())

    def on_close(self):
        self.stop(keep_job=False)
        self.destroy()


if __name__ == "__main__":
    if os.name != "nt":
        raise SystemExit("Esta aplicación solo funciona en Windows.")
    App().mainloop()
