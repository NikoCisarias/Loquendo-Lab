"""
LOQUENDO LAB v2
---------------
Lector de voces SAPI5 (Loquendo Jorge / Esperanza y todas las que tengas instaladas) con:
  - efectos de voz (tono, eco, delay, reverb, robot, coro, flanger, distorsión, teléfono...)
  - voces guardadas (presets) que se pueden exportar e importar
  - voces importadas (modelos Piper .onnx) que se usan igual que las demás
  - muñequito personalizable que dice cada palabra
  - diagnóstico para ver por qué no aparece una voz

Requisitos: Windows + Python 3 + numpy  (pip install numpy)
Uso: python loquendo_lab.py
"""
import os
import sys
import json
import math
import time
import wave
import queue
import shutil
import bisect
import tempfile
import threading
import traceback
import subprocess

import numpy as np
import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog, colorchooser

try:
    import winsound
except ImportError:  # fuera de Windows (solo pruebas de lógica)
    winsound = None

CREATE_NO_WINDOW = 0x08000000

# Cuadros del personaje (PNG base64): c1 = sombrero, c2 = gorra
SPRITES = {'c1_closed': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABUElEQVR42u2Z2xKEMAhDpdP//2X2VV2nQkmKjvC80+aUpBd326qqvl1CGldXzSuLhcM1CFO86j+PiEC1UACuhBtBhAHgsoVF/A2IIAE03BZ/NzgAIyEDX5thdmO4ABrDFiORVlhqB9AiIhnohsHUYpfAznO1aIKkPXRhLyJiLQOMINulrFxEYTx+U2bIZyG8abxVSoYRb4iHO9LVRJagWiHPmYNYCHGg3UF5OgAFAHndtdg9KsQLdP59dDvtW3INgEyt6qiJs6plTYy62DVPgJ9YPUs8yoLtjb73AOiTxaeGeCkA8vqAfs11RBg9otBWhJzEmfloGW1fCbBU+cxCtazwrbRQhnKBdwB5Acs4yIRtp9kxQ18liF8ghAXguqFOnuDC7ADzmp3+F9MMXHh+9qOevmWxr9P6VoBlh8U3HjQFUAAFUAAFUAAFUAAF8Mz6ARdXfIZfCmZHAAAAAElFTkSuQmCC', 'c1_mid': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABWklEQVR42u2ZwRLDIAhExfH/f5le29QqyK4mUzh3dJ8sRGkpGRn/HUJaV3ftK5uFwzUIU7zqN4+IQLVQAHrCjSDCAHDZwiJ+AiJIAA2nxZ8NDsBIyMDXZpi3NVwAlWGLkUgrLDUDaBGRGmiGxdRil0Dn6R2aIGk/svAuImItA4wg06WsuojCePymzCJfhfBW41QpGUa8RTzsSL2NLIVqhbzWHMRCiA/aDMqTASgAyOuuw25RIV6g6++j7bSVwzEAMqWqoTY+FfXUxqiLXfUU8B2jnRKPsmB9ou89AHpn8ZQ22itMJjz0SfmrqzBfcJV58jsgYACzLLFsVBGnOxPJrAHzm3hHF1oZcFWUx+98FzqhXChFzJis7epCwrbT6pqhqQRxAiEsANcNdXEAIMwMMK/Zx/9iWoEL789+1NNbFvtNrE8F2PaxODaVSIAESIAESIAESIAESIAEKC9Ue4Z/p6jP+wAAAABJRU5ErkJggg==', 'c1_open': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABYElEQVR42u2ZyxbDIAhEg8f//2W6TVOjIDOatrDO0bky4CPHkZHx3yGkcXXVvLJYOFyDMMWrfvKICFQLBaAl3AgiDACXLSziByCCBNBwWvzZ4AD0hHR8bYY5jeECKAxb9ERaYakZQIuI1EA1DKYWuwQ6T2vRBEn7loWziIi1DDCCTJey6iIK4/GbMot8FsJbjUOlZBjxFnG3I7UmshSqFfJacxALITa0EZQnA1AAkNddi12jQrxA1++j7bQem6MDZEpVRU28K8quiVEHu+Ip4CdGRYtvrWrLbigLFqTv7yzBPH4X6+rPimdDFFRBkjexZ1wpf6qNJoAHgHyJpwIIskainSxkodHgI3GsRmABMC/LncgJ8YL+UFes5szzYpkBZRT17JihVwniC4SwAFwn1MkHAGFmgHlH2P6LaQYuPD/7Uk/fwtlnIf1WgGWHpzxOJ0ACJEACJEACJEACJMC+eAFQ0Ix7UDNI6wAAAABJRU5ErkJggg==', 'c2_closed': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABXElEQVR42u2ZPQ6DMAyFeShde5zef+5xunZwh6pSBZTGznMchD0xhOR98U8cmKa0tHMbnOaVXuuis3C6BniKfz5uq0GX652qxQVgS3glCDwAVGFRI/4PiApidojpyRNYSyushRSeoHqgi/gWm41xehgABGgSugcCvCCsJFYdUuRkrtIJxq54wNSeD2C7lg2zAFnpLRbxIu9HAKZcYUKqQ+gjfnMy2IvWN5Sm4aMCVO2YHXLzxdIqRAu0HF8BtDugTMG2A1TlqsJaeOheyOUyDjQlvRZgjO02hpD0iP0uITRK3JuulCOKD03irgCj7j7FA9pSyCid1JNYRFSi2N7EaEmsbSWGutRbwmuOit2eSRyhHHQPMBuwiDIK73Cyztn0VYJRmX4IhxeAqkM1fgCApwc82+zwX0wWuOb1vS/17iXLu52WowJ0OyzOcaFJgARIgARIgARIgARIgDHtBQTsaXwN14xsAAAAAElFTkSuQmCC', 'c2_mid': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABaUlEQVR42u2ZOxLCMAxEs5nQchzuX3McWgpTMMww+SHJu3YySBWFsfdZH8vOMKSl/bdBNG9ptS4aC6drgFL883FbDLpc71QtEoA14UYQKABcYWER/wPEBTEKYnpQAntpC2shhyeoHmgivsbGYJyeBgAdNBW6Bzp4obCS2HVIkZPZpBOMXVHAWM8HsF3LhpmBLPROEfGlvH8CCOUKE9IdQh/xq5MhXrS+oTwNHxXAtGNxyNU/TrVCvEDz8Qag3QHT0Nl2gEyumlgLH7oXklzGgaqk9wIcY7uDIVRaxH6TEDpK3IeulEcU3zWJW+aAa/fXKovSe1QPbJVFRrmUA/wSqYIYGeIsYaIKI+qlfkukVXzES66nRXUpnQGAFUI9nlYgSWJWA9ajCkFdUaJzVr1KMHJiQzhUAK4ONfgAAKUHlG12909MEbjq9dWXennJUrfT5awAzQ6L019oEiABEiABEiABEiABEuDE9gJxcXJ5E5KjxQAAAABJRU5ErkJggg==', 'c2_open': 'iVBORw0KGgoAAAANSUhEUgAAADAAAAA8CAYAAAAgwDn8AAABZElEQVR42u2ZvZLCMAyEvZ7Q8ji8f32Pcy2Fr7hhhgmBSPKuTUCqKIy9n34iOSklLe27DaJ926hzMVg4XQOU4q+/l4dFp/MPVYsEYEu4EQQKAFdaWMTvgLggqiCnixLYS9tYBzkiQY3AEPE9VoN5ehgATNDU6BGYEIXGKmJXkyIXs0knGF5RwFj7A9ihZcOsQB70LhHxrf3/BBCqFSakO4Vu4jc3Q/yhdQ/lGfioACaPxSE3/7j0CvECrdcbgF4uWMpkewFkCtXCOvitZyHJZRzoKnovwHu4O5hCbUTuKwFch26lhbJezFfKqPjeBjesiPdEqiAqI3Ws4hQQtRzcvgNAWYQfdamPOKoyNrc+5xX9wAIAhjineEiKeG8AeyZS2YnDbyXYolaOgQJAAvEkojIA14QafAEAVQqpx+zpn5gicN3nqy/18kaonoXaUQGGjSA5TidAAiRAAiRAAiRAAiTAPPsD93Z4dRYHkPcAAAAASUVORK5CYII='}

# ---------------------------------------------------------------- rutas y persistencia
APPDIR = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), "LoquendoLab")
VOICES_DIR = os.path.join(APPDIR, "voices")
PRESETS_FILE = os.path.join(APPDIR, "presets.json")
CONFIG_FILE = os.path.join(APPDIR, "config.json")
LOG_FILE = os.path.join(APPDIR, "error.log")
try:
    os.makedirs(VOICES_DIR, exist_ok=True)
except OSError:
    pass


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def save_json(path, data):
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
        return True
    except Exception:
        return False


def log_error(text):
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(time.strftime("[%Y-%m-%d %H:%M:%S] ") + text + "\n")
    except Exception:
        pass


# ---------------------------------------------------------------- scripts de PowerShell
PS_TTS = r'''
param($Action, $Voice, $Rate, $Volume, $TextFile, $OutFile, $Fmt)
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
if ([int]$Fmt -gt 0) { try { $fs.Format.Type = [int]$Fmt } catch {} }
$fs.Open($OutFile, 3)
$v.AudioOutputStream = $fs
$v.Speak($text, 0) | Out-Null
$fs.Close()
'''

PS_DIAG = r'''
$ErrorActionPreference = 'SilentlyContinue'
[Console]::OutputEncoding = [System.Text.Encoding]::UTF8
"Proceso de 64 bits: " + [Environment]::Is64BitProcess
$v = New-Object -ComObject SAPI.SpVoice
"Voces SAPI5 visibles en este motor:"
$n = 0
foreach ($x in $v.GetVoices()) { "  - " + $x.GetDescription(); $n++ }
if ($n -eq 0) { "  (ninguna)" }
foreach ($p in 'HKLM:\SOFTWARE\Microsoft\Speech\Voices\Tokens', 'HKLM:\SOFTWARE\WOW6432Node\Microsoft\Speech\Voices\Tokens') {
    "Registro ${p}:"
    if (Test-Path $p) { Get-ChildItem $p | ForEach-Object { "  - " + $_.PSChildName } } else { "  (no existe)" }
}
"Carpetas de Loquendo encontradas:"
$f = 0
foreach ($root in 'C:\Program Files', 'C:\Program Files (x86)') {
    Get-ChildItem $root -Directory -Filter '*Loquendo*' | ForEach-Object { "  - " + $_.FullName; $f++ }
}
if ($f -eq 0) { "  (ninguna)" }
'''

FEMALE_HINTS = ("esperanza", "francisca", "soledad", "marisol", "angelica", "paulina", "monica",
                "helena", "sabina", "laura", "lucia", "maria", "carmen", "daniela", "female")

# ---------------------------------------------------------------- estilo retro
C_HEADER = "#2e5fae"
C_HEADER_DK = "#1d3f78"
C_PANEL = "#c9ccd1"
C_PANEL_DK = "#8d9097"
C_BAR = "#20252d"
C_BLUE = "#2f6fd6"
C_GREEN = "#3aa629"
C_RED = "#d03a2f"
C_ORANGE = "#e08a1e"
C_PURPLE = "#7d4fc0"
FONT = ("Arial", 10, "bold")
FONT_S = ("Arial", 9, "bold")

THEMES = {  # cielo arriba, cielo abajo, suelo, tachuela, borde tachuela, decoración
    "Día": ("#569eee", "#c8e6ff", "#4c9a2a", "#62b83c", "#3c7e20", "clouds"),
    "Atardecer": ("#ff7e3e", "#ffd9a0", "#6b8f2a", "#86ae3b", "#4f6d1f", "clouds"),
    "Noche": ("#0b1230", "#2a3f7a", "#1f4a2a", "#2b6a3a", "#163820", "stars"),
    "Espacio": ("#05010f", "#2b0f4e", "#3a3f55", "#51587a", "#2a2e40", "stars"),
}


# ---------------------------------------------------------------- DSP (numpy)
def load_wav(path):
    with wave.open(path, "rb") as w:
        sr, nch, width = w.getframerate(), w.getnchannels(), w.getsampwidth()
        raw = w.readframes(w.getnframes())
    if width == 2:
        a = np.frombuffer(raw, dtype="<i2").astype(np.float32) / 32768.0
    elif width == 1:
        a = (np.frombuffer(raw, dtype=np.uint8).astype(np.float32) - 128.0) / 128.0
    else:
        raise ValueError("Formato WAV no soportado (usá 16 bits)")
    if nch > 1:
        a = a[: len(a) // nch * nch].reshape(-1, nch).mean(axis=1)
    return a, sr


def save_wav(path, x, sr):
    data = (np.clip(x, -1.0, 1.0) * 32767).astype("<i2").tobytes()
    with wave.open(path, "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(int(sr))
        w.writeframes(data)


def _stft(x, n=1024, hop=256):
    win = np.hanning(n).astype(np.float32)
    pad = np.concatenate([np.zeros(n // 2, np.float32), x, np.zeros(n, np.float32)])
    frames = np.lib.stride_tricks.sliding_window_view(pad, n)[::hop]
    return np.fft.rfft(frames * win, axis=1)


def _istft(S, n=1024, hop=256):
    win = np.hanning(n).astype(np.float32)
    frames = np.fft.irfft(S, n=n, axis=1).astype(np.float32) * win
    out = np.zeros(hop * (len(S) - 1) + n, np.float32)
    wsum = np.zeros_like(out)
    w2 = win * win
    for i, f in enumerate(frames):
        out[i * hop:i * hop + n] += f
        wsum[i * hop:i * hop + n] += w2
    out /= np.maximum(wsum, 1e-6)
    return out[n // 2:]


def time_stretch(x, rate, n=1024, hop=256):
    """rate > 1 = más rápido (sin cambiar el tono). Vocoder de fase."""
    if abs(rate - 1.0) < 1e-3 or len(x) < n * 2:
        return x
    S = _stft(x, n, hop)
    steps = np.arange(0, len(S) - 1, rate)
    omega = 2 * np.pi * hop * np.arange(S.shape[1]) / n
    phase = np.angle(S[0])
    out = np.empty((len(steps), S.shape[1]), np.complex64)
    for i, t in enumerate(steps):
        k = int(t)
        f = t - k
        a, b = S[k], S[k + 1]
        mag = (1 - f) * np.abs(a) + f * np.abs(b)
        out[i] = mag * np.exp(1j * phase)
        dphi = np.angle(b) - np.angle(a) - omega
        dphi -= 2 * np.pi * np.round(dphi / (2 * np.pi))
        phase = phase + omega + dphi
    return _istft(out, n, hop)


def _resample(x, r):
    """Lee la señal a velocidad r (r > 1 = más agudo y más corto)."""
    if len(x) < 2:
        return x
    idx = np.arange(0, len(x) - 1, r)
    return np.interp(idx, np.arange(len(x)), x).astype(np.float32)


def pitch_shift(x, semi, keep_speed=True):
    r = 2.0 ** (semi / 12.0)
    if abs(r - 1.0) < 1e-4:
        return x
    if keep_speed:
        return _resample(time_stretch(x, 1.0 / r), r)
    return _resample(x, r)


def _fit(x, n):
    return x[:n] if len(x) >= n else np.concatenate([x, np.zeros(n - len(x), np.float32)])


def eq(x, sr, bass_db, treble_db):
    X = np.fft.rfft(x)
    f = np.fft.rfftfreq(len(x), 1.0 / sr)
    g = 10 ** ((bass_db / 20.0) / (1 + (f / 250.0) ** 2))
    g = g * 10 ** ((treble_db / 20.0) * ((f / 3500.0) ** 2 / (1 + (f / 3500.0) ** 2)))
    return np.fft.irfft(X * g, len(x)).astype(np.float32)


def bandpass(x, sr, low, high):
    X = np.fft.rfft(x)
    f = np.fft.rfftfreq(len(x), 1.0 / sr)
    hp = (f / max(low, 1.0)) ** 4 / (1 + (f / max(low, 1.0)) ** 4)
    lp = 1.0 / (1 + (f / max(high, 1.0)) ** 4)
    return np.fft.irfft(X * hp * lp, len(x)).astype(np.float32)


def lowpass(x, sr, cut):
    X = np.fft.rfft(x)
    f = np.fft.rfftfreq(len(x), 1.0 / sr)
    return np.fft.irfft(X / (1 + (f / max(cut, 1.0)) ** 4), len(x)).astype(np.float32)


def digital(x, bits, hold):
    levels = 2.0 ** (max(2, bits) - 1)
    y = np.round(x * levels) / levels
    if hold > 1:
        y = np.repeat(y[::hold], hold)[: len(x)]
    return y.astype(np.float32)


def distort(x, drive, mix):
    d = np.tanh(x * drive) / np.tanh(drive)
    return ((1 - mix) * x + mix * d).astype(np.float32)


def robot(x, sr, freq, mix):
    t = np.arange(len(x)) / sr
    m = x * np.sin(2 * np.pi * freq * t)
    d = max(1, int(sr / max(freq, 1.0)))
    m2 = m.copy()
    m2[d:] += 0.6 * m[:-d]
    return ((1 - mix) * x + mix * 0.8 * m2).astype(np.float32)


def tremolo(x, sr, rate, depth):
    t = np.arange(len(x)) / sr
    return (x * (1 - depth * (0.5 + 0.5 * np.sin(2 * np.pi * rate * t)))).astype(np.float32)


def mod_delay(x, sr, base_ms, depth_ms, rate, mix, fb=0.0):
    n = len(x)
    t = np.arange(n)
    d = (base_ms + depth_ms * np.sin(2 * np.pi * rate * t / sr)) * sr / 1000.0
    pos = np.clip(t - d, 0, n - 1)
    wet = np.interp(pos, t, x)
    if fb > 0:
        wet = wet + fb * np.interp(np.clip(pos - d, 0, n - 1), t, x)
    return (x + mix * wet).astype(np.float32)


def echo(x, sr, ms, fb, mix, repeats):
    d = max(1, int(sr * ms / 1000.0))
    out = np.zeros(len(x) + d * repeats, np.float32)
    out[: len(x)] += x
    g = mix
    for k in range(1, repeats + 1):
        if g < 0.01:
            break
        out[k * d:k * d + len(x)] += x * g
        g *= fb
    return out


def reverb(x, sr, size, mix, damp):
    n = max(64, int(sr * size))
    rng = np.random.default_rng(7)
    t = np.arange(n) / sr
    ir = (rng.standard_normal(n) * np.exp(-6.9 * t / size)).astype(np.float32)
    for ms, a in ((11, 0.8), (23, 0.6), (37, 0.5), (53, 0.4)):  # primeras reflexiones
        k = int(sr * ms / 1000.0)
        if k < n:
            ir[k] += a
    L = len(x) + n
    N = 1 << (L - 1).bit_length()
    f = np.fft.rfftfreq(N, 1.0 / sr)
    cut = 9000.0 * (1 - damp / 100.0 * 0.9) + 600.0
    irf = np.fft.rfft(ir, N) / (1 + (f / cut) ** 2)
    irf /= np.sqrt(np.sum(np.abs(irf) ** 2) / N) + 1e-9
    wet = np.fft.irfft(np.fft.rfft(x, N) * irf, N)[:L]
    dry = np.concatenate([x, np.zeros(n, np.float32)])
    return ((1 - mix) * dry + mix * 1.2 * wet).astype(np.float32)


# Definición de efectos: (clave, nombre, [(param, etiqueta, min, max, defecto, paso)])
FX = [
    ("pitch", "Tono (agudo / grave)", [("semi", "Semitonos", -12, 12, 0, 1),
                                       ("keep", "Mantener velocidad (1 = sí)", 0, 1, 1, 1)]),
    ("speed", "Velocidad extra", [("pct", "Velocidad %", 50, 200, 100, 1)]),
    ("harm", "Armonizador (voz doble)", [("semi", "Semitonos", -12, 12, -5, 1),
                                         ("mix", "Mezcla %", 0, 100, 50, 1)]),
    ("eq", "Ecualizador", [("bass", "Graves dB", -12, 12, 0, 1), ("treble", "Agudos dB", -12, 12, 0, 1)]),
    ("digital", "Digital / sintético", [("bits", "Bits", 4, 16, 10, 1), ("hold", "Reducción de calidad", 1, 12, 1, 1)]),
    ("distort", "Distorsión", [("drive", "Ganancia", 1, 20, 4, 1), ("mix", "Mezcla %", 0, 100, 70, 1)]),
    ("robot", "Robot", [("freq", "Frecuencia Hz", 20, 400, 70, 1), ("mix", "Mezcla %", 0, 100, 80, 1)]),
    ("tremolo", "Trémolo", [("rate", "Velocidad Hz", 1, 20, 6, 0.5), ("depth", "Profundidad %", 0, 100, 60, 1)]),
    ("chorus", "Coro", [("rate", "Velocidad Hz", 0.2, 5, 1.2, 0.1), ("depth", "Profundidad ms", 1, 15, 6, 0.5),
                        ("mix", "Mezcla %", 0, 100, 50, 1)]),
    ("flanger", "Flanger", [("rate", "Velocidad Hz", 0.1, 5, 0.4, 0.1), ("depth", "Profundidad ms", 0.5, 2.5, 2, 0.1),
                            ("fb", "Realimentación %", 0, 90, 50, 1), ("mix", "Mezcla %", 0, 100, 60, 1)]),
    ("filter", "Filtro (teléfono / radio / megáfono)", [("low", "Corte graves Hz", 100, 1000, 300, 10),
                                                       ("high", "Corte agudos Hz", 1500, 6000, 3400, 50),
                                                       ("drive", "Saturación", 0, 10, 0, 1)]),
    ("water", "Submarino", [("cut", "Corte Hz", 200, 2000, 700, 50)]),
    ("echo", "Eco", [("ms", "Tiempo ms", 50, 1000, 280, 10), ("fb", "Repeticiones %", 0, 90, 45, 1),
                     ("mix", "Mezcla %", 0, 100, 55, 1)]),
    ("delay", "Delay largo", [("ms", "Tiempo ms", 200, 1500, 650, 10), ("fb", "Repeticiones %", 0, 90, 55, 1),
                              ("mix", "Mezcla %", 0, 100, 60, 1)]),
    ("reverb", "Reverb", [("size", "Tamaño (segundos)", 0.2, 4.0, 1.5, 0.1), ("mix", "Mezcla %", 0, 100, 35, 1),
                          ("damp", "Absorción %", 0, 100, 50, 1)]),
    ("reverse", "Reversa", []),
]

FX_PRESETS = {
    "Sin efectos": {},
    "Digital sintética": {"digital": {"on": True, "bits": 11, "hold": 2}, "eq": {"on": True, "bass": -2, "treble": 4}},
    "Robot": {"robot": {"on": True, "freq": 60, "mix": 90}, "echo": {"on": True, "ms": 90, "fb": 30, "mix": 30}},
    "Teléfono": {"filter": {"on": True, "low": 400, "high": 3000, "drive": 1}},
    "Megáfono": {"filter": {"on": True, "low": 600, "high": 3800, "drive": 6}},
    "Monstruo": {"pitch": {"on": True, "semi": -7, "keep": 1}, "distort": {"on": True, "drive": 5, "mix": 50},
                 "reverb": {"on": True, "size": 1.2, "mix": 25, "damp": 60}},
    "Ardilla": {"pitch": {"on": True, "semi": 8, "keep": 1}},
    "Cueva": {"echo": {"on": True, "ms": 380, "fb": 55, "mix": 55}, "reverb": {"on": True, "size": 3.0, "mix": 50, "damp": 40}},
    "Espacio": {"reverb": {"on": True, "size": 4.0, "mix": 60, "damp": 30}, "chorus": {"on": True, "rate": 0.6, "depth": 8, "mix": 60},
                "pitch": {"on": True, "semi": -2, "keep": 1}},
    "Fantasma": {"reverb": {"on": True, "size": 3.0, "mix": 55, "damp": 30}, "flanger": {"on": True, "rate": 0.3, "depth": 2, "fb": 60, "mix": 60},
                 "pitch": {"on": True, "semi": -3, "keep": 1}},
    "Submarino": {"water": {"on": True, "cut": 600}},
    "Radio vieja": {"filter": {"on": True, "low": 500, "high": 2800, "drive": 3}, "digital": {"on": True, "bits": 12, "hold": 3},
                    "tremolo": {"on": True, "rate": 7, "depth": 25}},
}


def apply_fx(x, sr, fx):
    def on(k):
        return bool(fx.get(k, {}).get("on", False))

    def v(k, n):
        return float(fx[k][n])

    x = x.astype(np.float32)
    if on("pitch"):
        x = pitch_shift(x, v("pitch", "semi"), v("pitch", "keep") >= 0.5)
    if on("speed"):
        x = time_stretch(x, v("speed", "pct") / 100.0)
    if on("harm"):
        h = _fit(pitch_shift(x, v("harm", "semi"), True), len(x))
        x = x + (v("harm", "mix") / 100.0) * h
    if on("eq"):
        x = eq(x, sr, v("eq", "bass"), v("eq", "treble"))
    if on("digital"):
        x = digital(x, int(round(v("digital", "bits"))), int(round(v("digital", "hold"))))
    if on("distort"):
        x = distort(x, v("distort", "drive"), v("distort", "mix") / 100.0)
    if on("robot"):
        x = robot(x, sr, v("robot", "freq"), v("robot", "mix") / 100.0)
    if on("tremolo"):
        x = tremolo(x, sr, v("tremolo", "rate"), v("tremolo", "depth") / 100.0)
    if on("chorus"):
        x = mod_delay(x, sr, 18.0, v("chorus", "depth"), v("chorus", "rate"), v("chorus", "mix") / 100.0)
    if on("flanger"):
        x = mod_delay(x, sr, 2.5, v("flanger", "depth"), v("flanger", "rate"),
                      v("flanger", "mix") / 100.0, v("flanger", "fb") / 100.0)
    if on("filter"):
        x = bandpass(x, sr, v("filter", "low"), v("filter", "high"))
        if v("filter", "drive") > 0:
            x = distort(x, 1.0 + v("filter", "drive"), 0.8)
    if on("water"):
        x = mod_delay(lowpass(x, sr, v("water", "cut")), sr, 8.0, 3.0, 0.7, 0.5)
    if on("echo"):
        x = echo(x, sr, v("echo", "ms"), v("echo", "fb") / 100.0, v("echo", "mix") / 100.0, 8)
    if on("delay"):
        x = echo(x, sr, v("delay", "ms"), v("delay", "fb") / 100.0, v("delay", "mix") / 100.0, 4)
    if on("reverb"):
        x = reverb(x, sr, v("reverb", "size"), v("reverb", "mix") / 100.0, v("reverb", "damp"))
    if on("reverse"):
        x = x[::-1].copy()
    return x


def envelope(x, sr, step=0.04):
    """Envolvente 0..1 cada `step` s + inicio/fin de la voz."""
    n = max(1, int(sr * step))
    m = len(x) // n
    dur = len(x) / float(sr)
    if m < 1:
        return None, dur, 0.0, dur
    e = np.abs(x[: m * n]).reshape(m, n).mean(axis=1)
    peak = float(e.max())
    if peak <= 0:
        return None, dur, 0.0, dur
    e = e / peak
    idx = np.nonzero(e > 0.06)[0]
    start = float(idx[0]) * step if len(idx) else 0.0
    end = (float(idx[-1]) + 1) * step if len(idx) else dur
    return e.tolist(), dur, start, end


def word_schedule(words, t_start, t_end):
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


# ---------------------------------------------------------------- motores de voz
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


def find_piper(config):
    here = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))
    for p in (config.get("piper", ""), os.path.join(APPDIR, "piper", "piper.exe"),
              os.path.join(here, "piper", "piper.exe"), os.path.join(here, "piper.exe"),
              shutil.which("piper") or ""):
        if p and os.path.exists(p):
            return p
    return None


def sprite_color_key(char):
    return "c2" if char == "c2" else "c1"


# ---------------------------------------------------------------- aplicación
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("LOQUENDO LAB v2")
        self.geometry("1140x780")
        self.minsize(1040, 720)
        self.configure(bg=C_PANEL_DK)

        self.tmp = tempfile.mkdtemp(prefix="loquendo_lab_")
        self.ps_tts = os.path.join(self.tmp, "tts.ps1")
        self.ps_diag = os.path.join(self.tmp, "diag.ps1")
        self.text_path = os.path.join(self.tmp, "texto.txt")
        for p, s in ((self.ps_tts, PS_TTS), (self.ps_diag, PS_DIAG)):
            with open(p, "w", encoding="utf-8-sig") as f:
                f.write(s)

        self.config_data = load_json(CONFIG_FILE, {})
        self.presets = load_json(PRESETS_FILE, {})
        self.entries = []          # voces mostradas: dict(label, engine, id)
        self.job = 0
        self.pending = False
        self.results = queue.Queue()
        self.playing = False
        self.tick_id = None
        self.photos = {}
        self.cur_char = "c1"
        self.last_err = ""
        self.hat_c = ""
        self.face_c = ""
        self.line_c = ""
        self.words = []

        self._build_ui()
        self.rebuild_sprites()
        self._draw_stage()
        self.set_idle("¡Escribí algo abajo y apretá Enter!")
        self.refresh_presets()
        self.after(250, self.load_voices)
        self.protocol("WM_DELETE_WINDOW", self.on_close)

    def report_callback_exception(self, exc, val, tb):
        msg = "".join(traceback.format_exception(exc, val, tb))
        log_error(msg)
        self.status.set("Error interno (guardado en error.log): " + str(val))

    # ============================================================ interfaz
    def btn(self, parent, text, color, cmd, width=12):
        return tk.Button(parent, text=text, command=cmd, bg=color, fg="white", font=FONT_S,
                         activebackground="#ffffff", activeforeground="#000000",
                         relief="raised", bd=3, width=width, cursor="hand2")

    def _build_ui(self):
        head = tk.Canvas(self, height=54, bg=C_HEADER, highlightthickness=0)
        head.grid(row=0, column=0, columnspan=2, sticky="ew")
        for i in range(0, 1600, 28):
            head.create_rectangle(i, 44, i + 22, 52, fill=C_HEADER_DK, outline="")
        head.create_text(22, 24, text="LOQUENDO LAB", anchor="w", fill="#0d2147", font=("Arial Black", 22, "bold"))
        head.create_text(20, 22, text="LOQUENDO LAB", anchor="w", fill="white", font=("Arial Black", 22, "bold"))
        head.create_text(420, 26, text="v2 · efectos · voces guardadas · importar", anchor="w",
                         fill="#cfe0ff", font=("Arial", 10, "bold"))

        left = tk.Frame(self, bg=C_PANEL, bd=4, relief="ridge")
        left.grid(row=1, column=0, sticky="nsew", padx=(8, 4), pady=8)
        self.stage = tk.Canvas(left, width=600, height=460, highlightthickness=0, bg="#78b8f4")
        self.stage.pack(padx=4, pady=4)

        side = tk.Frame(self, bg=C_PANEL, bd=4, relief="ridge")
        side.grid(row=1, column=1, sticky="nsew", padx=(4, 8), pady=8)
        nb = ttk.Notebook(side)
        nb.pack(fill="both", expand=True)
        tabs = {}
        for name in ("Voz", "Efectos", "Muñequito", "Mis voces"):
            fr = tk.Frame(nb, bg=C_PANEL)
            nb.add(fr, text=name)
            tabs[name] = fr
        self._tab_voice(tabs["Voz"])
        self._tab_fx(tabs["Efectos"])
        self._tab_char(tabs["Muñequito"])
        self._tab_presets(tabs["Mis voces"])

        bar = tk.Frame(self, bg=C_BAR, bd=3, relief="ridge")
        bar.grid(row=2, column=0, columnspan=2, sticky="ew", padx=8)
        tk.Label(bar, text="Chat:", bg=C_BAR, fg="#9fd0ff", font=FONT).pack(side="left", padx=(8, 4))
        self.entry = tk.Text(bar, height=3, wrap="word", font=("Arial", 12), bg="#f4f7ff", fg="#0b1b3a",
                             bd=2, relief="sunken", insertbackground="#0b1b3a")
        self.entry.pack(side="left", fill="x", expand=True, padx=4, pady=6)
        self.entry.insert("1.0", "Hola, soy un personajito y digo cada palabra que escribas.")
        self.entry.bind("<Return>", self.on_enter)
        self.entry.focus_set()
        bf = tk.Frame(bar, bg=C_BAR)
        bf.pack(side="left", padx=6)
        self.btn(bf, "▶ DECIR", C_GREEN, self.say, 13).grid(row=0, column=0, padx=2, pady=2)
        self.btn(bf, "■ PARAR", C_RED, self.stop, 13).grid(row=0, column=1, padx=2, pady=2)
        self.btn(bf, "💾 Guardar WAV", C_BLUE, self.save_wav, 13).grid(row=1, column=0, padx=2, pady=2)
        self.btn(bf, "📂 Abrir TXT", C_BLUE, self.open_txt, 13).grid(row=1, column=1, padx=2, pady=2)

        self.status = tk.StringVar(value="")
        tk.Label(self, textvariable=self.status, bg=C_PANEL_DK, fg="white", anchor="w",
                 font=FONT_S).grid(row=3, column=0, columnspan=2, sticky="ew", padx=10, pady=(2, 4))
        self.columnconfigure(0, weight=3)
        self.columnconfigure(1, weight=2)
        self.rowconfigure(1, weight=1)

    # ---- pestaña Voz
    def _tab_voice(self, p):
        tk.Label(p, text="Motor de voces:", bg=C_PANEL, font=FONT_S).pack(anchor="w", padx=8, pady=(8, 0))
        self.bits_var = tk.StringVar(value="32 bits (Loquendo)")
        cb = ttk.Combobox(p, textvariable=self.bits_var, state="readonly",
                          values=["32 bits (Loquendo)", "64 bits"])
        cb.pack(fill="x", padx=8, pady=2)
        cb.bind("<<ComboboxSelected>>", lambda e: self.load_voices())

        lf = tk.Frame(p, bg=C_PANEL)
        lf.pack(fill="both", expand=True, padx=8, pady=4)
        sb = tk.Scrollbar(lf)
        sb.pack(side="right", fill="y")
        self.listbox = tk.Listbox(lf, yscrollcommand=sb.set, font=("Arial", 10, "bold"), bg="white",
                                  fg="#102040", selectbackground=C_BLUE, selectforeground="white",
                                  activestyle="none", exportselection=False, bd=2, relief="sunken", height=8)
        self.listbox.pack(side="left", fill="both", expand=True)
        sb.config(command=self.listbox.yview)
        self.listbox.bind("<<ListboxSelect>>", lambda e: self.on_voice_change())

        self.rate = tk.IntVar(value=0)
        self.volume = tk.IntVar(value=100)
        for text, var, a, b in (("Velocidad de la voz", self.rate, -10, 10), ("Volumen %", self.volume, 0, 100)):
            tk.Scale(p, from_=a, to=b, orient="horizontal", variable=var, label=text, bg=C_PANEL,
                     highlightthickness=0, troughcolor="#9fb8e8", font=FONT_S).pack(fill="x", padx=8)

        r1 = tk.Frame(p, bg=C_PANEL)
        r1.pack(pady=4)
        self.btn(r1, "↻ Recargar", C_ORANGE, self.load_voices, 14).grid(row=0, column=0, padx=2, pady=2)
        self.btn(r1, "🔎 Diagnóstico", C_PURPLE, self.run_diag, 14).grid(row=0, column=1, padx=2, pady=2)
        self.btn(r1, "⬇ Importar voz…", C_BLUE, self.import_voice, 14).grid(row=1, column=0, padx=2, pady=2)
        self.btn(r1, "🗑 Quitar importada", C_RED, self.remove_voice, 14).grid(row=1, column=1, padx=2, pady=2)
        self.btn(r1, "Elegir piper.exe…", C_BLUE, self.pick_piper, 14).grid(row=2, column=0, padx=2, pady=2)
        self.btn(r1, "🎧 Efectos a un WAV…", C_GREEN, self.fx_on_wav, 14).grid(row=2, column=1, padx=2, pady=2)

    # ---- pestaña Efectos
    def _tab_fx(self, p):
        top = tk.Frame(p, bg=C_PANEL)
        top.pack(fill="x", padx=6, pady=6)
        self.fx_preset_var = tk.StringVar(value="Sin efectos")
        ttk.Combobox(top, textvariable=self.fx_preset_var, state="readonly", width=20,
                     values=list(FX_PRESETS)).pack(side="left", padx=2)
        self.btn(top, "Aplicar plantilla", C_BLUE, self.apply_fx_preset, 15).pack(side="left", padx=4)

        wrap = tk.Frame(p, bg=C_PANEL)
        wrap.pack(fill="both", expand=True)
        canvas = tk.Canvas(wrap, bg=C_PANEL, highlightthickness=0)
        sb = tk.Scrollbar(wrap, command=canvas.yview)
        inner = tk.Frame(canvas, bg=C_PANEL)
        inner.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=inner, anchor="nw")
        canvas.configure(yscrollcommand=sb.set)
        canvas.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        canvas.bind("<Enter>", lambda e: canvas.bind_all(
            "<MouseWheel>", lambda ev: canvas.yview_scroll(int(-ev.delta / 120), "units")))
        canvas.bind("<Leave>", lambda e: canvas.unbind_all("<MouseWheel>"))

        self.fx_on, self.fx_par = {}, {}
        for key, label, params in FX:
            var = tk.BooleanVar(value=False)
            self.fx_on[key] = var
            chk = tk.Checkbutton(inner, text=label, variable=var, bg=C_PANEL, font=FONT, activebackground=C_PANEL)
            lf = tk.LabelFrame(inner, labelwidget=chk, bg=C_PANEL, bd=2, relief="groove")
            lf.pack(fill="x", padx=6, pady=3)
            self.fx_par[key] = {}
            for pk, pl, mn, mx, df, st in params:
                dv = tk.DoubleVar(value=df)
                self.fx_par[key][pk] = dv
                tk.Scale(lf, from_=mn, to=mx, resolution=st, orient="horizontal", variable=dv, label=pl,
                         bg=C_PANEL, highlightthickness=0, troughcolor="#9fb8e8", font=FONT_S,
                         length=300).pack(fill="x", padx=6)

    def apply_fx_preset(self, name=None):
        name = name or self.fx_preset_var.get()
        preset = FX_PRESETS.get(name, {})
        for key, _, params in FX:
            cfg = preset.get(key)
            self.fx_on[key].set(bool(cfg and cfg.get("on")))
            for pk, _, _, _, df, _ in params:
                self.fx_par[key][pk].set(cfg.get(pk, df) if cfg else df)
        self.status.set(f"Plantilla de efectos: {name}")

    # ---- pestaña Muñequito
    def _tab_char(self, p):
        pad = {"padx": 8, "pady": 3}
        tk.Label(p, text="Personaje:", bg=C_PANEL, font=FONT_S).pack(anchor="w", **pad)
        self.char_var = tk.StringVar(value="Automático")
        cb = ttk.Combobox(p, textvariable=self.char_var, state="readonly",
                          values=["Automático", "Sombrero", "Gorra"])
        cb.pack(fill="x", **pad)
        cb.bind("<<ComboboxSelected>>", lambda e: self.on_char_change())

        cols = tk.Frame(p, bg=C_PANEL)
        cols.pack(fill="x", **pad)
        self.swatches = {}
        for i, (attr, label) in enumerate((("hat_c", "Sombrero"), ("face_c", "Cara"), ("line_c", "Contorno"))):
            tk.Label(cols, text=label, bg=C_PANEL, font=FONT_S).grid(row=0, column=i, padx=10)
            b = tk.Button(cols, width=6, bg="#ffffff", relief="raised", bd=3, cursor="hand2",
                          command=lambda a=attr: self.pick_color(a))
            b.grid(row=1, column=i, padx=10)
            self.swatches[attr] = b

        self.acc_gafas = tk.BooleanVar(value=False)
        self.acc_rubor = tk.BooleanVar(value=False)
        self.acc_bow = tk.BooleanVar(value=False)
        for text, var in (("Lentes oscuros", self.acc_gafas), ("Cachetes rosados", self.acc_rubor),
                          ("Moño rojo", self.acc_bow)):
            tk.Checkbutton(p, text=text, variable=var, bg=C_PANEL, font=FONT_S, activebackground=C_PANEL,
                           command=self.on_char_change).pack(anchor="w", **pad)

        self.zoom = tk.IntVar(value=4)
        z = tk.Scale(p, from_=3, to=5, orient="horizontal", variable=self.zoom, label="Tamaño", bg=C_PANEL,
                     highlightthickness=0, troughcolor="#9fb8e8", font=FONT_S)
        z.pack(fill="x", **pad)
        z.bind("<ButtonRelease-1>", lambda e: self.on_char_change())

        tk.Label(p, text="Escenario:", bg=C_PANEL, font=FONT_S).pack(anchor="w", **pad)
        self.bg_var = tk.StringVar(value="Día")
        cb2 = ttk.Combobox(p, textvariable=self.bg_var, state="readonly", values=list(THEMES))
        cb2.pack(fill="x", **pad)
        cb2.bind("<<ComboboxSelected>>", lambda e: self._draw_stage())
        self.btn(p, "Restablecer muñequito", C_ORANGE, self.reset_char, 22).pack(pady=8)

    def pick_color(self, attr):
        c = colorchooser.askcolor(color=getattr(self, attr) or "#ffffff", parent=self)
        if c and c[1]:
            setattr(self, attr, c[1])
            self.swatches[attr].config(bg=c[1])
            self.on_char_change()

    def reset_char(self):
        self.hat_c = self.face_c = self.line_c = ""
        for b in self.swatches.values():
            b.config(bg="#ffffff")
        self.acc_gafas.set(False)
        self.acc_rubor.set(False)
        self.acc_bow.set(False)
        self.zoom.set(4)
        self.char_var.set("Automático")
        self.on_char_change()

    def on_char_change(self):
        self.rebuild_sprites()
        if not self.playing:
            self.set_idle()

    # ---- pestaña Mis voces
    def _tab_presets(self, p):
        tk.Label(p, text="Voces guardadas (voz + efectos + muñequito):", bg=C_PANEL,
                 font=FONT_S).pack(anchor="w", padx=8, pady=(8, 2))
        lf = tk.Frame(p, bg=C_PANEL)
        lf.pack(fill="both", expand=True, padx=8)
        sb = tk.Scrollbar(lf)
        sb.pack(side="right", fill="y")
        self.preset_list = tk.Listbox(lf, yscrollcommand=sb.set, font=("Arial", 10, "bold"), bg="white",
                                      selectbackground=C_BLUE, selectforeground="white", activestyle="none",
                                      exportselection=False, bd=2, relief="sunken", height=10)
        self.preset_list.pack(side="left", fill="both", expand=True)
        sb.config(command=self.preset_list.yview)
        self.preset_list.bind("<Double-Button-1>", lambda e: self.load_preset())
        r = tk.Frame(p, bg=C_PANEL)
        r.pack(pady=8)
        self.btn(r, "💾 Guardar actual…", C_GREEN, self.save_preset, 16).grid(row=0, column=0, padx=2, pady=2)
        self.btn(r, "▶ Cargar", C_BLUE, self.load_preset, 16).grid(row=0, column=1, padx=2, pady=2)
        self.btn(r, "🗑 Borrar", C_RED, self.delete_preset, 16).grid(row=1, column=0, padx=2, pady=2)
        self.btn(r, "📤 Exportar…", C_ORANGE, self.export_preset, 16).grid(row=1, column=1, padx=2, pady=2)
        self.btn(r, "📥 Importar…", C_ORANGE, self.import_preset, 16).grid(row=2, column=0, padx=2, pady=2)

    # ============================================================ escenario
    def _rrect(self, x0, y0, x1, y1, r, **kw):
        pts = [x0 + r, y0, x1 - r, y0, x1, y0, x1, y0 + r, x1, y1 - r, x1, y1, x1 - r, y1,
               x0 + r, y1, x0, y1, x0, y1 - r, x0, y0 + r, x0, y0]
        return self.stage.create_polygon(pts, smooth=True, **kw)

    @staticmethod
    def _mix(c1, c2, t):
        a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
        b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
        return "#%02x%02x%02x" % tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))

    def _draw_stage(self):
        c = self.stage
        W, H = 600, 460
        top, bot, ground, stud, stud_edge, deco = THEMES.get(self.bg_var.get(), THEMES["Día"])
        c.delete("bg")
        for i in range(24):
            c.create_rectangle(0, i * 12, W, i * 12 + 13, fill=self._mix(top, bot, i / 23.0), outline="", tags="bg")
        if deco == "clouds":
            for (x, y, w) in ((60, 50, 90), (400, 80, 110), (250, 30, 70)):
                c.create_rectangle(x, y, x + w, y + 22, fill="white", outline="", tags="bg")
                c.create_rectangle(x + 14, y - 14, x + w - 20, y, fill="white", outline="", tags="bg")
        else:
            rnd = np.random.default_rng(3)
            for _ in range(55):
                x, y, s = int(rnd.integers(0, W)), int(rnd.integers(0, 300)), int(rnd.integers(1, 4))
                c.create_rectangle(x, y, x + s, y + s, fill="white", outline="", tags="bg")
        c.create_polygon(0, 330, W, 330, W, H, 0, H, fill=ground, outline="", tags="bg")
        c.create_rectangle(0, 330, W, 338, fill=self._mix(ground, "#ffffff", 0.25), outline="", tags="bg")
        c.create_rectangle(0, H - 12, W, H, fill=self._mix(ground, "#000000", 0.35), outline="", tags="bg")
        row, y = 0, 348
        while y < H - 18:
            size = 5 + row * 1.6
            gap = 34 + row * 12
            x = (gap / 2) if row % 2 else 0
            while x < W + gap:
                c.create_oval(x - size, y - size / 2, x + size, y + size / 2, fill=stud, outline=stud_edge, tags="bg")
                x += gap
            y += 16 + row * 5
            row += 1
        if not c.find_withtag("sprite"):
            self.sprite = c.create_image(300, 375, image=self.photos["c1_closed"], anchor="s", tags="sprite")
            self.bubble = self._rrect(60, 14, 540, 130, 16, fill="white", outline="#2f6fd6", width=3)
            self.tail = c.create_polygon(285, 130, 315, 130, 300, 152, fill="white", outline="#2f6fd6", width=3)
            self.tail_cover = c.create_line(289, 130, 311, 130, fill="white", width=4)
            self.bubble_text = c.create_text(300, 72, text="", width=440, fill="#10264d",
                                             font=("Comic Sans MS", 14, "bold"), justify="center")
            self.word_shadow = c.create_text(302, 424, text="", fill="#1d3f78", font=("Arial Black", 26, "bold"))
            self.word_text = c.create_text(300, 422, text="", fill="white", font=("Arial Black", 26, "bold"))
        c.tag_lower("bg")

    # ============================================================ muñequito
    def _pixel(self, img, x, y):
        v = img.get(x, y)
        if isinstance(v, str):
            v = tuple(int(t) for t in v.split())
        return v

    def _make_frame(self, b64, char):
        img = tk.PhotoImage(data=b64)
        w, h = img.width(), img.height()
        hat, face, line = self.hat_c, self.face_c, self.line_c
        for y in range(h):
            for x in range(w):
                if img.transparency_get(x, y):
                    continue
                r, g, b = self._pixel(img, x, y)
                col = None
                if r < 60 and g < 60 and b < 60:
                    col = line
                elif r > 230 and g > 230 and b > 230:
                    col = hat if (char == "c1" and y <= 17 and hat) else face
                elif char == "c2" and r > 200 and g > 200 and b < 120:
                    col = hat
                if col:
                    img.put(col, (x, y))

        def rect(color, x0, y0, x1, y1):
            img.put(color, (x0, y0, x1 + 1, y1 + 1))

        if self.acc_rubor.get():
            rect("#ff8fa3", 13, 26, 15, 27)
            rect("#ff8fa3", 33, 28, 35, 29)
        if self.acc_gafas.get():
            rect("#111111", 13, 19, 19, 24)
            rect("#111111", 29, 22, 35, 27)
            for x in range(20, 29):
                img.put("#111111", (x, 21 + (x - 19) * 3 // 10))
        if self.acc_bow.get():
            rect("#d62828", 17, 46, 22, 48)
            rect("#d62828", 25, 46, 30, 48)
            rect("#8f1a1a", 23, 45, 24, 49)
        return img.zoom(max(3, min(5, self.zoom.get())))

    def rebuild_sprites(self):
        self.photos = {}
        for key, b64 in SPRITES.items():
            self.photos[key] = self._make_frame(b64, key.split("_")[0])
        if hasattr(self, "sprite"):
            self.set_frame("closed")

    def current_entry(self):
        sel = self.listbox.curselection()
        return self.entries[sel[0]] if sel and sel[0] < len(self.entries) else None

    def pick_char(self):
        mode = self.char_var.get()
        if mode == "Sombrero":
            return "c1"
        if mode == "Gorra":
            return "c2"
        ent = self.current_entry()
        name = (ent["label"] if ent else "").lower()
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

    # ============================================================ voces
    def bits(self):
        return 32 if self.bits_var.get().startswith("32") else 64

    def ps_cmd(self, action, voice="", out_file="x", fmt="22", rate=0, bits=None):
        return [powershell_path(bits or self.bits()), "-NoProfile", "-ExecutionPolicy", "Bypass",
                "-File", self.ps_tts, "-Action", action, "-Voice", voice, "-Rate", str(rate),
                "-Volume", "100", "-TextFile", self.text_path, "-OutFile", out_file, "-Fmt", str(fmt)]

    def load_voices(self, select=None):
        self.stop(quiet=True)
        self.status.set("Buscando voces instaladas…")
        self.update_idletasks()
        names = []
        try:
            r = subprocess.run(self.ps_cmd("list"), capture_output=True, timeout=40, creationflags=CREATE_NO_WINDOW)
            names = [l.strip() for l in r.stdout.decode("utf-8", errors="ignore").splitlines() if l.strip()]
            if r.stderr:
                self.last_err = r.stderr.decode("utf-8", errors="ignore")[-400:]
        except Exception as e:
            self.last_err = str(e)
            self.status.set(f"Error al listar voces: {e}")

        def rank(n):
            low = n.lower()
            return (0 if "loquendo" in low else 1 if ("jorge" in low or "esperanza" in low) else 2, low)

        self.entries = [{"label": n, "engine": "sapi", "id": n} for n in sorted(set(names), key=rank)]
        for v in self.config_data.get("imported", []):
            if os.path.exists(v["model"]):
                self.entries.append({"label": "[Importada] " + v["name"], "engine": "piper", "id": v["model"]})
        self.listbox.delete(0, "end")
        for e in self.entries:
            self.listbox.insert("end", e["label"])
        if self.entries:
            idx = 0
            if select:
                for i, e in enumerate(self.entries):
                    if e["engine"] == select.get("engine") and e["id"] == select.get("id"):
                        idx = i
                        break
            self.listbox.selection_set(idx)
            self.listbox.see(idx)
        msg = f"{len(names)} voces SAPI5 en el motor de {self.bits()} bits."
        if not any(k in n.lower() for n in names for k in ("loquendo", "jorge", "esperanza")):
            msg += " No veo voces Loquendo: probá el botón Diagnóstico."
        self.status.set(msg)
        self.set_idle()

    # ---- importar / quitar voces (Piper)
    def import_voice(self):
        path = filedialog.askopenfilename(title="Elegí el modelo de voz (.onnx)",
                                          filetypes=[("Modelo Piper", "*.onnx")])
        if not path:
            return
        base = os.path.basename(path)
        dest = os.path.join(VOICES_DIR, base)
        try:
            shutil.copy2(path, dest)
            for extra in (path + ".json", os.path.splitext(path)[0] + ".json"):
                if os.path.exists(extra):
                    shutil.copy2(extra, os.path.join(VOICES_DIR, os.path.basename(extra)))
                    break
        except Exception as e:
            messagebox.showerror("Error", f"No pude copiar la voz:\n{e}")
            return
        lst = self.config_data.setdefault("imported", [])
        name = os.path.splitext(base)[0]
        if not any(v["model"] == dest for v in lst):
            lst.append({"name": name, "model": dest})
        save_json(CONFIG_FILE, self.config_data)
        self.load_voices({"engine": "piper", "id": dest})
        if not find_piper(self.config_data):
            messagebox.showinfo("Falta Piper", "La voz quedó importada, pero para usarla necesito piper.exe.\n"
                                "Usá el botón 'Elegir piper.exe…' (o copialo a la carpeta 'piper' junto a esta app).")

    def remove_voice(self):
        ent = self.current_entry()
        if not ent or ent["engine"] != "piper":
            self.status.set("Elegí una voz importada para quitarla.")
            return
        self.config_data["imported"] = [v for v in self.config_data.get("imported", []) if v["model"] != ent["id"]]
        save_json(CONFIG_FILE, self.config_data)
        for f in (ent["id"], ent["id"] + ".json"):
            try:
                os.remove(f)
            except OSError:
                pass
        self.load_voices()

    def pick_piper(self):
        path = filedialog.askopenfilename(title="Elegí piper.exe", filetypes=[("piper.exe", "piper.exe"), ("Programa", "*.exe")])
        if path:
            self.config_data["piper"] = path
            save_json(CONFIG_FILE, self.config_data)
            self.status.set("piper.exe configurado.")

    # ---- diagnóstico
    def run_diag(self):
        self.status.set("Ejecutando diagnóstico…")
        self.update_idletasks()
        lines = ["== LOQUENDO LAB · diagnóstico ==",
                 f"Python {sys.version.split()[0]} ({'64' if sys.maxsize > 2**32 else '32'} bits)",
                 f"Carpeta de datos: {APPDIR}"]
        for bits in (32, 64):
            exe = powershell_path(bits)
            lines.append(f"\n--- PowerShell de {bits} bits ({exe}) ---")
            try:
                r = subprocess.run([exe, "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", self.ps_diag],
                                   capture_output=True, timeout=60, creationflags=CREATE_NO_WINDOW)
                lines.append(r.stdout.decode("utf-8", errors="replace").strip() or "(sin salida)")
                if r.stderr.strip():
                    lines.append("ERRORES: " + r.stderr.decode("utf-8", errors="replace").strip()[:600])
            except Exception as e:
                lines.append(f"No se pudo ejecutar: {e}")
        lines.append("\nÚltimo error al generar voz: " + (self.last_err or "(ninguno)"))
        lines.append("Piper: " + (find_piper(self.config_data) or "no encontrado"))
        lines.append("\nSi Jorge/Esperanza NO figuran en 'Registro ... WOW6432Node', Loquendo no está registrado como\n"
                     "voz SAPI5: reinstalá LTTS 7 y tildá la opción SAPI 5.")
        text = "\n".join(lines)
        win = tk.Toplevel(self)
        win.title("Diagnóstico")
        win.geometry("680x520")
        t = tk.Text(win, wrap="word", font=("Consolas", 10))
        t.pack(fill="both", expand=True)
        t.insert("1.0", text)

        def copy():
            self.clipboard_clear()
            self.clipboard_append(text)
            self.status.set("Diagnóstico copiado al portapapeles.")

        self.btn(win, "Copiar todo", C_BLUE, copy, 14).pack(pady=6)
        self.status.set("Diagnóstico listo.")

    # ============================================================ ajustes (guardar / cargar)
    def get_settings(self):
        ent = self.current_entry()
        fx = {}
        for key, _, params in FX:
            fx[key] = {"on": bool(self.fx_on[key].get())}
            for pk, *_ in params:
                fx[key][pk] = float(self.fx_par[key][pk].get())
        return {
            "bits": self.bits(),
            "voice": {"engine": ent["engine"], "id": ent["id"], "label": ent["label"]} if ent else None,
            "rate": int(self.rate.get()), "volume": int(self.volume.get()), "fx": fx,
            "char": {"base": self.char_var.get(), "hat": self.hat_c, "face": self.face_c, "line": self.line_c,
                     "gafas": bool(self.acc_gafas.get()), "rubor": bool(self.acc_rubor.get()),
                     "bow": bool(self.acc_bow.get()), "zoom": int(self.zoom.get()), "bg": self.bg_var.get()},
        }

    def apply_settings(self, s):
        want = "32 bits (Loquendo)" if s.get("bits", 32) == 32 else "64 bits"
        self.bits_var.set(want)
        self.rate.set(s.get("rate", 0))
        self.volume.set(s.get("volume", 100))
        for key, _, params in FX:
            cfg = s.get("fx", {}).get(key, {})
            self.fx_on[key].set(bool(cfg.get("on")))
            for pk, _, _, _, df, _ in params:
                self.fx_par[key][pk].set(cfg.get(pk, df))
        ch = s.get("char", {})
        self.char_var.set(ch.get("base", "Automático"))
        self.hat_c, self.face_c, self.line_c = ch.get("hat", ""), ch.get("face", ""), ch.get("line", "")
        for attr in ("hat_c", "face_c", "line_c"):
            self.swatches[attr].config(bg=getattr(self, attr) or "#ffffff")
        self.acc_gafas.set(ch.get("gafas", False))
        self.acc_rubor.set(ch.get("rubor", False))
        self.acc_bow.set(ch.get("bow", False))
        self.zoom.set(ch.get("zoom", 4))
        self.bg_var.set(ch.get("bg", "Día"))
        self.load_voices(s.get("voice"))
        self.rebuild_sprites()
        self._draw_stage()
        self.set_idle()

    def refresh_presets(self):
        self.preset_list.delete(0, "end")
        for n in sorted(self.presets):
            self.preset_list.insert("end", n)

    def selected_preset(self):
        sel = self.preset_list.curselection()
        return self.preset_list.get(sel[0]) if sel else None

    def save_preset(self):
        name = simpledialog.askstring("Guardar voz", "Nombre para esta voz:", parent=self)
        if not name:
            return
        self.presets[name.strip()] = self.get_settings()
        save_json(PRESETS_FILE, self.presets)
        self.refresh_presets()
        self.status.set(f"Voz '{name}' guardada.")

    def load_preset(self):
        n = self.selected_preset()
        if n:
            self.apply_settings(self.presets[n])
            self.status.set(f"Voz '{n}' cargada.")

    def delete_preset(self):
        n = self.selected_preset()
        if n and messagebox.askyesno("Borrar", f"¿Borrar la voz '{n}'?"):
            self.presets.pop(n, None)
            save_json(PRESETS_FILE, self.presets)
            self.refresh_presets()

    def export_preset(self):
        n = self.selected_preset()
        if not n:
            return
        path = filedialog.asksaveasfilename(defaultextension=".lvoice", initialfile=n,
                                            filetypes=[("Voz de Loquendo Lab", "*.lvoice")])
        if path and save_json(path, {"name": n, "settings": self.presets[n]}):
            self.status.set("Voz exportada.")

    def import_preset(self):
        path = filedialog.askopenfilename(filetypes=[("Voz de Loquendo Lab", "*.lvoice"), ("JSON", "*.json")])
        if not path:
            return
        d = load_json(path, None)
        if not d or "settings" not in d:
            messagebox.showerror("Error", "Ese archivo no es una voz válida.")
            return
        self.presets[d.get("name", os.path.splitext(os.path.basename(path))[0])] = d["settings"]
        save_json(PRESETS_FILE, self.presets)
        self.refresh_presets()
        self.status.set("Voz importada a 'Mis voces'.")

    # ============================================================ generar y reproducir
    def on_enter(self, event):
        if event.state & 0x0001:
            return None
        self.say()
        return "break"

    def get_text(self):
        return self.entry.get("1.0", "end").strip()

    def say(self):
        txt = self.get_text()
        if not txt:
            self.status.set("Escribí algo primero.")
            return
        if not self.current_entry():
            self.status.set("Elegí una voz de la lista.")
            return
        self.start_job("tts", text=txt, play=True,
                       out=os.path.join(self.tmp, f"voz{self.job + 1}.wav"))

    def save_wav(self):
        txt = self.get_text()
        if not txt or not self.current_entry():
            self.status.set("Escribí algo y elegí una voz.")
            return
        path = filedialog.asksaveasfilename(defaultextension=".wav", filetypes=[("Audio WAV", "*.wav")])
        if path:
            self.start_job("tts", text=txt, play=False, out=path)

    def fx_on_wav(self):
        src = filedialog.askopenfilename(title="Elegí un WAV (16 bits)", filetypes=[("Audio WAV", "*.wav")])
        if src:
            self.start_job("wav", text="", play=True, src=src, out=os.path.join(self.tmp, f"wav{self.job + 1}.wav"))

    def start_job(self, kind, text, play, out, src=None):
        self.stop(quiet=True)
        self.job += 1
        job = self.job
        settings = self.get_settings()
        self.words = text.split()
        self.cur_char = self.pick_char()
        self.set_frame("closed")
        self.stage.itemconfig(self.bubble_text, text="…")
        self.status.set("Generando voz…")
        if kind == "tts":
            with open(self.text_path, "w", encoding="utf-8") as f:
                f.write(text)
        threading.Thread(target=self._worker, args=(job, kind, text, settings, src, out, play), daemon=True).start()
        self.pending = True
        self.after(100, self._poll)

    def _engine_render(self, settings, text, raw):
        v = settings["voice"]
        if v["engine"] == "piper":
            exe = find_piper(self.config_data)
            if not exe:
                return False, "No encuentro piper.exe (botón 'Elegir piper.exe…')."
            ls = max(0.4, min(2.0, 1.0 - settings["rate"] * 0.05))
            try:
                r = subprocess.run([exe, "--model", v["id"], "--output_file", raw, "--length_scale", str(ls)],
                                   input=text.encode("utf-8"), capture_output=True, timeout=600,
                                   cwd=os.path.dirname(exe), creationflags=CREATE_NO_WINDOW)
                ok = os.path.exists(raw) and os.path.getsize(raw) > 100
                return ok, r.stderr.decode("utf-8", errors="ignore")[-400:]
            except Exception as e:
                return False, str(e)
        err = ""
        for fmt in ("22", "0"):  # si el formato 22 kHz falla, reintenta con el del motor
            try:
                if os.path.exists(raw):
                    os.remove(raw)
                r = subprocess.run(self.ps_cmd("save", v["id"], raw, fmt, settings["rate"], settings["bits"]),
                                   capture_output=True, timeout=600, creationflags=CREATE_NO_WINDOW)
                err = r.stderr.decode("utf-8", errors="ignore")[-400:]
                if os.path.exists(raw) and os.path.getsize(raw) > 100:
                    return True, err
            except Exception as e:
                err = str(e)
        return False, err or "El motor no generó audio."

    def _worker(self, job, kind, text, settings, src, out, play):
        info, err, ok = None, "", False
        try:
            raw = src
            if kind == "tts":
                raw = os.path.join(self.tmp, f"raw{job}.wav")
                ok, err = self._engine_render(settings, text, raw)
                if not ok:
                    self.results.put((job, False, out, play, err, None))
                    return
            x, sr = load_wav(raw)
            x = apply_fx(x, sr, settings["fx"])
            peak = float(np.abs(x).max()) if len(x) else 0.0
            if peak > 0:
                x = x / peak * 0.92 * (settings["volume"] / 100.0)
            save_wav(out, x, sr)
            info = envelope(x, sr)
            ok = True
        except Exception:
            err = traceback.format_exc()
            log_error(err)
        self.results.put((job, ok, out, play, err, info))

    def _poll(self):
        try:
            job, ok, path, play, err, info = self.results.get_nowait()
        except queue.Empty:
            if self.pending:
                self.after(100, self._poll)
            return
        if job != self.job:
            if self.pending:
                self.after(100, self._poll)
            return
        self.pending = False
        if err:
            self.last_err = err
        if not ok:
            self.status.set("No se pudo generar el audio. Probá el botón Diagnóstico.")
            self.set_idle("Uy, esa voz no funcionó…")
        elif play:
            self.start_playback(path, info)
        else:
            self.status.set("Audio guardado.")
            self.set_idle("¡Audio guardado!")
            messagebox.showinfo("Listo", f"Audio guardado en:\n{path}")

    def start_playback(self, path, info):
        env, dur, t_start, t_end = info
        words = self.words
        if env is None:
            t_start, t_end = 0.0, max(dur, 0.5)
        self.env, self.step = env, 0.04
        self.starts = word_schedule(words, t_start, t_end) if words else []
        self.total = max(dur, t_end) + 0.15
        self.last_word = -1
        self.playing = True
        self.status.set("Hablando…")
        if not words:
            self.stage.itemconfig(self.bubble_text, text="♪ ♪ ♪")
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
        if self.env:
            i = min(len(self.env) - 1, int(t / self.step))
            lvl = max(self.env[i], 0.6 * self.env[min(len(self.env) - 1, i + 1)])
            kind = "closed" if lvl < 0.10 else "mid" if lvl < 0.32 else "open"
        else:
            kind = ("closed", "mid", "open", "mid")[int(t / 0.12) % 4]
        dy = -abs(math.sin(t * 11.0)) * (7 if kind == "open" else 3 if kind == "mid" else 0)
        self.set_frame(kind, dy)
        if self.starts:
            idx = bisect.bisect_right(self.starts, t) - 1
            if idx != self.last_word and idx >= 0:
                self.last_word = idx
                self.stage.itemconfig(self.bubble_text, text=" ".join(self.words[max(0, idx - 13): idx + 1]))
                w = self.words[idx].strip("\"'()[]")
                self.stage.itemconfig(self.word_text, text=w)
                self.stage.itemconfig(self.word_shadow, text=w)
        self.tick_id = self.after(40, self._tick)

    def stop(self, quiet=False):
        self.job += 1
        self.pending = False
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
        if not quiet:
            self.set_idle()
            self.status.set("Detenido.")

    def open_txt(self):
        path = filedialog.askopenfilename(filetypes=[("Texto", "*.txt")])
        if path:
            with open(path, "r", encoding="utf-8", errors="ignore") as f:
                self.entry.delete("1.0", "end")
                self.entry.insert("1.0", f.read())

    def on_close(self):
        self.stop(quiet=True)
        self.destroy()


if __name__ == "__main__":
    if os.name != "nt":
        raise SystemExit("Esta aplicación solo funciona en Windows.")
    try:
        App().mainloop()
    except Exception:
        err = traceback.format_exc()
        log_error(err)
        try:
            messagebox.showerror("Loquendo Lab", f"Error al iniciar. Detalle guardado en:\n{LOG_FILE}\n\n{err[-800:]}")
        except Exception:
            pass
