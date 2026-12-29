# -*- coding: utf-8 -*-
"""Edytor PDF – wypełnianie druków PDF, podpis, szablony, strony i konwerter plików w obie strony."""
import base64
import copy
import datetime
import hashlib
import io
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
import threading
import traceback
import zipfile

import pymupdf as fitz
from PIL import Image, ImageChops, ImageFilter, ImageOps

from PySide6.QtCore import Qt, QObject, QPointF, QRectF, QSize, QTimer, Signal
from PySide6.QtGui import (QAction, QActionGroup, QColor, QFont, QFontDatabase, QFontMetricsF, QIcon, QImage,
                           QKeySequence, QPainter, QPalette, QPen, QPixmap, QTextCursor, QPageSize, QPageLayout,
                           QTextOption, QSyntaxHighlighter, QTextCharFormat)
from PySide6.QtWidgets import (QAbstractItemView, QApplication, QCheckBox, QColorDialog, QComboBox, QDialog,
                               QDialogButtonBox, QDoubleSpinBox, QFileDialog, QFrame, QGraphicsItem, QGraphicsScene,
                               QGraphicsView, QHBoxLayout, QHeaderView, QInputDialog, QLabel, QLineEdit, QListWidget,
                               QListWidgetItem, QMainWindow, QMenu, QMessageBox, QProgressDialog, QPushButton,
                               QStackedWidget, QTableWidget, QTableWidgetItem, QTextEdit, QToolBar, QToolButton,
                               QVBoxLayout, QWidget)

APP_NAME = "Edytor PDF"
VERSION = "1.7"
GITHUB_REPO = "bari12pl/EdytorPDF"
CFG_DIR = os.path.join(os.environ.get("APPDATA", os.path.expanduser("~")), "EdytorPDF")
CFG_FILE = os.path.join(CFG_DIR, "ustawienia.json")
TPL_DIR = os.path.join(CFG_DIR, "szablony")
SIG_DIR = os.path.join(CFG_DIR, "podpisy")
ORIG_DIR = os.path.join(CFG_DIR, "oryginaly")       # kopie plików sprzed pierwszego nadpisania
WORDS_FILE = os.path.join(CFG_DIR, "slownik.txt")
MEM_DIR = os.path.join(CFG_DIR, "zapisane")          # wpisy zapisanych PDF-ów, tylko na tym komputerze
IMG_EXT = (".jpg", ".jpeg", ".png", ".bmp", ".tif", ".tiff", ".webp")
DRAFT_EXT = ".epdf"
OPEN_FILTER = ("Dokumenty (*.pdf *.epdf *.jpg *.jpeg *.png *.bmp *.tif *.tiff *.webp);;"
               "PDF (*.pdf);;Wersje robocze (*.epdf);;Zdjęcia i skany (*.jpg *.jpeg *.png *.bmp *.tif *.tiff *.webp)")
DEFAULT_DATA = [["Imię i nazwisko", ""], ["Adres", ""], ["Kod i miejscowość", ""], ["Telefon", ""], ["E-mail", ""]]


PLAIN = {0xA0: " ", 0xAD: "-"}        # twarda spacja i ukryty myślnik, częste w PDF-ach pisanych Arialem


class ConvError(Exception):
    """Błąd z wyjaśnieniem dla użytkownika."""


# ---------------------------------------------------------------- ustawienia
def res_path(name):
    base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    p = os.path.join(base, name)
    return p if os.path.exists(p) else None


def app_version():
    f = res_path("wersja.txt")
    if f:
        try:
            with open(f, encoding="utf-8") as h:
                return h.read().strip() or VERSION
        except Exception:
            pass
    return VERSION


def load_cfg():
    try:
        with open(CFG_FILE, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_cfg(cfg):
    try:
        os.makedirs(CFG_DIR, exist_ok=True)
        tmp = CFG_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=1)
        os.replace(tmp, CFG_FILE)
    except OSError:
        pass


def write_file(path, data):
    """Najpierw plik tymczasowy, potem podmiana – przerwany zapis nie zepsuje istniejącego pliku."""
    tmp = path + ".tmp"
    try:
        with open(tmp, "wb") as f:
            f.write(data)
        os.replace(tmp, path)
    except Exception:
        try:
            os.remove(tmp)
        except OSError:
            pass
        raise


def today():
    return datetime.date.today().strftime("%d.%m.%Y")


def safe_name(s):
    return re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", s).strip(" .") or "bez nazwy"


# ---------------------------------------------------------------- czcionki (te same na ekranie i w PDF)
class Fonts:
    FILES = {
        "Arial": (("arial.ttf", "arialbd.ttf"), ("LiberationSans-Regular.ttf", "LiberationSans-Bold.ttf")),
        "Times New Roman": (("times.ttf", "timesbd.ttf"), ("LiberationSerif-Regular.ttf", "LiberationSerif-Bold.ttf")),
        "Courier New": (("cour.ttf", "courbd.ttf"), ("LiberationMono-Regular.ttf", "LiberationMono-Bold.ttf")),
    }
    cache = {}

    @classmethod
    def path(cls, fam, bold):
        win = os.path.join(os.environ.get("WINDIR", r"C:\Windows"), "Fonts")
        a, b = cls.FILES.get(fam, cls.FILES["Arial"])
        for p in (os.path.join(win, a[bold]), os.path.join("/usr/share/fonts/truetype/liberation", b[bold])):
            if os.path.exists(p):
                return p
        return None

    @classmethod
    def get(cls, fam, bold):
        key = (fam, bool(bold))
        if key not in cls.cache:
            p = cls.path(fam, int(bool(bold)))
            ff = pdf_font(p)[0]
            fams = QFontDatabase.applicationFontFamilies(QFontDatabase.addApplicationFont(p)) if p else []
            q = QFont(fams[0] if fams else fam)
            q.setPixelSize(100)
            q.setBold(bool(bold))
            q.setKerning(False)
            q.setHintingPreference(QFont.PreferNoHinting)
            asc = ff.ascender if 0.6 < ff.ascender < 1.1 else 0.9
            cls.cache[key] = (ff, q, asc)
        return cls.cache[key]


PDF_FONTS = {}


def pdf_font(path):
    """Czcionka do zapisu i tabela zamiany znaków. W Arialu zwykła i twarda spacja (tak samo myślnik) to jeden
    kształt, więc bez tego w PDF-ie lądowałyby niewidocznie inne znaki i nie działałoby wyszukiwanie."""
    if path not in PDF_FONTS:
        dup, font = {0xA0: 0x20, 0xAD: 0x2D}, None
        try:
            from fontTools.ttLib import TTFont
            f = TTFont(path)
            low = {}
            for code, glyph in sorted(f.getBestCmap().items()):
                if glyph in low:
                    dup[code] = low[glyph]
                else:
                    low[glyph] = code
            for t in f["cmap"].tables:
                if t.isUnicode():
                    for code in dup:
                        t.cmap.pop(code, None)
            b = io.BytesIO()
            f.save(b)
            font = fitz.Font(fontbuffer=b.getvalue())
        except Exception:
            pass
        PDF_FONTS[path] = (font or (fitz.Font(fontfile=path) if path else fitz.Font("helv")), dup)
    return PDF_FONTS[path]


LH = 1.17      # odstęp między wierszami


def new_text(x, y, text="", **kw):
    it = {"k": "text", "x": x, "y": y, "w": 0, "h": 0, "text": text, "font": "Arial", "size": 11.0, "bold": False,
          "color": "#000000", "comb": 0, "maxlen": 0, "align": 0, "name": "", "field": False, "multi": False,
          "choices": None, "auto": "", "avail": 0, "base": 0, "lock": False}
    it.update(kw)
    return it


def new_mark(x, y, s, sym="v", **kw):
    it = {"k": "mark", "x": x, "y": y, "w": s, "h": s, "sym": sym, "on": True, "field": False, "group": "",
          "name": "", "color": "#000000", "lock": False}
    it.update(kw)
    return it


def wrap(ff, text, size, width):
    out = []
    for para in text.split("\n"):
        line = ""
        for word in re.findall(r"\S+\s*|\s+", para) or [""]:
            if ff.text_length((line + word).rstrip(), size) <= width or not line:
                line += word
            else:
                out.append(line.rstrip())
                line = word
            while ff.text_length(line.rstrip(), size) > width and len(line) > 1:
                n = len(line)
                while n > 1 and ff.text_length(line[:n], size) > width:
                    n -= 1
                out.append(line[:n])
                line = line[n:]
        out.append(line.rstrip())
    return out


def layout(it):
    """Zwraca (rozmiar, [(tekst, x, linia bazowa)]). Wspólne dla ekranu i zapisu."""
    ff, _, asc = Fonts.get(it["font"], it["bold"])
    text = it["text"].translate(pdf_font(Fonts.path(it["font"], int(bool(it["bold"]))))[1])
    size, x, y, w, h = it["size"], it["x"], it["y"], it["w"], it["h"]
    if it["comb"]:
        pitch = it["comb"]
        size = min(size, pitch * 1.25)
        base = y + it["base"] if it["base"] or not h else y + h / 2 + 0.36 * size
        if not it["base"] and not h:
            base = y + asc * size
        return size, [(c, x + i * pitch + (pitch - ff.text_length(c, size)) / 2, base)
                      for i, c in enumerate(text.replace("\n", " ")) if c != " "]
    if not w:
        return size, [(s, x, y + asc * size + i * size * LH) for i, s in enumerate(text.split("\n"))]
    pad = 0 if it["base"] else 2
    aw = max(4, w - 2 * pad)
    if it["multi"]:
        while True:
            lines = wrap(ff, text, size, aw)
            if len(lines) * size * LH <= h - 2 or size <= 5:
                break
            size -= 0.5
        y0 = y + 1 + asc * size
        res = [(s, y0 + i * size * LH) for i, s in enumerate(lines)]
    else:
        s = text.replace("\n", " ")
        tl = ff.text_length(s, size)
        if tl > aw:
            size = max(4, size * aw / tl)
        res = [(s, y + it["base"] if it["base"] else y + h / 2 + 0.36 * size)]
    out = []
    for s, b in res:
        free = aw - ff.text_length(s, size)
        out.append((s, x + pad + (free / 2 if it["align"] == 1 else free if it["align"] == 2 else 0), b))
    return size, out


def bbox(it):
    if it["k"] != "text":
        return QRectF(it["x"], it["y"], it["w"], it["h"])
    if it["comb"]:
        n = max(1, len(it["text"]), it["maxlen"] if it["field"] else 0)
        return QRectF(it["x"], it["y"], it["w"] or n * it["comb"], it["h"] or it["size"] * LH)
    if it["w"]:
        return QRectF(it["x"], it["y"], it["w"], it["h"])
    ff = Fonts.get(it["font"], it["bold"])[0]
    lines = it["text"].split("\n")
    return QRectF(it["x"], it["y"], max(4, max(ff.text_length(s, it["size"]) for s in lines)),
                  len(lines) * it["size"] * LH)


def mark_lines(it):
    x, y, w, h = it["x"], it["y"], it["w"], it["h"]
    if it["sym"] == "x":
        return [[(x + .16 * w, y + .16 * h), (x + .84 * w, y + .84 * h)],
                [(x + .84 * w, y + .16 * h), (x + .16 * w, y + .84 * h)]]
    return [[(x + .14 * w, y + .54 * h), (x + .40 * w, y + .82 * h), (x + .88 * w, y + .16 * h)]]


def rgb(c):
    q = QColor(c)
    return q.redF(), q.greenF(), q.blueF()


def draw_items(page, items, images):
    """Wpisuje elementy na stałe w stronę PDF."""
    if not page.is_wrapped:
        page.wrap_contents()
    writers = {}
    for it in items:
        if it["k"] == "text" and it["text"].strip():
            size, lines = layout(it)
            ff = Fonts.get(it["font"], it["bold"])[0]
            tw = writers.setdefault(it["color"], fitz.TextWriter(page.rect))
            for s, x, b in lines:
                if s.strip():
                    tw.append((x, b), s, font=ff, fontsize=size)
        elif it["k"] == "mark" and it["on"]:
            sh = page.new_shape()
            for pts in mark_lines(it):
                sh.draw_polyline([fitz.Point(*p) for p in pts])
                sh.finish(color=rgb(it["color"]), width=max(.7, it["w"] * .12), lineCap=1, lineJoin=1, closePath=False)
            sh.commit()
        elif it["k"] == "img" and it["img"] in images:
            page.insert_image(fitz.Rect(it["x"], it["y"], it["x"] + it["w"], it["y"] + it["h"]),
                              stream=images[it["img"]], keep_proportion=False)
    for color, tw in writers.items():
        tw.write_text(page, color=rgb(color))


# ---------------------------------------------------------------- wczytywanie
class NeedPassword(Exception):
    pass


class Refused(Exception):
    pass


def import_widgets(doc, page):
    """Pola formularza zamienia na własne pola programu (działają wtedy polskie litery i każdy czytnik)."""
    items, dele = [], []
    m = page.rotation_matrix
    for w in page.widgets() or []:
        t = w.field_type
        if t in (fitz.PDF_WIDGET_TYPE_BUTTON, fitz.PDF_WIDGET_TYPE_SIGNATURE, fitz.PDF_WIDGET_TYPE_UNKNOWN):
            continue
        dele.append(w.xref)
        r = (w.rect * m).normalize()
        fl = w.field_flags or 0
        if w.field_display == 1 or r.is_empty:       # ukryte
            continue
        ro = bool(fl & 1)
        if w.fill_color or w.border_color:
            page.draw_rect(w.rect, color=w.border_color or None, fill=w.fill_color or None,
                           width=(w.border_width or 1) if w.border_color else 0)
        base = {"field": True, "lock": True, "name": w.field_label or w.field_name or ""}
        if t in (fitz.PDF_WIDGET_TYPE_CHECKBOX, fitz.PDF_WIDGET_TYPE_RADIOBUTTON):
            try:
                on = w.on_state()
            except Exception:
                on = "Yes"
            state = str(doc.xref_get_key(w.xref, "AS")[1]).lstrip("/")
            s = min(r.width, r.height)
            it = new_mark(r.x0 + (r.width - s) / 2, r.y0 + (r.height - s) / 2, s, "x",
                          on=state not in ("Off", "null", "") and (state == str(on) or bool(on)), **base)
            it["group"] = w.field_name if t == fitz.PDF_WIDGET_TYPE_RADIOBUTTON else ""
        else:
            multi = t == fitz.PDF_WIDGET_TYPE_TEXT and bool(fl & (1 << 12))
            val = w.field_value
            val = "" if val is None else ", ".join(map(str, val)) if isinstance(val, (list, tuple)) else str(val)
            size = float(w.text_fontsize or 0) or (10.0 if multi else max(5.0, min(12.0, r.height * .68)))
            q = doc.xref_get_key(w.xref, "Q")[1]
            it = new_text(r.x0, r.y0, val.replace("\r\n", "\n").replace("\r", "\n"), w=r.width, h=r.height, size=size,
                          multi=multi, align=int(q) if q in ("1", "2") else 0, maxlen=int(w.text_maxlen or 0), **base)
            if fl & (1 << 24) and it["maxlen"] and t == fitz.PDF_WIDGET_TYPE_TEXT:
                it["comb"] = r.width / it["maxlen"]
            if t in (fitz.PDF_WIDGET_TYPE_COMBOBOX, fitz.PDF_WIDGET_TYPE_LISTBOX):
                it["choices"] = [c[1] if isinstance(c, (list, tuple)) else str(c) for c in (w.choice_values or [])]
        it["ro"] = ro
        items.append(it)
    for x in dele:
        a = next((a for a in page.widgets() or [] if a.xref == x), None)
        if a:
            page.delete_widget(a)
    return items


def trim_page(doc, page):
    """Strona przycięta (CropBox) lub z przesuniętym początkiem → zwykła strona zaczynająca się w (0, 0)."""
    def box(key):
        x = page.xref
        for _ in range(20):
            t, v = doc.xref_get_key(x, key)
            if t == "array":
                a = [float(n) for n in re.findall(r"-?\d*\.?\d+", v)]
                return [min(a[0], a[2]), min(a[1], a[3]), max(a[0], a[2]), max(a[1], a[3])] if len(a) == 4 else None
            t, v = doc.xref_get_key(x, "Parent")
            if t != "xref":
                return None
            x = int(v.split()[0])
    m = box("MediaBox") or [0, 0, 612, 792]
    c = box("CropBox") or m
    b = [max(m[0], c[0]), max(m[1], c[1]), min(m[2], c[2]), min(m[3], c[3])]
    if b[2] - b[0] < 10 or b[3] - b[1] < 10:
        b = m
    if b == m and abs(b[0]) < .01 and abs(b[1]) < .01:
        return False
    dx, dy = -b[0], -b[1]
    if not page.is_wrapped:
        page.wrap_contents()
    if abs(dx) > .01 or abs(dy) > .01:
        head, tail = doc.get_new_xref(), doc.get_new_xref()
        for x, st in ((head, f"q 1 0 0 1 {dx:.4f} {dy:.4f} cm\n"), (tail, "\nQ")):
            doc.update_object(x, "<<>>")
            doc.update_stream(x, st.encode(), new=True)
        body = " ".join(f"{x} 0 R" for x in page.get_contents())
        doc.xref_set_key(page.xref, "Contents", f"[{head} 0 R {body} {tail} 0 R]")
        t, v = doc.xref_get_key(page.xref, "Annots")
        if t == "xref":
            v = doc.xref_object(int(v.split()[0]))
        if t in ("xref", "array"):
            for x in re.findall(r"(\d+) 0 R", v):
                rt, rv = doc.xref_get_key(int(x), "Rect")
                n = [float(k) for k in re.findall(r"-?\d*\.?\d+", rv)] if rt == "array" else []
                if len(n) == 4:
                    doc.xref_set_key(int(x), "Rect", f"[{n[0] + dx:.4f} {n[1] + dy:.4f} {n[2] + dx:.4f} {n[3] + dy:.4f}]")
    doc.xref_set_key(page.xref, "MediaBox", f"[0 0 {b[2] - b[0]:.4f} {b[3] - b[1]:.4f}]")
    for k in ("CropBox", "TrimBox", "BleedBox", "ArtBox"):
        if doc.xref_get_key(page.xref, k)[0] != "null" or k == "CropBox":
            doc.xref_set_key(page.xref, k, f"[0 0 {b[2] - b[0]:.4f} {b[3] - b[1]:.4f}]")
    return True


def import_pdf(data, password=None):
    """Zwraca (dane PDF bez pól, elementy stron, zabezpieczenie, ostrzeżenia)."""
    doc = fitz.open(stream=data, filetype="pdf")
    enc, warn = None, []
    if doc.needs_pass:
        if password is None or not doc.authenticate(password):
            raise NeedPassword()
    full = fitz.PDF_PERM_MODIFY | fitz.PDF_PERM_ANNOTATE | fitz.PDF_PERM_FORM | fitz.PDF_PERM_ASSEMBLE
    perms = doc.permissions
    restricted = perms & full != full or not perms & fitz.PDF_PERM_PRINT or not perms & fitz.PDF_PERM_COPY
    if not perms & (fitz.PDF_PERM_MODIFY | fitz.PDF_PERM_ANNOTATE | fitz.PDF_PERM_FORM):
        raise Refused("Autor tego dokumentu zablokował wypełnianie i zmiany.\n"
                      "Poproś go o wersję bez blokady albo o hasło właściciela.")
    if password or restricted:
        enc = {"pw": password or "", "perms": perms if restricted else -1}
    if doc.is_repaired:
        warn.append("Plik był lekko uszkodzony i został naprawiony przy otwieraniu.")
    if doc.get_sigflags() == 3:
        warn.append("Ten dokument ma podpis elektroniczny. Po zapisaniu zmian w nowym pliku ten podpis przestanie "
                    "być ważny, dlatego program zapisze go jako nowy plik.")
    xfa = doc.xref_get_key(doc.pdf_catalog(), "AcroForm/XFA")[0] != "null"
    trimmed = [t for t in (trim_page(doc, p) for p in doc) if t]
    if trimmed:
        doc = fitz.open(stream=doc.tobytes(garbage=1, encryption=fitz.PDF_ENCRYPT_NONE), filetype="pdf")
    pages, left = [], False
    for i in range(doc.page_count):
        page = doc[i]
        if not page.is_wrapped:
            page.wrap_contents()
        pages.append(import_widgets(doc, page))
    doc = fitz.open(stream=doc.tobytes(garbage=1, encryption=fitz.PDF_ENCRYPT_NONE), filetype="pdf")
    for page in doc:
        if page.rotation:
            page.remove_rotation()
        left = left or any(True for _ in page.widgets() or [])
    if xfa:
        if not any(pages) and doc.page_count == 1:
            warn.append("To formularz typu XFA, który działa tylko w Adobe Readerze. Jeśli zamiast druku widać "
                        "komunikat „Please wait…”, otwórz go w Adobe i wydrukuj do PDF, a potem otwórz tutaj.")
        doc.xref_set_key(doc.pdf_catalog(), "AcroForm/XFA", "null")
    if not left and doc.xref_get_key(doc.pdf_catalog(), "AcroForm")[0] != "null":
        doc.xref_set_key(doc.pdf_catalog(), "AcroForm", "null")
    return doc.tobytes(garbage=1, deflate=True, encryption=fitz.PDF_ENCRYPT_NONE), pages, enc, warn


def image_to_pdf(path):
    """Zdjęcie lub skan na stronę A4 (dopasowane, bez przycinania)."""
    im = Image.open(path)
    doc = fitz.open()
    for n in range(getattr(im, "n_frames", 1)):
        im.seek(n)
        fr = ImageOps.exif_transpose(im)
        if fr.mode in ("RGBA", "LA", "P"):
            fr = fr.convert("RGBA")
            bg = Image.new("RGBA", fr.size, "white")
            fr = Image.alpha_composite(bg, fr)
        fr = fr.convert("RGB")
        fr.thumbnail((3600, 3600))
        b = io.BytesIO()
        fr.save(b, "JPEG", quality=90)
        pw, ph = (842, 595) if fr.width > fr.height else (595, 842)
        page = doc.new_page(width=pw, height=ph)
        page.insert_image(page.rect, stream=b.getvalue(), keep_proportion=True)
    return doc.tobytes(deflate=True)


def export_pdf(base, pages, images, enc=None):
    doc = fitz.open(stream=base, filetype="pdf")
    for i, items in enumerate(pages):
        if items:
            draw_items(doc[i], items, images)
    if any(pages):
        try:
            doc.subset_fonts()
        except Exception:
            pass
    kw = {}
    if enc:
        kw = {"encryption": fitz.PDF_ENCRYPT_AES_256, "user_pw": enc["pw"],
              "owner_pw": enc["pw"] if enc["perms"] == -1 else secrets.token_urlsafe(24), "permissions": enc["perms"]}
    return doc.tobytes(garbage=3, deflate=True, **kw)


def pack(base, pages, images, extra):
    used = {it["img"] for p in pages for it in p if it["k"] == "img"}
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("druk.pdf", base)
        z.writestr("dane.json", json.dumps({**extra, "pages": pages, "images": {
            k: base64.b64encode(v).decode() for k, v in images.items() if k in used}}, ensure_ascii=False))
    return b.getvalue()


def unpack(path):
    with zipfile.ZipFile(path) as z:
        d = json.loads(z.read("dane.json").decode("utf-8"))
        d["images"] = {k: base64.b64decode(v) for k, v in d["images"].items()}
        return z.read("druk.pdf"), d


def template_meta(path):
    with zipfile.ZipFile(path) as z:
        return json.loads(z.read("dane.json").decode("utf-8"))


# ---------------------------------------------------------------- tekst, który już jest w PDF
def page_text(page):
    """Wiersze tekstu strony; każdy znak ma prostokąt, linię bazową i styl."""
    out = []
    fl = fitz.TEXT_PRESERVE_WHITESPACE | fitz.TEXT_MEDIABOX_CLIP
    for n, b in enumerate(page.get_text("rawdict", flags=fl)["blocks"]):
        for ln in b.get("lines", []):
            row = []
            for sp in ln["spans"]:
                f = sp["flags"]
                nm = sp["font"].lower()
                st = {"size": sp["size"], "color": "#%06x" % (sp["color"] & 0xFFFFFF),
                      "bold": bool(f & 16) or "bold" in nm,
                      "font": "Courier New" if f & 8 or "courier" in nm else
                              "Times New Roman" if f & 4 and "arial" not in nm and "helv" not in nm else "Arial",
                      "hidden": not sp.get("char_flags", 8) & 24 or sp.get("alpha", 255) == 0}
                row += [{"c": c["c"], "r": fitz.Rect(c["bbox"]), "o": c["origin"], "st": st} for c in sp["chars"]]
            for c in row:
                c["lead"] = False
            for m in re.finditer(r"([._…·])(?:\s?\1){3,}|…{2,}", "".join(c["c"] for c in row)):
                for c in row[m.start():m.end()]:        # wykropkowana linia do wypełnienia
                    c["lead"] = True
            if any(c["c"].strip() for c in row):
                out.append({"chars": row, "dir": ln["dir"], "hor": abs(ln["dir"][0] - 1) < .01})
    return out


def runs_text(runs):
    out, last = "", None
    for ln, chars in runs:
        t = "".join(c["c"] for c in chars).translate(PLAIN)
        r = chars[0]["r"]
        if last is not None:
            same = abs((r.y0 + r.y1) - (last.y0 + last.y1)) < (r.y1 - r.y0) and r.x0 >= last.x0
            out = out.rstrip() + (" " if same else "\n")
        out += t
        last = r
    return out.strip()


def char_keys(lines):
    from collections import Counter
    return Counter((c["c"], round(c["o"][0]), round(c["o"][1])) for ln in lines for c in ln["chars"] if c["c"].strip())


def missing_chars(page, keep):
    """Znaki, które miały zostać, a zniknęły, oraz czy zostało coś, co miało zniknąć."""
    left = {}
    for ln in page_text(page):
        for c in ln["chars"]:
            if c["c"].strip():
                left.setdefault(c["c"], []).append(c["o"])
    lost = []
    for c in keep:
        q = left.get(c["c"], [])
        k = next((k for k, o in enumerate(q) if abs(o[0] - c["o"][0]) < .6 and abs(o[1] - c["o"][1]) < .6), None)
        if k is None:
            lost.append(c)
        else:
            q.pop(k)
    return lost, any(left.values())


def cut_runs(page, runs, band):
    """Usuwa znaki cienkim paskiem na wysokości „band” (0 = góra litery, 1 = dół)."""
    for ln, cs in runs:
        a, b = cs[0]["r"], cs[-1]["r"]
        if ln["hor"]:
            y = a.y0 + a.height * band
            x0, x1 = a.x0 + a.width * .35, b.x1 - b.width * .35
            page.add_redact_annot(fitz.Rect(x0, y - .12, max(x1, x0 + .2), y + .12), fill=False, cross_out=False)
        else:
            for c in cs:
                q = c["r"]
                page.add_redact_annot(fitz.Rect(q.x0 + q.width * .4, q.y0 + q.height * .4, q.x1 - q.width * .4,
                                                q.y1 - q.height * .4), fill=False, cross_out=False)
    page.apply_redactions(images=fitz.PDF_REDACT_IMAGE_NONE, graphics=fitz.PDF_REDACT_LINE_ART_NONE,
                          text=fitz.PDF_REDACT_TEXT_REMOVE)


def wipe_text(page, runs):
    """Usuwa z PDF dokładnie te znaki (nie zakrywa). Skan z ukrytym tekstem: zamalowuje też obraz."""
    clean = []
    for ln, chars in runs:
        cs = [c for c in chars if c["c"].strip()]
        part = []
        for c in cs + [None]:                   # kawałki bez dziur: między nimi mogą stać inne znaki
            if part and (c is None or ln["hor"] and c["r"].x0 - part[-1]["r"].x1 > 1.5 * c["st"]["size"]):
                clean.append((ln, part))
                part = []
            if c is not None:
                part.append(c)
    hidden = [q for q in clean if q[1][0]["st"]["hidden"]]
    clean = [q for q in clean if not q[1][0]["st"]["hidden"]]
    if hidden:
        for ln, cs in hidden:
            page.add_redact_annot(cs[0]["r"] | cs[-1]["r"], fill=(1, 1, 1), cross_out=False)
        page.apply_redactions(images=fitz.PDF_REDACT_IMAGE_PIXELS, graphics=fitz.PDF_REDACT_LINE_ART_NONE,
                              text=fitz.PDF_REDACT_TEXT_REMOVE)
    if not clean:
        return
    gone = char_keys([{"chars": cs} for _, cs in clean])
    keep = []
    for ln in page_text(page):
        for c in ln["chars"]:
            k = (c["c"], round(c["o"][0]), round(c["o"][1]))
            if c["c"].strip():
                if gone.get(k, 0) > 0:
                    gone[k] -= 1
                else:
                    keep.append(c)
    # próby na kopii strony: szuka wysokości, na której pasek nie dotyka sąsiednich znaków
    best = None
    for band in (.5, .3, .12, .7, .05, .88, .02, .95):
        d = fitz.open()
        d.insert_pdf(page.parent, from_page=page.number, to_page=page.number)
        cut_runs(d[0], clean, band)
        lost, rest = missing_chars(d[0], keep)
        if rest:
            continue
        if best is None or len(lost) < len(best[1]):
            best = (band, lost)
        if not lost:
            break
    if best is None or any(c["c"] not in "._…·-–—" for c in best[1]):
        raise ConvError("Tego fragmentu nie da się usunąć bez naruszenia sąsiedniego tekstu. Nic nie zostało zmienione.")
    cut_runs(page, clean, best[0])
    if best[1]:             # kropki lub linia pod tekstem wracają dokładnie na swoje miejsca
        if not page.is_wrapped:
            page.wrap_contents()
        ff, tws = pdf_font(Fonts.path("Arial", 0))[0], {}
        for c in best[1]:
            tws.setdefault(c["st"]["color"], fitz.TextWriter(page.rect)).append(c["o"], c["c"], font=ff,
                                                                               fontsize=c["st"]["size"])
        for color, tw in tws.items():
            tw.write_text(page, color=rgb(color))


def wipe_area(page, rect):
    """Czyści prostokąt na biało, razem z pikselami skanu pod spodem."""
    page.add_redact_annot(fitz.Rect(rect), fill=(1, 1, 1), cross_out=False)
    page.apply_redactions(images=fitz.PDF_REDACT_IMAGE_PIXELS, graphics=fitz.PDF_REDACT_LINE_ART_REMOVE_IF_COVERED,
                          text=fitz.PDF_REDACT_TEXT_REMOVE)


# ---------------------------------------------------------------- pisownia
class PolishDict:
    """Czyta słownik SJP.PL (format Hunspell) bez dodatkowych bibliotek, więc działa tak samo na każdym komputerze."""
    PLAIN = str.maketrans("ąćęłńóśźż", "acelnoszz")
    ALT = {"a": "ą", "c": "ć", "e": "ę", "l": "ł", "n": "ń", "o": "ó", "s": "ś", "z": "żź",
           "ą": "a", "ć": "c", "ę": "e", "ł": "l", "ń": "n", "ó": "ou", "ś": "s", "ź": "zż", "ż": "zź", "u": "ó"}
    LETTERS = "aąbcćdeęfghijklłmnńoóprsśtuwyzźż"

    def __init__(self, folder):
        self.end, self.pre, self.rep = {}, [], []
        with open(os.path.join(folder, "pl_PL.aff"), encoding="iso8859-2") as f:
            for ln in f:
                p = ln.split()
                if len(p) >= 5 and p[0] in ("SFX", "PFX"):
                    strip, add = p[2].replace("0", ""), p[3].split("/")[0].replace("0", "")
                    if p[0] == "PFX":
                        self.pre.append((p[1], strip, add))
                    else:
                        c = None if p[4] == "." or strip.endswith(p[4]) else re.compile(p[4] + "$")
                        self.end.setdefault(add, []).append((p[1], strip, c))
                elif len(p) == 3 and p[0] == "REP":
                    self.rep.append((p[1], p[2]))
        self.longest = max(map(len, self.end))
        self.stems = {}
        with open(os.path.join(folder, "pl_PL.dic"), encoding="iso8859-2") as f:
            next(f)
            for ln in f:
                w, _, fl = ln.rstrip("\r\n").partition("/")
                self.stems[w] = self.stems[w] + fl if w in self.stems else fl

    def form(self, w, need=""):
        fl = self.stems.get(w)
        if fl is not None and (not need or need in fl):
            return True
        for k in range(min(self.longest, len(w) - 1) + 1):
            for flag, strip, cond in self.end.get(w[len(w) - k:], ()):
                stem = w[:len(w) - k] + strip
                fl = self.stems.get(stem)
                if fl and flag in fl and (not need or need in fl) and (cond is None or cond.search(stem)):
                    return True
        if not need:
            for flag, strip, add in self.pre:
                if w.startswith(add) and len(w) > len(add) and self.form(strip + w[len(add):], flag):
                    return True
        return False

    def spell(self, w):
        if self.form(w):
            return True
        if w[:1].isupper():
            low = w.lower()
            if w == low[:1].upper() + low[1:]:
                return self.form(low)
            if w.isupper():
                return self.form(low) or self.form(low[:1].upper() + low[1:])
        return False

    def accents(self, w, limit):
        """Wszystkie warianty z polskimi znakami, od najmniejszej liczby zmian."""
        out, seen = [w], {w}
        for x in out:
            for i, c in enumerate(x):
                if x[i] == w[i]:
                    for a in self.ALT.get(c, ""):
                        y = x[:i] + a + x[i + 1:]
                        if y not in seen:
                            seen.add(y)
                            out.append(y)
                            if len(out) >= limit:
                                return out
        return out

    def edits(self, w):
        n = len(w)
        for i in range(n - 1):
            yield w[:i] + w[i + 1] + w[i] + w[i + 2:]
        for i in range(n):
            yield w[:i] + w[i + 1:]
        for i in range(n + 1):
            for c in self.LETTERS:
                yield w[:i] + c + w[i:]
        for i in range(n):
            for c in self.LETTERS:
                yield w[:i] + c + w[i + 1:]

    def suggest(self, word):
        import time
        stop = time.monotonic() + .6
        low, res = word.lower(), []
        cap = (lambda x: x.upper()) if word.isupper() and len(word) > 1 else \
              (lambda x: x[:1].upper() + x[1:]) if word[:1].isupper() else (lambda x: x)

        def take(xs, most=99):
            for x in xs:
                if len(res) >= most or time.monotonic() > stop:
                    return
                if x != low and x not in seen and x:
                    seen.add(x)
                    if self.spell(x):
                        res.append(x)
                    elif self.form(x[:1].upper() + x[1:]):          # nazwa własna wpisana małą literą
                        res.append(x[:1].upper() + x[1:])
        seen = set()
        if self.form(low[:1].upper() + low[1:]):
            res.append(low[:1].upper() + low[1:])
        diff = lambda x: sum(a != b for a, b in zip(x, low))
        take(sorted(self.accents(low, 1500), key=lambda x: (diff(x), x[-1:] == low[-1:])))       # „prosze” → „proszę”
        for a, b in self.rep:
            i = low.find(a)
            while i >= 0:
                take([low[:i] + b + low[i + len(a):]])
                i = low.find(a, i + 1)
        take(self.edits(low))
        if not res:             # literówka i brak polskich znaków naraz
            for x in self.edits(low):
                take(self.accents(x, 12), 6)
                if len(res) >= 6 or time.monotonic() > stop:
                    break
        if len(res) < 3:
            res += [low[:i] + " " + low[i:] for i in range(1, len(low) - 1) if (i > 1 or low[0] in "wzouia") and self.spell(low[:i]) and self.spell(low[i:])]
        return [x if x != x.lower() and not word.isupper() else cap(x) for x in dict.fromkeys(res)]


class Speller:
    """Polska pisownia bez internetu (słownik SJP.PL)."""
    WORD = re.compile(r"[^\W\d_]+(?:['’][^\W\d_]+)*")
    SKIP = re.compile(r"\d|@|/{2}|www\.|\w\.\w|_")

    def __init__(self):
        self.on, self.h, self.tried, self.cache, self.extra = True, None, False, {}, set()
        self.own, self.why = set(), "brak pliku słownika"
        try:
            with open(WORDS_FILE, encoding="utf-8") as f:
                self.own = {w.strip() for w in f if w.strip()}
        except OSError:
            pass

    def ready(self):
        if not self.tried:
            self.tried = True
            for d in (getattr(sys, "_MEIPASS", ""), os.path.dirname(os.path.abspath(__file__)), "/tmp/sp/ldic/pl_PL"):
                if d and os.path.exists(os.path.join(d, "pl_PL.dic")):
                    try:
                        self.h = PolishDict(d)
                    except Exception:
                        self.why = traceback.format_exc()
                    break
        return self.h is not None

    def good(self, w):
        if w not in self.cache:
            low = {x.lower() for x in self.own | self.extra}
            self.cache[w] = len(w) < 2 or w.lower() in low or w.isupper() and len(w) <= 6 or \
                self.h.spell(w) or self.h.spell(w + ".")
        return self.cache[w]

    def bad(self, text):
        """Pozycje błędnych słów: [(początek, koniec)]. Numery, adresy i kody pomija."""
        if not self.on or not self.ready():
            return []
        out = []
        for t in re.finditer(r"\S+", text):
            if not self.SKIP.search(t.group()):
                out += [(t.start() + m.start(), t.start() + m.end()) for m in self.WORD.finditer(t.group())
                        if not self.good(m.group())]
        return out

    def suggest(self, w):
        plain = lambda x: x.lower().translate(str.maketrans("ąćęłńóśźż", "acelnoszz"))
        res = [x for x in self.h.suggest(w) if "-" not in x or "-" in w]
        res.sort(key=lambda x: (plain(x) != plain(w), " " in x))        # najpierw brakujące polskie znaki
        return res[:6]

    def store(self, words):
        self.own = {w for w in words if w}
        self.cache.clear()
        os.makedirs(CFG_DIR, exist_ok=True)
        write_file(WORDS_FILE, "\n".join(sorted(self.own, key=str.lower)).encode("utf-8"))


SPELL = Speller()


def spell_menu(m, word, replace, refresh):
    """Podpowiedzi do błędnego słowa na górze menu."""
    first = m.actions()[0] if m.actions() else None
    acts = []
    for x in SPELL.suggest(word):
        a = QAction(x, m)
        f = a.font()
        f.setBold(True)
        a.setFont(f)
        a.triggered.connect(lambda _=0, x=x: replace(x))
        acts.append(a)
    if not acts:
        a = QAction("(brak podpowiedzi)", m)
        a.setEnabled(False)
        acts.append(a)
    a = QAction(f"Dodaj „{word}” do słownika", m)
    a.triggered.connect(lambda: (SPELL.store(SPELL.own | {word}), refresh()))
    acts.append(a)
    sep = QAction(m)
    sep.setSeparator(True)
    acts.append(sep)
    for a in acts:
        m.insertAction(first, a)


class SpellMarks(QSyntaxHighlighter):
    def __init__(self, ed):
        super().__init__(ed.document())
        self.ed = ed
        self.fmt = QTextCharFormat()
        self.fmt.setUnderlineStyle(QTextCharFormat.WaveUnderline)
        self.fmt.setUnderlineColor(QColor("#e02020"))

    def highlightBlock(self, text):
        it = self.ed.view.edit_item
        if it is None or it["comb"]:
            return
        c = self.ed.textCursor()
        at = c.position() - self.currentBlock().position() if self.ed.typing else -1
        for a, b in SPELL.bad(text):
            if b != at:                 # słowo w trakcie pisania jeszcze nie jest błędem
                self.setFormat(a, b - a, self.fmt)


# ---------------------------------------------------------------- pamięć wpisów zapisanych PDF-ów
def mem_path(data):
    return os.path.join(MEM_DIR, hashlib.sha1(data).hexdigest() + DRAFT_EXT)


def mem_files():
    try:
        fs = [os.path.join(MEM_DIR, f) for f in os.listdir(MEM_DIR) if f.endswith(DRAFT_EXT)]
        return sorted(fs, key=os.path.getmtime, reverse=True)
    except OSError:
        return []


def mem_trim():
    total = 0
    for n, p in enumerate(mem_files()):
        try:
            total += os.path.getsize(p)
            if n >= 300 or total > 500 * 1048576:
                os.remove(p)
        except OSError:
            pass


# ---------------------------------------------------------------- wyczuwanie linii i kratek na druku
class Raster:
    """Szary obraz strony, 2 punkty na 1 pt. Działa tak samo dla druków, kropek i skanów."""
    S = 2

    def __init__(self, page):
        pm = page.get_pixmap(matrix=fitz.Matrix(self.S, self.S), colorspace=fitz.csGRAY, alpha=False)
        self.w, self.h, self.st, self.d = pm.width, pm.height, pm.stride, pm.samples

    def dark(self, x, y):
        return 0 <= x < self.w and 0 <= y < self.h and self.d[y * self.st + x] < 175

    def line_below(self, px, py):
        """Linia, podkreślenie lub kropki tuż pod kliknięciem: (góra linii w pt, prawy koniec w pt)."""
        cx, cy = int(px * self.S), int(py * self.S)
        x0, x1 = cx, cx + 50
        for r in range(max(0, cy - 6), min(self.h, cy + 34)):
            last, cover = x0 - 5, 0
            if not any(self.dark(x, r) for x in range(cx - 6, cx + 8)):
                continue
            last = None
            for x in range(x0 - 6, x1 + 6):
                if self.dark(x, r):
                    last = x
                if x0 <= x - 6 and last is not None and x - last <= 11:
                    cover += 1
            if cover < (x1 - x0) * .9:
                continue
            up = [self.dark(x, y) for y in range(r - 12, r - 3) for x in range(cx - 2, cx + 24)]
            if sum(up) > len(up) * .02:
                continue
            x, miss = cx, 0
            while x < self.w and miss <= 11:
                if any(self.dark(x, y) for y in range(r - 13, r - 4)):
                    break
                miss = 0 if self.dark(x, r) or self.dark(x, r + 1) else miss + 1
                x += 1
            return r / self.S, (x - miss) / self.S
        return None

    def vline(self, x, cy, half=7):
        n = sum(self.dark(x, y) for y in range(cy - half, cy + half + 1))
        return n >= 2 * half

    def comb_at(self, px, py):
        """Rząd równych kratek: (lewa krawędź klikniętej, szerokość kratki, ile kratek od niej, góra, dół)."""
        cx, cy = int(px * self.S), int(py * self.S)
        xs, x = [], max(0, cx - 700)
        while x < min(self.w, cx + 1100):
            if self.vline(x, cy):
                a = x
                while x < self.w and self.vline(x, cy):
                    x += 1
                if x - a <= 6:
                    xs.append((a + x - 1) / 2)
            x += 1
        i = next((k for k in range(len(xs) - 1) if xs[k] <= cx < xs[k + 1]), None)
        if i is None:
            return None
        p = xs[i + 1] - xs[i]
        if not 16 <= p <= 56:
            return None
        a = b = i
        while a > 0 and abs(xs[a] - xs[a - 1] - p) <= 2:
            a -= 1
        while b + 2 < len(xs) and abs(xs[b + 2] - xs[b + 1] - p) <= 2:
            b += 1
        if b - a + 1 < 4:
            return None
        pitch = (xs[b + 1] - xs[a]) / (b - a + 1)
        mx = int((xs[i] + xs[i + 1]) / 2)
        t = cy
        while t > cy - 60 and not self.dark(mx, t):
            t -= 1
        u = cy
        while u < cy + 60 and not self.dark(mx, u):
            u += 1
        if u - t > 64:
            return None
        return (xs[a] + (i - a) * pitch) / self.S, pitch / self.S, b - i + 1, t / self.S, u / self.S

    def cell_at(self, px, py):
        """Niska komórka tabeli wokół kliknięcia: (góra, dół, prawa krawędź) w pt."""
        cx, cy = int(px * self.S), int(py * self.S)
        t = u = cy
        while cy - t < 64 and not self.dark(cx, t):
            t -= 1
        while u - cy < 64 and not self.dark(cx, u):
            u += 1
        if not (20 <= u - t <= 64 and self.dark(cx, t) and self.dark(cx, u)):
            return None
        mid, half = (t + u) // 2, (u - t) // 2 - 2
        le = next((x for x in range(cx, max(-1, cx - 1000), -1) if self.vline(x, mid, half)), None)
        ri = next((x for x in range(cx, min(self.w, cx + 1000)) if self.vline(x, mid, half)), None)
        if le is None or ri is None:
            return None
        for y in (t, u):        # góra i dół to naprawdę linie, a nie litery
            row = [any(self.dark(x, y + d) for d in (-1, 0, 1)) for x in range(le, ri)]
            if sum(row) < len(row) * .95:
                return None
        return t / self.S, u / self.S, ri / self.S

    def box_at(self, px, py):
        """Mały kwadrat do zaznaczenia wokół kliknięcia: prostokąt w pt."""
        cx, cy, lim = int(px * self.S), int(py * self.S), 40
        e = []
        for dx, dy in ((-1, 0), (1, 0), (0, -1), (0, 1)):
            n = 0
            while n < lim and not self.dark(cx + dx * n, cy + dy * n):
                n += 1
            if n >= lim:
                return None
            e.append(n)
        w, h = e[0] + e[1], e[2] + e[3]
        if not (9 <= w <= 44 and 9 <= h <= 44 and .7 <= w / h <= 1.43):
            return None
        return QRectF((cx - e[0] + 1) / self.S, (cy - e[2] + 1) / self.S, (w - 1) / self.S, (h - 1) / self.S)


def clean_signature(path):
    """Wycina białe tło ze zdjęcia/skanu podpisu lub pieczątki i przycina do treści."""
    im = ImageOps.exif_transpose(Image.open(path))
    im.thumbnail((1600, 1600))
    if im.mode in ("RGBA", "LA", "P"):
        im = im.convert("RGBA")
        if im.getchannel("A").getextrema()[0] < 200:
            im = im.crop(im.getchannel("A").getbbox() or (0, 0) + im.size)
            b = io.BytesIO()
            im.save(b, "PNG")
            return b.getvalue()
    im = im.convert("RGB")
    lo = im.split()
    dark = ImageChops.darker(ImageChops.darker(lo[0], lo[1]), lo[2])       # łapie też niebieski i czerwony tusz
    k = max(9, max(im.size) // 40 | 1)
    small = dark.resize((max(1, im.width // 4), max(1, im.height // 4)))
    bg = small.filter(ImageFilter.MaxFilter(min(31, k // 2 * 2 + 1))).filter(ImageFilter.GaussianBlur(k / 2))
    bg = bg.resize(im.size)
    diff = ImageChops.subtract(bg, dark)
    alpha = diff.point(lambda v: 0 if v < 28 else min(255, (v - 28) * 5))
    alpha = ImageChops.darker(alpha, alpha.filter(ImageFilter.MedianFilter(3)).point(lambda v: 255 if v > 8 else 0))
    box = alpha.point(lambda v: 255 if v > 70 else 0).getbbox()
    if not box:
        raise ValueError("Na tym obrazku nie widać podpisu. Zrób zdjęcie ciemnym długopisem na białej kartce.")
    im.putalpha(alpha)
    m = 6
    im = im.crop((max(0, box[0] - m), max(0, box[1] - m), min(im.width, box[2] + m), min(im.height, box[3] + m)))
    b = io.BytesIO()
    im.save(b, "PNG")
    return b.getvalue()


# ---------------------------------------------------------------- aktualizacje (jak w Konwerterze filmów)
def version_tuple(v):
    try:
        return tuple(int(x) for x in str(v).strip().lstrip("vV").split("."))
    except Exception:
        return ()


def ssl_context():
    """Certyfikaty Windows i aktualny zestaw z programu (stary certyfikat w Windowsie nie blokuje aktualizacji)."""
    import ssl
    ctx = ssl.create_default_context()
    try:
        import certifi
        ctx.load_verify_locations(certifi.where())
    except Exception:
        pass
    return ctx


class UpdateChecker(QObject):
    found = Signal(dict)
    none = Signal(str)

    def check(self, manual=False):
        def work():
            import urllib.request
            try:
                req = urllib.request.Request(f"https://api.github.com/repos/{GITHUB_REPO}/releases/latest",
                                             headers={"User-Agent": "EdytorPDF",
                                                      "Accept": "application/vnd.github+json"})
                with urllib.request.urlopen(req, timeout=10, context=ssl_context()) as r:
                    data = json.loads(r.read().decode("utf-8"))
                remote, local = version_tuple(data.get("tag_name", "")), version_tuple(app_version())
                asset = next((a for a in data.get("assets", []) if a.get("name", "").endswith("Instalator.exe")), None)
                if asset and local and remote > local:
                    self.found.emit({"name": data.get("name", ""), "url": asset["browser_download_url"],
                                     "size": asset.get("size", 0)})
                elif manual:
                    self.none.emit("Masz najnowszą wersję.")
            except Exception as e:
                if manual:
                    msg = str(e)
                    if "404" in msg:
                        msg = ("Nie widać wydań na GitHubie. Repozytorium EdytorPDF musi być publiczne "
                               "(Settings → Change visibility → Public).")
                    self.none.emit("Nie udało się sprawdzić aktualizacji:\n" + msg)
        threading.Thread(target=work, daemon=True).start()


def download_and_install(parent, info):
    import urllib.request
    dest = os.path.join(tempfile.gettempdir(), "Edytor_PDF_Instalator.exe")
    dlg = QProgressDialog("Pobieranie nowej wersji…", "Anuluj", 0, 100, parent)
    dlg.setWindowModality(Qt.WindowModal)
    dlg.setMinimumDuration(0)
    try:
        req = urllib.request.Request(info["url"], headers={"User-Agent": "EdytorPDF"})
        with urllib.request.urlopen(req, timeout=30, context=ssl_context()) as r, open(dest, "wb") as f:
            total, got = int(r.headers.get("Content-Length") or info.get("size") or 0), 0
            while chunk := r.read(1 << 20):
                f.write(chunk)
                got += len(chunk)
                if total:
                    dlg.setValue(int(got * 100 / total))
                QApplication.processEvents()
                if dlg.wasCanceled():
                    return
        dlg.close()
        subprocess.Popen([dest, "/SILENT", "/CLOSEAPPLICATIONS", "/NORESTART"], close_fds=True)
    except Exception as e:
        dlg.close()
        QMessageBox.warning(parent, APP_NAME, f"Nie udało się zaktualizować programu:\n{e}")
        return
    QApplication.quit()


# ---------------------------------------------------------------- strona na ekranie
class PageItem(QGraphicsItem):
    def __init__(self, view, idx, size):
        super().__init__()
        self.view, self.idx, self.size = view, idx, size
        self.pm, self.pm_scale = None, 0

    def boundingRect(self):
        return QRectF(-2, -2, self.size[0] + 4, self.size[1] + 4)

    def render(self):
        w, h = self.size
        s = self.view.zoom * self.view.devicePixelRatioF()
        s = min(s, (16e6 / (w * h)) ** .5)
        if self.pm is None or abs(self.pm_scale - s) > 1e-3:
            px = self.view.win.doc[self.idx].get_pixmap(matrix=fitz.Matrix(s, s), alpha=False)
            self.pm = QPixmap.fromImage(QImage(px.samples, px.width, px.height, px.stride, QImage.Format_RGB888))
            self.pm_scale = s

    def paint(self, p, opt, widget=None):
        if self.pm is None or not self.view.zooming:
            self.render()
        p.setRenderHints(QPainter.Antialiasing | QPainter.SmoothPixmapTransform | QPainter.TextAntialiasing)
        r = QRectF(0, 0, *self.size)
        p.fillRect(r.adjusted(-1, -1, 1, 1), QColor("#14171a"))
        p.drawPixmap(r, self.pm, QRectF(self.pm.rect()))
        win = self.view.win
        for it in win.pages[self.idx]:
            self.view.paint_item(p, it, it is win.view.edit_item, it is win.sel)
        ts = self.view.tsel
        if ts and ts["page"] == self.idx:
            for q in ts["rects"]:
                p.fillRect(q, QColor(40, 120, 255, 80))
            if ts["area"] is not None and not ts["runs"]:
                p.setPen(QPen(QColor("#2f7de1"), 1.2 / self.view.zoom, Qt.DashLine))
                p.setBrush(QColor(40, 120, 255, 35))
                p.drawRect(ts["area"])
                p.setBrush(Qt.NoBrush)


class Editor(QTextEdit):
    """Pole do pisania położone dokładnie nad drukiem."""
    def __init__(self, view):
        super().__init__(view.viewport())
        self.view = view
        self.setFrameShape(QFrame.NoFrame)
        self.setAcceptRichText(False)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.document().setDocumentMargin(0)
        self.setStyleSheet("QTextEdit{background:#fffbe0;color:#000;selection-background-color:#3b6ea5;"
                           "selection-color:#fff;padding:0;border:0}")
        self.typing = False
        self.marks = SpellMarks(self)
        self.cursorPositionChanged.connect(self.moved)
        self.hide()

    def moved(self):
        if not self.typing and self.view.edit_item is not None:
            return
        # kursor wyszedł ze słowa: teraz można je ocenić
        QTimer.singleShot(0, self.settle)

    def settle(self):
        c = self.textCursor()
        t = self.toPlainText()
        p = c.position()
        if self.typing and not (p and p <= len(t) and (t[p - 1].isalpha() or t[p - 1] in "'’")):
            self.typing = False
            self.marks.rehighlight()

    def contextMenuEvent(self, e):
        m = self.createStandardContextMenu()
        self.typing = False
        t, p = self.toPlainText(), self.cursorForPosition(e.pos()).position()
        hit = next(((a, b) for a, b in SPELL.bad(t) if a <= p <= b), None) if not (self.view.edit_item or {}).get("comb") else None
        if hit:
            def put(x):
                c = self.textCursor()
                c.setPosition(hit[0])
                c.setPosition(hit[1], QTextCursor.KeepAnchor)
                c.insertText(x)
                self.setTextCursor(c)
            spell_menu(m, t[hit[0]:hit[1]], put, self.marks.rehighlight)
        m.exec(e.globalPos())
        self.setFocus()

    def keyPressEvent(self, e):
        k, it = e.key(), self.view.edit_item
        if k == Qt.Key_Escape:
            self.view.commit()
        elif k in (Qt.Key_Tab, Qt.Key_Backtab):
            self.view.win.next_field(-1 if k == Qt.Key_Backtab else 1)
        elif k in (Qt.Key_Return, Qt.Key_Enter):
            if it and (it["multi"] or (not it["field"] and not it["comb"] and e.modifiers() & Qt.ShiftModifier)):
                self.insertPlainText("\n")
            else:
                self.view.commit()
        else:
            if e.text().isalpha():
                self.typing = True
            elif k in (Qt.Key_Left, Qt.Key_Right, Qt.Key_Up, Qt.Key_Down, Qt.Key_Home, Qt.Key_End):
                self.typing = False
                self.marks.rehighlight()
            super().keyPressEvent(e)

    def focusNextPrevChild(self, nxt):
        return False


class PdfView(QGraphicsView):
    def __init__(self, win):
        super().__init__()
        self.win = win
        self.sc = QGraphicsScene(self)
        self.setScene(self.sc)
        self.setBackgroundBrush(QColor("#1a1d21"))
        self.setViewportUpdateMode(QGraphicsView.FullViewportUpdate)
        self.setTransformationAnchor(QGraphicsView.AnchorUnderMouse)
        self.setFrameShape(QFrame.NoFrame)
        self.setMouseTracking(True)
        self.setAcceptDrops(False)
        self.zoom, self.zooming, self.fit = 1.0, False, True
        self.items_p = []
        self.edit_item, self.edit_page, self.edit_before = None, 0, None
        self.drag = None
        self.rasters = {}
        self.texts = {}
        self.tsel = None          # zaznaczony tekst dokumentu
        self.tdrag = None
        self.imgs = {}
        self.ed = Editor(self)
        self.ed.textChanged.connect(self.on_text)
        self.ztimer = QTimer(self, singleShot=True, interval=130)
        self.ztimer.timeout.connect(self.zoom_done)
        for sb in (self.verticalScrollBar(), self.horizontalScrollBar()):
            sb.valueChanged.connect(self.on_scroll)

    # ----- strony
    def rebuild(self):
        self.sc.clear()
        self.items_p, self.rasters, self.texts, self.tsel = [], {}, {}, None
        y, mw = 0, 0
        doc = self.win.doc
        sizes = [(doc[i].rect.width, doc[i].rect.height) for i in range(doc.page_count)]
        mw = max((s[0] for s in sizes), default=0)
        for i, s in enumerate(sizes):
            it = PageItem(self, i, s)
            it.setPos((mw - s[0]) / 2, y)
            self.sc.addItem(it)
            self.items_p.append(it)
            y += s[1] + 14
        self.sc.setSceneRect(-14, -14, mw + 28, y + 14)
        if self.fit:
            self.fit_width()

    def goto_page(self, i):
        if 0 <= i < len(self.items_p):
            self.verticalScrollBar().setValue(int((self.items_p[i].y() - 10 - self.sceneRect().y()) * self.zoom))

    def current_page(self):
        c = self.mapToScene(self.viewport().rect().center()).y()
        for it in self.items_p:
            if c < it.y() + it.size[1] + 14:
                return it.idx
        return max(0, len(self.items_p) - 1)

    def on_scroll(self):
        self.place_editor()
        cur = self.current_page()
        for it in self.items_p:
            if abs(it.idx - cur) > 5:
                it.pm = None
        self.win.page_changed(cur)

    # ----- powiększenie
    def set_zoom(self, z, fit=False):
        self.fit = fit
        self.zoom = max(.25, min(6, z))
        self.zooming = True
        self.resetTransform()
        self.scale(self.zoom, self.zoom)
        self.place_editor()
        self.ztimer.start()
        self.win.zoom_label.setText(f"{round(self.zoom * 100)}%")

    def zoom_done(self):
        self.zooming = False
        self.viewport().update()

    def fit_width(self):
        if self.items_p:
            w = self.sceneRect().width()
            self.set_zoom(min(2.2, (self.viewport().width() - 4) / w), True)

    def resizeEvent(self, e):
        super().resizeEvent(e)
        if self.fit:
            QTimer.singleShot(0, lambda: self.fit and self.fit_width())

    def wheelEvent(self, e):
        if e.modifiers() & Qt.ControlModifier:
            self.set_zoom(self.zoom * (1.12 if e.angleDelta().y() > 0 else 1 / 1.12))
            e.accept()
        else:
            super().wheelEvent(e)

    # ----- rysowanie elementów
    def paint_item(self, p, it, editing, selected):
        r = bbox(it)
        if it["field"] and not it.get("ro"):
            p.fillRect(r, QColor(70, 140, 255, 90 if selected else 42))
        if it["k"] == "text":
            if it["comb"] and (editing or selected or it["field"]):
                p.setPen(QPen(QColor(70, 140, 255, 130), 0))
                for i in range(1, int(r.width() / it["comb"] + .01)):
                    x = r.x() + i * it["comb"]
                    p.drawLine(QPointF(x, r.y()), QPointF(x, r.bottom()))
            if not editing or it["comb"]:
                _, q, _ = Fonts.get(it["font"], it["bold"])
                size, lines = layout(it)
                p.setPen(QColor(it["color"]))
                p.setFont(q)
                for s, x, b in lines:
                    p.save()
                    p.translate(x, b)
                    p.scale(size / 100, size / 100)
                    p.drawText(QPointF(0, 0), s)
                    p.restore()
                if not it["comb"] and not it.get("ro"):
                    ff = Fonts.get(it["font"], it["bold"])[0]
                    p.setPen(QPen(QColor("#e02020"), max(.6, 1.5 / self.zoom)))
                    for s, x, b in lines:
                        for a, c in SPELL.bad(s):
                            x0, x1 = x + ff.text_length(s[:a], size), x + ff.text_length(s[:c], size)
                            n = max(2, int((x1 - x0) / 1.8))
                            p.drawPolyline([QPointF(x0 + (x1 - x0) * k / n, b + size * .25 + (k % 2) * 1.4)
                                            for k in range(n + 1)])
        elif it["k"] == "mark":
            if it["on"]:
                p.setPen(QPen(QColor(it["color"]), max(.7, it["w"] * .12), Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
                for pts in mark_lines(it):
                    p.drawPolyline([QPointF(*a) for a in pts])
        else:
            pm = self.imgs.get(it["img"])
            if pm is None:
                pm = QPixmap()
                pm.loadFromData(self.win.images.get(it["img"], b""))
                self.imgs[it["img"]] = pm
            if not pm.isNull():
                p.drawPixmap(r, pm, QRectF(pm.rect()))
        if selected and not editing:
            p.setPen(QPen(QColor("#2f7de1"), 1.4 / self.zoom, Qt.DashLine))
            p.setBrush(Qt.NoBrush)
            p.drawRect(r.adjusted(-1.5, -1.5, 1.5, 1.5))
            if self.movable(it):
                p.setPen(Qt.NoPen)
                p.setBrush(QColor("#2f7de1"))
                p.drawRect(self.handle(it))
                p.setBrush(Qt.NoBrush)

    def handle(self, it):
        r, s = bbox(it), 9 / self.zoom
        return QRectF(r.right() + 1.5 - s / 2, r.bottom() + 1.5 - s / 2, s, s)

    def movable(self, it):
        return not it["lock"] or (self.win.layout_mode and not it.get("form"))

    # ----- zaznaczanie tekstu, który jest w PDF
    def text(self, page):
        if page not in self.texts:
            self.texts[page] = page_text(self.win.doc[page])
        return self.texts[page]

    def line_at(self, page, lp):
        m = 1.5
        best = None
        for ln in self.text(page):
            for i, c in enumerate(ln["chars"]):
                r = c["r"]
                if c["c"].strip() and r.x0 - m <= lp.x() <= r.x1 + m and r.y0 <= lp.y() <= r.y1:
                    d = abs(lp.y() - (r.y0 + r.y1) / 2) + 100 * c["lead"]      # tekst przed kropkami pod nim
                    if best is None or d < best[0]:
                        best = (d, ln, i)
        return best and best[1:]

    def segment(self, ln, i):
        """Spójny kawałek wiersza wokół znaku (dziura jak między kolumnami rozdziela)."""
        cs = ln["chars"]
        if not ln["hor"]:
            return cs
        gap = lambda a, b: b["r"].x0 - a["r"].x1 > 1.2 * a["st"]["size"]
        solid = [k for k, c in enumerate(cs) if c["c"].strip() and c["lead"] == cs[i]["lead"]]
        n = solid.index(i)
        a = b = n
        far = lambda p, q: gap(cs[solid[p]], cs[solid[q]]) or solid[q] - solid[p] > 4
        while a > 0 and not far(a - 1, a):
            a -= 1
        while b < len(solid) - 1 and not far(b, b + 1):
            b += 1
        return cs[solid[a]:solid[b] + 1]

    def set_tsel(self, page, runs=(), area=None):
        runs = [(ln, cs) for ln, cs in runs if cs]
        rects = []
        for ln, cs in runs:
            q = fitz.Rect(cs[0]["r"])
            for c in cs[1:]:
                q |= c["r"]
            rects.append(QRectF(q.x0, q.y0, q.width, q.height))
        self.tsel = {"page": page, "runs": runs, "area": area, "rects": rects} if runs or area is not None else None
        self.viewport().update()

    def tsel_drag(self, lp):
        d = self.tdrag
        lines = self.text(d["page"])
        if d["flow"]:
            flat = [(n, i) for n, ln in enumerate(lines) for i, c in enumerate(ln["chars"]) if d["lead"] or not c["lead"]]

            def spot(p):
                best = None
                for k, (n, i) in enumerate(flat):
                    q = lines[n]["chars"][i]["r"]
                    dy = max(q.y0 - p.y(), 0, p.y() - q.y1)
                    dx = max(q.x0 - p.x(), 0, p.x() - q.x1)
                    v = dy * 4 + dx + abs(p.y() - (q.y0 + q.y1) / 2) * .01
                    if best is None or v < best[0]:
                        best = (v, k + (p.x() > (q.x0 + q.x1) / 2))
                return best[1]
            a, b = sorted((spot(d["p0"]), spot(lp)))
            runs = {}
            for n, i in flat[a:b]:
                runs.setdefault(n, []).append(lines[n]["chars"][i])
            self.set_tsel(d["page"], [(lines[n], cs) for n, cs in runs.items()])
        else:
            q = QRectF(d["p0"], lp).normalized() & QRectF(0, 0, *self.items_p[d["page"]].size)
            runs = []
            for ln in lines:
                cs = [c for c in ln["chars"] if q.contains(QPointF((c["r"].x0 + c["r"].x1) / 2, (c["r"].y0 + c["r"].y1) / 2))]
                if any(c["c"].strip() for c in cs):
                    runs.append((ln, cs))
            real = [(ln, [c for c in cs if not c["lead"]]) for ln, cs in runs]
            real = [(ln, cs) for ln, cs in real if any(c["c"].strip() for c in cs)]
            runs = real or runs             # kropki zaznaczają się tylko wtedy, gdy nie ma nic innego
            self.set_tsel(d["page"], runs, q)

    def one_line(self):
        t = self.tsel
        return bool(t and len(t["runs"]) == 1 and t["runs"][0][0]["hor"] and not t["runs"][0][1][0]["st"]["hidden"])

    # ----- pisanie
    def start_edit(self, page, it, select_all=False, before=None):
        self.commit()
        if it.get("ro"):
            return
        self.edit_before = before or self.win.snap()
        self.edit_item, self.edit_page = it, page
        self.ed.typing = False
        self.win.select(it)
        self.ed.blockSignals(True)
        self.ed.setPlainText(it["text"])
        self.ed.setWordWrapMode(QTextOption.WrapAtWordBoundaryOrAnywhere if it["multi"] else QTextOption.NoWrap)
        self.ed.blockSignals(False)
        self.ed.moveCursor(QTextCursor.End)
        if select_all:
            self.ed.selectAll()
        self.place_editor()
        self.ed.marks.rehighlight()
        self.ed.show()
        self.ed.setFocus()
        self.viewport().update()

    def on_text(self):
        it = self.edit_item
        if not it:
            return
        t = self.ed.toPlainText()
        lim = it["maxlen"]
        if lim and len(t) > lim:
            pos = self.ed.textCursor().position()
            t = t[:lim]
            self.ed.blockSignals(True)
            self.ed.setPlainText(t)
            c = self.ed.textCursor()
            c.setPosition(min(pos, lim))
            self.ed.setTextCursor(c)
            self.ed.blockSignals(False)
        if t != it["text"]:
            it["auto"] = ""
        it["text"] = t
        self.place_editor()
        self.viewport().update()

    def place_editor(self):
        it = self.edit_item
        if not it or self.edit_page >= len(self.items_p):
            return
        z, r = self.zoom, bbox(it)
        size, lines = layout(it)
        q = QFont(Fonts.get(it["font"], it["bold"])[1])
        if it["comb"]:
            q.setPixelSize(16)
        else:
            q.setPixelSize(max(4, round(size * z)))
        self.ed.setFont(q)
        opt = self.ed.document().defaultTextOption()
        opt.setAlignment((Qt.AlignLeft, Qt.AlignHCenter, Qt.AlignRight)[it["align"] if not it["comb"] else 0])
        opt.setWrapMode(QTextOption.WrapAtWordBoundaryOrAnywhere if it["multi"] else QTextOption.NoWrap)
        if self.ed.document().defaultTextOption().alignment() != opt.alignment():
            self.ed.document().setDefaultTextOption(opt)
        fm = QFontMetricsF(q)
        o = self.items_p[self.edit_page].pos()
        if it["comb"]:      # kratki: litery od razu wskakują w kratki, a pisze się w pasku pod spodem
            a = self.mapFromScene(o + QPointF(r.x(), r.bottom()))
            self.ed.setGeometry(a.x(), a.y() + 6, int(max(180, r.width() * z)), int(fm.height()) + 4)
            return
        pad = 2 if it["w"] and not it["base"] else 0
        base = lines[0][2]
        a = self.mapFromScene(o + QPointF(it["x"] + pad, base))
        top = a.y() - fm.ascent()
        if it["multi"]:
            w, h = (it["w"] - 2 * pad) * z, (it["y"] + it["h"] - base) * z + fm.ascent()
        else:
            n = max(1, it["text"].count("\n") + 1)
            h = fm.height() * n + 2
            w = (it["w"] - 2 * pad) * z if it["w"] else max(r.width() * z + 24, 40)
        self.ed.setGeometry(a.x(), round(top), int(w) + 2, int(h) + 1)

    def commit(self):
        it = self.edit_item
        if not it:
            return
        self.edit_item = None
        self.ed.hide()
        if "was" in it:             # poprawiany tekst dokumentu: bez zmian wraca oryginał z jego czcionką
            if it.pop("was") == it["text"]:
                self.win.restore(self.edit_before)
                self.setFocus()
                return
        if not it["field"] and not it["text"].strip():
            pg = self.win.pages[self.edit_page]
            pg[:] = [i for i in pg if i is not it]
            self.win.select(None)
        self.win.push(self.edit_before)
        self.setFocus()
        self.viewport().update()

    # ----- mysz
    def locate(self, pos):
        sp = self.mapToScene(pos)
        for pi in self.items_p:
            lp = sp - pi.pos()
            if 0 <= lp.x() <= pi.size[0] and 0 <= lp.y() <= pi.size[1]:
                return pi.idx, lp
        return None, None

    def hit(self, page, lp):
        m = 2 / self.zoom
        for it in reversed(self.win.pages[page]):
            if not it.get("ro") and bbox(it).adjusted(-m, -m, m, m).contains(lp):
                return it
        return None

    def raster(self, page):
        if page not in self.rasters:
            self.rasters[page] = Raster(self.win.doc[page])
        return self.rasters[page]

    def mousePressEvent(self, e):
        if e.button() != Qt.LeftButton or not self.win.doc:
            return super().mousePressEvent(e)
        self.commit()
        self.setFocus()
        page, lp = self.locate(e.position().toPoint())
        if page is None:
            self.win.select(None)
            return
        win, sel = self.win, self.win.sel
        if sel is not None and self.movable(sel) and any(i is sel for i in win.pages[page]) and \
                self.handle(sel).adjusted(-2, -2, 2, 2).contains(lp):
            self.drag = {"mode": "size", "it": sel, "p0": lp, "o": dict(sel), "r": bbox(sel), "before": win.snap()}
            return
        it = self.hit(page, lp)
        if win.tool == "sel" and it is None:
            win.select(None)
            self.set_tsel(page)
            on = self.line_at(page, lp)
            self.tdrag = {"page": page, "p0": lp, "flow": on is not None, "at": e.position(),
                          "lead": bool(on and on[0]["chars"][on[1]]["lead"])}
            return
        self.set_tsel(page)
        if it is None or (win.tool in ("v", "x") and not it["field"]) or win.tool in ("img", "stamp"):
            if it is not None and it["field"] and win.tool == "stamp" and it["k"] == "text":
                b = win.snap()
                it["text"], it["auto"] = win.stamp
                win.push(b)
                win.set_tool("text")
                win.select(it)
                return
            self.place(page, lp)
            return
        if not self.movable(it):
            win.activate(page, it)
            return
        was = it is sel
        win.select(it)
        self.drag = {"mode": "move", "it": it, "p0": lp, "o": dict(it), "page": page, "was": was, "moved": False,
                     "before": win.snap()}

    def mouseMoveEvent(self, e):
        page, lp = self.locate(e.position().toPoint())
        d = self.drag
        if self.tdrag:
            if (e.position() - self.tdrag["at"]).manhattanLength() > 4:
                self.tsel_drag(self.mapToScene(e.position().toPoint()) - self.items_p[self.tdrag["page"]].pos())
            return
        if not d:
            if page is not None:
                it, s = self.hit(page, lp), self.win.sel
                if s is not None and self.movable(s) and any(i is s for i in self.win.pages[page]) and \
                        self.handle(s).adjusted(-2, -2, 2, 2).contains(lp):
                    c = Qt.SizeFDiagCursor
                elif it is not None and self.movable(it):
                    c = Qt.SizeAllCursor
                elif it is not None:
                    c = Qt.PointingHandCursor if it["k"] == "mark" or it["choices"] else Qt.IBeamCursor
                else:
                    c = Qt.IBeamCursor if self.win.tool == "text" or \
                        self.win.tool == "sel" and self.line_at(page, lp) else Qt.CrossCursor
                self.viewport().setCursor(c)
            else:
                self.viewport().setCursor(Qt.ArrowCursor)
            return
        it, o = d["it"], d["o"]
        pi = next((p for p in self.items_p if any(i is it for i in self.win.pages[p.idx])), None)
        if pi is None:
            return
        lp = self.mapToScene(e.position().toPoint()) - pi.pos()
        dx, dy = lp.x() - d["p0"].x(), lp.y() - d["p0"].y()
        if d["mode"] == "move":
            if not d["moved"] and abs(dx) + abs(dy) < 4 / self.zoom:
                return
            d["moved"] = True
            r = bbox(it)
            it["x"] = min(max(o["x"] + dx, -r.width() / 2), pi.size[0] - r.width() / 2)
            it["y"] = min(max(o["y"] + dy, -r.height() / 2), pi.size[1] - r.height() / 2)
        else:
            r = d["r"]
            if it["k"] == "text" and it["field"]:
                it["w"] = max(10, r.width() + dx)
                it["comb"] = it["w"] / max(1, it["maxlen"]) if it["comb"] else 0
            elif it["k"] == "text":
                f = max(.3, (r.height() + dy) / r.height(), (r.width() + dx) / r.width())
                it["size"] = round(min(120, max(4, o["size"] * f)) * 2) / 2
                self.win.sync_props()
            else:
                f = max(5 / r.width(), (r.width() + dx) / r.width(), (r.height() + dy) / r.height())
                it["w"], it["h"] = r.width() * f, r.height() * f
        self.viewport().update()

    def mouseReleaseEvent(self, e):
        d, self.drag = self.drag, None
        if self.tdrag:
            self.tdrag = None
            a = self.tsel and self.tsel["area"]
            if a is not None and a and not self.tsel["runs"] and (a.width() < 3 or a.height() < 3):
                self.set_tsel(0)
            self.win.update_hint()
            return
        if not d:
            return super().mouseReleaseEvent(e)
        if d["mode"] == "move" and not d["moved"]:
            it = d["it"]
            if it["k"] == "text" and (d["was"] or self.win.tool == "text"):
                self.start_edit(d["page"], it)
            return
        self.win.push(d["before"])

    def mouseDoubleClickEvent(self, e):
        if self.win.tool == "sel" and e.button() == Qt.LeftButton and self.win.doc:
            page, lp = self.locate(e.position().toPoint())
            if page is not None and self.hit(page, lp) is None:
                at = self.line_at(page, lp)
                if at:
                    self.win.guard(lambda: self.win.edit_text(page, at[0], self.segment(*at)))
                return
        self.mousePressEvent(e)

    def contextMenuEvent(self, e):
        if not self.win.doc:
            return
        self.commit()
        page, lp = self.locate(e.pos())
        it = self.hit(page, lp) if page is not None else None
        if it is None:
            win, m, t = self.win, QMenu(self), self.tsel
            if page is None:
                return
            inside = t and t["page"] == page and any(q.contains(lp) for q in t["rects"] + ([t["area"]] if t["area"] else []))
            if not inside:
                at = self.line_at(page, lp)
                self.set_tsel(page, [(at[0], self.segment(*at))] if at else [])
                t = self.tsel
            if t:
                m.addAction("Kopiuj", lambda: win.guard(win.copy_text))
                if self.one_line():
                    m.addAction("Popraw", lambda: win.guard(lambda: win.edit_text(page, *t["runs"][0])))
                m.addAction("Usuń" if t["runs"] else "Wyczyść na biało", lambda: win.guard(win.delete_text))
            if QApplication.clipboard().text().strip():
                m.addAction("Wklej tutaj", lambda: win.guard(lambda: win.paste_at(page, lp)))
            if m.actions():
                m.exec(e.globalPos())
            return
        self.win.select(it)
        m = QMenu(self)
        if it["k"] == "text":
            size, lines = layout(it)
            ff = Fonts.get(it["font"], it["bold"])[0]
            for s, x, b in lines if not it["comb"] else []:
                for a, c in SPELL.bad(s):
                    if b - size <= lp.y() <= b + size * .3 and \
                            x + ff.text_length(s[:a], size) <= lp.x() <= x + ff.text_length(s[:c], size):
                        w = s[a:c]

                        def put(y, w=w):
                            self.win.set_text(it, re.sub(r"(?<!\w)" + re.escape(w) + r"(?!\w)", y.replace("\\", ""), it["text"]))
                        spell_menu(m, w, put, self.viewport().update)
            m.addAction("Popraw tekst", lambda: self.start_edit(page, it))
            m.addAction("Kopiuj", lambda: QApplication.clipboard().setText(it["text"]))
            if self.movable(it):
                m.addAction("Powiel", self.win.duplicate)
        if self.movable(it):
            m.addAction("Usuń", self.win.delete_sel)
        elif it["k"] == "text":
            m.addAction("Wyczyść pole", self.win.delete_sel)
        m.exec(e.globalPos())

    def place(self, page, lp):
        """Kliknięcie w puste miejsce druku."""
        win, t = self.win, self.win.tool
        before = win.snap()
        ras = self.raster(page)
        x, y = lp.x(), lp.y()
        if t in ("v", "x"):
            b = ras.box_at(x, y)
            if b:
                s = min(b.width(), b.height()) * .92
                it = new_mark(b.center().x() - s / 2, b.center().y() - s / 2, s, t)
            else:
                it = new_mark(x - 6, y - 6, 12, t)
            it["color"] = win.style["color"]
            win.pages[page].append(it)
            win.select(it)
            win.push(before)
            return
        if t == "img":
            data = win.pending_img
            key = hashlib.sha1(data).hexdigest()[:16]
            win.images[key] = data
            q = QImage.fromData(data)
            w = 130.0
            h = w * q.height() / max(1, q.width())
            if h > 70:
                w, h = w * 70 / h, 70
            it = {"k": "img", "x": x - w / 2, "y": y - h * .7, "w": w, "h": h, "img": key, "field": False,
                  "name": "", "lock": False}
            win.pages[page].append(it)
            win.set_tool("text")
            win.select(it)
            win.push(before)
            return
        st = win.style
        text, auto = win.stamp if t == "stamp" else ("", "")
        it = new_text(x, y, text, auto=auto, font=st["font"], size=st["size"], bold=st["bold"], color=st["color"])
        asc = Fonts.get(it["font"], it["bold"])[2]
        grid = ras.comb_at(x, y)
        if grid and win.use_snap():
            gx, pitch, n, top, bot = grid
            it["x"], it["comb"], it["maxlen"] = gx, pitch, n
            size = min(it["size"], pitch * 1.25, (bot - top) * .9)
            it["size"] = round(size * 2) / 2
            it["y"] = (top + bot) / 2 + .36 * it["size"] - asc * it["size"]
            text = it["text"] = text[:n] if len(text) <= n else re.sub(r"[ .\-/]", "", text)[:n]
        else:
            cell = ras.cell_at(x, y) if win.use_snap() else None
            ln = ras.line_below(x, y) if win.use_snap() and not cell else None
            if cell:
                it["size"] = min(it["size"], int((cell[1] - cell[0]) * .8 * 2) / 2)
                it["y"] = (cell[0] + cell[1]) / 2 + (.36 - asc) * it["size"]
                it["avail"] = max(0, cell[2] - x - 2)
            elif ln:
                it["y"] = ln[0] - 1.6 - asc * it["size"]
                it["avail"] = max(0, ln[1] - x)
            else:
                it["y"] = y + .36 * it["size"] - asc * it["size"]
        win.pages[page].append(it)
        if t == "stamp":
            win.set_tool("text")
            win.select(it)
            win.push(before)
        else:
            self.start_edit(page, it, before=before)

    def keyPressEvent(self, e):
        win, it, k = self.win, self.win.sel, e.key()
        if e.matches(QKeySequence.Copy):
            if self.tsel:
                win.guard(win.copy_text)
            elif it is not None and it["k"] == "text":
                QApplication.clipboard().setText(it["text"])
        elif e.matches(QKeySequence.Paste):
            t = QApplication.clipboard().text().strip()
            if t:
                win.set_stamp(t.replace("\r\n", "\n"), "")
        elif e.matches(QKeySequence.SelectAll) and win.doc:
            win.set_tool("sel")
            page = self.current_page()
            self.set_tsel(page, [(ln, ln["chars"]) for ln in self.text(page)])
        elif self.tsel and k in (Qt.Key_Delete, Qt.Key_Backspace):
            win.guard(win.delete_text)
        elif k in (Qt.Key_Tab, Qt.Key_Backtab):
            win.next_field(-1 if k == Qt.Key_Backtab else 1)
        elif it is not None and k in (Qt.Key_Delete, Qt.Key_Backspace):
            win.delete_sel()
        elif it is not None and k in (Qt.Key_Space, Qt.Key_Return, Qt.Key_Enter):
            page = win.page_of(it)
            if it["k"] == "text":
                self.start_edit(page, it)
            elif it["field"]:
                win.activate(page, it)
        elif it is not None and self.movable(it) and k in (Qt.Key_Left, Qt.Key_Right, Qt.Key_Up, Qt.Key_Down):
            b, s = win.snap(), 5 if e.modifiers() & Qt.ShiftModifier else .5
            it["x"] += {Qt.Key_Left: -s, Qt.Key_Right: s}.get(k, 0)
            it["y"] += {Qt.Key_Up: -s, Qt.Key_Down: s}.get(k, 0)
            win.push(b)
        elif k == Qt.Key_Escape:
            win.set_tool("text")
            win.select(None)
            self.set_tsel(0)
        else:
            super().keyPressEvent(e)

    def focusNextPrevChild(self, nxt):
        return False


# ---------------------------------------------------------------- konwerter (działa w osobnym procesie)
OFFICE = {".doc": "word", ".docx": "word", ".docm": "word", ".rtf": "word", ".odt": "word",
          ".xls": "excel", ".xlsx": "excel", ".xlsm": "excel", ".xlsb": "excel", ".ods": "excel",
          ".ppt": "power", ".pptx": "power", ".pptm": "power", ".odp": "power"}
CONV_EXT = (".pdf",) + IMG_EXT + tuple(OFFICE)
OCR_DPI = 300


def tessdata_dir():
    for d in (getattr(sys, "_MEIPASS", ""), os.path.dirname(os.path.abspath(__file__)), "/tmp/tessdata"):
        if d and os.path.exists(os.path.join(d, "pol.traineddata")):
            return d
    return None


def free_name(folder, stem, ext):
    p, n = os.path.join(folder, stem + ext), 2
    while os.path.exists(p):
        p = os.path.join(folder, f"{stem}_{n}{ext}")
        n += 1
    return p


# ----- Office → PDF
def office_to_pdf(path, out):
    kind, why = OFFICE[os.path.splitext(path)[1].lower()], None
    if os.name == "nt":
        import pythoncom
        import win32com.client as wc
        pythoncom.CoInitialize()
        app = None
        try:
            try:
                app = wc.DispatchEx({"word": "Word.Application", "excel": "Excel.Application",
                                     "power": "PowerPoint.Application"}[kind])
            except Exception:
                why = "brak"
            if app is not None:
                if kind != "power":
                    app.Visible = False
                    app.DisplayAlerts = False
                try:
                    app.AutomationSecurity = 3          # makra w pliku się nie uruchomią
                except Exception:
                    if path.lower().endswith("m"):
                        raise ConvError("Nie udało się wyłączyć makr, więc dla bezpieczeństwa nie otwieram tego pliku.")
                src, dst = os.path.abspath(path), os.path.abspath(out)
                d = None
                try:
                    # hasło na niby: zwykły plik je pomija, a plik z hasłem zgłasza błąd zamiast czekać w ukryciu
                    if kind == "word":
                        d = app.Documents.Open(src, False, True, False, "\x01brak")
                        d.ExportAsFixedFormat(dst, 17)
                    elif kind == "excel":
                        d = app.Workbooks.Open(src, 0, True, None, "\x01brak")
                        d.ExportAsFixedFormat(0, dst)
                    else:
                        d = app.Presentations.Open(src, True, False, False)
                        d.SaveAs(dst, 32)
                except Exception as e:
                    info = getattr(e, "excepinfo", None)
                    raise ConvError("Office nie otworzył albo nie zapisał tego pliku (może ma hasło, jest pusty lub "
                                    "uszkodzony).\n" + str((info and info[2]) or e))
                finally:
                    try:
                        if d is not None:
                            if kind == "power":
                                d.Close()
                            else:
                                d.Close(False)
                    except Exception:
                        pass
                if os.path.exists(out):
                    return
                raise ConvError("Office nie utworzył pliku PDF.")
        finally:
            try:
                if app is not None and (kind != "power" or app.Presentations.Count == 0):
                    app.Quit()
            except Exception:
                pass
            app = None
            pythoncom.CoUninitialize()
    so = next((p for p in (r"C:\Program Files\LibreOffice\program\soffice.exe",
                           r"C:\Program Files (x86)\LibreOffice\program\soffice.exe", "/usr/bin/soffice")
               if os.path.exists(p)), None)
    if not so:
        nm = {"word": "Worda", "excel": "Excela", "power": "PowerPointa"}[kind]
        raise ConvError(f"Na tym komputerze nie ma {nm} ani LibreOffice, a są potrzebne do tego pliku.")
    with tempfile.TemporaryDirectory() as td:
        subprocess.run([so, "--headless", f"-env:UserInstallation=file:///{td.replace(os.sep, '/').lstrip('/')}/prof",
                        "--convert-to", "pdf", "--outdir", td, os.path.abspath(path)],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=300,
                       creationflags=0x08000000 if os.name == "nt" else 0)
        r = os.path.join(td, os.path.splitext(os.path.basename(path))[0] + ".pdf")
        if not os.path.exists(r):
            raise ConvError("LibreOffice nie przerobił tego pliku.")
        with open(r, "rb") as f:
            write_file(out, f.read())


def load_source(f, tmp):
    """Dowolny plik wejściowy → otwarty PDF i informacja o haśle."""
    path, ext = f["path"], os.path.splitext(f["path"])[1].lower()
    if ext in OFFICE:
        out = os.path.join(tmp, f"office_{secrets.token_hex(4)}.pdf")
        office_to_pdf(path, out)
        with open(out, "rb") as h:
            return fitz.open(stream=h.read(), filetype="pdf")
    if ext in IMG_EXT:
        return fitz.open(stream=image_to_pdf(path), filetype="pdf")
    with open(path, "rb") as h:
        doc = fitz.open(stream=h.read(), filetype="pdf")
    if doc.needs_pass and not doc.authenticate(f.get("pw") or ""):
        raise ConvError("Plik ma hasło. Dodaj go jeszcze raz i wpisz hasło.")
    need = fitz.PDF_PERM_COPY | fitz.PDF_PERM_MODIFY
    if doc.permissions & need != need:
        raise ConvError("Autor tego dokumentu zablokował kopiowanie lub zmiany, więc go nie konwertuję.")
    return doc


def flat_copy(doc):
    """Zwykłe strony: bez obrotu i przycięcia, z polami formularza wtopionymi w stronę."""
    try:
        doc.bake()
    except Exception:
        pass
    d = fitz.open(stream=doc.tobytes(garbage=1, encryption=fitz.PDF_ENCRYPT_NONE), filetype="pdf")
    if any([trim_page(d, p) for p in d]):
        d = fitz.open(stream=d.tobytes(garbage=1), filetype="pdf")
    for p in d:
        if p.rotation:
            p.remove_rotation()
    return d


def needs_ocr(page, force=False):
    txt = "".join(page.get_text().split())
    area = max(1, abs(page.rect))
    cover = max((abs(fitz.Rect(i["bbox"]) & page.rect) / area for i in page.get_image_info()), default=0)
    if force:
        return cover > .3 or not txt
    if cover > .8:
        hidden = sum(len(s["chars"]) for s in page.get_texttrace() if s["type"] == 3)
        return hidden < 25
    if len(txt) >= 15:
        return txt.count("\ufffd") > len(txt) * .2
    return cover > .25 or len(page.get_drawings()) > 60


# ----- rozpoznawanie tekstu
class Ocr:
    def __init__(self):
        import tesserocr
        d = tessdata_dir()
        if not d:
            raise ConvError("Brakuje pliku rozpoznawania polskiego tekstu (pol.traineddata). Zainstaluj program jeszcze raz.")
        self.t = tesserocr
        self.api = tesserocr.PyTessBaseAPI(path=d, lang="pol", psm=tesserocr.PSM.AUTO)

    def words(self, psm, rect=None):
        """Słowa: [tekst, pewność, x0, y0, x1, y1, linia bazowa, nr wiersza]"""
        a, L = self.api, self.t.RIL
        a.SetPageSegMode(psm)
        if rect:
            a.SetRectangle(*rect)
        if not a.Recognize():
            return []
        out, row, it = [], -1, a.GetIterator()
        if it is None:
            return []
        while True:
            if it.IsAtBeginningOf(L.TEXTLINE):
                row += 1
            try:
                s = it.GetUTF8Text(L.WORD)
            except RuntimeError:
                s = ""
            if s and s.strip():
                b, bl = it.BoundingBox(L.WORD), it.Baseline(L.WORD)
                base = (bl[0][1] + bl[1][1]) / 2 if bl else b[3]
                if not b[1] <= base <= b[3] + 6:
                    base = b[3]
                out.append([s.strip(), it.Confidence(L.WORD), *b, base, row])
            if not it.Next(L.WORD):
                break
        return out

    def score(self, g):
        import cv2
        h = cv2.resize(g, None, fx=.5, fy=.5, interpolation=cv2.INTER_AREA)
        self.api.SetImage(Image.fromarray(h))
        self.api.SetSourceResolution(150)
        # Tesseract czyta też tekst pionowy, więc liczą się tylko słowa leżące poziomo
        w = [x for x in self.words(self.t.PSM.AUTO) if len(x[0]) > 2 and x[4] - x[2] > x[5] - x[3]]
        n = sum(len(x[0]) for x in w)
        return (sum(x[1] * len(x[0]) for x in w) / n if n else 0), n

    def page(self, page, say=lambda s: None):
        """Rozpoznaje stronę. Zwraca słownik: słowa (pt), linie tabel, obrót, rozmiar."""
        import cv2
        import numpy as np
        dpi = min(OCR_DPI, 6000 / max(page.rect.width, page.rect.height) * 72)
        px = page.get_pixmap(dpi=int(dpi), colorspace=fitz.csGRAY, alpha=False)
        k = 72 / int(dpi)
        g = np.frombuffer(px.samples, np.uint8).reshape(px.height, px.stride)[:, :px.width].copy()
        # wyrównanie światła (zdjęcia z telefonu)
        s = cv2.resize(g, None, fx=.25, fy=.25, interpolation=cv2.INTER_AREA)
        bg = cv2.GaussianBlur(cv2.dilate(s, np.ones((13, 13), np.uint8)), (0, 0), 12)
        bg = cv2.resize(bg, (g.shape[1], g.shape[0]))
        g = cv2.divide(g, np.maximum(bg, 60), scale=250)
        rot = 0
        c, n = self.score(g)
        if c < 65 or n < 20:                 # może strona leży bokiem albo do góry nogami
            best = (c * min(n, 400) ** .5, 0)
            for r in (1, 2, 3):
                c2, n2 = self.score(np.ascontiguousarray(np.rot90(g, -r)))
                best = max(best, (c2 * min(n2, 400) ** .5 * .9, r))
            rot = best[1]
            if rot:
                g = np.ascontiguousarray(np.rot90(g, -rot))
        H, W = g.shape
        # prostowanie
        t = cv2.threshold(cv2.resize(g, None, fx=.25, fy=.25, interpolation=cv2.INTER_AREA), 160, 255, cv2.THRESH_BINARY_INV)[1]
        cx = (t.shape[1] / 2, t.shape[0] / 2)

        def sharp(a):
            r = cv2.warpAffine(t, cv2.getRotationMatrix2D(cx, a, 1), (t.shape[1], t.shape[0])).sum(1, dtype=np.float64)
            return float(((r[1:] - r[:-1]) ** 2).sum())
        a0 = max((x / 2 for x in range(-14, 15)), key=sharp)
        ang = max((a0 + x / 10 for x in range(-5, 6)), key=sharp)
        if sharp(ang) < sharp(0) * 1.03 or abs(ang) < .15:
            ang = 0
        M = cv2.getRotationMatrix2D((W / 2, H / 2), ang, 1)
        if ang:
            g = cv2.warpAffine(g, M, (W, H), flags=cv2.INTER_CUBIC, borderValue=255)
        # linie tabel
        bw = cv2.threshold(g, 175, 255, cv2.THRESH_BINARY_INV)[1]
        ln = max(30, int(14 / k))
        mask, lines = np.zeros_like(g), []
        for ker, close in (((ln, 1), (3, 1)), ((1, ln), (1, 3))):
            m = cv2.morphologyEx(cv2.morphologyEx(bw, cv2.MORPH_CLOSE, np.ones(close[::-1], np.uint8)),
                                 cv2.MORPH_OPEN, np.ones(ker[::-1], np.uint8))
            cnt, _, st, _ = cv2.connectedComponentsWithStats(m)
            for x, y, w, h, _ in st[1:cnt]:
                hor = ker[0] > 1
                if (h if hor else w) > max(16, 4 / k):        # zdjęcie albo ciemne pole, nie linia
                    continue
                # prawdziwa linia ma po bokach głównie puste miejsce, a kreska z liter nie
                q = 5
                if hor:
                    side = [bw[max(0, y - q):max(0, y - 2), x:x + w], bw[y + h + 2:y + h + q, x:x + w]]
                else:
                    side = [bw[y:y + h, max(0, x - q):max(0, x - 2)], bw[y:y + h, x + w + 2:x + w + q]]
                if any(z.size and cv2.countNonZero(z) > z.size * .3 for z in side):
                    continue
                e = 5
                lines.append((x - e, y + h / 2, x + w + e, y + h / 2) if hor else (x + w / 2, y - e, x + w / 2, y + h + e))
                mask[max(0, y - 2):y + h + 2, max(0, x - 2):x + w + 2] = 255
        lines = [tuple(v * k for v in q) for q in lines]
        clean = g.copy()
        clean[mask > 0] = 255
        bw[mask > 0] = 0
        cells = []
        if len(lines) >= 4:
            d = fitz.open()
            p = d.new_page(width=W * k, height=H * k)
            sh = p.new_shape()
            for q in lines:
                sh.draw_line(q[:2], q[2:])
            sh.finish(width=.5)
            sh.commit()
            tw, hv = fitz.TextWriter(p.rect), fitz.Font("helv")       # tabele bez żadnego tekstu są pomijane
            for y in range(int(min(q[1] for q in lines)), int(max(q[3] for q in lines)), 9):
                for x in range(int(min(q[0] for q in lines)), int(max(q[2] for q in lines)), 9):
                    tw.append((x + 3, y + 5), "x", font=hv, fontsize=3)
            tw.write_text(p)
            for tb in p.find_tables(strategy="lines").tables:
                if tb.row_count * tb.col_count >= 2:
                    cells += [c for c in tb.cells if c]
        img = Image.fromarray(clean)
        self.api.SetImage(img)
        self.api.SetSourceResolution(int(dpi))
        words, lone, base_row, P = [], [], 0, self.t.PSM
        for i, c in enumerate(cells):
            x0, y0, x1, y1 = (int(c[0] / k) + 3, int(c[1] / k) + 3, int(c[2] / k) - 3, int(c[3] / k) - 3)
            x0, y0, x1, y1 = max(0, x0), max(0, y0), min(W, x1), min(H, y1)
            if x1 - x0 < 8 or y1 - y0 < 8 or cv2.countNonZero(bw[y0:y1, x0:x1]) < 25:
                continue
            if i % 15 == 0:
                say(f"tabela, komórka {i + 1} z {len(cells)}")
            one = (x1 - x0) * k < 17 and (y1 - y0) * k < 30
            r = self.words(P.SINGLE_CHAR if one else P.AUTO if (y1 - y0) * k > 130 else P.SINGLE_BLOCK,
                           (x0, y0, x1 - x0, y1 - y0))
            if sum(len(w[0]) for w in r) <= 2 and (not r or min(w[1] for w in r) < 90 or not r[0][0].isalnum()):
                lone.append(((x0, y0, x1, y1), r, base_row))       # samotny znak, np. liczba porządkowa
                base_row += 1
                continue
            for w in r:
                w[7] += base_row
            words += r
            base_row = max((w[7] for w in words), default=0) + 1
        def zoom(x0, y0, x1, y1, f, passes):
            """Powiększony wycinek z białym marginesem, przeczytany jeszcze raz."""
            ix, iy, iw, ih = cv2.boundingRect(cv2.findNonZero(bw[y0:y1, x0:x1]))
            cut = clean[y0 + iy:y0 + iy + ih, x0 + ix:x0 + ix + iw]
            cut = cv2.resize(cut, None, fx=f, fy=f, interpolation=cv2.INTER_CUBIC)
            cut = cv2.copyMakeBorder(cut, 40, 40, 40, 40, cv2.BORDER_CONSTANT, value=250)
            self.api.SetImage(Image.fromarray(cut))
            self.api.SetSourceResolution(int(dpi * f))
            res = []
            for psm, chars in passes:
                self.api.SetVariable("tessedit_char_whitelist", chars)
                res.append(self.words(psm))
            self.api.SetVariable("tessedit_char_whitelist", "")
            return res, (x0 + ix, y0 + iy, x0 + ix + iw, y0 + iy + ih)

        for box, old, row in lone:         # samotne znaki
            res, at = zoom(*box, 1, ((P.SINGLE_LINE, ""), (P.SINGLE_CHAR, "0123456789")))
            res += zoom(*box, 1.6, ((P.SINGLE_WORD, ""), (P.SINGLE_CHAR, "0123456789")))[0]
            votes = {}
            for w in [q[0] for q in res if q] + old[:1]:
                if w[0].isalnum():
                    votes.setdefault(w[0], []).append(w[1])
            if votes:
                t, c = max(votes.items(), key=lambda v: (len(v[1]) + v[0].isdigit(), max(v[1])))
                sure = len(votes) == 1 and len(c) >= 3
                words.append([t, max(c) if sure else 50, *at, at[3], row])
            else:
                words += [[w[0], 50] + w[2:7] + [row] for w in old]
        nums = {}
        for w in words:                    # liczby z tabeli czytane dwa razy: różnica = żółta komórka
            nums.setdefault(w[7], []).append(w)
        nums = [q for q in nums.values() if len(q[0]) == 8 and any(ch.isdigit() for w in q for ch in w[0])
                and sum(ch.isdigit() for w in q for ch in w[0]) * 2 >= sum(len(w[0]) for w in q)]
        for i, q in enumerate(nums):
            if i % 20 == 0:
                say(f"sprawdzam liczby, {i + 1} z {len(nums)}")
            b = (max(0, int(min(w[2] for w in q)) - 3), max(0, int(min(w[3] for w in q)) - 6),
                 min(W, int(max(w[4] for w in q)) + 6), min(H, int(max(w[5] for w in q)) + 10))
            if cv2.countNonZero(bw[b[1]:b[3], b[0]:b[2]]) == 0:
                continue
            again = zoom(*b, 1.5, ((P.SINGLE_LINE, ""),))[0][0]
            if "".join(w[0] for w in again) != "".join(w[0] for w in q):
                if again and min(w[1] for w in again) > min(w[1] for w in q) and len(again) == len(q):
                    for w, n in zip(q, again):
                        w[0] = n[0]
                for w in q:
                    w[1] = 50
        if cells:
            say("tekst poza tabelą")
            for c in cells:
                clean[max(0, int(c[1] / k)):int(c[3] / k) + 1, max(0, int(c[0] / k)):int(c[2] / k) + 1] = 255
            self.api.SetImage(Image.fromarray(clean))
            self.api.SetSourceResolution(int(dpi))
        r = self.words(P.AUTO)
        for w in r:
            w[7] += base_row
        words += r
        words = [w for w in words if w[1] > 20 and not (w[1] < 55 and not any(ch.isalnum() for ch in w[0]))]
        for w in words:
            w[2:7] = [v * k for v in w[2:7]]
        clean_words(words)
        return {"words": words, "lines": lines, "rot": rot * 90, "w": W * k, "h": H * k,
                "inv": cv2.invertAffineTransform(M) if ang else None, "k": k}


def ff_arial():
    return pdf_font(Fonts.path("Arial", 0))[0]


def clean_words(words):
    """Rozpoznane słowa ze zwykłymi znakami (spacja, myślnik), takimi jak w czcionce zapisu."""
    m = pdf_font(Fonts.path("Arial", 0))[1]
    for w in words:
        w[0] = w[0].translate(m)
    return words


def redraw_page(out, o):
    """Z rozpoznanego skanu rysuje czystą stronę: linie tabel i prawdziwy tekst."""
    page, ff = out.new_page(width=o["w"], height=o["h"]), ff_arial()
    sh = page.new_shape()
    for q in o["lines"]:
        sh.draw_line(q[:2], q[2:])
    if o["lines"]:
        sh.finish(width=.5)
        sh.commit()
    segs, last = [], None
    side = [w for w in o["words"] if len(w[0]) > 2 and w[5] - w[3] > 1.5 * (w[4] - w[2])]
    for w in side:              # tekst pionowy
        z = min(40, max(4, (w[5] - w[3]) / max(.1, ff.text_length(w[0], 1))))
        at = fitz.Point(w[4] - z * .2, w[5])
        tw = fitz.TextWriter(page.rect)
        tw.append(at, w[0], font=ff, fontsize=z)
        tw.write_text(page, morph=(at, fitz.Matrix(90)))
    for w in [w for w in o["words"] if w not in side]:
        hgt = max(4, w[5] - w[3])
        if last and last[-1][7] == w[7] and -2 <= w[2] - last[-1][4] < 1.6 * hgt + 3:
            last.append(w)
        else:
            last = [w]
            segs.append(last)
    sized = []
    for s in segs:
        t = " ".join(w[0] for w in s)
        fit = (s[-1][4] - s[0][2]) / max(.1, ff.text_length(t, 1))
        sized.append((s, t, min(48, max(5, fit)), len(t)))
    long = sorted(z for _, _, z, n in sized if n > 6)
    med = round(long[len(long) // 2] * 2) / 2 if long else 10
    tw = fitz.TextWriter(page.rect)
    for s, t, z, n in sized:
        z = med if abs(z - med) < med * .22 or n < 4 and z < med * 1.8 else round(z)
        tw.append((s[0][2], sorted(w[6] for w in s)[len(s) // 2]), t, font=ff, fontsize=z)
    if segs:
        tw.write_text(page)
    return page


def prepare(doc, force, say, ocr_box):
    """Strony ze skanów zamienia na czysty tekst. Zwraca (PDF, {strona: słowa z pewnością}, liczba skanów)."""
    src = flat_copy(doc)
    todo = [i for i in range(src.page_count) if needs_ocr(src[i], force)]
    if not todo:
        return src, {}, 0
    out, conf = fitz.open(), {}
    for i in range(src.page_count):
        if i not in todo:
            out.insert_pdf(src, from_page=i, to_page=i)
            continue
        head = f"Rozpoznaję tekst, strona {i + 1} z {src.page_count}"
        say(head, i / src.page_count * .9)
        o = ocr_box().page(src[i], lambda s: say(f"{head}: {s}", i / src.page_count * .9))
        redraw_page(out, o)
        conf[i] = o["words"]
    return fitz.open(stream=out.tobytes(garbage=1), filetype="pdf"), conf, len(todo)


# ----- PDF → Word
def tidy_docx(path):
    """Prawdziwe szerokości kolumn, wiersze rosnące razem z tekstem i całkowite wymiary."""
    import docx
    from docx.oxml.ns import qn
    d = docx.Document(path)
    for tb in d.element.body.iter(qn("w:tbl")):
        rows = []
        for tr in tb.findall(qn("w:tr")):
            x, row = 0, []
            for tc in tr.findall(qn("w:tc")):
                pr = tc.tcPr
                sp, w = (pr.find(qn("w:gridSpan")), pr.find(qn("w:tcW"))) if pr is not None else (None, None)
                n, w = int(sp.get(qn("w:val"))) if sp is not None else 1, float(w.get(qn("w:w"))) if w is not None else 0
                row.append((x, n, w))
                x += n
            rows.append(row)
        grid = tb.find(qn("w:tblGrid"))
        cols = grid.findall(qn("w:gridCol")) if grid is not None else []
        wid = {}
        for n in range(1, len(cols) + 1):           # najpierw komórki pojedyncze, potem scalone
            for x, k, w in (c for r in rows for c in r if c[1] == n and c[2] > 0):
                miss = [i for i in range(x, x + k) if i not in wid]
                for i in miss:
                    wid[i] = max(20, (w - sum(wid.get(j, 0) for j in range(x, x + k) if j not in miss)) / len(miss))
        for i, c in enumerate(cols):
            if i in wid:
                c.set(qn("w:w"), str(round(wid[i])))
        for h in tb.iter(qn("w:trHeight")):
            h.set(qn("w:hRule"), "atLeast")
    for t in d.element.body.iter(qn("w:t")):
        if t.text:
            t.text = t.text.translate(PLAIN)
    # dwie kolumny jako jedna sekcja ze zwykłym podziałem kolumny (działa tak samo w każdym programie)
    secs = list(d.element.body.iter(qn("w:sectPr")))
    for a, b in reversed(list(zip(secs, secs[1:]))):
        t = b.find(qn("w:type"))
        if t is None or t.get(qn("w:val")) != "nextColumn" or a.getparent().tag != qn("w:pPr"):
            continue
        p = a.getparent().getparent()
        nx, ta = p.getnext(), a.find(qn("w:type"))
        if nx is None or p.getparent() is not d.element.body:
            continue
        br = docx.oxml.OxmlElement("w:r")
        x = docx.oxml.OxmlElement("w:br")
        x.set(qn("w:type"), "column")
        br.append(x)
        if nx.tag == qn("w:p"):
            nx.insert(1 if nx.find(qn("w:pPr")) is not None else 0, br)
            p.getparent().remove(p)
        else:
            a.getparent().remove(a)
            p.append(br)
        if ta is not None:
            t.set(qn("w:val"), ta.get(qn("w:val")))
        else:
            b.remove(t)
    for e in d.element.body.iter():
        for k, v in e.attrib.items():
            if re.fullmatch(r"-?\d+\.\d+(e-?\d+)?", v) and k.startswith("{" + e.nsmap.get("w", "-") + "}"):
                e.set(k, str(round(float(v))))
    d.save(path)


def to_docx(doc, path, say):
    say("Tworzę plik Worda", .92)
    if not any(p.get_text().strip() or p.get_images() or p.get_drawings() for p in doc):
        raise ConvError("Nie znalazłem w tym pliku żadnej treści.")
    import logging
    logging.disable(logging.CRITICAL)
    with tempfile.TemporaryDirectory() as td:
        a, b = os.path.join(td, "a.pdf"), os.path.join(td, "b.docx")
        doc.save(a)
        note = ""
        try:
            from pdf2docx import Converter
            cv = Converter(a)
            try:
                cv.convert(b, ignore_page_error=False, multi_processing=False)
            finally:
                cv.close()
        except Exception:
            import docx
            d = docx.Document()
            for i, p in enumerate(doc):
                if i:
                    d.add_page_break()
                for bl in p.get_text("blocks", sort=True):
                    if bl[6] == 0 and bl[4].strip():
                        d.add_paragraph(re.sub(r"[\x00-\x08\x0b-\x1f]", "", " ".join(bl[4].split())))
            d.save(b)
            note = "Układ był zbyt złożony, więc w Wordzie jest sam tekst"
        try:
            tidy_docx(b)
        except Exception:
            pass
        with open(b, "rb") as f:
            write_file(path, f.read())
    return note


# ----- PDF → Excel
def as_number(s):
    """Polskie liczby na prawdziwe liczby. Numery, daty, telefony, PESEL i kody zostają tekstem."""
    t = s.replace("\u00a0", " ").replace("\u202f", " ").replace("−", "-").strip()
    t = re.sub(r"\s*(zł|PLN)$", "", t)
    if re.fullmatch(r"-?\d{1,3}( \d{3})+,\d+|-?\d{1,3}(\.\d{3})+,\d+|-?\d{1,10},\d+|-?\d{1,3} \d{3}|-?\d{1,9}", t):
        if re.match(r"-?0\d", t):
            return None
        u = t.replace(" ", "")
        if "," in u:
            u = u.replace(".", "").replace(",", ".")
            dec = len(u.split(".")[1])
            return float(u), ("#,##0." if " " in t or "." in t else "0.") + "0" * min(dec, 8)
        return int(u), "#,##0" if " " in t else "0"
    return None


def spans(vals, tol=2.5):
    out = []
    for v in sorted(vals):
        if not out or v - out[-1] > tol:
            out.append(v)
    return out


def near(edges, v):
    return min(range(len(edges)), key=lambda i: abs(edges[i] - v))


def cell_text(words, r):
    ws = [w for w in words if r[0] <= (w[0] + w[2]) / 2 <= r[2] and r[1] <= (w[1] + w[3]) / 2 <= r[3]]
    ws.sort(key=lambda w: (w[1] + w[3]) / 2)
    rows = []
    for w in ws:
        m = (w[1] + w[3]) / 2
        if rows and abs(m - rows[-1][0]) < max(3, (w[3] - w[1]) * .5):
            rows[-1][1].append(w)
        else:
            rows.append([m, [w]])
    return "\n".join(" ".join(w[4] for w in sorted(r_[1])) for r_ in rows)


def to_xlsx(doc, conf, path, say):
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Border, PatternFill, Side
    from openpyxl.utils import get_column_letter
    wb = Workbook()
    wb.remove(wb.active)
    thin = Border(*[Side(style="thin", color="999999")] * 4)
    yellow = PatternFill("solid", fgColor="FFF200")
    unsure_n = tables_n = 0

    def put(ws, r, c, s, unsure=False, border=False, plain=False):
        nonlocal unsure_n
        s = re.sub(r"[\x00-\x08\x0b-\x1f]", "", s)
        cell = ws.cell(r, c)
        n = as_number(s) if s and not plain else None
        if n:
            cell.value, cell.number_format = n
        elif s:
            cell.value = s
            cell.data_type = "s"            # „=…” z dokumentu nie stanie się formułą
            cell.alignment = Alignment(wrap_text=border or "\n" in s, vertical="center" if border else "top")
        if border:
            cell.border = thin
        if unsure and s:
            cell.fill = yellow
            unsure_n += 1

    for i, page in enumerate(doc):
        say(f"Szukam tabel, strona {i + 1} z {doc.page_count}", .9 + .1 * i / doc.page_count if conf else i / doc.page_count)
        words = [(*w[:4], w[4].translate(PLAIN)) for w in page.get_text("words")]
        if not words:
            continue
        bad = [((w[2] + w[4]) / 2, (w[3] + w[5]) / 2) for w in conf.get(i, [])
               if w[1] < (85 if any(ch.isdigit() for ch in w[0]) else 70)]
        sus = lambda r: any(r[0] <= x <= r[2] and r[1] <= y <= r[3] for x, y in bad)
        ws = wb.create_sheet(f"Strona {i + 1}")
        tabs = [t for t in page.find_tables(strategy="lines").tables if t.row_count * t.col_count >= 2]
        tabs = [t for t in tabs if cell_text(words, t.bbox)]
        tables_n += len(tabs)
        inside = lambda w: any(t.bbox[0] <= (w[0] + w[2]) / 2 <= t.bbox[2] and t.bbox[1] <= (w[1] + w[3]) / 2 <= t.bbox[3]
                               for t in tabs)
        free = sorted((w for w in words if not inside(w)), key=lambda w: (w[1] + w[3]) / 2)
        rows = []
        for w in free:
            m = (w[1] + w[3]) / 2
            if rows and abs(m - rows[-1][0]) < max(3, (w[3] - w[1]) * .45):
                rows[-1][1].append(w)
            else:
                rows.append([m, [w]])
        segrows = []
        for m, ws_ in rows:
            segs = []
            for w in sorted(ws_):
                if segs and w[0] - segs[-1][2] < max(7, (w[3] - w[1]) * .8):
                    s = segs[-1]
                    segs[-1] = [s[0], min(s[1], w[1]), max(s[2], w[2]), max(s[3], w[3]), s[4] + " " + w[4]]
                else:
                    segs.append(list(w))
            segrows.append((m, segs))
        # tabela bez linii: wiele wierszy po kilka kolumn → wspólne kolumny
        cols = []
        if not tabs and sum(len(s) > 1 for _, s in segrows) >= 3:
            for s in sorted((s for _, r in segrows if len(r) > 1 for s in r), key=lambda s: s[0]):
                c = next((c for c in cols if s[0] < c[1] - 1 and s[2] > c[0] + 1), None)
                if c:
                    c[0], c[1] = min(c[0], s[0]), max(c[1], s[2])
                else:
                    cols.append([s[0], s[2]])
            cols.sort()
        items = [(m, "row", s) for m, s in segrows] + [(t.bbox[1], "tab", t) for t in tabs]
        items.sort(key=lambda x: x[0])
        # wspólna siatka kolumn dla tabel o tych samych krawędziach
        r, widths = 1, {}
        for _, kind, x in items:
            if kind == "row":
                used = 0
                for n, s in enumerate(x):
                    c = near([(a + b) / 2 for a, b in cols], (s[0] + s[2]) / 2) + 1 if cols and len(x) > 1 else n + 1
                    c = max(c, used + 1)
                    used = c
                    put(ws, r, c, s[4], sus(s))
                    if cols and len(x) > 1:
                        widths[c] = max(widths.get(c, 0), len(s[4]) + 2)
                r += 1
                continue
            cells = [c for c in x.cells if c]
            ex, ey = spans([c[0] for c in cells] + [c[2] for c in cells]), spans([c[1] for c in cells] + [c[3] for c in cells])
            if r > 1:
                r += 1
            # kolumna z numerami typu 004512 zostaje w całości tekstem
            codes = {near(ex, c[0]) for c in cells if re.fullmatch(r"0\d+", cell_text(words, c).strip())}
            for c in cells:
                c0, c1, r0, r1 = near(ex, c[0]), near(ex, c[2]), near(ey, c[1]), near(ey, c[3])
                for rr in range(r0, r1):
                    for cc in range(c0, c1):
                        ws.cell(r + rr, cc + 1).border = thin
                put(ws, r + r0, c0 + 1, cell_text(words, c), sus(c), True, c0 in codes)
                if r1 - r0 > 1 or c1 - c0 > 1:
                    try:
                        ws.merge_cells(start_row=r + r0, end_row=r + r1 - 1, start_column=c0 + 1, end_column=c1)
                    except Exception:
                        pass
            for n in range(len(ex) - 1):
                widths[n + 1] = max(widths.get(n + 1, 0), (ex[n + 1] - ex[n]) / 5.2)
            r += len(ey)
        for c, v in widths.items():
            ws.column_dimensions[get_column_letter(c)].width = max(4, min(70, v))
        ws.page_setup.orientation = "landscape" if page.rect.width > page.rect.height else "portrait"
        ws.page_setup.paperSize = 9
        ws.page_setup.fitToWidth, ws.page_setup.fitToHeight = 1, 0
        ws.sheet_properties.pageSetUpPr.fitToPage = True
    if not wb.worksheets:
        raise ConvError("Nie znalazłem w tym pliku żadnego tekstu.")
    b = io.BytesIO()
    wb.save(b)
    write_file(path, b.getvalue())
    notes = []
    if not tables_n:
        notes.append("Nie było tabel z liniami, kolumny są ułożone według odstępów")
    if unsure_n:
        notes.append(f"Na żółto: niepewne komórki ({unsure_n})")
    return ". ".join(notes)


# ----- skan → PDF z tekstem, mniejszy PDF
def to_searchable(doc, force, say, ocr_box):
    d = flat_copy(doc)
    todo = [i for i in range(d.page_count) if needs_ocr(d[i], force)]
    if not todo:
        raise ConvError("Ten PDF ma już tekst, w którym można szukać. Jeśli wychodzi błędnie, zaznacz „Rozpoznaj tekst od nowa”.")
    ff = ff_arial()
    for n, i in enumerate(todo):
        head = f"Rozpoznaję tekst, strona {i + 1} z {d.page_count}"
        say(head, n / len(todo))
        if force:           # stara, błędna warstwa ukrytego tekstu
            p = d[i]
            if any(s["type"] == 3 for s in p.get_texttrace()):
                p.add_redact_annot(p.rect)
                p.apply_redactions(images=fitz.PDF_REDACT_IMAGE_NONE, graphics=fitz.PDF_REDACT_LINE_ART_NONE)
        o = ocr_box().page(d[i], lambda s: say(f"{head}: {s}", n / len(todo)))
        p = d[i]
        if o["rot"]:
            p.set_rotation(o["rot"])
            p.remove_rotation()
        if not p.is_wrapped:
            p.wrap_contents()
        tw, k, inv = fitz.TextWriter(p.rect), o["k"], o["inv"]
        for w in o["words"]:
            x, y = w[2], w[6]
            if inv is not None:
                a, b = x / k, y / k
                x, y = (inv[0][0] * a + inv[0][1] * b + inv[0][2]) * k, (inv[1][0] * a + inv[1][1] * b + inv[1][2]) * k
            tw.append((x, y), w[0] + " ", font=ff,
                      fontsize=max(2, min(90, (w[4] - w[2]) / max(.1, ff.text_length(w[0], 1)))))
        if o["words"]:
            tw.write_text(p, render_mode=3)
    try:
        d.subset_fonts()
    except Exception:
        pass
    return d.tobytes(garbage=3, deflate=True), len(todo)


SHRINK = {"mail": (110, 55), "norm": (150, 70), "lekko": (220, 82)}


def shrink(doc, level, size, say):
    say("Zmniejszam obrazy", .3)
    dpi, q = SHRINK[level]
    doc.rewrite_images(dpi_threshold=int(dpi * 1.15), dpi_target=dpi, quality=q)
    say("Porządkuję plik", .8)
    try:
        doc.subset_fonts()
    except Exception:
        pass
    b = doc.tobytes(garbage=4, deflate=True, deflate_images=True, deflate_fonts=True, use_objstms=1,
                    encryption=fitz.PDF_ENCRYPT_KEEP)
    if len(b) > size * .97:
        raise ConvError("Ten plik jest już mały, nie da się go sensownie zmniejszyć w tym ustawieniu.")
    return b


def fmt_size(n):
    return f"{n / 1048576:.1f} MB".replace(".", ",") if n >= 1048576 else f"{max(1, round(n / 1024))} KB"


def convert_one(f, job, tmp, say, ocr_box):
    """Zwraca (lista plików, uwaga)."""
    t, src = job["target"], f["path"]
    stem, folder, ext = f["stem"], f["out"], os.path.splitext(src)[1].lower()
    if (t, OFFICE.get(ext)) in (("docx", "word"), ("xlsx", "excel")):
        raise ConvError("Ten plik jest już w tym formacie.")
    if t == "pdf" and ext == ".pdf":
        raise ConvError("To już jest PDF. Zaznacz „Połącz w jeden PDF”, jeśli chcesz go złączyć z innymi.")
    say("Otwieram w Office" if ext in OFFICE else "Otwieram", 0)
    signed = False
    if t == "fragment":
        d = fitz.open(src)
        x0, y0, x1, y1 = job["rect"]
        o = ocr_box().page(d[0], say)
        if o["rot"]:
            raise ConvError("Ta strona leży bokiem albo do góry nogami. Najpierw ją obróć (menu Strony).")
        ws, k = [], o["k"]
        for w in o["words"]:
            x, y = (w[2] + w[4]) / 2, (w[3] + w[5]) / 2
            if o["inv"] is not None:
                q, a, b = o["inv"], x / k, y / k
                x, y = (q[0][0] * a + q[0][1] * b + q[0][2]) * k, (q[1][0] * a + q[1][1] * b + q[1][2]) * k
            if x0 <= x <= x1 and y0 <= y <= y1:
                ws.append((*w[2:6], w[0]))
        return [], cell_text(ws, (-1e6, -1e6, 1e6, 1e6))
    doc = load_source(f, tmp)
    if ext == ".pdf":
        signed = doc.get_sigflags() == 3
    if t == "pdf":
        p = free_name(folder, stem, ".pdf")
        write_file(p, doc.tobytes(garbage=3, deflate=True))
        return [p], ""
    if t in ("jpg", "png"):
        res, n = [], doc.page_count
        doc.bake()
        for i in range(n):
            say(f"Strona {i + 1} z {n}", i / n)
            pg = doc[i]
            dpi = min(job["dpi"], int(12000 / max(pg.rect.width, pg.rect.height) * 72))
            px = pg.get_pixmap(dpi=dpi, alpha=False)
            p = free_name(folder, stem + (f"_strona_{i + 1:0{len(str(n))}d}" if n > 1 else ""), "." + t)
            write_file(p, px.tobytes("jpg", jpg_quality=92) if t == "jpg" else px.tobytes("png"))
            res.append(p)
        return res, ""
    if t == "small":
        old = os.path.getsize(src) if ext == ".pdf" else len(doc.tobytes(garbage=3, deflate=True))
        b = shrink(doc, job["level"], old, say)
        p = free_name(folder, stem + "_mniejszy", ".pdf")
        write_file(p, b)
        return [p], f"{fmt_size(old)} → {fmt_size(len(b))}" + (". Podpis elektroniczny w kopii nie jest ważny" if signed else "")
    if t == "ocr":
        pw = f.get("pw") or ""
        b, n = to_searchable(doc, job["force"], say, ocr_box)
        if pw:
            b = fitz.open(stream=b, filetype="pdf").tobytes(encryption=fitz.PDF_ENCRYPT_AES_256, user_pw=pw, owner_pw=pw)
        p = free_name(folder, stem + "_z_tekstem", ".pdf")
        write_file(p, b)
        return [p], f"Rozpoznane strony: {n}" + (". Podpis elektroniczny w kopii nie jest ważny" if signed else "")
    ready, conf, n = prepare(doc, job["force"], say, ocr_box)
    p = free_name(folder, stem, "." + t)
    if t == "docx":
        note = to_docx(ready, p, say)
        if n:
            note = (note + ". " if note else "") + "Skan: sprawdź tekst, obrazki i pieczątki pominięte"
    elif t == "xlsx":
        note = to_xlsx(ready, conf, p, say)
        if n:
            note = (note + ". " if note else "") + "Skan: porównaj liczby z oryginałem"
    else:
        s = "\n\n".join(pg.get_text(sort=True).strip() for pg in ready).strip().translate(PLAIN)
        if not s:
            raise ConvError("Nie znalazłem w tym pliku żadnego tekstu.")
        write_file(p, s.replace("\n", "\r\n").encode("utf-8-sig"))
        note = "Skan: sprawdź tekst z oryginałem" if n else ""
    return [p], note


def convert_worker(job_path):
    """Osobny proces: czyta zlecenie, a postęp dopisuje do pliku."""
    if sys.stdout is None or sys.stderr is None:
        sys.stdout = sys.stderr = open(os.devnull, "w", encoding="utf-8")
    with open(job_path, encoding="utf-8") as h:
        job = json.load(h)
    log = open(job["log"], "a", encoding="utf-8", buffering=1)

    def send(**k):
        log.write(json.dumps(k, ensure_ascii=False) + "\n")
        log.flush()
    box = []

    def ocr_box():
        if not box:
            box.append(Ocr())
        return box[0]
    tmp = os.path.dirname(job_path)
    joined, names, kept = fitz.open(), [], []
    for i, f in enumerate(job["files"]):
        say = lambda m, p=0.0, i=i: send(i=i, msg=m, p=round(p, 3))
        try:
            if job["merge"]:
                say("Dołączam", 0)
                d = load_source(f, tmp)
                if d.is_encrypted or f.get("pw"):
                    raise ConvError("Plik z hasłem pomijam, bo w połączonym PDF hasło by zniknęło.")
                try:
                    d.bake()
                except Exception:
                    pass
                joined.insert_pdf(d)
                names.append(f)
                kept.append(i)
                send(i=i, wait=1)
            else:
                res, note = convert_one(f, job, tmp, say, ocr_box)
                send(i=i, done=res, note=note)
        except ConvError as e:
            send(i=i, err=str(e))
        except PermissionError:
            send(i=i, err="Nie mogę odczytać lub zapisać pliku. Zamknij go w innym programie albo wybierz inny folder.")
        except fitz.FileDataError:
            send(i=i, err="Ten plik jest uszkodzony albo pusty i nie da się go otworzyć.")
        except Exception as e:
            send(i=i, err=f"Nie udało się: {e}", trace=traceback.format_exc())
    if job["merge"] and names:
        try:
            p = free_name(names[0]["out"], names[0]["stem"] + "_połączony", ".pdf")
            write_file(p, joined.tobytes(garbage=3, deflate=True))
            for i in kept:
                send(i=i, done=[p], note="W połączonym pliku")
        except Exception as e:
            for i in kept:
                send(i=i, err=f"Nie udało się zapisać połączonego pliku: {e}")
    send(end=1)
    log.close()
    return 0


# ----- okno konwertera
class ConvertDialog(QDialog):
    TARGETS = [("docx", "Word (.docx)"), ("xlsx", "Excel (.xlsx)"), ("pdf", "PDF"), ("jpg", "Obrazy JPG"),
               ("png", "Obrazy PNG"), ("txt", "Tekst (.txt)"), ("ocr", "PDF z tekstem (ze skanu)"),
               ("small", "Mniejszy PDF")]
    HINTS = {"docx": "Pisma i tabele do dalszej edycji. Skany są rozpoznawane automatycznie.",
             "xlsx": "Każda strona trafia do osobnego arkusza. W skanach niepewne komórki będą żółte.",
             "pdf": "Z Worda, Excela, PowerPointa i zdjęć. Pliki Office otwiera Office zainstalowany na komputerze.",
             "jpg": "Każda strona jako osobne zdjęcie.", "png": "Każda strona jako osobny obraz, bez strat jakości.",
             "txt": "Sama treść, bez układu strony.",
             "ocr": "Wygląda tak samo jak skan, ale można w nim szukać i kopiować tekst.",
             "small": "Kopia ze zmniejszonymi zdjęciami, np. do wysłania mailem."}

    def __init__(self, win):
        super().__init__(win)
        self.win, self.files, self.proc, self.dir, self.pos = win, [], None, None, 0
        self.temp_src = []
        self.setWindowTitle("Konwertuj pliki")
        self.setWindowFlag(Qt.WindowMinimizeButtonHint, True)
        self.resize(900, 560)
        self.setAcceptDrops(True)
        lay = QVBoxLayout(self)
        h = QHBoxLayout()
        self.b_add, self.b_del, self.b_clr = QPushButton("Dodaj pliki…"), QPushButton("Usuń z listy"), QPushButton("Wyczyść listę")
        self.b_add.clicked.connect(self.pick)
        self.b_del.clicked.connect(self.remove)
        self.b_clr.clicked.connect(self.clear)
        for b in (self.b_add, self.b_del, self.b_clr):
            b.setAutoDefault(False)
            h.addWidget(b)
        h.addStretch()
        h.addWidget(QLabel("Zamień na:"))
        self.target = QComboBox()
        for k, n in self.TARGETS:
            self.target.addItem(n, k)
        self.target.setMinimumWidth(210)
        self.target.setCurrentIndex(max(0, self.target.findData(win.cfg.get("konw_na", "docx"))))
        self.target.currentIndexChanged.connect(self.options)
        h.addWidget(self.target)
        lay.addLayout(h)
        self.tab = QTableWidget(0, 2)
        self.tab.setHorizontalHeaderLabels(["Plik", "Stan"])
        self.tab.verticalHeader().hide()
        self.tab.setSelectionBehavior(QAbstractItemView.SelectRows)
        self.tab.setEditTriggers(QAbstractItemView.NoEditTriggers)
        self.tab.horizontalHeader().setSectionResizeMode(1, QHeaderView.Stretch)
        self.tab.setColumnWidth(0, 330)
        self.tab.setWordWrap(True)
        self.tab.cellDoubleClicked.connect(self.open_row)
        lay.addWidget(self.tab, 1)
        self.hint = QLabel()
        self.hint.setStyleSheet("color:#9aa4ae")
        self.hint.setWordWrap(True)
        lay.addWidget(self.hint)
        h = QHBoxLayout()
        self.merge = QCheckBox("Połącz w jeden PDF")
        self.force = QCheckBox("Rozpoznaj tekst od nowa")
        self.force.setToolTip("Zaznacz, gdy z PDF-a wychodzą krzaczki albo błędny tekst")
        self.dpi = QComboBox()
        for d, n in ((100, "Na ekran (100 dpi)"), (150, "Zwykła jakość (150 dpi)"), (300, "Do druku (300 dpi)")):
            self.dpi.addItem(n, d)
        self.dpi.setCurrentIndex(1)
        self.level = QComboBox()
        for k, n in (("mail", "Jak najmniejszy (do maila)"), ("norm", "Zwykły"), ("lekko", "Prawie bez straty jakości")):
            self.level.addItem(n, k)
        self.level.setCurrentIndex(1)
        for w in (self.merge, self.force, self.dpi, self.level):
            h.addWidget(w)
        h.addStretch()
        h.addWidget(QLabel("Zapisz:"))
        self.where = QComboBox()
        self.where.addItem("obok oryginału", "")
        if win.cfg.get("konw_folder"):
            self.where.addItem(win.cfg["konw_folder"], win.cfg["konw_folder"])
        self.where.addItem("Wybierz folder…", "?")
        self.where.setMinimumWidth(190)
        self.where.setMaximumWidth(320)
        self.where.activated.connect(self.pick_folder)
        h.addWidget(self.where)
        lay.addLayout(h)
        h = QHBoxLayout()
        self.b_open = QPushButton("Pokaż gotowe pliki")
        self.b_open.clicked.connect(self.open_folder)
        self.b_open.setAutoDefault(False)
        self.b_open.setEnabled(False)
        self.b_go = QPushButton("Konwertuj")
        self.b_go.setStyleSheet("QPushButton{background:#3b6ea5;color:#fff;font-size:15px;padding:9px 30px;border-radius:6px;"
                                "border:0} QPushButton:hover{background:#4a80bb} QPushButton:disabled{background:#3a4149;color:#7d8791}")
        self.b_go.clicked.connect(lambda: self.win.guard(self.go))
        h.addWidget(self.b_open)
        h.addStretch()
        h.addWidget(self.b_go)
        lay.addLayout(h)
        self.timer = QTimer(self, interval=200)
        self.timer.timeout.connect(self.poll)
        self.options()

    def options(self):
        t = self.target.currentData()
        self.hint.setText(self.HINTS[t])
        self.merge.setVisible(t == "pdf")
        self.force.setVisible(t in ("docx", "xlsx", "txt", "ocr"))
        self.dpi.setVisible(t in ("jpg", "png"))
        self.level.setVisible(t == "small")
        self.ui()

    def ui(self):
        busy = self.proc is not None
        for w in (self.b_add, self.b_del, self.b_clr, self.target, self.merge, self.force, self.dpi, self.level, self.where):
            w.setEnabled(not busy)
        self.b_go.setText("Przerwij" if busy else "Konwertuj")
        self.b_go.setEnabled(busy or bool(self.files))

    def pick(self):
        ps, _ = QFileDialog.getOpenFileNames(self, "Dodaj pliki", self.win.cfg.get("folder", ""),
                                             "Obsługiwane pliki (" + " ".join("*" + e for e in CONV_EXT) + ")")
        self.add(ps)

    def add(self, paths, stem=None, folder=None, pw=None):
        for p in paths:
            p = os.path.abspath(p)
            if not p.lower().endswith(CONV_EXT) or not os.path.isfile(p) or \
                    any(os.path.normcase(f["path"]) == os.path.normcase(p) for f in self.files):
                continue
            if p.lower().endswith(".pdf") and pw is None:
                try:
                    d = fitz.open(p, filetype="pdf")
                    ask = f"{os.path.basename(p)} ma hasło. Wpisz je:"
                    while d.needs_pass and not (pw and d.authenticate(pw)):
                        pw, ok = QInputDialog.getText(self, "Hasło", ask, QLineEdit.Password)
                        if not ok:
                            pw = False
                            break
                        ask = "Hasło nie pasuje. Spróbuj jeszcze raz:"
                    d.close()
                except Exception:
                    pw = None
                if pw is False:
                    pw = None
                    continue
            f = {"path": p, "pw": pw, "stem": stem or os.path.splitext(os.path.basename(p))[0],
                 "folder": folder or os.path.dirname(p), "res": []}
            pw = None
            self.files.append(f)
            r = self.tab.rowCount()
            self.tab.insertRow(r)
            it = QTableWidgetItem((stem + " (otwarty dokument)") if stem else os.path.basename(p))
            it.setToolTip(folder or p)
            self.tab.setItem(r, 0, it)
            self.tab.setItem(r, 1, QTableWidgetItem("Czeka"))
        self.ui()

    def remove(self):
        for r in sorted({i.row() for i in self.tab.selectedIndexes()}, reverse=True):
            self.tab.removeRow(r)
            del self.files[r]
        self.ui()

    def clear(self):
        self.tab.setRowCount(0)
        self.files.clear()
        self.b_open.setEnabled(False)
        self.ui()

    def pick_folder(self):
        if self.where.currentData() == "?":
            d = QFileDialog.getExistingDirectory(self, "Folder na gotowe pliki", self.win.cfg.get("folder", ""))
            if d:
                self.win.cfg["konw_folder"] = d
                self.where.insertItem(1, d, d)
            self.where.setCurrentIndex(1 if d else 0)

    def go(self):
        if self.proc is not None:
            self.stop()
            return
        t, w = self.target.currentData(), self.where.currentData()
        self.win.cfg["konw_na"] = t
        save_cfg(self.win.cfg)
        self.dir = tempfile.mkdtemp(prefix="edytorpdf_")
        for f in self.files:
            f["out"], f["res"] = w or f["folder"], []
        job = {"files": self.files, "target": t, "merge": t == "pdf" and self.merge.isChecked(),
               "force": self.force.isChecked(), "dpi": self.dpi.currentData(), "level": self.level.currentData(),
               "log": os.path.join(self.dir, "postep.txt")}
        jp = os.path.join(self.dir, "zlecenie.json")
        with open(jp, "w", encoding="utf-8") as h:
            json.dump(job, h, ensure_ascii=False)
        open(job["log"], "w").close()
        self.log, self.pos, self.ended, self.office, self.stopping = job["log"], 0, False, False, False
        cmd = [sys.executable] + ([] if getattr(sys, "frozen", False) else [os.path.abspath(__file__)]) + ["--konwertuj", jp]
        self.proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                     creationflags=0x08004000 if os.name == "nt" else 0)
        for r in range(len(self.files)):
            self.state(r, "Czeka")
        self.b_open.setEnabled(False)
        self.timer.start()
        self.ui()

    def state(self, r, text, color=None):
        it = self.tab.item(r, 1)
        it.setText(text)
        it.setToolTip(text)
        it.setForeground(QColor(color or "#e3e7eb"))

    def poll(self):
        alive = self.proc.poll() is None
        try:
            with open(self.log, "rb") as h:
                h.seek(self.pos)
                data = h.read()
        except OSError:
            data = b""
        cut = data.rfind(b"\n") + 1
        self.pos += cut
        for line in data[:cut].decode("utf-8").splitlines():
            m = json.loads(line)
            if "end" in m:
                self.ended = True
                continue
            r = m["i"]
            if "msg" in m:
                self.office = m["msg"] == "Otwieram w Office" or m["msg"] == "Dołączam"
                self.state(r, m["msg"] + (f"  ({round(m['p'] * 100)}%)" if m["p"] else "…"), "#8fbcf2")
            elif "wait" in m:
                self.state(r, "Dołączony, czeka na resztę")
            elif "done" in m:
                self.files[r]["res"] = m["done"]
                n = len(m["done"])
                s = "Gotowe: " + (os.path.basename(m["done"][0]) if n == 1 else f"{n} plików")
                self.state(r, s + (f". {m['note']}" if m["note"] else ""), "#7fd08a")
                self.tab.resizeRowToContents(r)
                if self.stopping:
                    self.kill()
                    return
            else:
                self.state(r, m["err"], "#ff9a8a")
                self.tab.resizeRowToContents(r)
                if "trace" in m:
                    try:
                        with open(os.path.join(CFG_DIR, "bledy.txt"), "a", encoding="utf-8") as h:
                            h.write(f"--- konwersja v{app_version()}\n{m['trace']}\n")
                    except OSError:
                        pass
        if not alive and not data[:cut]:
            if not self.ended:
                self.unfinished("Konwersja nagle się przerwała")
            self.finish()

    def unfinished(self, text):
        for r, f in enumerate(self.files):
            if not f["res"] and self.tab.item(r, 1).foreground().color() != QColor("#ff9a8a"):
                self.state(r, text, "#ff9a8a")

    def stop(self):
        if self.office and not self.stopping:       # ubity w połowie Office zostałby otwarty w tle
            self.stopping = True
            self.b_go.setEnabled(False)
            self.b_go.setText("Kończę bieżący plik…")
            QTimer.singleShot(60000, lambda: self.stopping and self.kill())
        else:
            self.kill()

    def kill(self):
        if self.proc is None:
            return
        self.proc.kill()
        self.proc.wait(10)
        self.unfinished("Przerwane")
        self.finish()

    def finish(self):
        self.timer.stop()
        self.proc, self.stopping = None, False
        import shutil
        shutil.rmtree(self.dir, ignore_errors=True)
        self.b_open.setEnabled(any(f["res"] for f in self.files))
        self.ui()
        QApplication.alert(self)

    def show_file(self, p):
        if os.name == "nt":
            subprocess.Popen(f'explorer /select,"{os.path.normpath(p)}"')

    def open_folder(self):
        p = next((f["res"][0] for f in self.files if f["res"]), None)
        if p:
            self.show_file(p)

    def open_row(self, r, c):
        res = self.files[r]["res"]
        if len(res) > 1:
            self.show_file(res[0])
        elif res and os.path.exists(res[0]) and os.name == "nt":
            os.startfile(res[0])

    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls() and self.proc is None:
            e.acceptProposedAction()

    def dropEvent(self, e):
        ps = [u.toLocalFile() for u in e.mimeData().urls() if u.isLocalFile()]
        QTimer.singleShot(0, lambda: self.add(ps))

    def reject(self):
        self.close()

    def closeEvent(self, e):
        if self.proc is not None:
            if not self.win.ask("Trwa konwersja. Przerwać ją?", "Przerwij", "Czekaj dalej"):
                e.ignore()
                return
            self.kill()
        for p in self.temp_src:
            try:
                os.remove(p)
            except OSError:
                pass
        self.win.conv = None
        e.accept()
        self.deleteLater()


# ---------------------------------------------------------------- okienka
class DataDialog(QDialog):
    def __init__(self, parent, rows):
        super().__init__(parent)
        self.setWindowTitle("Moje dane")
        self.resize(560, 420)
        lay = QVBoxLayout(self)
        t = QLabel("Wpisz raz, a potem wstawiaj jednym kliknięciem. Dane są zapisane tylko na tym komputerze.")
        t.setWordWrap(True)
        lay.addWidget(t)
        self.tab = QTableWidget(0, 2)
        self.tab.setHorizontalHeaderLabels(["Nazwa", "Treść"])
        self.tab.horizontalHeader().setSectionResizeMode(1, QHeaderView.Stretch)
        self.tab.setColumnWidth(0, 180)
        self.tab.verticalHeader().hide()
        lay.addWidget(self.tab)
        for r in rows:
            self.add(*r)
        h = QHBoxLayout()
        a, d = QPushButton("Dodaj wiersz"), QPushButton("Usuń wiersz")
        a.clicked.connect(lambda: self.add("", ""))
        d.clicked.connect(lambda: self.tab.currentRow() >= 0 and self.tab.removeRow(self.tab.currentRow()))
        h.addWidget(a)
        h.addWidget(d)
        h.addStretch()
        bb = QDialogButtonBox(QDialogButtonBox.Save | QDialogButtonBox.Cancel)
        bb.button(QDialogButtonBox.Save).setText("Zapisz")
        bb.button(QDialogButtonBox.Cancel).setText("Anuluj")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        h.addWidget(bb)
        lay.addLayout(h)

    def add(self, a, b):
        r = self.tab.rowCount()
        self.tab.insertRow(r)
        self.tab.setItem(r, 0, QTableWidgetItem(a))
        self.tab.setItem(r, 1, QTableWidgetItem(b))

    def rows(self):
        self.tab.setCurrentCell(-1, -1)
        out = [[self.tab.item(r, c).text().strip() for c in (0, 1)] for r in range(self.tab.rowCount())]
        return [[a or b, b] for a, b in out if a or b]


class DrawPad(QWidget):
    def __init__(self):
        super().__init__()
        self.setFixedSize(640, 240)
        self.strokes = []

    def paintEvent(self, e):
        p = QPainter(self)
        p.fillRect(self.rect(), Qt.white)
        p.setPen(QPen(QColor("#c9d2da"), 1, Qt.DashLine))
        p.drawLine(30, 180, 610, 180)
        self.draw(p)

    def draw(self, p):
        from PySide6.QtGui import QPainterPath
        p.setRenderHint(QPainter.Antialiasing)
        p.setPen(QPen(QColor("#10206e"), 3.2, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
        for s in self.strokes:
            path = QPainterPath(s[0])
            for a, b in zip(s, s[1:]):
                path.quadTo(a, (a + b) / 2)
            path.lineTo(s[-1] + QPointF(.1, .1))
            p.drawPath(path)

    def mousePressEvent(self, e):
        self.strokes.append([e.position()])
        self.update()

    def mouseMoveEvent(self, e):
        if self.strokes and e.buttons() & Qt.LeftButton:
            self.strokes[-1].append(e.position())
            self.update()

    def png(self):
        q = QImage(self.size() * 3, QImage.Format_ARGB32)
        q.fill(Qt.transparent)
        p = QPainter(q)
        p.scale(3, 3)
        self.draw(p)
        p.end()
        from PySide6.QtCore import QBuffer, QByteArray
        ba = QByteArray()
        b = QBuffer(ba)
        b.open(QBuffer.WriteOnly)
        q.save(b, "PNG")
        im = Image.open(io.BytesIO(bytes(ba)))
        im = im.crop(im.getchannel("A").getbbox())
        out = io.BytesIO()
        im.save(out, "PNG")
        return out.getvalue()


class DrawDialog(QDialog):
    def __init__(self, parent):
        super().__init__(parent)
        self.setWindowTitle("Narysuj podpis")
        lay = QVBoxLayout(self)
        lay.addWidget(QLabel("Podpisz się myszką, touchpadem albo palcem na ekranie dotykowym:"))
        self.pad = DrawPad()
        lay.addWidget(self.pad)
        h = QHBoxLayout()
        c, ok = QPushButton("Wyczyść"), QPushButton("Zapisz podpis")
        c.clicked.connect(lambda: (self.pad.strokes.clear(), self.pad.update()))
        ok.clicked.connect(lambda: self.pad.strokes and self.accept())
        h.addWidget(c)
        h.addStretch()
        h.addWidget(ok)
        lay.addLayout(h)


class TemplateDialog(QDialog):
    """Które wpisy mają być pustymi polami, a które zostają na stałe."""
    def __init__(self, parent, entries, name):
        super().__init__(parent)
        self.setWindowTitle("Zapisz jako szablon")
        self.resize(680, 480)
        self.entries = entries
        lay = QVBoxLayout(self)
        h = QHBoxLayout()
        h.addWidget(QLabel("Nazwa szablonu:"))
        self.name = QLineEdit(name)
        h.addWidget(self.name)
        lay.addLayout(h)
        t = QLabel("Każdy wpis stanie się polem w tym samym miejscu. Zaznacz „Zostaw”, jeśli treść ma być wpisana "
                   "na stałe, np. Twoje nazwisko. Data wstawiona przyciskiem będzie zawsze dzisiejsza.")
        t.setWordWrap(True)
        lay.addWidget(t)
        self.tab = QTableWidget(len(entries), 3)
        self.tab.setHorizontalHeaderLabels(["Zostaw", "Nazwa pola", "Teraz wpisane"])
        self.tab.verticalHeader().hide()
        self.tab.setColumnWidth(0, 70)
        self.tab.setColumnWidth(1, 220)
        self.tab.horizontalHeader().setSectionResizeMode(2, QHeaderView.Stretch)
        for r, (pg, it) in enumerate(entries):
            c = QTableWidgetItem()
            c.setFlags(Qt.ItemIsUserCheckable | Qt.ItemIsEnabled)
            keep = it["k"] == "img" or bool(it.get("auto"))
            c.setCheckState(Qt.Checked if keep else Qt.Unchecked)
            self.tab.setItem(r, 0, c)
            nm = it.get("name") or (it.get("auto", "")[5:] if it.get("auto", "").startswith("dane:") else "") or \
                ("Data" if it.get("auto") == "date" else
                 {"text": "Pole", "mark": "Zaznaczenie", "img": "Podpis"}[it["k"]] + f" {r + 1}")
            self.tab.setItem(r, 1, QTableWidgetItem(nm))
            v = it["text"].replace("\n", " ") if it["k"] == "text" else \
                ("obrazek" if it["k"] == "img" else "zaznaczone" if it["on"] else "puste")
            d = QTableWidgetItem(v)
            d.setFlags(Qt.ItemIsEnabled)
            self.tab.setItem(r, 2, d)
        lay.addWidget(self.tab)
        bb = QDialogButtonBox(QDialogButtonBox.Save | QDialogButtonBox.Cancel)
        bb.button(QDialogButtonBox.Save).setText("Zapisz szablon")
        bb.button(QDialogButtonBox.Cancel).setText("Anuluj")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        lay.addWidget(bb)

    def result_rows(self):
        self.tab.setCurrentCell(-1, -1)
        return [(self.tab.item(r, 0).checkState() == Qt.Checked, self.tab.item(r, 1).text().strip())
                for r in range(self.tab.rowCount())]


def make_template_pages(pages, choices):
    """choices: {id(element): (zostaw, nazwa)}"""
    out = []
    for items in pages:
        new = []
        for it in items:
            keep, name = choices.get(id(it), (True, it.get("name", "")))
            n = copy.deepcopy(it)
            n["name"] = name
            if n["k"] == "img" and not keep:
                continue
            if n["k"] == "text":
                if not n["field"]:
                    b = bbox(n)
                    asc = Fonts.get(n["font"], n["bold"])[2]
                    multi = "\n" in n["text"]
                    if n["comb"]:
                        n["maxlen"] = max(n["maxlen"], len(n["text"]))
                        n["w"] = n["maxlen"] * n["comb"]
                    else:
                        n["w"] = max(b.width() + 4, n["avail"] or 0, 0 if n["avail"] else 60)
                    n["h"], n["multi"] = b.height() + (2 if multi else 0), multi
                    n["base"] = asc * n["size"]
                    n["field"] = n["lock"] = True
                if not keep:
                    n["text"], n["auto"] = "", ""
            elif n["k"] == "mark":
                n["field"] = n["lock"] = True
                n["on"] = n["on"] and keep
            new.append(n)
        if not any(i.get("form") for i in new):
            new.sort(key=lambda i: (round((i["y"] + i["h"] / 2) / 9), i["x"]))
        out.append(new)
    return out


# ---------------------------------------------------------------- okno główne
class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.cfg = load_cfg()
        self.cfg.setdefault("dane", copy.deepcopy(DEFAULT_DATA))
        self.cfg.setdefault("ostatnie", [])
        self.style = {"font": "Arial", "size": 11.0, "bold": False, "color": "#000000", **self.cfg.get("styl", {})}
        self.doc, self.base, self.pages, self.images, self.enc = None, b"", [], {}, None
        self.undo_st, self.redo_st = [], []
        self.sel, self.tool, self.stamp, self.pending_img = None, "text", ("", ""), b""
        self.layout_mode = False
        self.src_path, self.src_sha, self.title, self.out_path = "", "", "", ""
        self.draft_path = self.tpl_name = ""
        self.conv = None
        self.saved_state = None
        self.setWindowTitle(APP_NAME)
        self.resize(1280, 860)
        self.setAcceptDrops(True)
        self.zoom_label = QLabel("100%")
        self.view = PdfView(self)
        self.build_ui()
        self.updater = UpdateChecker(self)
        self.updater.found.connect(self.update_found)
        self.updater.none.connect(lambda m: QMessageBox.information(self, APP_NAME, m))
        SPELL.on = self.cfg.get("pisownia", True)
        self.spell_names()
        self.written = set()
        self.signed = False
        g = self.cfg.get("okno")
        if g:
            from PySide6.QtCore import QByteArray
            self.restoreGeometry(QByteArray.fromBase64(g.encode()))
        self.refresh_ui()
        if self.cfg.get("auto_akt", True) and getattr(sys, "frozen", False) and "--test" not in sys.argv:
            QTimer.singleShot(2500, self.updater.check)

    # ----- budowa okna
    def act(self, text, fn, key=None, tip=None, checkable=False):
        a = QAction(text, self)
        a.triggered.connect(lambda *_: self.guard(fn))
        if key:
            a.setShortcut(QKeySequence(key))
        a.setToolTip((tip or text) + (f"  ({QKeySequence(key).toString(QKeySequence.NativeText)})" if key else ""))
        a.setCheckable(checkable)
        self.addAction(a)
        return a

    def guard(self, fn):
        try:
            fn()
        except ConvError as e:
            QMessageBox.information(self, APP_NAME, str(e))
        except Exception as e:
            self.log_error()
            QMessageBox.warning(self, APP_NAME, f"Coś poszło nie tak:\n{e}\n\nTwoja praca jest nadal otwarta.")

    def log_error(self):
        try:
            os.makedirs(CFG_DIR, exist_ok=True)
            with open(os.path.join(CFG_DIR, "bledy.txt"), "a", encoding="utf-8") as f:
                f.write(f"--- {datetime.datetime.now():%Y-%m-%d %H:%M} v{app_version()}\n{traceback.format_exc()}\n")
        except OSError:
            pass

    def menu_button(self, text, tip, fill):
        b = QToolButton()
        b.setText(text)
        b.setToolTip(tip)
        b.setPopupMode(QToolButton.InstantPopup)
        m = QMenu(b)
        m.setToolTipsVisible(True)
        m.aboutToShow.connect(lambda: (m.clear(), fill(m)))
        b.setMenu(m)
        return b

    def build_ui(self):
        tb = QToolBar("Główny")
        tb.setMovable(False)
        tb.setContextMenuPolicy(Qt.PreventContextMenu)
        self.addToolBar(tb)
        self.a_open = self.act("Otwórz", self.open_dialog, "Ctrl+O", "Otwórz PDF, zdjęcie druku albo wersję roboczą")
        self.a_save = self.act("Zapisz", self.save, "Ctrl+S", "Zapisz zmiany w otwartym pliku")
        self.a_saveas = self.act("Zapisz jako", lambda: self.save(True), "Ctrl+Shift+S", "Zapisz jako nowy plik")
        self.a_print = self.act("Drukuj", self.print_doc, "Ctrl+P")
        self.a_conv = self.act("Konwertuj", self.convert, "Ctrl+K", "Zamień PDF na Worda, Excela, zdjęcia i odwrotnie")
        tb.addActions([self.a_open, self.a_save, self.a_saveas, self.a_print, self.a_conv])
        tb.addSeparator()
        grp = QActionGroup(self)
        self.tools = {}
        for key, text, tip in (("text", "Tekst", "Kliknij w druk i pisz"),
                               ("v", "✓", "Kliknij w kratkę, żeby ją zaznaczyć ptaszkiem"),
                               ("x", "✗", "Kliknij w kratkę, żeby postawić krzyżyk"),
                               ("sel", "Zaznacz", "Zaznacz tekst z PDF-a: Ctrl+C kopiuje, Delete usuwa, dwuklik poprawia")):
            a = self.act(text, lambda k=key: self.set_tool(k), None, tip, True)
            grp.addAction(a)
            self.tools[key] = a
            tb.addAction(a)
        self.a_date = self.act("Data", lambda: self.set_stamp(today(), "date"), None,
                               "Wstaw dzisiejszą datę: kliknij, a potem wskaż miejsce")
        tb.addAction(self.a_date)
        self.b_sig = self.menu_button("Podpis", "Podpis albo pieczątka z obrazka", self.fill_sig)
        self.b_dat = self.menu_button("Moje dane", "Imię, nazwisko, adres i inne stałe wpisy", self.fill_data)
        tb.addWidget(self.b_sig)
        tb.addWidget(self.b_dat)
        tb.addSeparator()
        self.b_tpl = self.menu_button("Szablony", "Druki wypełniane często", self.fill_tpl)
        self.b_pg = self.menu_button("Strony", "Dołączanie, obracanie, usuwanie i kolejność stron", self.fill_pages)
        tb.addWidget(self.b_tpl)
        tb.addWidget(self.b_pg)
        tb.addSeparator()
        self.a_undo = self.act("↶", self.undo, "Ctrl+Z", "Cofnij")
        self.a_redo = self.act("↷", self.redo, "Ctrl+Y", "Ponów")
        tb.addActions([self.a_undo, self.a_redo])
        sp = QWidget()
        sp.setSizePolicy(sp.sizePolicy().Policy.Expanding, sp.sizePolicy().Policy.Preferred)
        tb.addWidget(sp)
        tb.addAction(self.act("−", lambda: self.view.set_zoom(self.view.zoom / 1.2), "Ctrl+-", "Pomniejsz"))
        tb.addWidget(self.zoom_label)
        tb.addAction(self.act("+", lambda: self.view.set_zoom(self.view.zoom * 1.2), "Ctrl++", "Powiększ"))
        tb.addAction(self.act("↔", self.view.fit_width, "Ctrl+0", "Dopasuj do szerokości okna"))
        tb.addWidget(self.menu_button("Więcej", "Wersja robocza, pomoc, aktualizacje", self.fill_more))
        self.act("Usuń", self.delete_sel)
        self.a_dup = self.act("Powiel", self.duplicate, "Ctrl+D")

        # pasek czcionki
        self.addToolBarBreak()
        self.pb = pb = QToolBar("Czcionka")
        pb.setMovable(False)
        pb.setContextMenuPolicy(Qt.PreventContextMenu)
        self.addToolBar(pb)
        self.c_font = QComboBox()
        self.c_font.addItems(list(Fonts.FILES))
        self.c_font.activated.connect(lambda: self.set_prop("font", self.c_font.currentText()))
        self.c_size = QDoubleSpinBox(minimum=4, maximum=120, singleStep=.5, decimals=1)
        self.c_size.valueChanged.connect(lambda v: self.set_prop("size", v))
        self.c_bold = QCheckBox("Pogrubienie")
        self.c_bold.clicked.connect(lambda v: self.set_prop("bold", v))
        self.c_color = QToolButton()
        self.c_color.setPopupMode(QToolButton.InstantPopup)
        m = QMenu(self.c_color)
        for n, c in (("Czarny", "#000000"), ("Granatowy", "#10206e"), ("Niebieski", "#1a4fd0"), ("Czerwony", "#c01818")):
            pm = QPixmap(16, 16)
            pm.fill(QColor(c))
            m.addAction(QIcon(pm), n, lambda c=c: self.set_prop("color", c))
        m.addAction("Inny…", self.pick_color)
        self.c_color.setMenu(m)
        self.c_comb = QCheckBox("Kratki")
        self.c_comb.setToolTip("Każdy znak w osobnej kratce, np. PESEL, data, numer konta")
        self.c_comb.clicked.connect(self.toggle_comb)
        self.c_pitch = QDoubleSpinBox(minimum=4, maximum=80, singleStep=.1, decimals=1, suffix=" pt")
        self.c_pitch.setToolTip("Szerokość jednej kratki")
        self.c_pitch.valueChanged.connect(lambda v: self.set_prop("comb", v))
        self.c_snap = QCheckBox("Wyrównuj do linii")
        self.c_snap.setToolTip("Tekst sam ustawia się na linii, kropkach albo w kratkach druku")
        self.c_snap.setChecked(self.cfg.get("snap", True))
        self.c_snap.clicked.connect(lambda v: self.cfg.update(snap=v))
        for w in (self.c_font, self.c_size, self.c_bold, self.c_color, self.c_comb, self.c_pitch, self.c_snap):
            w.setFocusPolicy(Qt.ClickFocus if w in (self.c_size, self.c_pitch) else Qt.NoFocus)
            pb.addWidget(w)
            g = QWidget()
            g.setFixedWidth(8)
            pb.addWidget(g)

        # środek
        self.thumbs = QListWidget()
        self.thumbs.setIconSize(QSize(110, 150))
        self.thumbs.setFixedWidth(158)
        self.thumbs.setSpacing(4)
        self.thumbs.setDragDropMode(QAbstractItemView.InternalMove)
        self.thumbs.setDefaultDropAction(Qt.MoveAction)
        self.thumbs.setSelectionMode(QAbstractItemView.SingleSelection)
        self.thumbs.setToolTip("Przeciągnij stronę, żeby zmienić kolejność. Prawy przycisk: obróć, usuń.")
        self.thumbs.itemClicked.connect(lambda i: self.view.goto_page(self.thumbs.row(i)))
        self.thumbs.model().rowsMoved.connect(lambda *_: QTimer.singleShot(0, self.thumbs_moved))
        self.thumbs.setContextMenuPolicy(Qt.CustomContextMenu)
        self.thumbs.customContextMenuRequested.connect(self.thumb_menu)
        work = QWidget()
        h = QHBoxLayout(work)
        h.setContentsMargins(0, 0, 0, 0)
        h.setSpacing(0)
        h.addWidget(self.thumbs)
        h.addWidget(self.view, 1)
        self.stack = QStackedWidget()
        self.start = QWidget()
        self.start_lay = QVBoxLayout(self.start)
        self.stack.addWidget(self.start)
        self.stack.addWidget(work)
        self.setCentralWidget(self.stack)
        self.hint = QLabel()
        self.hint.setContentsMargins(8, 0, 0, 0)
        self.statusBar().addWidget(self.hint, 1)
        self.page_label = QLabel()
        self.statusBar().addPermanentWidget(self.page_label)

    def build_start(self):
        lay = self.start_lay
        while lay.count():
            w = lay.takeAt(0).widget()
            if w:
                w.hide()
                w.deleteLater()
        lay.addStretch(2)

        def center(w):
            lay.addWidget(w, 0, Qt.AlignHCenter)
        t = QLabel("Wypełnij druk na komputerze")
        t.setStyleSheet("font-size:26px;font-weight:600")
        center(t)
        s = QLabel("Otwórz PDF albo zdjęcie druku, kliknij w puste miejsce i pisz.\nMożesz też przeciągnąć plik na to okno.")
        s.setAlignment(Qt.AlignCenter)
        s.setStyleSheet("color:#9aa4ae;margin:6px")
        center(s)
        b = QPushButton("Otwórz plik")
        b.setStyleSheet("QPushButton{background:#3b6ea5;color:#fff;font-size:16px;padding:11px 34px;border-radius:6px;"
                        "border:0;margin:8px} QPushButton:hover{background:#4a80bb}")
        b.clicked.connect(self.a_open.trigger)
        center(b)
        b = QPushButton("Konwertuj pliki")
        b.setStyleSheet("QPushButton{background:#2f363d;font-size:14px;padding:9px 26px;border-radius:6px;border:0}"
                        "QPushButton:hover{background:#3a424b}")
        b.setToolTip("PDF na Worda, Excela, zdjęcia i odwrotnie, także ze skanów")
        b.clicked.connect(self.a_conv.trigger)
        center(b)
        link = ("QPushButton{border:0;color:#8fbcf2;padding:4px;text-align:center;background:transparent}"
                "QPushButton:hover{text-decoration:underline}")
        for head, rows in (("Szablony", [(n, p, self.use_template) for n, p in self.templates()][:8]),
                           ("Ostatnio otwierane", [(os.path.basename(p), p, self.open_path)
                                                   for p in self.cfg["ostatnie"] if os.path.exists(p)][:6])):
            if rows:
                hl = QLabel(head)
                hl.setStyleSheet("color:#9aa4ae;margin-top:16px")
                center(hl)
                for n, p, fn in rows:
                    w = QPushButton(n.replace("&", "&&"))
                    w.setStyleSheet(link)
                    w.setCursor(Qt.PointingHandCursor)
                    w.clicked.connect(lambda _=0, p=p, fn=fn: self.guard(lambda: fn(p)))
                    if head == "Szablony":
                        center(w)
                        continue
                    w.setToolTip(p)
                    x = QPushButton("✕")
                    x.setToolTip("Usuń z listy (plik zostaje na dysku)")
                    x.setCursor(Qt.PointingHandCursor)
                    x.setFixedWidth(26)
                    x.setStyleSheet("QPushButton{border:0;color:#7d8791;background:transparent;padding:4px}"
                                    "QPushButton:hover{color:#ff9a8a}")
                    x.clicked.connect(lambda _=0, p=p: self.guard(lambda: self.forget_recent(p)))
                    row = QWidget()
                    rl = QHBoxLayout(row)
                    rl.setContentsMargins(26, 0, 0, 0)       # nazwa zostaje na środku mimo krzyżyka
                    rl.setSpacing(0)
                    rl.addWidget(w)
                    rl.addWidget(x)
                    center(row)
                if head != "Szablony":
                    c = QPushButton("Wyczyść historię")
                    c.setStyleSheet(link.replace("#8fbcf2", "#9aa4ae") + "QPushButton{margin-top:8px}")
                    c.setCursor(Qt.PointingHandCursor)
                    c.clicked.connect(lambda: self.guard(self.clear_history))
                    center(c)
        lay.addStretch(3)

    def forget_recent(self, p):
        self.cfg["ostatnie"] = [q for q in self.cfg["ostatnie"] if q != p]
        save_cfg(self.cfg)
        QTimer.singleShot(0, self.refresh_start)

    def refresh_start(self):
        if not self.doc:
            self.build_start()

    def clear_history(self):
        """Lista ostatnich plików, a na życzenie także zapamiętane wpisy i kopie oryginałów."""
        n, k = len(mem_files()), len(self.originals())
        b = QMessageBox(QMessageBox.Question, APP_NAME, "Co wyczyścić? Twoje pliki PDF zostaną na dysku.", parent=self)
        only = b.addButton("Tylko lista", QMessageBox.AcceptRole)
        every = b.addButton("Lista, wpisy i kopie", QMessageBox.DestructiveRole) if n or k else None
        b.addButton("Anuluj", QMessageBox.RejectRole)
        if every:
            b.setInformativeText(f"„Lista, wpisy i kopie” usunie też zapamiętane wpisy ({n}) i kopie oryginałów ({k}). "
                                 "Zapisane wcześniej wpisy zostaną na stałe w PDF-ach, a nadpisanych plików nie da się już przywrócić.")
        b.setDefaultButton(only)
        b.exec()
        if b.clickedButton() is None or b.clickedButton() not in (only, every):
            return
        self.cfg["ostatnie"] = []
        left = 0
        if b.clickedButton() is every:
            self.cfg.pop("folder", None)
            for p in mem_files() + [q[0] for q in self.originals()]:
                try:
                    os.remove(p)
                except OSError:
                    left += 1
        save_cfg(self.cfg)
        QTimer.singleShot(0, self.refresh_start)
        self.statusBar().showMessage(f"Nie udało się usunąć plików: {left}. Spróbuj po ponownym uruchomieniu programu."
                                     if left else "Wyczyszczono.", 6000)

    def set_recent(self, on):
        self.cfg["historia"] = on
        if not on:
            self.cfg["ostatnie"] = []
        save_cfg(self.cfg)
        QTimer.singleShot(0, self.refresh_start)

    def refresh_ui(self):
        on = self.doc is not None
        for w in (self.a_save, self.a_saveas, self.a_print, self.a_date, self.b_sig, self.b_dat, self.b_pg, *self.tools.values()):
            w.setEnabled(on)
        self.pb.setVisible(on)
        self.a_undo.setEnabled(on and bool(self.undo_st))
        self.a_redo.setEnabled(on and bool(self.redo_st))
        if not on:
            self.build_start()
        self.stack.setCurrentIndex(1 if on else 0)
        self.setWindowTitle(f"{self.title}{' *' if self.dirty() else ''} – {APP_NAME}" if on else f"{APP_NAME} {app_version()}")
        self.sync_props()
        self.update_hint()

    def update_hint(self):
        if not self.doc:
            t = ""
        elif self.layout_mode:
            t = "Poprawianie układu: przesuwaj i rozciągaj pola. Potem zapisz szablon jeszcze raz (Szablony)."
        elif self.tool == "img":
            t = "Kliknij miejsce, w którym ma być podpis. Esc anuluje."
        elif self.tool == "stamp":
            t = f"Kliknij miejsce, w którym ma być „{self.stamp[0][:40]}”. Esc anuluje."
        elif self.tool == "sel":
            ts = self.view.tsel
            t = ("Przeciągnij po tekście, żeby go zaznaczyć. Dwuklik poprawia tekst. Na skanie zaznacz prostokąt." if not ts else
                 "Ctrl+C kopiuje, Delete usuwa z pliku." if ts["runs"] else
                 "Ctrl+C rozpoznaje i kopiuje tekst z tego miejsca, Delete czyści je na biało.")
        elif self.tool in ("v", "x"):
            t = "Klikaj w kratki do zaznaczenia. Żeby wrócić do pisania, wybierz Tekst albo naciśnij Esc."
        elif any(i["field"] and not i.get("ro") for p in self.pages for i in p):
            t = "Kliknij niebieskie pole i pisz. Tab przechodzi do następnego. Możesz też pisać poza polami."
        else:
            t = "Kliknij w puste miejsce i pisz. Enter kończy, Shift+Enter robi nowy wiersz. Wpis można przeciągnąć."
        self.hint.setText(t)

    def page_changed(self, i):
        if self.doc:
            self.page_label.setText(f"Strona {i + 1} z {len(self.pages)}")
            if self.thumbs.currentRow() != i:
                self.thumbs.setCurrentRow(i)

    # ----- cofanie
    def snap(self):
        return self.base, json.dumps(self.pages)

    def push(self, before):
        if before is not None and before != self.snap():
            self.undo_st.append(before)
            del self.undo_st[:-200]
            seen, total = set(), 0          # duże dokumenty: cofanie nie może zająć całej pamięci
            for n in range(len(self.undo_st) - 1, -1, -1):
                q = self.undo_st[n][0]
                if id(q) not in seen:
                    seen.add(id(q))
                    total += len(q)
                    if total > 400e6 and len(seen) > 2:
                        del self.undo_st[:n + 1]
                        break
            self.redo_st.clear()
        self.view.viewport().update()
        self.refresh_ui()

    def restore(self, st):
        base, pages = st
        changed = base != self.base
        self.pages = json.loads(pages)
        self.sel = None
        if changed:
            self.base = base
            self.doc = fitz.open(stream=base, filetype="pdf")
            sb, z = self.view.verticalScrollBar(), (self.view.zoom, self.view.fit)
            at = sb.value()
            self.reload_pages()
            if not z[1]:
                self.view.set_zoom(z[0])
            sb.setValue(at)
        self.view.set_tsel(0)
        self.view.viewport().update()
        self.refresh_ui()

    def undo(self):
        self.view.commit()
        if self.undo_st:
            self.redo_st.append(self.snap())
            self.restore(self.undo_st.pop())

    def redo(self):
        self.view.commit()
        if self.redo_st:
            self.undo_st.append(self.snap())
            self.restore(self.redo_st.pop())

    def dirty(self):
        return self.doc is not None and self.saved_state != self.snap()

    # ----- elementy
    def page_of(self, it):
        return next((n for n, p in enumerate(self.pages) if any(i is it for i in p)), 0)

    def select(self, it):
        self.sel = it
        self.sync_props()
        self.view.viewport().update()

    def activate(self, page, it):
        """Kliknięcie w pole formularza lub szablonu."""
        if it["k"] == "mark":
            b = self.snap()
            on = not it["on"] or bool(it["group"])
            if it["group"]:
                for p in self.pages:
                    for o in p:
                        if o["k"] == "mark" and o["group"] == it["group"]:
                            o["on"] = False
            it["on"] = on
            self.select(it)
            self.push(b)
        elif it["k"] == "text" and it["choices"]:
            self.select(it)
            m = QMenu(self)
            for c in it["choices"]:
                m.addAction((c or "(puste)").replace("&", "&&"), lambda c=c: self.set_text(it, c))
            r = bbox(it)
            m.exec(self.view.viewport().mapToGlobal(
                self.view.mapFromScene(self.view.items_p[page].pos() + r.bottomLeft())))
        elif it["k"] == "text":
            self.view.start_edit(page, it)
        else:
            self.select(it)

    def set_text(self, it, text):
        b = self.snap()
        it["text"] = text
        self.push(b)

    def next_field(self, step):
        cur = self.view.edit_item or self.sel
        fl = [(n, i) for n, p in enumerate(self.pages) for i in p
              if i["field"] and i["k"] != "img" and not i.get("ro")]
        self.view.commit()
        if not fl:
            return
        k = next((n for n, (_, i) in enumerate(fl) if i is cur), None)
        k = (0 if step > 0 else -1) if k is None else (k + step) % len(fl)
        page, it = fl[k]
        r = bbox(it)
        r.translate(self.view.items_p[page].pos())
        self.view.ensureVisible(r, 60, 80)
        if it["k"] == "text" and not it["choices"]:
            self.view.start_edit(page, it, True)
        else:
            self.select(it)
            self.view.setFocus()
            self.hint.setText("Spacja zaznacza lub rozwija listę, Tab przechodzi dalej.")

    def delete_sel(self):
        it = self.sel
        if it is None or self.view.edit_item:
            return
        b = self.snap()
        if self.view.movable(it):
            p = self.pages[self.page_of(it)]
            p[:] = [i for i in p if i is not it]
            self.select(None)
        elif it["k"] == "text":
            it["text"] = ""
        elif it["k"] == "mark":
            it["on"] = False
        self.push(b)

    def duplicate(self):
        self.view.commit()
        it = self.sel
        if it is not None and self.view.movable(it):
            b = self.snap()
            n = copy.deepcopy(it)
            n["y"] += max(14, bbox(it).height() + 3)
            self.pages[self.page_of(it)].append(n)
            self.select(n)
            self.push(b)

    # ----- tekst, który jest w PDF
    def allowed(self, perm, what):
        if self.enc and self.enc["perms"] != -1 and not self.enc["perms"] & perm:
            QMessageBox.information(self, APP_NAME, f"Autor tego dokumentu zablokował {what}.")
            return False
        return True

    def change_page(self, i, fn):
        """Zmienia treść jednej strony, bez przeskakiwania widoku."""
        doc = fitz.open(stream=self.base, filetype="pdf")
        fn(doc[i])
        self.base = doc.tobytes(garbage=1, deflate=True)
        self.doc = self.thumb_doc = fitz.open(stream=self.base, filetype="pdf")
        self.view.items_p[i].pm = None
        self.view.rasters.pop(i, None)
        self.view.texts.pop(i, None)
        self.view.set_tsel(0)
        self.thumb_q = [i] + [k for k in self.thumb_q if k != i]
        QTimer.singleShot(0, self.next_thumb)

    def copy_text(self):
        t = self.view.tsel
        if not t or not self.allowed(fitz.PDF_PERM_COPY, "kopiowanie"):
            return
        s = runs_text(t["runs"]) if t["runs"] else self.read_area(t["page"], t["area"])
        if s:
            QApplication.clipboard().setText(s)
            self.statusBar().showMessage("Skopiowano: " + s.replace("\n", " ")[:80] +
                                         ("" if t["runs"] else "   (ze skanu, sprawdź z oryginałem)"), 6000)
        else:
            self.statusBar().showMessage("W tym miejscu nie znalazłem tekstu.", 6000)

    def read_area(self, i, q):
        """Tekst z fragmentu skanu. OCR działa w osobnym procesie, więc nie zagraża otwartemu dokumentowi."""
        self.statusBar().showMessage("Rozpoznaję tekst…")
        QApplication.setOverrideCursor(Qt.WaitCursor)
        QApplication.processEvents()
        try:
            with tempfile.TemporaryDirectory() as td:
                d = fitz.open(stream=self.base, filetype="pdf")
                d.select([i])
                p = os.path.join(td, "s.pdf")
                d.save(p)
                job = {"files": [{"path": p, "pw": None, "stem": "s", "out": td}], "target": "fragment", "merge": False,
                       "rect": [q.left(), q.top(), q.right(), q.bottom()], "log": os.path.join(td, "log")}
                jp = os.path.join(td, "j.json")
                with open(jp, "w", encoding="utf-8") as h:
                    json.dump(job, h)
                subprocess.run([sys.executable] + ([] if getattr(sys, "frozen", False) else [os.path.abspath(__file__)]) +
                               ["--konwertuj", jp], timeout=120, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL, creationflags=0x08000000 if os.name == "nt" else 0)
                with open(job["log"], encoding="utf-8") as h:
                    log = [json.loads(x) for x in h]
        except subprocess.TimeoutExpired:
            raise ConvError("Rozpoznawanie trwało zbyt długo.")
        finally:
            QApplication.restoreOverrideCursor()
        for m in log:
            if "err" in m:
                raise ConvError(m["err"])
        return next((m["note"] for m in log if "done" in m), "").strip()

    def delete_text(self):
        t = self.view.tsel
        if not t or not self.allowed(fitz.PDF_PERM_MODIFY, "zmiany"):
            return
        b = self.snap()
        if t["runs"]:
            self.change_page(t["page"], lambda p: wipe_text(p, t["runs"]))
        else:
            q = t["area"]
            self.change_page(t["page"], lambda p: wipe_area(p, (q.left(), q.top(), q.right(), q.bottom())))
        self.push(b)
        self.statusBar().showMessage("Usunięto. Ctrl+Z cofa.", 5000)

    def edit_text(self, i, ln, chars):
        """Istniejący tekst zamienia na wpis, który można poprawić i przesunąć."""
        if not self.allowed(fitz.PDF_PERM_MODIFY, "zmiany"):
            return
        cs = [c for c in chars]
        while cs and not cs[0]["c"].strip():
            cs.pop(0)
        while cs and not cs[-1]["c"].strip():
            cs.pop()
        if not cs:
            return
        if cs[0]["st"]["hidden"]:
            QMessageBox.information(self, APP_NAME, "To jest skan, więc litery są obrazkiem. Zaznacz ten fragment, naciśnij "
                                    "Delete, a potem wpisz nowy tekst.")
            return
        if not ln["hor"]:
            QMessageBox.information(self, APP_NAME, "Pionowego lub ukośnego tekstu nie da się tu poprawić. Można go usunąć.")
            return
        b, st = self.snap(), cs[0]["st"]
        self.change_page(i, lambda p: wipe_text(p, [(ln, cs)]))
        size = round(st["size"] * 10) / 10
        it = new_text(cs[0]["o"][0], 0, "".join(c["c"] for c in cs).translate(PLAIN), font=st["font"], size=size,
                      bold=st["bold"], color=st["color"])
        it["y"] = cs[0]["o"][1] - Fonts.get(it["font"], it["bold"])[2] * size
        it["was"] = it["text"]
        self.pages[i].append(it)
        self.view.start_edit(i, it, before=b)

    def paste_at(self, page, lp):
        self.set_stamp(QApplication.clipboard().text().strip().replace("\r\n", "\n"), "")
        if self.tool == "stamp":
            self.view.place(page, lp)

    # ----- pasek czcionki
    def use_snap(self):
        return self.c_snap.isChecked()

    def sync_props(self):
        it = self.sel if self.sel is not None and self.sel["k"] == "text" else None
        s = it or self.style
        ws = (self.c_font, self.c_size, self.c_bold, self.c_comb, self.c_pitch)
        for w in ws:
            w.blockSignals(True)
        self.c_font.setCurrentText(s["font"])
        self.c_size.setValue(s["size"])
        self.c_bold.setChecked(s["bold"])
        self.c_comb.setEnabled(it is not None)
        self.c_comb.setChecked(bool(it and it["comb"]))
        self.c_pitch.setEnabled(bool(it and it["comb"]))
        if it and it["comb"]:
            self.c_pitch.setValue(it["comb"])
        for w in ws:
            w.blockSignals(False)
        c = self.sel["color"] if self.sel is not None and "color" in self.sel else self.style["color"]
        pm = QPixmap(16, 16)
        pm.fill(QColor(c))
        self.c_color.setIcon(QIcon(pm))
        self.c_color.setText("Kolor")
        self.c_color.setToolButtonStyle(Qt.ToolButtonTextBesideIcon)

    def set_prop(self, key, v):
        it = self.sel
        if it is not None and key in it:
            b = None if self.view.edit_item else self.snap()
            if it["k"] == "text" and key in ("size", "font", "bold") and not it["field"]:
                old = it["y"] + Fonts.get(it["font"], it["bold"])[2] * it["size"]      # linia bazowa zostaje
                it[key] = v
                it["y"] = old - Fonts.get(it["font"], it["bold"])[2] * it["size"]
            else:
                it[key] = v
            self.view.place_editor()
            if b:
                self.push(b)
        if key != "comb" and (it is None or it["k"] == "text" and not it["field"] or key == "color"):
            self.style[key] = v
        self.view.viewport().update()
        self.sync_props()

    def pick_color(self):
        c = QColorDialog.getColor(QColor(self.style["color"]), self, "Kolor")
        if c.isValid():
            self.set_prop("color", c.name())

    def toggle_comb(self, on):
        it = self.sel
        if it is None or it["k"] != "text":
            return
        editing = self.view.edit_item
        b = None if editing else self.snap()
        it["comb"] = (it["w"] / it["maxlen"] if it["w"] and it["maxlen"] else 14.2) if on else 0
        if not on and not it["field"]:
            it["maxlen"] = 0
        self.view.place_editor()
        if b:
            self.push(b)
        self.sync_props()
        self.view.viewport().update()

    def set_tool(self, t):
        self.view.commit()
        self.view.set_tsel(0)
        self.tool = t
        for k, a in self.tools.items():
            a.setChecked(k == t)
        if t not in self.tools:
            grp = self.tools["text"].actionGroup()
            grp.setExclusive(False)
            for a in self.tools.values():
                a.setChecked(False)
            grp.setExclusive(True)
        self.update_hint()

    def set_stamp(self, text, auto):
        ed = self.view.edit_item
        if ed is not None:              # w trakcie pisania wstawia od razu w to pole
            empty = not ed["text"]
            self.view.ed.insertPlainText(text)
            if empty:
                ed["auto"] = auto
            self.view.ed.setFocus()
            return
        s = self.sel
        if s is not None and s["field"] and s["k"] == "text":
            b = self.snap()
            s["text"], s["auto"] = text[:s["maxlen"]] if s["maxlen"] else text, auto
            self.push(b)
            return
        self.set_tool("stamp")
        self.stamp = (text, auto)
        self.update_hint()

    # ----- menu
    def fill_data(self, m):
        rows = [r for r in self.cfg["dane"] if r[1]]
        for a, v in rows:
            m.addAction(f"{a}:  {v}".replace("&", "&&"), lambda a=a, v=v: self.set_stamp(v, "dane:" + a))
        if rows:
            m.addSeparator()
        m.addAction("Zmień moje dane…" if rows else "Wpisz moje dane…", self.edit_data)

    def edit_data(self):
        self.view.commit()
        d = DataDialog(self, self.cfg["dane"])
        if d.exec():
            self.cfg["dane"] = d.rows()
            self.spell_names()
            save_cfg(self.cfg)

    def signatures(self):
        if not os.path.isdir(SIG_DIR):
            return []
        return [os.path.join(SIG_DIR, f) for f in sorted(os.listdir(SIG_DIR)) if f.endswith(".png")]

    def fill_sig(self, m):
        for p in self.signatures():
            m.addAction(QIcon(p), os.path.basename(p)[:-4].replace("&", "&&"), lambda p=p: self.use_sig(p))
        m.addSeparator()
        m.addAction("Dodaj ze zdjęcia lub skanu…", lambda: self.guard(self.add_sig_file))
        m.addAction("Narysuj podpis…", lambda: self.guard(self.add_sig_draw))
        if self.signatures():
            s = m.addMenu("Usuń zapisany")
            for p in self.signatures():
                s.addAction(QIcon(p), os.path.basename(p)[:-4].replace("&", "&&"), lambda p=p: self.del_sig(p))

    def use_sig(self, p):
        with open(p, "rb") as f:
            self.pending_img = f.read()
        self.set_tool("img")
        self.select(None)

    def store_sig(self, data):
        name, ok = QInputDialog.getText(self, "Podpis", "Nazwa (np. Podpis, Pieczątka):", text="Podpis")
        if not ok:
            return
        os.makedirs(SIG_DIR, exist_ok=True)
        name, n = safe_name(name), 2
        p = os.path.join(SIG_DIR, name + ".png")
        while os.path.exists(p):
            p = os.path.join(SIG_DIR, f"{name} {n}.png")
            n += 1
        write_file(p, data)
        self.use_sig(p)

    def add_sig_file(self):
        self.view.commit()
        p, _ = QFileDialog.getOpenFileName(self, "Zdjęcie podpisu na białej kartce", "",
                                           "Obrazy (*.jpg *.jpeg *.png *.bmp *.webp *.tif *.tiff)")
        if p:
            self.store_sig(clean_signature(p))

    def add_sig_draw(self):
        self.view.commit()
        d = DrawDialog(self)
        if d.exec():
            self.store_sig(d.pad.png())

    def del_sig(self, p):
        if self.ask(f"Usunąć zapisany podpis „{os.path.basename(p)[:-4]}”?", "Usuń"):
            os.remove(p)

    def ask(self, text, yes, no="Anuluj"):
        b = QMessageBox(QMessageBox.Question, APP_NAME, text, parent=self)
        y = b.addButton(yes, QMessageBox.AcceptRole)
        b.addButton(no, QMessageBox.RejectRole)
        b.exec()
        return b.clickedButton() is y

    def templates(self):
        if not os.path.isdir(TPL_DIR):
            return []
        return [(f[:-len(DRAFT_EXT)], os.path.join(TPL_DIR, f)) for f in sorted(os.listdir(TPL_DIR), key=str.lower)
                if f.endswith(DRAFT_EXT)]

    def fill_tpl(self, m):
        ts = self.templates()
        for n, p in ts:
            m.addAction(n.replace("&", "&&"), lambda p=p: self.guard(lambda: self.use_template(p)))
        if ts:
            m.addSeparator()
        a = m.addAction("Zapisz ten druk jako szablon…", lambda: self.guard(self.save_template))
        a.setEnabled(self.doc is not None)
        a = m.addAction("Popraw układ pól")
        a.setCheckable(True)
        a.setChecked(self.layout_mode)
        a.setEnabled(self.doc is not None and any(i["field"] and not i.get("form") for p in self.pages for i in p))
        a.triggered.connect(self.set_layout_mode)
        if ts:
            s = m.addMenu("Usuń szablon")
            for n, p in ts:
                s.addAction(n.replace("&", "&&"), lambda n=n, p=p: self.del_template(n, p))

    def set_layout_mode(self, on):
        self.view.commit()
        self.layout_mode = on
        self.select(None)
        self.update_hint()

    def del_template(self, n, p):
        if self.ask(f"Usunąć szablon „{n}”? Zapisane wcześniej PDF-y zostaną.", "Usuń"):
            os.remove(p)
            if not self.doc:
                self.build_start()

    def save_template(self):
        self.view.commit()
        if self.enc:
            QMessageBox.information(self, APP_NAME, "Z dokumentu z hasłem lub blokadą autora nie robię szablonu, "
                                    "bo jego kopia leżałaby na dysku bez zabezpieczenia.")
            return
        ent = [(n, i) for n, p in enumerate(self.pages) for i in p if not i.get("ro")]
        if not ent:
            QMessageBox.information(self, APP_NAME, "Najpierw wypełnij druk choć raz, np. przykładowymi danymi. "
                                    "Miejsca wpisów staną się polami szablonu.")
            return
        d = TemplateDialog(self, ent, self.tpl_name or os.path.splitext(self.title)[0])
        if not d.exec():
            return
        ch = {id(i): r for (_, i), r in zip(ent, d.result_rows())}
        pages = make_template_pages(self.pages, ch)
        name = safe_name(d.name.text())
        path = os.path.join(TPL_DIR, name + DRAFT_EXT)
        if os.path.exists(path) and not self.ask(f"Szablon „{name}” już istnieje. Zastąpić go?", "Zastąp"):
            return
        os.makedirs(TPL_DIR, exist_ok=True)
        write_file(path, pack(self.base, pages, self.images, {"title": name, "src": self.src_sha, "tpl": True}))
        self.tpl_name = name
        self.layout_mode = False
        self.update_hint()
        self.statusBar().showMessage(f"Szablon „{name}” zapisany. Znajdziesz go w menu Szablony.", 6000)

    def use_template(self, path):
        if not self.may_close():
            return
        base, d = unpack(path)
        self.fresh(d["pages"])
        self.set_document(base, d["pages"], d["images"], d["title"], "", d.get("src", ""))
        self.tpl_name = d["title"]
        self.next_field(1)

    def fresh(self, pages):
        mine = dict(self.cfg["dane"])
        for p in pages:
            for i in p:
                a = i.get("auto", "")
                if a == "date":
                    t = today()
                    i["text"] = re.sub(r"\D", "", t) if i["comb"] and "." not in i["text"] and i["text"] else t
                elif a.startswith("dane:") and mine.get(a[5:]):
                    i["text"] = mine[a[5:]]

    def fill_pages(self, m):
        i = self.view.current_page()
        n = len(self.pages)
        g = lambda f: (lambda: self.guard(f))
        m.addAction("Dołącz PDF lub zdjęcie na końcu…", g(self.append_file))
        m.addSeparator()
        m.addAction(f"Obróć stronę {i + 1} w prawo", g(lambda: self.rotate(i, 90)))
        m.addAction(f"Obróć stronę {i + 1} w lewo", g(lambda: self.rotate(i, -90)))
        m.addAction(f"Obróć stronę {i + 1} do góry nogami", g(lambda: self.rotate(i, 180)))
        m.addSeparator()
        a = m.addAction(f"Przesuń stronę {i + 1} wyżej", g(lambda: self.move_page(i, i - 1)))
        a.setEnabled(i > 0)
        a = m.addAction(f"Przesuń stronę {i + 1} niżej", g(lambda: self.move_page(i, i + 1)))
        a.setEnabled(i < n - 1)
        a = m.addAction(f"Usuń stronę {i + 1}", g(lambda: self.delete_page(i)))
        a.setEnabled(n > 1)
        m.addSeparator()
        m.addAction(f"Zapisz tylko stronę {i + 1} jako PDF…", g(lambda: self.extract_page(i)))

    def thumb_menu(self, pos):
        it = self.thumbs.itemAt(pos)
        if it:
            self.view.goto_page(self.thumbs.row(it))
            m = QMenu(self)
            self.fill_pages(m)
            m.exec(self.thumbs.viewport().mapToGlobal(pos))

    def fill_more(self, m):
        a = m.addAction("Zapisz wersję roboczą…", lambda: self.guard(self.save_draft))
        a.setToolTip("Do dokończenia później: wpisy nadal będzie można zmieniać")
        a.setEnabled(self.doc is not None)
        a = m.addAction("Zamknij dokument", self.close_doc)
        a.setEnabled(self.doc is not None)
        a = m.addAction("Sprawdzaj pisownię")
        a.setCheckable(True)
        a.setChecked(SPELL.on)
        a.toggled.connect(self.set_spell)
        m.addAction("Moje słowa w słowniku…", lambda: self.guard(self.edit_words))
        m.addSeparator()
        if self.originals():
            o = m.addMenu("Oryginały sprzed nadpisania")
            for p, name, day in self.originals()[:20]:
                o.addAction(f"{name}  ({day})".replace("&", "&&"), lambda p=p, name=name: self.guard(lambda: self.take_original(p, name)))
            o.addSeparator()
            o.addAction("Usuń wszystkie kopie…", self.drop_originals)
        a = m.addAction("Pamiętaj wpisy zapisanych PDF-ów")
        a.setToolTip("Wtedy zapisany PDF można otworzyć i dalej poprawiać. Wpisy są tylko na tym komputerze.")
        a.setCheckable(True)
        a.setChecked(self.cfg.get("pamietaj", True))
        a.toggled.connect(lambda v: (self.cfg.update(pamietaj=v), save_cfg(self.cfg)))
        if mem_files():
            m.addAction("Usuń zapamiętane wpisy…", self.forget_entries)
        m.addSeparator()
        a = m.addAction("Pamiętaj ostatnio otwierane")
        a.setCheckable(True)
        a.setChecked(self.cfg.get("historia", True))
        a.toggled.connect(self.set_recent)
        if self.cfg["ostatnie"] or mem_files() or self.originals():
            m.addAction("Wyczyść historię…", lambda: self.guard(self.clear_history))
        m.addSeparator()
        m.addAction("Jak tego używać", self.show_help)
        m.addAction("Sprawdź aktualizacje…", lambda: self.updater.check(True))
        a = m.addAction("Sprawdzaj aktualizacje przy starcie")
        a.setCheckable(True)
        a.setChecked(self.cfg.get("auto_akt", True))
        a.toggled.connect(lambda v: (self.cfg.update(auto_akt=v), save_cfg(self.cfg)))
        m.addAction("O programie", lambda: QMessageBox.about(
            self, APP_NAME, f"<b>{APP_NAME} {app_version()}</b><br><br>Wypełnianie druków PDF i konwersja plików.<br>"
            "Działa bez internetu, dokumenty nie opuszczają komputera.<br><br>"
            "Korzysta z PyMuPDF (AGPL), Qt (LGPL), Tesseract, pdf2docx, OpenCV, openpyxl, Pillow "
            "i słownika SJP.PL."))

    def show_help(self):
        QMessageBox.information(self, "Jak tego używać", (
            "<b>Pisanie.</b> Kliknij w puste miejsce i pisz. Tekst sam siada na linii, kropkach albo w kratkach. "
            "Enter kończy, Shift+Enter robi nowy wiersz.<br><br>"
            "<b>Poprawianie.</b> Kliknij wpis, żeby go zmienić. Przeciągnij, żeby przesunąć. Niebieski kwadracik w rogu "
            "zmienia wielkość. Strzałki przesuwają dokładnie, Delete usuwa.<br><br>"
            "<b>Niebieskie pola.</b> Tab przechodzi do następnego, spacja zaznacza kratkę.<br><br>"
            "<b>Kratki.</b> Jeśli program sam ich nie wyczuje, zaznacz „Kratki” i ustaw szerokość.<br><br>"
            "<b>Szablon.</b> Wypełnij druk raz i wybierz Szablony → Zapisz ten druk jako szablon.<br><br>"
            "<b>Konwertuj.</b> Dodaj pliki, wybierz format i kliknij raz. Skany są rozpoznawane automatycznie, ale liczby "
            "zawsze porównaj z oryginałem.<br><br>"
            "<b>Zaznacz.</b> Przeciągnij po tekście z PDF-a: Ctrl+C kopiuje, Delete usuwa z pliku, dwuklik poprawia. "
            "Na skanie zaznacz prostokąt.<br><br>"
            "<b>Pisownia.</b> Czerwone podkreślenie to możliwy błąd. Prawy przycisk pokazuje podpowiedzi.<br><br>"
            "<b>Zapis.</b> „Zapisz” zapisuje w otwartym pliku, „Zapisz jako” tworzy nowy. Przed pierwszym nadpisaniem kopia "
            "oryginału trafia do Więcej → Oryginały sprzed nadpisania. Na tym komputerze zapisany plik możesz otworzyć i "
            "dalej zmieniać wpisy. Na inny komputer przenieś wersję roboczą (Więcej)."))

    # ----- konwerter
    def convert(self, paths=()):
        self.view.commit()
        if self.conv is None:
            self.conv = ConvertDialog(self)
            if self.doc and not paths:
                p = os.path.join(tempfile.gettempdir(), f"edytorpdf_{secrets.token_hex(6)}.pdf")
                write_file(p, export_pdf(self.base, self.pages, self.images, self.enc))
                self.conv.temp_src.append(p)
                self.conv.add([p], os.path.splitext(self.title)[0],
                              os.path.dirname(self.src_path) if self.src_path else self.cfg.get("folder") or
                              os.path.expanduser("~"), self.enc["pw"] if self.enc else None)
        if paths:
            self.conv.add(paths)
        self.conv.show()
        self.conv.raise_()
        self.conv.activateWindow()

    # ----- otwieranie
    def open_dialog(self):
        self.view.commit()
        p, _ = QFileDialog.getOpenFileName(self, "Otwórz", self.cfg.get("folder", ""), OPEN_FILTER)
        if p:
            self.open_path(p)

    def read_any(self, path):
        """PDF lub obraz → (baza, elementy, zabezpieczenie, ostrzeżenia, skrót) albo None."""
        if path.lower().endswith(IMG_EXT):
            data = image_to_pdf(path)
        else:
            with open(path, "rb") as f:
                data = f.read()
        sha, pw, ask = hashlib.sha1(data).hexdigest(), None, "Ten dokument ma hasło. Wpisz je:"
        while True:
            try:
                base, pages, enc, warn = import_pdf(data, pw)
                for p in pages:
                    for i in p:
                        i["form"] = True
                return base, pages, enc, warn, sha
            except NeedPassword:
                pw, ok = QInputDialog.getText(self, "Hasło", ask, QLineEdit.Password)
                if not ok:
                    return None
                ask = "Hasło nie pasuje. Spróbuj jeszcze raz:"

    def open_path(self, path):
        if not self.may_close():
            return
        try:
            if path.lower().endswith(".pdf"):
                with open(path, "rb") as h:
                    mem = mem_path(h.read())
                if os.path.exists(mem):
                    try:
                        base, d = unpack(mem)
                    except Exception:
                        base = None
                    if base:
                        self.set_document(base, d["pages"], d["images"], os.path.basename(path), d.get("src_path", ""),
                                          d.get("src", ""))
                        self.out_path, self.mem_key = path, mem
                        self.disk_sha = os.path.basename(mem)[:40]
                        self.remember(path)
                        self.statusBar().showMessage("To Twój zapisany druk: wpisy można dalej poprawiać. "
                                                     "Ctrl+S zapisze zmiany w tym samym pliku.", 10000)
                        return
            if path.lower().endswith(DRAFT_EXT):
                base, d = unpack(path)
                self.set_document(base, d["pages"], d["images"], d["title"], path, d.get("src", ""))
                self.draft_path = path
                self.remember(path)
                return
            r = self.read_any(path)
        except Refused as e:
            QMessageBox.information(self, APP_NAME, str(e))
            return
        except Exception as e:
            self.log_error()
            QMessageBox.warning(self, APP_NAME, f"Nie udało się otworzyć pliku:\n{os.path.basename(path)}\n\n{e}")
            return
        if not r:
            return
        base, pages, enc, warn, sha = r
        self.remember(path)
        for n, p in self.templates():
            try:
                if not enc and template_meta(p).get("src") == sha:
                    if self.ask(f"Masz szablon „{n}” do tego druku. Użyć go?", "Użyj szablonu", "Otwórz pusty druk"):
                        self.saved_state = self.snap() if self.doc else None
                        self.use_template(p)
                        self.src_path = path
                        return
                    break
            except Exception:
                continue
        self.set_document(base, pages, {}, os.path.basename(path), path, sha, enc)
        if path.lower().endswith(".pdf"):
            self.out_path, self.disk_sha = path, sha
        self.signed = any("podpis elektroniczny" in x for x in warn)
        if warn:
            QMessageBox.information(self, APP_NAME, "\n\n".join(warn))

    def remember(self, path):
        path = os.path.abspath(path)
        self.cfg["folder"] = os.path.dirname(path)
        if self.cfg.get("historia", True):
            self.cfg["ostatnie"] = [path] + [p for p in self.cfg["ostatnie"] if p != path][:9]
        save_cfg(self.cfg)

    def set_document(self, base, pages, images, title, path, sha, enc=None):
        self.view.edit_item = None
        self.view.ed.hide()
        self.base, self.pages, self.images, self.enc = base, pages, dict(images), enc
        self.view.imgs = {}
        self.doc = fitz.open(stream=base, filetype="pdf")
        self.title, self.src_path, self.src_sha = title, path, sha
        self.out_path, self.draft_path, self.tpl_name, self.mem_key = "", "", "", ""
        self.disk_sha, self.signed = "", False
        self.sel, self.layout_mode, self.undo_st, self.redo_st = None, False, [], []
        self.saved_state = self.snap()
        self.view.fit = True
        self.set_tool("text")
        self.stack.setCurrentIndex(1)
        self.reload_pages()
        self.refresh_ui()
        self.view.verticalScrollBar().setValue(self.view.verticalScrollBar().minimum())
        self.page_changed(0)
        self.view.setFocus()

    def reload_pages(self):
        self.view.rebuild()
        self.thumbs.blockSignals(True)
        self.thumbs.clear()
        for i in range(self.doc.page_count):
            it = QListWidgetItem(str(i + 1))
            it.setData(Qt.UserRole, i)
            it.setTextAlignment(Qt.AlignCenter)
            it.setSizeHint(QSize(138, 164))
            self.thumbs.addItem(it)
        self.thumbs.blockSignals(False)
        self.thumb_q = list(range(self.doc.page_count))
        self.thumb_doc = self.doc
        QTimer.singleShot(0, self.next_thumb)

    def next_thumb(self):
        if not self.doc or self.thumb_doc is not self.doc or not self.thumb_q:
            return
        i = self.thumb_q.pop(0)
        r = self.doc[i].rect
        s = min(220 / r.width, 300 / r.height)
        px = self.doc[i].get_pixmap(matrix=fitz.Matrix(s, s), alpha=False)
        it = self.thumbs.item(i)
        if it:
            pm = QPixmap.fromImage(QImage(px.samples, px.width, px.height, px.stride, QImage.Format_RGB888))
            ic = QIcon(pm)
            ic.addPixmap(pm, QIcon.Selected)
            it.setIcon(ic)
        QTimer.singleShot(0, self.next_thumb)

    def close_doc(self):
        if self.may_close():
            self.doc, self.pages, self.sel = None, [], None
            self.thumbs.clear()
            self.view.sc.clear()
            self.view.items_p = []
            self.refresh_ui()

    def may_close(self):
        self.view.commit()
        if not self.dirty():
            return True
        b = QMessageBox(QMessageBox.Question, APP_NAME, "Masz niezapisane wpisy. Co z nimi zrobić?", parent=self)
        s = b.addButton("Zapisz", QMessageBox.AcceptRole)
        d = b.addButton("Nie zapisuj", QMessageBox.DestructiveRole)
        b.addButton("Wróć do druku", QMessageBox.RejectRole)
        b.exec()
        if b.clickedButton() is s:
            self.guard(self.save)
            return not self.dirty()
        return b.clickedButton() is d

    # ----- strony
    def page_op(self, fn, goto=None):
        self.view.commit()
        if self.enc and self.enc["perms"] != -1 and \
                not self.enc["perms"] & (fitz.PDF_PERM_MODIFY | fitz.PDF_PERM_ASSEMBLE):
            QMessageBox.information(self, APP_NAME, "Autor tego dokumentu zablokował zmiany stron. Wypełniać go można.")
            self.reload_pages()
            return
        b = self.snap()
        doc = fitz.open(stream=self.base, filetype="pdf")
        pages = json.loads(json.dumps(self.pages))
        pages = fn(doc, pages) or pages
        self.base = doc.tobytes(garbage=1, deflate=True)
        self.doc = fitz.open(stream=self.base, filetype="pdf")
        self.pages, self.sel = pages, None
        self.reload_pages()
        self.push(b)
        if goto is not None:
            self.view.goto_page(goto)

    def thumbs_moved(self):
        order = [self.thumbs.item(i).data(Qt.UserRole) for i in range(self.thumbs.count())]
        if sorted(order) == list(range(len(self.pages))) and order != sorted(order):
            self.guard(lambda: self.reorder(order, self.thumbs.currentRow()))

    def reorder(self, order, goto=None):
        def f(doc, pages):
            doc.select(order)
            return [pages[i] for i in order]
        self.page_op(f, goto)

    def move_page(self, i, j):
        o = list(range(len(self.pages)))
        o.insert(j, o.pop(i))
        self.reorder(o, j)

    def rotate(self, i, deg):
        def f(doc, pages):
            page = doc[i]
            draw_items(page, pages[i], self.images)
            pages[i] = []
            page.set_rotation(deg % 360)
            page.remove_rotation()
        self.view.commit()
        filled = any((t["k"] != "text" or t["text"]) for t in self.pages[i]) or any(t["field"] for t in self.pages[i])
        if filled and not self.ask("Na tej stronie są już wpisy lub pola. Po obróceniu zostaną na stałe w stronie i nie "
                                   "będzie można ich zmieniać (chyba że cofniesz obrót). Obrócić?", "Obróć"):
            return
        self.page_op(f, i)

    def delete_page(self, i):
        self.reorder([k for k in range(len(self.pages)) if k != i], min(i, len(self.pages) - 2))

    def append_file(self):
        self.view.commit()
        ps, _ = QFileDialog.getOpenFileNames(self, "Dołącz na końcu", self.cfg.get("folder", ""),
                                             "PDF i zdjęcia (*.pdf *.jpg *.jpeg *.png *.bmp *.tif *.tiff *.webp)")
        self.append_paths(ps)

    def append_paths(self, paths):
        new = []
        for p in paths:
            try:
                r = self.read_any(p)
            except Refused as e:
                QMessageBox.information(self, APP_NAME, f"{os.path.basename(p)}:\n{e}")
                continue
            if r and r[2]:
                QMessageBox.information(self, APP_NAME, f"{os.path.basename(p)} ma hasło lub blokadę autora, "
                                        "więc go nie dołączam: w połączonym pliku zniknęłoby to zabezpieczenie.")
            elif r:
                new.append(r)
        if not new:
            return
        at = len(self.pages)

        def f(doc, pages):
            for k, (base, pg, _, _, _) in enumerate(new):
                doc.insert_pdf(fitz.open(stream=base, filetype="pdf"))
                for p in pg:
                    for i in p:
                        if i["k"] == "mark" and i["group"]:
                            i["group"] += f"#{at}-{k}"
                pages += pg
            return pages
        self.page_op(f, at)

    def extract_page(self, i):
        self.view.commit()
        name = f"{os.path.splitext(self.title)[0]}_strona_{i + 1}.pdf"
        p, _ = QFileDialog.getSaveFileName(self, "Zapisz stronę", os.path.join(self.cfg.get("folder", ""), name), "PDF (*.pdf)")
        if p and not self.is_source(p):
            doc = fitz.open(stream=self.base, filetype="pdf")
            doc.select([i])
            write_file(p, export_pdf(doc.tobytes(garbage=3), [self.pages[i]], self.images, self.enc))
            self.statusBar().showMessage(f"Zapisano: {p}", 6000)

    # ----- zapis i druk
    def is_source(self, p):
        if self.src_path and os.path.normcase(os.path.abspath(p)) == os.path.normcase(os.path.abspath(self.src_path)):
            QMessageBox.information(self, APP_NAME, "To jest oryginalny plik. Podaj inną nazwę, żeby pusty druk "
                                    "został nietknięty.")
            return True
        return False

    def save(self, ask=False):
        if not self.doc:
            return
        self.view.commit()
        path = self.out_path
        norm = lambda q: os.path.normcase(os.path.abspath(q))
        if ask or not path or self.signed and self.src_path and norm(path) == norm(self.src_path):
            folder = os.path.dirname(path or self.src_path) or self.cfg.get("folder", "")
            stem = re.sub(r"_wypełniony(_\d+)?$", "", os.path.splitext(self.title)[0])
            sug, n = os.path.join(folder, f"{stem}_wypełniony.pdf"), 2
            while os.path.exists(sug):
                sug = os.path.join(folder, f"{stem}_wypełniony_{n}.pdf")
                n += 1
            path, _ = QFileDialog.getSaveFileName(self, "Zapisz jako", sug, "PDF (*.pdf)")
            if not path:
                return
            if not path.lower().endswith(".pdf"):
                path += ".pdf"
                if os.path.exists(path) and not self.ask(f"Plik „{os.path.basename(path)}” już istnieje. Zastąpić go?", "Zastąp"):
                    return
            if self.signed and self.src_path and norm(path) == norm(self.src_path):
                QMessageBox.information(self, APP_NAME, "Oryginał ma podpis elektroniczny, który po zmianach przestałby być "
                                        "ważny. Podaj inną nazwę.")
                return
        same = bool(self.out_path) and norm(path) == norm(self.out_path)
        first = False
        try:
            if os.path.exists(path):
                if same and self.disk_sha:
                    with open(path, "rb") as f:
                        if hashlib.sha1(f.read()).hexdigest() != self.disk_sha and not self.ask(
                                "Ten plik zmienił się od otwarcia, np. zapisał go inny program. Nadpisać go?", "Nadpisz"):
                            return
                n = len(self.originals())
                self.keep_original(path)
                first = len(self.originals()) > n
            data = export_pdf(self.base, self.pages, self.images, self.enc)
            write_file(path, data)
        except PermissionError:
            QMessageBox.warning(self, APP_NAME, "Nie mogę zapisać tego pliku. Pewnie jest otwarty w innym programie albo "
                                "tylko do odczytu. Zamknij go tam lub użyj „Zapisz jako”.")
            return
        self.out_path = path
        self.disk_sha = hashlib.sha1(data).hexdigest()
        self.written.add(self.disk_sha)
        self.title = os.path.basename(path)
        self.saved_state = self.snap()
        self.keep_entries(data, same)
        self.remember(path)
        self.refresh_ui()
        extra = "  Zachowuje zabezpieczenie oryginału." if self.enc else ""
        if first:
            extra += "  Poprzednia wersja: Więcej → Oryginały sprzed nadpisania."
        self.statusBar().showMessage(f"Zapisano: {path}{extra}", 10000)

    def keep_entries(self, data, same):
        """Zapamiętuje wpisy na tym komputerze, żeby zapisany PDF dało się dalej poprawiać. W PDF-ie nic nie ukrywa."""
        if self.enc or not self.cfg.get("pamietaj", True):
            return
        try:
            os.makedirs(MEM_DIR, exist_ok=True)
            p = mem_path(data)
            write_file(p, pack(self.base, self.pages, self.images,
                               {"title": self.title, "src": self.src_sha, "src_path": self.src_path}))
            if same and self.mem_key and self.mem_key != p and os.path.exists(self.mem_key):
                os.remove(self.mem_key)
            self.mem_key = p
            mem_trim()
        except OSError:
            self.log_error()

    # ----- pisownia
    def set_spell(self, on):
        SPELL.on = on
        self.cfg["pisownia"] = on
        save_cfg(self.cfg)
        self.view.ed.marks.rehighlight()
        self.view.viewport().update()

    def edit_words(self):
        t, ok = QInputDialog.getMultiLineText(self, "Moje słowa", "Słowa, których program nie podkreśla (jedno w wierszu):",
                                              "\n".join(sorted(SPELL.own, key=str.lower)))
        if ok:
            SPELL.store({w.strip() for w in t.splitlines()})
            self.view.viewport().update()

    def spell_names(self):
        """Słowa z „Moje dane” są z założenia poprawne."""
        SPELL.extra = {w for r in self.cfg["dane"] for w in Speller.WORD.findall(r[1])}
        SPELL.cache.clear()

    # ----- kopie oryginałów
    def originals(self):
        out = []
        try:
            for f in os.listdir(ORIG_DIR):
                p = os.path.join(ORIG_DIR, f)
                m = re.fullmatch(r"[0-9a-f]{40} (.+)", f)
                if m:
                    out.append((os.path.getmtime(p), p, m.group(1)))
        except OSError:
            pass
        return [(p, n, datetime.datetime.fromtimestamp(t).strftime("%d.%m.%Y %H:%M")) for t, p, n in sorted(out, reverse=True)]

    def keep_original(self, path):
        """Przed pierwszym nadpisaniem odkłada kopię pliku. Bez udanej kopii nie nadpisuje."""
        with open(path, "rb") as f:
            data = f.read()
        if os.path.exists(mem_path(data)) or hashlib.sha1(data).hexdigest() in self.written:
            return              # to już nasz zapis, a nie oryginał
        os.makedirs(ORIG_DIR, exist_ok=True)
        sha = hashlib.sha1(data).hexdigest()
        if not any(f.startswith(sha) for f in os.listdir(ORIG_DIR)):
            write_file(os.path.join(ORIG_DIR, f"{sha} {os.path.basename(path)[-120:]}"), data)
        for p, _, _ in self.originals()[200:]:
            os.remove(p)

    def take_original(self, p, name):
        stem, ext = os.path.splitext(name)
        d, _ = QFileDialog.getSaveFileName(self, "Zapisz oryginał jako",
                                           os.path.join(self.cfg.get("folder", ""), f"{stem}_oryginał{ext}"), "PDF (*.pdf)")
        if d:
            if self.doc and self.out_path and os.path.normcase(os.path.abspath(d)) == os.path.normcase(os.path.abspath(self.out_path)):
                QMessageBox.information(self, APP_NAME, "Ten plik masz teraz otwarty. Podaj inną nazwę.")
                return
            with open(p, "rb") as f:
                write_file(d, f.read())
            self.statusBar().showMessage(f"Zapisano oryginał: {d}", 8000)

    def drop_originals(self):
        if self.ask("Usunąć wszystkie kopie oryginałów? Nadpisanych plików nie da się już potem przywrócić.", "Usuń"):
            for p, _, _ in self.originals():
                try:
                    os.remove(p)
                except OSError:
                    pass

    def forget_entries(self):
        n = len(mem_files())
        if self.ask(f"Usunąć zapamiętane wpisy ({n})? Zapisane PDF-y zostaną, ale ich wpisów nie da się już przesuwać ani "
                    "zmieniać jako pól.", "Usuń"):
            for p in mem_files():
                try:
                    os.remove(p)
                except OSError:
                    pass

    def save_draft(self):
        self.view.commit()
        if self.enc:
            QMessageBox.information(self, APP_NAME, "Dokumentu z hasłem lub blokadą autora nie zapisuję roboczo, "
                                    "bo jego kopia byłaby bez zabezpieczenia.")
            return
        sug = self.draft_path or os.path.join(self.cfg.get("folder", ""), os.path.splitext(self.title)[0] + DRAFT_EXT)
        p, _ = QFileDialog.getSaveFileName(self, "Zapisz wersję roboczą", sug, f"Wersja robocza (*{DRAFT_EXT})")
        if p:
            p = p if p.lower().endswith(DRAFT_EXT) else p + DRAFT_EXT
            write_file(p, pack(self.base, self.pages, self.images, {"title": self.title, "src": self.src_sha}))
            self.draft_path = p
            self.saved_state = self.snap()
            self.remember(p)
            self.refresh_ui()
            self.statusBar().showMessage(f"Zapisano wersję roboczą: {p}", 8000)

    def print_doc(self):
        if not self.doc:
            return
        self.view.commit()
        if self.enc and self.enc["perms"] != -1 and not self.enc["perms"] & fitz.PDF_PERM_PRINT:
            QMessageBox.information(self, APP_NAME, "Autor tego dokumentu zablokował drukowanie.")
            return
        from PySide6.QtPrintSupport import QPrinter, QPrintDialog
        pr = QPrinter(QPrinter.HighResolution)
        pr.setPageSize(QPageSize(QPageSize.A4))
        pr.setDocName(self.title)
        d = QPrintDialog(pr, self)
        d.setMinMax(1, len(self.pages))
        d.setOption(QPrintDialog.PrintPageRange)
        if d.exec():
            a, b = (pr.fromPage(), pr.toPage()) if pr.printRange() == QPrinter.PageRange and pr.fromPage() else \
                (1, len(self.pages))
            self.print_to(pr, range(a - 1, min(b, len(self.pages))))

    def print_to(self, pr, nums):
        from PySide6.QtPrintSupport import QPrinter
        doc = fitz.open(stream=export_pdf(self.base, self.pages, self.images), filetype="pdf")
        dpi = min(300, max(150, pr.resolution()))
        QApplication.setOverrideCursor(Qt.WaitCursor)
        p = QPainter()
        try:
            for k, i in enumerate(nums):
                r = doc[i].rect
                pr.setPageOrientation(QPageLayout.Landscape if r.width > r.height else QPageLayout.Portrait)
                pr.setFullPage(True)
                if k == 0:
                    if not p.begin(pr):
                        raise RuntimeError("Drukarka nie odpowiada.")
                else:
                    pr.newPage()
                px = doc[i].get_pixmap(dpi=dpi, alpha=False)
                im = QImage(px.samples, px.width, px.height, px.stride, QImage.Format_RGB888)
                area, u = pr.paperRect(QPrinter.DevicePixel), pr.resolution() / 72
                s = min(1, area.width() / (r.width * u), area.height() / (r.height * u))      # 1:1, chyba że za duże
                w, h = r.width * u * s, r.height * u * s
                p.drawImage(QRectF((area.width() - w) / 2, (area.height() - h) / 2, w, h), im)
        finally:
            if p.isActive():
                p.end()
            QApplication.restoreOverrideCursor()

    # ----- okno
    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls():
            e.acceptProposedAction()

    def dropEvent(self, e):
        ps = [u.toLocalFile() for u in e.mimeData().urls() if u.isLocalFile()]
        if ps and all(p.lower().endswith(tuple(OFFICE)) for p in ps):
            QTimer.singleShot(0, lambda: self.guard(lambda: self.convert(ps)))
            return
        ps = [p for p in ps if p.lower().endswith((".pdf", DRAFT_EXT) + IMG_EXT)]
        if not ps:
            return

        def go():
            if self.doc and not ps[0].lower().endswith(DRAFT_EXT):
                b = QMessageBox(QMessageBox.Question, APP_NAME, "Co zrobić z tym plikiem?", parent=self)
                o = b.addButton("Otwórz", QMessageBox.AcceptRole)
                a = b.addButton("Dołącz na końcu", QMessageBox.ActionRole)
                b.addButton("Anuluj", QMessageBox.RejectRole)
                b.exec()
                if b.clickedButton() is a:
                    self.append_paths([p for p in ps if not p.lower().endswith(DRAFT_EXT)])
                if b.clickedButton() is not o:
                    return
            self.open_path(ps[0])
        QTimer.singleShot(0, lambda: self.guard(go))

    def update_found(self, info):
        b = QMessageBox(QMessageBox.Information, "Nowa wersja",
                        f"Dostępna jest nowa wersja:\n{info.get('name', '')}\n\nMasz wersję {app_version()}.", parent=self)
        go = b.addButton("Aktualizuj teraz", QMessageBox.AcceptRole)
        b.addButton("Później", QMessageBox.RejectRole)
        b.exec()
        if b.clickedButton() is go and (self.conv is None or self.conv.close()) and self.may_close():
            self.saved_state = self.snap() if self.doc else None
            download_and_install(self, info)

    def closeEvent(self, e):
        if self.conv is not None and not self.conv.close() or not self.may_close():
            e.ignore()
            return
        self.cfg["okno"] = bytes(self.saveGeometry().toBase64()).decode()
        self.cfg["styl"] = self.style
        save_cfg(self.cfg)
        e.accept()


# ---------------------------------------------------------------- wygląd i start
def dark_palette():
    p = QPalette()
    text = QColor("#e3e7eb")
    for role, c in ((QPalette.Window, "#23272d"), (QPalette.Base, "#1e2227"), (QPalette.AlternateBase, "#262b31"),
                    (QPalette.ToolTipBase, "#2f353c"), (QPalette.Button, "#2c3238"), (QPalette.BrightText, "#ff6b6b"),
                    (QPalette.Highlight, "#3b6ea5"), (QPalette.HighlightedText, "#ffffff"), (QPalette.Link, "#6fa8ff"),
                    (QPalette.PlaceholderText, "#7d8791")):
        p.setColor(role, QColor(c))
    for role in (QPalette.WindowText, QPalette.ToolTipText, QPalette.Text, QPalette.ButtonText):
        p.setColor(role, text)
    for role in (QPalette.WindowText, QPalette.Text, QPalette.ButtonText):
        p.setColor(QPalette.Disabled, role, QColor("#6b737b"))
    return p


QSS = """
QToolBar{border:0;padding:4px;spacing:2px;background:#23272d}
QToolBar QToolButton{padding:6px 7px;border-radius:5px;border:0}
QToolBar QToolButton:hover{background:#343b43}
QToolBar QToolButton:checked{background:#3b6ea5;color:#fff}
QToolBar QToolButton::menu-indicator{subcontrol-position:right center;width:9px;left:-3px}
QToolBar QToolButton[popupMode="2"]{padding-right:18px}
QListWidget{border:0;background:#1e2227}
QListWidget::item{border-radius:5px;padding:3px}
QListWidget::item:selected{background:#34536f}
QStatusBar{color:#9aa4ae}
"""


def check_style():
    """Wyraźne kratki wyboru na ciemnym tle."""
    css = ("QCheckBox::indicator,QTableWidget::indicator{width:14px;height:14px;border:1px solid #8b96a1;"
           "border-radius:3px;background:#1e2227}"
           "QCheckBox::indicator:disabled{border-color:#4a525a}"
           "QCheckBox::indicator:checked,QTableWidget::indicator:checked{background:#3b6ea5;border-color:#6fa0d6%s}")
    try:
        os.makedirs(CFG_DIR, exist_ok=True)
        path = os.path.join(CFG_DIR, "ptaszek.png")
        pm = QPixmap(28, 28)
        pm.fill(Qt.transparent)
        p = QPainter(pm)
        p.setRenderHint(QPainter.Antialiasing)
        p.setPen(QPen(QColor("#ffffff"), 4, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
        p.drawPolyline([QPointF(6, 15), QPointF(12, 21), QPointF(22, 8)])
        p.end()
        pm.save(path, "PNG")
        return css % (';image:url("' + path.replace("\\", "/") + '")')
    except OSError:
        return css % ""


def test_convert():
    """Skan z tabelą → Word, Excel, tekst, PDF z tekstem – w osobnym procesie, tak jak w programie."""
    ff, res, td = Fonts.path("Arial", 0), {}, tempfile.mkdtemp()
    d = fitz.open()
    p = d.new_page()
    p.insert_text((60, 80), "Protokół przekazania urządzeń", fontsize=16, fontname="A", fontfile=ff)
    for y in (120, 150, 180):
        p.draw_line((60, y), (460, y))
    for x in (60, 260, 460):
        p.draw_line((x, 120), (x, 180))
    for x, y, s in ((66, 140, "Pompa zasilająca"), (266, 140, "1 250,75"), (66, 170, "Łożysko główne"), (266, 170, "384")):
        p.insert_text((x, y), s, fontsize=12, fontname="A", fontfile=ff)
    scan = os.path.join(td, "skan próba.png")
    p.get_pixmap(dpi=200).save(scan)
    pd = os.path.join(td, "skan próba.pdf")
    write_file(pd, image_to_pdf(scan))
    for t in ("docx", "xlsx", "txt", "ocr", "pdf", "small", "fragment"):
        job = {"files": [{"path": pd if t == "fragment" else scan, "pw": None, "stem": "wynik", "out": td}], "target": t, "merge": False,
               "force": False, "dpi": 150, "level": "mail", "log": os.path.join(td, t + ".log"), "rect": [50, 120, 255, 185]}
        jp = os.path.join(td, t + ".json")
        with open(jp, "w", encoding="utf-8") as h:
            json.dump(job, h)
        subprocess.run([sys.executable] + ([] if getattr(sys, "frozen", False) else [os.path.abspath(__file__)]) +
                       ["--konwertuj", jp], timeout=100)
        with open(job["log"], encoding="utf-8") as h:
            log = [json.loads(x) for x in h]
        if t == "fragment":
            res[t] = any(x.get("note") == "Pompa zasilająca\nŁożysko główne" for x in log) or str(log[-2:])
            continue
        done = next((x["done"][0] for x in log if "done" in x), None)
        if not done:
            res[t] = next((x.get("trace") or x["err"] for x in log if "err" in x), "brak wyniku")
            continue
        if t == "docx":
            import docx
            w = docx.Document(done)
            s = " ".join(x.text for x in w.paragraphs) + " ".join(c.text for tb in w.tables for r in tb.rows for c in r.cells)
            res[t] = ("Łożysko" in s and "Protokół" in s) or s
        elif t == "xlsx":
            import openpyxl
            v = [c for r in openpyxl.load_workbook(done).active.iter_rows(values_only=True) for c in r]
            res[t] = (1250.75 in v and 384 in v and "Łożysko główne" in v) or str(v)
        elif t == "txt":
            with open(done, encoding="utf-8-sig") as h:
                s = h.read()
            res[t] = "Pompa zasilająca" in s or s
        elif t == "ocr":
            s = fitz.open(done)[0].get_text()
            res[t] = "Protokół" in s or s
        else:
            res[t] = True
    if os.name == "nt":
        try:
            import pythoncom, win32com.client
            res["pywin32"] = True
        except Exception as e:
            res["pywin32"] = str(e)
    return res


def self_test(win, out):
    """Sprawdzenie po zbudowaniu na GitHubie: polskie litery, formularz, druk na linii, zapis."""
    d = fitz.open()
    p = d.new_page()
    p.draw_line((100, 200), (400, 200))
    w = fitz.Widget()
    w.field_name, w.field_type, w.rect = "imie", fitz.PDF_WIDGET_TYPE_TEXT, fitz.Rect(100, 300, 300, 320)
    p.add_widget(w)
    base, pages, enc, warn = import_pdf(d.tobytes())
    win.set_document(base, pages, {}, "test.pdf", "", "")
    win.show()
    QApplication.processEvents()
    win.pages[0][0]["text"] = "Zażółć gęślą jaźń"
    win.view.place(0, QPointF(120, 195))
    win.view.ed.insertPlainText("Łódź ŚĆ 58-500")
    win.view.commit()
    data = export_pdf(win.base, win.pages, win.images)
    t = fitz.open(stream=data, filetype="pdf")[0].get_text()
    ok = "Zażółć gęślą jaźń" in t and "Łódź ŚĆ 58-500" in t and Fonts.path("Arial", 0) is not None
    # usuwanie, poprawianie i ponowne otwarcie zapisanego pliku
    import shutil
    td = tempfile.mkdtemp()
    p = os.path.join(td, "zapis.pdf")
    write_file(p, data)
    win.saved_state = win.snap()
    base, pages, _, _ = import_pdf(data)
    win.set_document(base, pages, {}, "zapis.pdf", "", "")
    ln = next(q for q in win.view.text(0) if "58-500" in runs_text([(q, q["chars"])]))
    win.edit_text(0, ln, ln["chars"])
    win.view.ed.setPlainText("Poprawiono żółć")
    win.view.commit()
    t2 = fitz.open(stream=export_pdf(win.base, win.pages, {}), filetype="pdf")[0].get_text()
    edit_ok = "Poprawiono żółć" in t2 and "58-500" not in t2 and "Zażółć gęślą jaźń" in t2
    shutil.rmtree(td, ignore_errors=True)
    conv = test_convert()
    sp = (SPELL.bad("złącze zlacze 58-500"), SPELL.suggest("zlacze")[:1] if SPELL.ready() else SPELL.why)
    conv["pisownia"] = sp == ([(7, 13)], ["złącze"]) or ascii(sp)
    conv["poprawianie"] = edit_ok or ascii(t2)
    import certifi
    conv["certyfikaty"] = os.path.exists(certifi.where()) and len(ssl_context().get_ca_certs()) > 50
    ok = ok and all(v is True for v in conv.values())
    with open(out, "w", encoding="utf-8") as f:
        f.write(f"{'OK' if ok else 'BŁĄD'}\n{t}\n{ascii(t)}\n{len(data)} B\nczcionka: {Fonts.path('Arial', 0)}\n")
        f.write("".join(f"{k}: {v}\n" for k, v in conv.items()))
    return 0 if ok else 1


def main():
    if len(sys.argv) > 2 and sys.argv[1] == "--konwertuj":
        try:
            os._exit(convert_worker(sys.argv[2]))
        except Exception:
            os._exit(1)
    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("bari12pl.EdytorPDF")
        except Exception:
            pass
    app = QApplication(sys.argv)
    try:
        from PySide6.QtCore import QTranslator, QLibraryInfo, QLocale
        for name in ("qtbase", "qt"):
            tr = QTranslator(app)
            if tr.load(QLocale(QLocale.Polish, QLocale.Poland), name, "_",
                       QLibraryInfo.path(QLibraryInfo.TranslationsPath)):
                app.installTranslator(tr)
                break
    except Exception:
        pass
    app.setApplicationName(APP_NAME)
    app.setStyle("Fusion")
    app.setPalette(dark_palette())
    app.setStyleSheet(QSS + check_style())
    ico = res_path("ikona.ico")
    if ico:
        app.setWindowIcon(QIcon(ico))
    w = MainWindow()
    if "--test" in sys.argv:
        out = sys.argv[sys.argv.index("--test") + 1]
        try:
            code = self_test(w, out)
        except Exception:
            code = 1
            with open(out, "w", encoding="utf-8") as f:
                f.write("BŁĄD\n" + traceback.format_exc())
        os._exit(code)
    w.show()
    f = next((a for a in sys.argv[1:] if os.path.isfile(a)), None)
    if f:
        QTimer.singleShot(0, lambda: w.guard(lambda: w.open_path(f)))
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
