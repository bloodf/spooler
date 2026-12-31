"""Filament matching shared by the Orca plugins (Spooler, U1 Control, Kobra Control).

Standard library only, and no `orca` import, so it runs and tests anywhere. It ships in
@orca-plugins/ui-foundation as python/filmatch.py; each plugin's build copies it into its own package
and commits the copy. Edit it here, release a tag, then bump the plugins.

What it holds: colour parsing and distance, material names (Spoolman spellings, OrcaFilamentLibrary
families and their generic filament_id), Spooler's choice of a parent system preset and U1 Control's
choice of a filament preset for a toolhead, each also as a ranked list with the reasons for every score, the
remembered matches (matches.json) the user confirmed, and proposals from the Open Filament Database (OFD).
"""

import contextlib
import hashlib
import json
import math
import os
import re
import threading
import time
import unicodedata
import urllib.error
import urllib.request

try:
    import fcntl
except ImportError:   # Windows
    fcntl = None
    import msvcrt

# --- Colours -------------------------------------------------------------------------------------


def norm_colour(value):
    """'#ff0000', 'FF0000FF', 'ff0000' -> '#FF0000'; anything else -> None."""
    m = re.fullmatch(r"#?([0-9a-fA-F]{6})([0-9a-fA-F]{2})?", str(value or "").strip())
    return "#" + m.group(1).upper() if m else None


COLOUR_UNKNOWN = 765.0     # colour_distance (redmean, 0 to 765) of an unknown colour
DELTA_E_UNKNOWN = 1000.0   # delta_e of an unknown colour: further than any two colours (white-black is 100)
# Calibrated by python/calibrate_colour.py: the CIEDE2000 values that accept as many nearby colour pairs as the
# plugins' old cut-offs did. NEAR: two colours count as the same (redmean 120, the spool and preset matches). FAR:
# a slot's colour differs from the filament's (Kobra Control's plain RGB 0.25 of black-white; also U1 Control's page
# redmean 150, which calibrates to the same 22.0).
DELTA_E_NEAR = 15.0
DELTA_E_FAR = 22.0


def to_lab(value):
    """CIELAB (D65) of a hex sRGB colour, or None."""
    hex_ = norm_colour(value)
    if not hex_:
        return None

    def linear(c):
        c /= 255.0
        return c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4
    r, g, b = (linear(int(hex_[i:i + 2], 16)) for i in (1, 3, 5))
    x = (0.4124564 * r + 0.3575761 * g + 0.1804375 * b) / 0.95047
    y = 0.2126729 * r + 0.7151522 * g + 0.0721750 * b
    z = (0.0193339 * r + 0.1191920 * g + 0.9503041 * b) / 1.08883

    def f(t):
        return t ** (1 / 3) if t > 216 / 24389 else (24389 / 27 * t + 16) / 116
    fx, fy, fz = f(x), f(y), f(z)
    return 116 * fy - 16, 500 * (fx - fy), 200 * (fy - fz)


def ciede2000(lab1, lab2):
    """The CIEDE2000 colour difference of two CIELAB colours (kL = kC = kH = 1; Sharma, Wu and Dalal 2005); DELTA_E_UNKNOWN when a value is not finite."""
    L1, a1, b1 = lab1
    L2, a2, b2 = lab2
    if not all(map(math.isfinite, (L1, a1, b1, L2, a2, b2))):
        return DELTA_E_UNKNOWN  # NaN or infinity would pass neither DELTA_E_NEAR nor DELTA_E_FAR
    c_bar = (math.hypot(a1, b1) + math.hypot(a2, b2)) / 2
    g = 0.5 * (1 - math.sqrt(c_bar ** 7 / (c_bar ** 7 + 25 ** 7)))
    a1p, a2p = a1 * (1 + g), a2 * (1 + g)
    c1p, c2p = math.hypot(a1p, b1), math.hypot(a2p, b2)
    h1p = math.degrees(math.atan2(b1, a1p)) % 360 if c1p else 0.0
    h2p = math.degrees(math.atan2(b2, a2p)) % 360 if c2p else 0.0
    dl, dc = L2 - L1, c2p - c1p
    dh = 0.0
    if c1p * c2p:
        dh = h2p - h1p
        if dh > 180:
            dh -= 360
        elif dh < -180:
            dh += 360
    dH = 2 * math.sqrt(c1p * c2p) * math.sin(math.radians(dh) / 2)
    l_bar, cp_bar = (L1 + L2) / 2, (c1p + c2p) / 2
    if not c1p * c2p:
        h_bar = h1p + h2p
    elif abs(h1p - h2p) <= 180:
        h_bar = (h1p + h2p) / 2
    else:
        h_bar = (h1p + h2p + 360) / 2 if h1p + h2p < 360 else (h1p + h2p - 360) / 2
    t = (1 - 0.17 * math.cos(math.radians(h_bar - 30)) + 0.24 * math.cos(math.radians(2 * h_bar))
         + 0.32 * math.cos(math.radians(3 * h_bar + 6)) - 0.20 * math.cos(math.radians(4 * h_bar - 63)))
    sl = 1 + 0.015 * (l_bar - 50) ** 2 / math.sqrt(20 + (l_bar - 50) ** 2)
    sc = 1 + 0.045 * cp_bar
    sh = 1 + 0.015 * cp_bar * t
    rt = -2 * math.sqrt(cp_bar ** 7 / (cp_bar ** 7 + 25 ** 7)) * math.sin(math.radians(60 * math.exp(-((h_bar - 275) / 25) ** 2)))
    return math.sqrt((dl / sl) ** 2 + (dc / sc) ** 2 + (dH / sh) ** 2 + rt * (dc / sc) * (dH / sh))


def delta_e(a, b):
    """How different two hex colours look: CIEDE2000 of their CIELAB values (0 the same, about 1 barely visible, 100
    white against black); DELTA_E_UNKNOWN when one is not a colour. Use it with DELTA_E_NEAR and DELTA_E_FAR."""
    la, lb = to_lab(a), to_lab(b)
    if la is None or lb is None:
        return DELTA_E_UNKNOWN
    return ciede2000(la, lb)


def colour_distance(a, b):
    """Deprecated since 5.22: use delta_e (CIEDE2000, with DELTA_E_NEAR and DELTA_E_FAR). Weighted RGB distance
    ('redmean', 0 to 765); unknown colours are far apart (765). Kept as it was for plugins that compare it with
    redmean thresholds."""
    a, b = norm_colour(a), norm_colour(b)
    if not a or not b:
        return COLOUR_UNKNOWN
    r1, g1, b1 = (int(a[i:i + 2], 16) for i in (1, 3, 5))
    r2, g2, b2 = (int(b[i:i + 2], 16) for i in (1, 3, 5))
    rm = (r1 + r2) / 2
    return ((2 + rm / 256) * (r1 - r2) ** 2 + 4 * (g1 - g2) ** 2 + (2 + (255 - rm) / 256) * (b1 - b2) ** 2) ** 0.5


def colour_diff(first, second):
    """Plain RGB distance between two hex colours (the first six digits), None when one is not a colour."""
    def rgb(value):
        digits = (value or "").strip().lstrip("#")[:6]
        if not re.fullmatch(r"[0-9a-fA-F]{6}", digits):
            return None
        return tuple(int(digits[i:i + 2], 16) for i in (0, 2, 4))

    a, b = rgb(first), rgb(second)
    return None if a is None or b is None else sum((x - y) ** 2 for x, y in zip(a, b)) ** 0.5


# --- Materials -----------------------------------------------------------------------------------

# Spoolman material spellings to the material names OrcaSlicer's presets use.
MATERIAL_ALIASES = {
    "PLA+": "PLA", "PLAPLUS": "PLA", "PLAPRO": "PLA", "HSPLA": "PLA", "PLAHS": "PLA",
    "SILKPLA": "PLA", "PLASILK": "PLA", "MATTEPLA": "PLA", "PLAMATTE": "PLA", "PETG+": "PETG",
    "HSPETG": "PETG", "PETGHS": "PETG", "PETGHF": "PETG", "ABS+": "ABS", "NYLON": "PA",
    # Words before the polymer: OrcaSlicer's HT-PLA presets have the filament_type PLA (spooler#237).
    "HTPLA": "PLA", "HIGHSPEEDPLA": "PLA", "HIGHSPEEDPETG": "PETG",
}

# Material -> OrcaFilamentLibrary family (MRA map_filament_type_to_generic_id).
FILAMENT_FAMILIES = {
    "PLA": "PLA", "PLA-CF": "PLA-CF", "PLA SILK": "PLA Silk", "PLA-SILK": "PLA Silk", "PLA MATTE": "PLA Matte",
    "PLA HIGH SPEED": "PLA High Speed", "PLA-HS": "PLA High Speed", "PLA HS": "PLA High Speed",
    "ABS": "ABS", "ASA": "ASA", "PETG": "PETG", "PET": "PETG", "PCTG": "PCTG",
    "PA": "PA", "NYLON": "PA", "PA-CF": "PA-CF", "PPA": "PPA-CF", "PPA-CF": "PPA-CF", "PPA-GF": "PPA-GF",
    "PC": "PC", "PE": "PE", "PP": "PP", "PVA": "PVA", "HIPS": "HIPS", "BVOH": "BVOH", "TPU": "TPU",
    "EVA": "EVA", "PHA": "PHA", "COPE": "CoPE", "SBS": "SBS",
}
# filament_id of each "Generic <family> @System" preset in OrcaSlicer's OrcaFilamentLibrary (resources/profiles/
# OrcaFilamentLibrary/filament, resolved through "inherits", OrcaSlicer main 32f6db87; python/generic_ids.py checks
# them). OrcaSlicer's plugin API doesn't show a preset's filament_id, so they are listed here. An id OrcaSlicer
# doesn't know still works: its sync from AMS then takes "Generic <tray_type>" (PresetBundle::sync_ams_list); only
# an empty one becomes "Generic PLA".
GENERIC_IDS = {
    "ABS": "OFY9muEs", "ASA": "OFLPAxz3", "BVOH": "OFo2UF2C", "CoPE": "OFjt9en1", "EVA": "OFCD8qiU",
    "HIPS": "OFsFon5l", "PA": "OFg8ndtj", "PA-CF": "OFQLcbps", "PC": "OFLakOUI", "PCTG": "OFu1evlr",
    "PE": "OFPklMI1", "PETG": "OFYPdQJh", "PHA": "OF74KeQR", "PLA": "OFDSrzZ8", "PLA High Speed": "OFmpMwxS",
    "PLA Matte": "OFmY0l6t", "PLA Silk": "OFesA6rF", "PLA-CF": "OFWbdGsC", "PP": "OF1UNk9P", "PPA-CF": "OF8tPByX",
    "PPA-GF": "OF8Tlg47", "PVA": "OFDvXujf", "SBS": "OFhQfUQY", "TPU": "OFgbpcy9",
}


def material_base(ftype):
    """'PLA-CF' / 'PLA Matte' / 'PLA+' -> 'PLA': the leading letters, upper case."""
    m = re.match(r"[A-Za-z]+", (ftype or "").strip())
    return m.group(0).upper() if m else ""


def material_key(material):
    """Upper case, letters, digits and '+' only: 'pla+ silk' -> 'PLA+SILK' (the MATERIAL_ALIASES keys)."""
    return re.sub(r"[^A-Z0-9+]", "", str(material or "").upper())


# A nylon grade between the polymer and its filler: 'PA6-CF', 'PA12', 'PAHT-CF', 'PPA6'.
_GRADE_RE = re.compile(r"(?<![A-Z0-9])(P?PA)(?:6|11|12|66|612|HT)(?![A-Z0-9])")


def generic_family(material, families=FILAMENT_FAMILIES):
    """OrcaFilamentLibrary family of a material, or None: the table, else the longest family named in it as a
    whole word. A nylon grade is its nylon ('PA6-CF' -> 'PA-CF', 'PA12' -> 'PA'), never no family."""
    text = _GRADE_RE.sub(r"\1", " ".join(str(material or "").split()).upper())
    return families.get(text) or next(
        (families[k] for k in sorted(families, key=len, reverse=True)
         if re.search(r"(?<![A-Z0-9])%s(?![A-Z0-9])" % re.escape(k), text)), None)


def generic_filament_id(material, families=FILAMENT_FAMILIES):
    """filament_id of the material's "Generic <family> @System" preset, or ""."""
    return GENERIC_IDS.get(generic_family(material, families), "")


# --- Parent system preset (Spooler) --------------------------------------------------------------


def _norm(text):
    return re.sub(r"[^a-z0-9+]", "", str(text or "").lower())


def _name_words(text):
    return {w for w in re.split(r"[^a-z0-9+]+", str(text or "").lower()) if w}


_FILLER_RE = re.compile(r"(?<![A-Z])(CF|GF|ESD)(?![A-Z])")


def fillers(text):
    """The fillers a material names, fibre or conductive ("PA6-CF" -> {"CF"}, "PETG GF" -> {"GF"}, "PA612-ESD" -> {"ESD"},
    "PLA" -> set())."""
    return set(_FILLER_RE.findall(str(text or "").upper()))


def type_score(candidate, material):
    """How well a preset's filament_type fits a material: 6 same, 1 a variant (the same polymer, 'PLA-CF' for 'PLA', or
    the same OrcaFilamentLibrary family, 'PET' for 'PETG'), -1 another material. A shared prefix is not enough: 'PE' is
    not 'PETG', 'PC' not 'PCTG', 'PP' not 'PPA-CF', and plain 'PETG' is not 'PET-CF'. Nothing is the same as an empty
    type."""
    alias = MATERIAL_ALIASES.get(material_key(material), material)
    want = {material_key(material), material_key(alias)} - {""}
    have = material_key(candidate)
    if not have or not want:
        return -1
    if have in want:
        return 6

    def kin(text):
        return {k for k in (material_base(text), generic_family(text)) if k}
    # A variant extends the name ('PLA' -> 'PLA-CF', 'PET' -> 'PETG') and is the same polymer or family. The name alone
    # took 'PE' for 'PETG'; the family alone took plain 'PETG' for 'PET-CF' (its family is PETG) over PET-CF presets.
    named = any(w.startswith(have) or have.startswith(w) for w in want)
    # The same polymer with the same filler is a variant too, whatever the grade between ('PA-CF' for 'PA6-CF').
    filled = bool(fillers(candidate)) and fillers(candidate) == fillers(material) \
        and material_base(candidate) == material_base(material)
    return 1 if (named or filled) and kin(candidate) & (kin(material) | kin(alias)) else -1


# A reason is [code, value], for the page to word in its own language. Codes: "material" (the same material),
# "variant" (a variant of it), "vendor" (the same vendor), "generic" (a Generic preset), "other_vendor", "word" (a
# word of the preset's name the filament has too), "extra_word" (one it lacks), "printer" (made for this printer),
# "other_printer" (made for another one), "nozzle" (a 0.4 nozzle preset), "no_filler" (the filler, CF, GF or ESD, the
# filament has and the preset lacks).
PARENT_MARGIN = 3     # points the best parent needs over the next one to count as a confident pick
PRESET_MARGIN = 10    # the same for a toolhead's filament preset
FILLER_MISSING = 50   # points off a preset without the toolhead's filler (CF, GF, ESD): more than vendor and printer give
# A support material's preset ("Bambu Support For PA/PET", "Snapmaker Breakaway Support For PLA") loses FILLER_MISSING too
# unless the filament is a support one: it shares the polymer, so without this a vendor match picked it for plain PA.
SUPPORT_WORDS = {"support", "breakaway"}


def parent_reasons(candidate, filament, target):
    """(score, reasons) of a system preset for a filament on one printer; (None, []) when it can't be used.
    candidate: {"name", "vendor", "type", "printers"}; filament: Spoolman's ({"name", "material", "vendor": {"name"}});
    target: the printer preset's name."""
    specific = target in candidate["printers"]
    if candidate["printers"] and not specific:
        return None, []
    material = str(filament.get("material") or "")
    score = type_score(candidate["type"], material)
    if score < 0:
        return None, []
    reasons = [["material" if score == 6 else "variant", candidate["type"]]]
    vendor = _norm((filament.get("vendor") or {}).get("name"))
    theirs = _norm(candidate["vendor"])
    if vendor and theirs == vendor:
        score += 5
        reasons.append(["vendor", candidate["vendor"]])
    elif theirs == "generic":
        score += 1
        reasons.append(["generic", ""])
    elif theirs:
        score -= 2
        reasons.append(["other_vendor", candidate["vendor"]])
    base = candidate["name"].split("@")[0]
    extra = _name_words(base) - _name_words(candidate["vendor"]) - _name_words(candidate["type"]) - {"generic"}
    named = _name_words(filament.get("name")) | _name_words(material)
    for word in sorted(extra):
        score += 2 if word in named else -3
        reasons.append(["word" if word in named else "extra_word", word])
    if specific:
        score += 3
        reasons.append(["printer", ""])
    # PA for a PA-CF spool, only when nothing filled fits. The preset's name counts: OrcaSlicer's own "Snapmaker PA-CF" and
    # "Elegoo PLA-CF" have the plain polymer as their filament_type.
    for filler in sorted(fillers(material) - fillers(candidate["type"]) - fillers(base)):
        score -= FILLER_MISSING
        reasons.append(["no_filler", filler])
    # A support preset only when nothing else fits, unless the filament is a support one; its "extra_word" reason
    # already names it.
    if SUPPORT_WORDS & _name_words(base) and not SUPPORT_WORDS & named:
        score -= FILLER_MISSING
    return score, reasons


def parent_score(candidate, filament, target):
    """How well a system preset fits a filament on one printer; None when it can't be used (parent_reasons)."""
    return parent_reasons(candidate, filament, target)[0]


def rank_parents(filament, target, parents, limit=None):
    """The usable system presets for a filament on one printer, best first: [{"name", "score", "reasons"}].
    Ties go to the shorter name, then to the earlier one in parents."""
    ranked = []
    for candidate in parents:
        score, reasons = parent_reasons(candidate, filament, target)
        if score is not None:
            ranked.append({"name": candidate["name"], "score": score, "reasons": reasons})
    ranked.sort(key=lambda r: (-r["score"], len(r["name"])))
    return ranked[:limit] if limit else ranked


def best_parent(filament, target, parents):
    """The best-fitting system preset for a filament on one printer, or ''. Ties go to the shorter name."""
    ranked = rank_parents(filament, target, parents, 1)
    return ranked[0]["name"] if ranked else ""


def confident(ranked, margin):
    """Whether the first of a ranked list is a clear pick: alone, or `margin` points ahead of the next one."""
    return bool(ranked) and (len(ranked) < 2 or ranked[0]["score"] - ranked[1]["score"] >= margin)


# --- Filament preset for a toolhead (U1 Control) -------------------------------------------------

# Words of a preset's name that make it a special line: a filament without them takes the plain preset
# ("Snapmaker PLA @U1" over "Snapmaker PLA Translucent @U1 0.4 nozzle").
SUB_TYPE_WORDS = {"matte", "silk", "snapspeed", "hf", "cf", "gf", "basic", "pro", "lite", "tough", "galaxy",
                  "marble", "glow", "sparkle", "wood", "metal", "high", "speed", "rapid", "translucent", "transparent",
                  "clear", "full", "spectrum", "eco", "aero", "esd", "metallic", "neon", "satin", "starlight",
                  "celestial", "luminous", "uv", "temp", "shift", "pure", "dynamic", "impact", "benchy", "support",
                  "breakaway"}


def _words(text):
    return set(re.findall(r"[a-z0-9]+", (text or "").lower()))


def override_name(names, head, tag, overrides):
    """User-pinned preset: UID: first, then SKU:, then "Vendor|TYPE|SubType". Only if it exists."""
    pins = {str(k).strip().lower(): v for k, v in (overrides or {}).items()}
    tag = tag or {}
    vendor = tag.get("vendor") or tag.get("manufacturer") or head.get("vendor") or ""
    ftype = tag.get("type") or head.get("type") or ""
    sub = tag.get("sub_type") or head.get("sub_type") or ""
    keys = ["uid:" + str(tag.get("uid") or ""), "sku:" + str(tag.get("sku") or ""),
            "%s|%s|%s" % (vendor, ftype, sub), "%s|%s|" % (vendor, ftype)]
    for key in keys:
        name = pins.get(key.lower())
        if name in names:
            return name
    return ""


def _has_material_alias(text, family):
    # Join whole tokens only: "High SpeedPLA" matches, "XHigh SpeedPLA2" does not.
    words = re.findall(r"[A-Z0-9+]+", text)
    longest = max(map(len, MATERIAL_ALIASES))
    for start in range(len(words)):
        key = ""
        for end in range(start, len(words)):
            key += words[end]
            if len(key) > longest:
                break
            if MATERIAL_ALIASES.get(key) == family:
                return True
    return False


def _preset_scorer(head, tag, printer_hint):
    """score(name) -> (points, reasons), or (None, []) for a preset of another material, for one toolhead."""
    ftype = (tag.get("type") or head.get("type") or "").upper()
    family = MATERIAL_ALIASES.get(material_key(ftype)) or material_base(ftype)
    filled = fillers(ftype) | fillers(tag.get("sub_type") or head.get("sub_type"))   # "PLA" with the subtype "CF" is filled
    vendor = (tag.get("vendor") or tag.get("manufacturer") or head.get("vendor") or "").lower()
    # The subtype words of the type itself ("PLA Matte") count as the filament's subtype.
    sub = (_words(tag.get("sub_type") or head.get("sub_type")) | (_words(ftype) & SUB_TYPE_WORDS)) - {"basic"}
    # No printer known: no preset is "this printer's" (an empty hint matched every "@printer") and none is another's.
    hint = str(printer_hint or "").strip()
    on_printer = re.compile(r"@\s*(snapmaker\s*)?%s\b" % re.escape(hint), re.I) if hint else None

    def score(name, preset_type):
        base, separator, printer = name.partition("@")
        n, up = base.lower(), (preset_type or base).upper()
        polymer = MATERIAL_ALIASES.get(material_key(up), up)
        # The whole polymer: "PLA" in "PLA-CF", "PLA+" and "PA" in "PA12", not "PE" in "PETG" or "PA" in "PASTEL".
        if not family:
            return None, []
        if not re.search(r"(?<![A-Z0-9])%s(?![A-Z])" % re.escape(family), polymer) and not _has_material_alias(up, family):
            return None, []
        exact = re.search(r"(?<![A-Z0-9])%s(?![A-Z0-9+])" % re.escape(ftype.replace(" ", "-")), up.replace(" ", "-"))
        s, reasons = (20, [["material", ftype]]) if exact else (5, [["variant", family]])
        # A filled filament (PA-CF) takes a plain preset (PA), and a plain one a filled preset ("PA6-CF20"), only when
        # nothing else fits; a support preset goes last unless the filament is a support one.
        if filled != fillers(up) | fillers(base.upper()):
            s -= FILLER_MISSING
        if SUPPORT_WORDS & _words(base) and not SUPPORT_WORDS & sub:
            s -= FILLER_MISSING
        if vendor and vendor in n:
            s += 30
            reasons.append(["vendor", tag.get("vendor") or tag.get("manufacturer") or head.get("vendor")])
        elif "generic" in n:
            s += 5
            reasons.append(["generic", ""])
        if on_printer is None:
            pass
        elif on_printer.search(separator + printer):
            s += 10
            reasons.append(["printer", ""])
        elif separator:
            s -= 10
            reasons.append(["other_printer", ""])
        if "0.4" in (printer if separator else base):
            s += 1
            reasons.append(["nozzle", "0.4"])
        extra = (_words(base) & SUB_TYPE_WORDS) - {"basic"}
        s += 8 * len(sub & extra) - 6 * len(extra - sub)
        reasons += [["word", w] for w in sorted(sub & extra)] + [["extra_word", w] for w in sorted(extra - sub)]
        return s, reasons
    return score


def rank_filament_presets(names, head, tag=None, printer_hint="U1", colours=None, limit=None):
    """The filament presets of a toolhead's material, best first: [{"name", "score", "reasons"}]. Equal scores go
    to the nearest colour (delta_e since 5.22; colours: preset name -> "#RRGGBB"), then the shorter name, then by name."""
    tag = tag or {}
    score = _preset_scorer(head, tag, printer_hint)
    want = tag.get("colour") or head.get("colour")

    def far(name):
        return delta_e(want, colours.get(name)) if colours and want else 0

    ranked = []
    for preset in names:
        # Accept the same structured candidates as rank_parents, as well as legacy names.
        name = preset["name"] if isinstance(preset, dict) else preset
        preset_type = (preset.get("filament_type") or preset.get("type")) if isinstance(preset, dict) else None
        points, reasons = score(name, preset_type)
        if points is not None:
            ranked.append((-points, far(name), len(name), name, reasons))
    ranked.sort(key=lambda r: r[:4])
    out = [{"name": r[3], "score": -r[0], "reasons": r[4]} for r in ranked]
    return out[:limit] if limit else out


def pick_filament_preset(names, head, tag=None, overrides=None, printer_hint="U1", preference=None, colours=None):
    """Best Orca filament preset name for what a toolhead (and its RFID tag) holds, or "".
    preference(names, head, tag) -> name or None is consulted after overrides, before scoring.
    colours: preset name -> "#RRGGBB"; the nearest colour wins between equally scored presets."""
    tag = tag or {}
    pinned = override_name(names, head, tag, overrides)
    if pinned:
        return pinned
    if preference:
        chosen = preference(names, head, tag)
        if chosen in names:
            return chosen
    ranked = rank_filament_presets(names, head, tag, printer_hint, colours, 1)
    return ranked[0]["name"] if ranked else ""


# --- Shared files ---------------------------------------------------------------------------------
# Two OrcaSlicer windows are two processes, and Spooler's matches.json is read and written by three plugins: a temporary
# file is named for its process and thread, and a read-modify-write holds a lock file next to its file.
LOCK_WAIT = 10.0   # s a writer waits for the lock before giving up (TimeoutError, an OSError)


def _replace(src, dst, tries=20):
    """os.replace, retried briefly: on Windows it is refused while another window reads or replaces the same file."""
    for n in range(tries):
        try:
            return os.replace(src, dst)
        except PermissionError:
            if n == tries - 1 or os.name != "nt":
                raise
            time.sleep(0.025)


def _tmp_name(path):
    return os.path.join(os.path.dirname(path), ".%s.%d.%d.tmp" % (os.path.basename(path), os.getpid(), threading.get_ident()))


@contextlib.contextmanager
def _file_lock(path, wait=LOCK_WAIT):
    """Hold the lock of path (the file ".<name>.lock" next to it, opened by path) against other threads and processes.
    The system lets go of it when its process ends, so a crash leaves no lock behind."""
    folder = os.path.dirname(path)
    if folder:
        os.makedirs(folder, exist_ok=True)
    deadline = time.monotonic() + wait
    with open(os.path.join(folder, ".%s.lock" % os.path.basename(path)), "a+b") as f:
        while True:
            try:
                if fcntl:
                    fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                else:
                    f.seek(0)
                    msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
                break
            except OSError:
                if time.monotonic() >= deadline:
                    raise TimeoutError("%s is busy in another window" % os.path.basename(path))
                time.sleep(0.02)
        try:
            yield
        finally:
            if fcntl:
                fcntl.flock(f.fileno(), fcntl.LOCK_UN)
            else:
                f.seek(0)
                msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)


# --- Remembered matches (matches.json) -----------------------------------------------------------
# The preset the user confirmed for a spool, tag or kind of filament, kept so the next match starts from it:
#   {"version": 1, "entries": {"<key>": {"default": "<preset>", "printers": {"<printer>": "<preset>"},
#                                        "updated": <unix s>}}}
# Spooler keeps it in <OrcaSlicer data folder>/spooler/matches.json, which U1 Control and Kobra Control read first;
# without Spooler each keeps its own in its data folder. Keys, most specific first (observation_keys):
#   spool:<Spoolman spool id>, tag:<RFID uid>, sku:<SKU>, mat:<vendor>|<material>|<subtype>, mat:<vendor>|<material>|
# and filament:<Spoolman filament id>, Spooler's own: the parent system preset of its presets for that filament.
# A remembered preset is used only while it still exists and still fits what is loaded (the caller checks).
MATCHES_FILE = "matches.json"
MATCHES_VERSION = 1


def observation_keys(spool_id=None, uid="", sku="", vendor="", material="", sub_type=""):
    """The keys a remembered match may be stored under for what a slot holds, most specific first."""
    keys = ["spool:%s" % spool_id] if spool_id not in (None, "") else []
    keys += ["%s:%s" % (k, str(v).strip().lower()) for k, v in (("tag", uid), ("sku", sku)) if str(v or "").strip()]
    if str(material or "").strip():
        kind = "%s|%s|" % (vendor or "", material)
        keys += ["mat:" + (kind + (sub_type or "")).lower()] + (["mat:" + kind.lower()] if sub_type else [])
    return keys


def toolhead_keys(head, tag=None, spool_id=None):
    """observation_keys of a toolhead and its RFID tag: the same vendor, material and subtype pick_filament_preset
    and override_name read."""
    tag = tag or {}
    return observation_keys(spool_id, tag.get("uid") or "", tag.get("sku") or "",
                            tag.get("vendor") or tag.get("manufacturer") or head.get("vendor") or "",
                            tag.get("type") or head.get("type") or "", tag.get("sub_type") or head.get("sub_type") or "")


def overrides_as_matches(overrides):
    """U1 Control's old profile_overrides ({"uid:..", "sku:..", "vendor|type|sub": preset}) as matches.json keys."""
    out = {}
    for key, name in (overrides or {}).items():
        key = str(key).strip().lower()
        if not isinstance(name, str) or not name.strip():
            continue
        if key.startswith("uid:") and key[4:]:
            out["tag:" + key[4:]] = name.strip()
        elif key.startswith("sku:") and key[4:]:
            out[key] = name.strip()
        elif "|" in key:
            out["mat:" + key] = name.strip()
    return out


def load_matches(path, strict=False):
    """The remembered matches in path; an empty store when it is missing, unreadable or of another version.
    strict (a writer, under the file's lock): a file there but unreadable, or of another version (a newer plugin's),
    raises OSError, so nothing built on an empty store replaces it; a damaged one raises ValueError."""
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
    except FileNotFoundError:
        return {"version": MATCHES_VERSION, "entries": {}}
    except OSError:
        if strict:
            raise
        data = None
    except (ValueError, TypeError):
        if strict:
            raise ValueError("%s is damaged" % os.path.basename(path))
        data = None
    if strict and isinstance(data, dict) and data.get("version") != MATCHES_VERSION:
        raise OSError("%s is of another version" % os.path.basename(path))
    if strict and not (isinstance(data, dict) and isinstance(data.get("entries"), dict)):
        raise ValueError("%s is damaged" % os.path.basename(path))   # JSON, but not a store ([], null, "entries": [])
    if not isinstance(data, dict) or data.get("version") != MATCHES_VERSION or not isinstance(data.get("entries"), dict):
        return {"version": MATCHES_VERSION, "entries": {}}
    return data


def recall(stores, keys, printer=""):
    """The remembered preset names for keys, best first: per key, most specific first, each store in turn (the
    printer's choice, then the default). The caller takes the first one that still exists and fits."""
    out = []
    for key in keys:
        for store in stores:
            entry = ((store or {}).get("entries") or {}).get(key)
            if not isinstance(entry, dict):
                continue
            printers = entry.get("printers") if isinstance(entry.get("printers"), dict) else {}
            for name in (printers.get(printer) if printer else None, entry.get("default")):
                if isinstance(name, str) and name and name not in out:
                    out.append(name)
    return out


def remember(path, choices, printer="", now=None):
    """Store choices ({key: preset name}, "" forgets) for printer, or as the default when printer is "", in path
    (read again first, under its lock, and written in one step). Returns the store as written."""
    path = os.fspath(path)   # a Path too: a damaged file is set aside as path + ".bad"
    with _file_lock(path):
        return _remember(path, choices, printer, now)


def _remember(path, choices, printer, now):
    try:
        store, damaged = load_matches(path, strict=True), False
    except ValueError:   # damaged: kept aside as <path>.bad once the new store is written
        store, damaged = {"version": MATCHES_VERSION, "entries": {}}, True
    entries = store["entries"]
    for key, name in choices.items():
        entry = dict(entries.get(key) or {}) if isinstance(entries.get(key), dict) else {}
        printers = dict(entry.get("printers") or {}) if isinstance(entry.get("printers"), dict) else {}
        if printer:
            printers[printer] = name
            printers = {k: v for k, v in printers.items() if isinstance(v, str) and v}
        else:
            entry["default"] = name
        entry = {**{k: v for k, v in entry.items() if k != "default" or v}, "printers": printers,
                 "updated": int(time.time() if now is None else now)}
        if printers or entry.get("default"):
            entries[key] = entry
        else:
            entries.pop(key, None)
    tmp = _tmp_name(path)
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(store, f, indent=1, sort_keys=True, ensure_ascii=False)
            f.flush()
            os.fsync(f.fileno())   # on disk before the replace: a crash never leaves an empty matches file
        if damaged:
            _replace(path, path + ".bad")
        _replace(tmp, path)
    except OSError:
        try:
            os.remove(tmp)
        except OSError:
            pass
        raise
    return store


# --- Open Filament Database (read-only proposals) -----------------------------------------------------------------
# The Open Filament Database (https://openfilamentdatabase.org, data under the MIT licence, (c) OpenFilamentCollective)
# publishes OrcaSlicer filament presets generated from its data: one index of every preset, fetched only while the user
# has turned OFD on, kept for a day in <folder>/index.json (with index.meta.json), and used as it is when the network
# fails. Nothing from OFD ships with a plugin. Its presets are a starting point (temperatures, density, diameter, some
# speeds and fans), not tuned: flow, retraction and pressure advance are the inherited generic preset's.
OFD_ORIGIN = "https://api.openfilamentdatabase.org"
OFD_BASE = OFD_ORIGIN + "/orcaslicer/"
OFD_INDEX = "index.json"
OFD_META = "index.meta.json"
OFD_DIR = "ofd"            # the cache folder's name, under Spooler's data folder (shared) or a plugin's own
OFD_TTL = 24 * 3600        # seconds an index is used before it is fetched again
OFD_TIMEOUT = 10           # seconds per request
OFD_MAX_BYTES = 16 * 1024 * 1024
OFD_VERSIONS = ("2",)      # the preset_version major versions this code reads
OFD_LICENSE = "Open Filament Database, (c) OpenFilamentCollective, MIT licence"
OFD_FIELDS = ("id", "brand", "material", "filament", "profile_name", "inherits", "path")
_ofd_lock = threading.Lock()
_ofd_parsed = {}           # index path -> ((mtime, size), profiles)


def ofd_profiles(doc):
    """The usable presets of an OFD index: each a dict with the OFD_FIELDS as text (path relative, no "..")."""
    if not isinstance(doc, dict) or str(doc.get("preset_version") or "").split(".")[0] not in OFD_VERSIONS:
        return []
    out = []
    for p in doc.get("profiles") if isinstance(doc.get("profiles"), list) else ():
        if not isinstance(p, dict) or not all(isinstance(p.get(k), str) and p[k].strip() for k in OFD_FIELDS):
            continue
        path = p["path"].strip()
        if path.startswith("/") or ".." in path.split("/") or "\\" in path or not path.endswith(".json"):
            continue
        out.append({k: p[k].strip() for k in OFD_FIELDS})
    return out


def _ofd_read(folder):
    """(profiles, meta) of the index kept in folder; ([], {}) when there is none or it is unreadable."""
    path = os.path.join(folder, OFD_INDEX)
    try:
        st = os.stat(path)
        with open(os.path.join(folder, OFD_META), encoding="utf-8") as f:
            meta = json.load(f)
    except (OSError, ValueError):
        return [], {}
    stamp = (st.st_mtime_ns, st.st_size)
    with _ofd_lock:   # the parsed cache only: never held across a fetch, so readers of the kept index don't wait
        cached = _ofd_parsed.get(path)
        if not cached or cached[0] != stamp:
            try:
                with open(path, encoding="utf-8") as f:
                    cached = _ofd_parsed[path] = (stamp, ofd_profiles(json.load(f)))
            except (OSError, ValueError):
                return [], {}
    return cached[1], meta if isinstance(meta, dict) else {}


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    """A redirect is an error: the OFD fetch reaches OFD_ORIGIN only, never another host, plain http or the LAN."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise urllib.error.HTTPError(req.full_url, code, "redirect refused: %s" % msg, headers, fp)


_OFD_OPENER = urllib.request.build_opener(_NoRedirect)


def _ofd_get(url, headers=None):
    """(status, body bytes, response headers) of one GET, redirects refused; raises on a network error."""
    request = urllib.request.Request(url, headers={"User-Agent": "orca-plugins-filmatch", "Accept": "application/json",
                                                   **(headers or {})})
    try:
        with _OFD_OPENER.open(request, timeout=OFD_TIMEOUT) as response:
            body = response.read(OFD_MAX_BYTES + 1)
            if len(body) > OFD_MAX_BYTES:
                raise ValueError("the answer is too large")
            return response.status, body, dict(response.headers)
    except urllib.error.HTTPError as e:
        if e.code == 304:
            return 304, b"", dict(e.headers or {})
        raise


def _write_bytes(path, data):
    folder = os.path.dirname(path)
    os.makedirs(folder, exist_ok=True)
    tmp = _tmp_name(path)
    try:
        with open(tmp, "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        _replace(tmp, path)
    except OSError:
        try:
            os.remove(tmp)
        except OSError:
            pass
        raise


def ofd_index(folder, force=False, now=None, get=None, offline=False):
    """The OFD index kept in folder, fetched again when it is a day old (or force): {"profiles", "version", "fetched"
    (unix s, 0 for none), "stale" (older than a day), "error" ("" or why the last fetch failed)}. On a failed fetch
    the kept index is used as it is. offline: never fetch (only what is kept). Call it from a worker thread."""
    now = time.time() if now is None else now
    get = get or _ofd_get
    profiles, meta = _ofd_read(folder)
    fetched = meta.get("fetched") if isinstance(meta.get("fetched"), (int, float)) else 0
    error = ""
    # A fetch time ahead of now (a clock that ran fast) counts as old, not as fresh until that time.
    old = not 0 <= now - fetched < OFD_TTL
    if not offline and (force or not profiles or old):
        try:   # the file lock serialises fetchers (threads and windows); the index is replaced atomically
            with _file_lock(os.path.join(folder, OFD_INDEX), wait=3 * OFD_TIMEOUT):
                profiles, meta, fetched = _ofd_fetch(folder, force, now, get)
            old = False
        except Exception as e:   # offline, refused, or not an index: the kept one stays in use
            error = str(e) or e.__class__.__name__
    return {"profiles": profiles, "version": str(meta.get("version") or ""), "fetched": fetched,
            "stale": bool(profiles) and old, "error": error}


def _ofd_fetch(folder, force, now, get):
    """ofd_index's fetch, under the index's lock: (profiles, meta, fetched). Another window may have fetched the index
    while this one waited for the lock: it is read again first, and kept unless forced."""
    profiles, meta = _ofd_read(folder)
    fetched = meta.get("fetched") if isinstance(meta.get("fetched"), (int, float)) else 0
    if not force and profiles and 0 <= now - fetched < OFD_TTL:
        return profiles, meta, fetched
    headers = {k: v for k, v in (("If-None-Match", meta.get("etag")), ("If-Modified-Since", meta.get("last_modified")))
               if profiles and isinstance(v, str) and v}
    status, body, answer = get(OFD_BASE + OFD_INDEX, headers)
    if status == 304:
        meta = {**meta, "fetched": now}
    else:
        doc = json.loads(body.decode("utf-8"))
        fresh = ofd_profiles(doc)
        if not fresh:
            raise ValueError("the index has no presets this version can read")
        _write_bytes(os.path.join(folder, OFD_INDEX), body)
        meta = {"fetched": now, "version": str(doc.get("version") or ""), "etag": answer.get("ETag") or answer.get("etag") or "",
                "last_modified": answer.get("Last-Modified") or answer.get("last-modified") or "", "count": len(fresh)}
    _write_bytes(os.path.join(folder, OFD_META), json.dumps(meta).encode("utf-8"))
    profiles, meta = _ofd_read(folder)
    return profiles, meta, meta.get("fetched") or now


def rank_ofd(profiles, vendor="", material="", name="", limit=5):
    """OFD presets of the same manufacturer and material, best first: [{"name", "score", "reasons", "source": "ofd",
    "id", "path", "inherits", "brand", "material"}]. Without a manufacturer there is nothing to propose: every brand's
    PLA would fit equally. A manufacturer matches OFD's brand ignoring case, spaces and punctuation, or as the start of
    it ("eSUN" is OFD's "eSUN 3D", "Bambu" its "Bambu Lab")."""
    want = _norm(vendor)
    if len(want) < 3 or not str(material or "").strip():
        return []
    words = _name_words(name) | _name_words(material)
    out = []
    for p in profiles:
        brand = _norm(p["brand"])
        if not (brand == want or brand.startswith(want) or (len(brand) >= 3 and want.startswith(brand))):
            continue
        kind = type_score(p["material"], material)
        if kind < 0:
            continue
        score, reasons = (20, [["material", p["material"]]]) if kind == 6 else (5, [["variant", p["material"]]])
        score += 30
        reasons.append(["vendor", p["brand"]])
        shared = sorted((_name_words(p["filament"]) - _name_words(p["brand"]) - _name_words(p["material"])) & words)
        score += 4 * len(shared)
        reasons += [["word", w] for w in shared]
        out.append({"name": p["profile_name"], "score": score, "reasons": reasons, "source": "ofd", "id": p["id"],
                    "path": p["path"], "inherits": p["inherits"], "brand": p["brand"], "material": p["material"]})
    out.sort(key=lambda r: (-r["score"], len(r["name"]), r["name"]))
    return out[:limit] if limit else out


# --- Installing an OFD preset ----------------------------------------------------------------------------------------
# An OFD preset inherits a generic system preset ("Generic PLA @System"), so OrcaSlicer's sync from AMS, which loads
# presets by filament_id, would load that generic one again. A plugin therefore installs it flattened: the parent's own
# settings, OFD's values over them, "inherits" empty and a filament_id of its own. Every OFD preset is checked first:
# only the keys below, every value a list of text, numbers finite, the name and parent the index gave. Spooler layers
# OFD's values into its own presets (its preset builder); U1 Control and Kobra Control, without Spooler, write their own
# local bundle (install_bundle), never a user's preset folder or another plugin's bundle.
OFD_PRESETS = "presets"   # <OFD cache>/presets/<OFD id>.json: each preset fetched once
OFD_META_KEYS = frozenset({"name", "inherits", "from", "version", "is_custom_defined", "filament_settings_id", "type",
                           "instantiation", "setting_id", "filament_id", "compatible_printers",
                           "compatible_printers_condition"})
# The settings an OFD preset may set (OrcaSlicer 2.5 PrintConfig.cpp names), and which of them are text.
OFD_PLATE_KEYS = tuple("%s_plate_temp%s" % (plate, layer) for plate in ("cool", "eng", "hot", "supertack", "textured_cool",
                                                                       "textured") for layer in ("", "_initial_layer"))
OFD_VALUE_KEYS = frozenset({
    *OFD_PLATE_KEYS, "nozzle_temperature", "nozzle_temperature_initial_layer", "nozzle_temperature_range_low",
    "nozzle_temperature_range_high", "filament_density", "filament_diameter", "filament_max_volumetric_speed",
    "fan_min_speed", "fan_max_speed", "filament_flow_ratio", "pressure_advance", "enable_pressure_advance",
    "filament_retraction_length", "filament_retraction_speed", "filament_deretraction_speed", "filament_z_hop",
    "slow_down_layer_time", "slow_down_min_speed", "temperature_vitrification", "chamber_temperature",
    "overhang_fan_speed", "close_fan_the_first_x_layers", "full_fan_speed_layer", "additional_cooling_fan_speed",
    "filament_shrink", "filament_cost", "filament_notes", "filament_type", "filament_vendor", "default_filament_colour",
})
OFD_TEXT_KEYS = frozenset({"filament_notes", "filament_type", "filament_vendor", "default_filament_colour"})
OFD_NAME_SUFFIX = " (OFD)"
_UNSAFE = re.compile(r'[\x00-\x1f\\/:*?"<>|;@]')


def _finite(text):
    try:
        number = float(text.rstrip("%"))
    except ValueError:
        return False
    return number == number and number not in (float("inf"), float("-inf"))


def ofd_problem(preset, profile, parents=None):
    """Why an OFD preset can't be installed, "" when it can. profile: its ofd_profiles() entry; parents: the names of
    the system presets OrcaSlicer has, when known (the preset's parent must be one of them)."""
    if not isinstance(preset, dict):
        return "not a preset"
    name = preset.get("name")
    if name != profile["profile_name"] or not str(name).endswith(OFD_NAME_SUFFIX) or _UNSAFE.search(name) \
            or len(name) > 120 or name.strip(" .") != name:
        return "unexpected name %r" % (name,)
    if preset.get("inherits") != profile["inherits"]:
        return "unexpected parent %r" % (preset.get("inherits"),)
    if parents is not None and preset["inherits"] not in parents:
        return "its parent %s is not an OrcaSlicer preset here" % preset["inherits"]
    for key, value in preset.items():
        if key in OFD_META_KEYS:
            continue
        if key not in OFD_VALUE_KEYS:
            return "unknown setting %s" % key
        if not isinstance(value, list) or not value or not all(isinstance(v, str) for v in value):
            return "%s is not a list of text" % key
        if key not in OFD_TEXT_KEYS and not all(v == "nil" or _finite(v) for v in value):
            return "%s is not a number" % key
    return ""


def ofd_preset(folder, profile, parents=None, offline=False, get=None):
    """(preset, problem) of one OFD preset: kept in folder/presets/<id>.json once fetched (it changes only with a new
    index entry), else fetched now unless offline. problem "" when it can be installed (ofd_problem). Worker thread."""
    path = os.path.join(folder, OFD_PRESETS, re.sub(r"[^A-Za-z0-9_.-]", "_", profile["id"]) + ".json")
    try:
        with open(path, encoding="utf-8") as f:
            preset = json.load(f)
    except (OSError, ValueError):
        preset = None
    if not isinstance(preset, dict) or preset.get("name") != profile["profile_name"]:
        if offline:
            return None, "not fetched yet"
        try:
            status, body, _ = (get or _ofd_get)(OFD_BASE + profile["path"], {})
            preset = json.loads(body.decode("utf-8"))
        except Exception as e:
            return None, str(e) or e.__class__.__name__
        problem = ofd_problem(preset, profile)
        if problem:
            return None, problem
        _write_bytes(path, json.dumps(preset, indent=1, ensure_ascii=False).encode("utf-8"))
    problem = ofd_problem(preset, profile, parents)
    return (None, problem) if problem else (preset, "")


_WINDOWS_RESERVED = re.compile(r"(CON|PRN|AUX|NUL|COM\d|LPT\d)(\..*)?", re.I)
# OrcaSlicer refuses any plugin write to a path containing these words, and a preset's name is its file name, so they
# are split with an invisible zero-width space ("Con\u200bfetti"), as Spooler does.
_DENIED_WORDS = re.compile(r"(?i)secret|cert|conf")


# A file name is at most 255 bytes on most file systems; this leaves room for ".json" (and ".info") and the "_" prefix.
_NAME_BYTES = 200


def safe_preset_name(text, limit=100):
    """A preset name that is also a safe file name: no path or reserved characters, not a Windows device name, at most
    limit characters and _NAME_BYTES bytes of UTF-8 (whole characters), and no word OrcaSlicer blocks in plugin paths."""
    name = re.sub(r'[\x00-\x1f\u200b\\/:*?"<>|;@]', " ", unicodedata.normalize("NFC", str(text or "")))
    name = re.sub(r"\s+", " ", name).strip(" .")[:limit]
    name = _DENIED_WORDS.sub(lambda m: m.group(0)[0] + "\u200b" + m.group(0)[1:], name)
    name = name.encode("utf-8")[:_NAME_BYTES].decode("utf-8", "ignore").strip(" .\u200b")
    return "_" + name if _WINDOWS_RESERVED.fullmatch(name) else name


def ofd_values(preset):
    """{key: [text]}: the settings an OFD preset sets, for a filament preset made from it (no name, parent or ids)."""
    return {k: list(v) for k, v in preset.items() if k in OFD_VALUE_KEYS}


def own_filament_id(prefix, key):
    """A filament_id of a plugin's own (prefix, three letters no OrcaSlicer system id starts with), stable for key."""
    return prefix + hashlib.sha256(str(key).encode("utf-8")).hexdigest()[:10].upper()


# Settings a flattened copy never takes from its parent: they name the parent, or are set for the copy itself.
FLAT_SKIP = frozenset({"inherits", "compatible_printers", "compatible_printers_condition", "filament_settings_id",
                       "filament_id", "name", "version", "from", "instantiation", "type", "setting_id", "description",
                       "url", "is_custom_defined", "renamed_from", "includes"})


def flatten_ofd(preset, parent_config, filament_id, name=None):
    """A standalone filament preset made from an OFD preset: its parent's settings (parent_config: {key: text as
    OrcaSlicer serializes it}), then OFD's values (one value repeated for every nozzle variant the parent has), with
    "inherits" empty, its own filament_id, and every printer it is compatible with left to OrcaSlicer (none listed)."""
    name = name or preset["name"]
    flat = {k: v for k, v in parent_config.items() if k not in FLAT_SKIP and isinstance(v, str)}
    for key, value in ofd_values(preset).items():
        parent = flat.get(key)
        if len(value) == 1 and key not in OFD_TEXT_KEYS and isinstance(parent, str):
            value = value * max(1, len(parent.split(",")))
        flat[key] = value
    flat.update({"type": "filament", "name": name, "from": "User", "instantiation": "true", "inherits": "",
                 "version": str(preset.get("version") or "1.0.0"), "filament_id": filament_id,
                 "filament_settings_id": [name], "compatible_printers": [], "compatible_printers_condition": "",
                 "description": "Open Filament Database preset (untuned), a standalone copy of %s with OFD's values"
                                % preset.get("inherits")})
    return flat


def user_folders(root, preset_files=()):
    """OrcaSlicer's account preset folders under root/user to try, best first: the one a user preset's file is in, else
    every one there but "default", then "default"."""
    user = os.path.join(root, "user")
    for path in preset_files:
        try:
            rel = os.path.relpath(os.path.abspath(path), user) if path else ".."
        except ValueError:   # Windows: a path on another drive than root
            continue
        parts = os.path.normpath(rel).split(os.sep)
        if not rel.startswith("..") and len(parts) > 1:
            return [parts[0]]
    try:
        found = sorted(n for n in os.listdir(user) if os.path.isdir(os.path.join(user, n)) and n != "default")
    except OSError:
        found = []
    return found + ["default"]


def install_bundle(root, folders, bundle_id, bundle_name, version, presets, reload):
    """Write presets ({file name: preset dict}) into the plugin's own local bundle (root/user/<folder>/_local/
    <bundle_id>/filament/), next to the presets it already holds, and reload it (reload(bundle_id); OrcaSlicer raises
    RuntimeError "... does not exist" for a folder that isn't the signed-in account's, and the next one is tried). Each
    file replaced is kept first and put back, with the bundle's metadata, when OrcaSlicer refuses the bundle or a write
    fails. Returns the folder that took it; raises the last error when none did.
    Another window installing into the same bundle waits (the lock root/user/<folder>/.<bundle_id>.install.lock,
    outside _local, which OrcaSlicer reads as bundles): a rollback can't remove a preset the other one just wrote."""
    for name in presets:   # a file name, nothing more: never a path out of the bundle's filament folder
        if not isinstance(name, str) or name in ("", ".", "..") or "/" in name or "\\" in name or os.path.isabs(name) \
                or os.path.basename(name) != name:
            raise ValueError("not a preset file name: %r" % (name,))
    last = None
    for folder in folders:
        base = os.path.join(root, "user", folder)
        chain = [base, os.path.join(base, "_local"), os.path.join(base, "_local", bundle_id),
                 os.path.join(base, "_local", bundle_id, "filament")]
        made = [d for d in chain if not os.path.isdir(d)]
        lock = os.path.join(base, bundle_id + ".install")
        try:
            with _file_lock(lock):
                return _install_into(root, folder, bundle_id, bundle_name, version, presets, reload)
        except RuntimeError as e:
            if "does not exist" not in str(e):
                raise
            last = e
        # Refused: take away what this call created (an empty bundle folder OrcaSlicer might list; the user folder and
        # its lock when they weren't there). The lock of a folder that was there stays: another window may wait on it.
        if base in made:
            with contextlib.suppress(OSError):
                os.remove(os.path.join(base, ".%s.lock" % os.path.basename(lock)))
        for d in reversed(made):
            with contextlib.suppress(OSError):
                os.rmdir(d)   # only when empty
    raise last or RuntimeError("no OrcaSlicer user folder took the presets")


def _install_into(root, folder, bundle_id, bundle_name, version, presets, reload):
    """install_bundle in one folder, under its lock: the folder, or the error after putting every file back."""
    target = os.path.join(root, "user", folder, "_local", bundle_id)
    files = {os.path.join(target, "filament", name): json.dumps(preset, indent=2, ensure_ascii=False).encode("utf-8")
             for name, preset in presets.items()}
    files[os.path.join(target, "bundle_metadata.json")] = json.dumps(
        {"id": bundle_id, "name": bundle_name, "version": version}).encode("utf-8")
    saved = {}
    for path in files:   # read before anything is written: a file that can't be read is never replaced
        try:
            with open(path, "rb") as f:
                saved[path] = f.read()
        except FileNotFoundError:   # only a file that isn't there is removed again on rollback
            saved[path] = None
    try:
        for path, data in files.items():
            _write_bytes(path, data)
        reload(bundle_id)
        return folder
    except Exception:
        for path, data in saved.items():
            try:
                if data is None:
                    os.remove(path)
                else:
                    _write_bytes(path, data)
            except OSError:
                pass
        raise
