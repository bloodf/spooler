"""Texts worded in Python (notices, dialogs, action results, plate rows) in all eight languages: every
tr() text has an entry with the same placeholders, the language follows the page's choice, then
OrcaSlicer's, and numbers, money and sentences are written the way each language writes them."""

import ast
import re
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load, sources

sp, orca = load()

LANGS = ("pt-BR", "es", "de", "zh-CN", "pl", "ru", "fr", "tr")
HAN = re.compile(r"[一-鿿]")


def tr_texts() -> list[str]:
    """Every English text the plugin passes to tr(), constants and both arms of a conditional included."""
    trees = [ast.parse(text) for text in sources().values()]
    consts = {}
    for node in (n for tree in trees for n in tree.body):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                consts[node.targets[0].id] = ast.literal_eval(node.value)
            except ValueError:
                continue
    found: list[str] = []

    def collect(arg):
        if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
            found.append(arg.value)
        elif isinstance(arg, ast.IfExp):
            collect(arg.body)
            collect(arg.orelse)
        elif isinstance(arg, ast.Name) and isinstance(consts.get(arg.id), str):
            found.append(consts[arg.id])
        elif isinstance(arg, ast.Attribute) and isinstance(consts.get(arg.attr), str):   # _core.NAME from another module
            found.append(consts[arg.attr])
        # tr(region) and tr(stage): their values come from BAMBU_REGIONS and STAGES, checked below.

    def is_tr(func):   # tr(...) in i18n.py, _i18n.tr(...) in the other modules
        return (isinstance(func, ast.Name) and func.id == "tr") or (
            isinstance(func, ast.Attribute) and func.attr == "tr" and isinstance(func.value, ast.Name) and func.value.id == "_i18n")

    for node in (n for tree in trees for n in ast.walk(tree)):
        if isinstance(node, ast.Call) and is_tr(node.func) and node.args:
            collect(node.args[0])
    return found + list(sp.BAMBU_REGIONS.values()) + list(sp.STAGES.values())


def names(text: str) -> list[str]:
    return sorted(re.findall(r"\{(\w*)\}", text))


class Language:
    """Run with the plugin's texts in one language, restored afterwards."""

    def __init__(self, lang):
        self.lang = lang

    def __enter__(self):
        self.saved = sp._lang["value"]
        sp._lang["value"] = self.lang

    def __exit__(self, *exc):
        sp._lang["value"] = self.saved


class TableTest(unittest.TestCase):
    def test_every_text_has_an_entry_in_every_language(self):
        texts = set(tr_texts())
        self.assertGreater(len(texts), 150)
        for lang in LANGS:
            self.assertEqual(sorted(texts - set(sp._TEXTS[lang])), [], lang)
        self.assertEqual(sorted(set(sp._TEXT_ROWS) - texts), [], "entries no tr() call uses")

    def test_same_placeholders_and_nothing_empty(self):
        for english, row in sp._TEXT_ROWS.items():
            self.assertEqual(len(row), len(sp._TEXT_LANGS), english)
        self.assertEqual(sorted(set(sp._TEXTS["fr"]) ^ set(sp._TEXT_ROWS)), [], "French has exactly the other languages' texts")
        self.assertEqual(sorted(set(sp._TEXTS["tr"]) ^ set(sp._TEXT_ROWS)), [], "Turkish has exactly the other languages' texts")
        for lang in LANGS:
            for english in sp._TEXT_ROWS:
                text = sp._TEXTS[lang][english]
                self.assertEqual(names(text), names(english), f"{lang}: {english!r} -> {text!r}")
                self.assertTrue(text.strip() or english.strip() == "", f"{lang}: {english!r} is empty")

    def test_french_spacing_fits_the_page_font(self):
        """French puts a no-break space (U+00A0) before : ; ? ! and inside « »; Manrope has no U+202F and no Ÿ."""
        for english, text in sp._TEXTS["fr"].items():
            plain = text.replace("Spooler: Keep Slots Synced", "")   # OrcaSlicer's menu entry, as it is named
            self.assertNotRegex(text, "[\u202fŸ]", english)
            self.assertNotRegex(plain, " [:;?!]", english)
            self.assertNotRegex(plain, r"[\w)}»][;?!]|[\w)}»]:\s", english)
            self.assertNotRegex(text, "«(?!\u00a0)|(?<!\u00a0)»", english)
            # A text joined to another keeps its leading or trailing space.
            self.assertEqual((text[:1] == " ", text[-1:] == " "), (english[:1] == " ", english[-1:] == " "), english)

    def test_turkish_typography_and_terms(self):
        """Turkish uses U+2019 (’) as the apostrophe and no no-break spaces: the page font has ’ and numbers group with a dot."""
        for english, text in sp._TEXTS["tr"].items():
            self.assertNotIn("'", text, english)
            self.assertNotRegex(text, "[\u00a0\u202f]", english)
            self.assertEqual((text[:1] == " ", text[-1:] == " "), (english[:1] == " ", english[-1:] == " "), english)
        joined = [text for text in sp._TEXTS["tr"].values()]
        self.assertGreater(sum("’" in text for text in joined), 30, "Turkish writes its apostrophes with U+2019")

    def test_chinese_is_chinese_with_chinese_punctuation(self):
        for english, text in sp._TEXTS["zh-CN"].items():
            if not re.search(r"[A-Za-z]{3}", re.sub(r"\{\w*\}|Spooler", "", english)):
                continue
            if english in ("Calibrating Micro Lidar", "Keep Slots Synced is already running."):
                self.assertTrue(HAN.search(text), english)
                continue
            self.assertTrue(HAN.search(text), f"untranslated: {english!r}")
            self.assertNotRegex(text, r"[一-鿿][,:;?!]|[一-鿿]\.(\s|$)", english)


class ChoiceTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        for patch in (mock.patch.object(sp, "SETTINGS_FILE", Path(self.tmp.name) / "s.json"),
                      mock.patch.object(sp, "OLD_SETTINGS", Path(self.tmp.name) / "none.json")):
            patch.start()
            self.addCleanup(patch.stop)
        self.addCleanup(self.tmp.cleanup)
        self.addCleanup(lambda: sp.text_language(fresh=True))
        self.addCleanup(lambda: vars(orca.host).pop("app_language", None))

    def host(self, lang):
        orca.host.app_language = lambda: lang
        return sp.text_language(fresh=True)

    def test_orca_codes_map_to_the_page_languages(self):
        cases = {"pt_BR": "pt-BR", "es": "es", "es_ES": "es", "de": "de", "de_DE": "de", "zh_CN": "zh-CN",
                 "zh_TW": "zh-CN", "pl": "pl", "pl_PL": "pl", "pl-PL": "pl", "PL": "pl", "ru": "ru", "ru_RU": "ru", "ru-RU": "ru", "fr": "fr", "fr_FR": "fr", "fr-CA": "fr", "fr_BE": "fr", "FR": "fr",
                 "tr": "tr", "tr_TR": "tr", "tr-TR": "tr", "TR": "tr",
                 "en": "en", "en_US": "en", "nl_NL": None, "ja": None, "": None, None: None, 5: None}
        for code, lang in cases.items():
            self.assertEqual(sp.normalize_language(code), lang, code)

    def test_follows_orca_then_english_and_the_explicit_choice_wins(self):
        self.assertEqual(self.host("de_DE"), "de")
        self.assertEqual(self.host("zh_TW"), "zh-CN")
        self.assertEqual(self.host("ja"), "en")
        self.assertEqual(self.host("es"), "es")
        self.assertEqual(sp.tr("Unknown spool action."), "Acción de carrete desconocida.")
        sp.save_ui_language("zh-CN")
        self.assertEqual(sp.text_language(), "zh-CN")   # saved: at once, without a new page
        self.assertEqual(sp.tr("No spool chosen."), "未选择料盘。")
        sp.save_ui_language("auto")
        self.assertEqual(sp.text_language(), "es")
        sp.save_ui_language("fr")
        self.assertEqual(sp.text_language(), "fr")
        self.assertEqual(sp.tr("No spool chosen."), "Aucune bobine choisie.")
        sp.save_ui_language("tr")
        self.assertEqual(sp.text_language(), "tr")
        self.assertEqual(sp.tr("No spool chosen."), "Makara seçilmedi.")
        sp.save_ui_language("auto")
        sp.save_ui_language("ja")   # not offered: ignored
        self.assertEqual(sp.ui_language(), "auto")

    def test_released_orcaslicer_gives_its_language_in_app_info(self):
        """ORG-001: OrcaSlicer 2.5+ has no app_language; the language is app_info()["language"] (UI thread only)."""
        self.addCleanup(lambda: vars(orca.host).pop("app_info", None))
        vars(orca.host).pop("app_language", None)
        orca.host.app_info = lambda: {"version": "2.5.3", "language": "ru_RU"}
        self.assertEqual(sp.text_language(fresh=True), "ru")
        self.assertEqual(sp.host_language(), "ru_RU")

        def worker_thread():
            raise RuntimeError("app_info must be called on the main thread")
        orca.host.app_info = worker_thread
        self.assertEqual(sp.host_language(), "ru_RU", "the last language read on the UI thread")

    def test_french_orcaslicer_gives_french_texts(self):
        self.addCleanup(lambda: vars(orca.host).pop("app_info", None))
        for code in ("fr", "fr_FR", "fr-CA"):
            orca.host.app_info = lambda code=code: {"version": "2.5.3", "language": code}
            self.assertEqual(sp.text_language(fresh=True), "fr", code)
        self.assertEqual(sp.tr("Unknown spool action."), "Action sur la bobine inconnue.")

    def test_turkish_orcaslicer_gives_turkish_texts(self):
        self.addCleanup(lambda: vars(orca.host).pop("app_info", None))
        for code in ("tr", "tr_TR", "tr-TR"):
            orca.host.app_info = lambda code=code: {"version": "2.6.0", "language": code}
            self.assertEqual(sp.text_language(fresh=True), "tr", code)
            self.assertEqual(sp.tr("Unknown spool action."), "Bilinmeyen makara eylemi.")

    def test_app_info_without_a_language_falls_back_to_app_language(self):
        self.addCleanup(lambda: vars(orca.host).pop("app_info", None))
        orca.host.app_info = lambda: {"version": "2.5.0"}
        self.assertEqual(self.host("de_DE"), "de")

    def test_no_host_language_is_english(self):
        vars(orca.host).pop("app_language", None)
        self.assertEqual(sp.text_language(fresh=True), "en")
        self.assertEqual(sp.tr("Spool #{id} archived.", id=3), "Spool #3 archived.")


class FormatTest(unittest.TestCase):
    def test_numbers(self):
        expect = {"en": "12,345.5", "pt-BR": "12.345,5", "es": "12.345,5", "de": "12.345,5", "zh-CN": "12,345.5",
                  "pl": "12\u00a0345,5", "ru": "12\u00a0345,5", "fr": "12\u00a0345,5", "tr": "12.345,5"}
        for lang, text in expect.items():
            with Language(lang):
                self.assertEqual(sp.fmt_num(12345.5, 1, group=True), text, lang)
                self.assertEqual(sp.fmt_grams(1380), "1.38 kg" if lang in ("en", "zh-CN") else "1,38 kg", lang)
        with Language("es"):   # Spanish groups only from 10,000 up, as Intl.NumberFormat does
            self.assertEqual(sp.fmt_num(5000, group=True), "5000")
        with Language("de"):
            self.assertEqual(sp.fmt_num(5000, group=True), "5.000")
        with Language("pl"):   # Polish too, with a no-break space, as Intl.NumberFormat("pl") does
            self.assertEqual(sp.fmt_num(5000, group=True), "5000")
            self.assertEqual(sp.fmt_num(1234567.891, 2, group=True), "1\u00a0234\u00a0567,89")
        with Language("ru"):   # Russian groups from 1,000 up, with a no-break space, as Intl.NumberFormat("ru") does
            self.assertEqual(sp.fmt_num(5000, group=True), "5\u00a0000")
        with Language("fr"):   # French groups from 1,000 up like Intl.NumberFormat("fr"), with U+00A0 instead of its U+202F
            self.assertEqual(sp.fmt_num(5000, group=True), "5\u00a0000")
            self.assertEqual(sp.fmt_num(1234567.891, 2, group=True), "1\u00a0234\u00a0567,89")
            self.assertEqual(sp.fmt_num(-0.5, 1), "-0,5")
        with Language("tr"):   # Turkish: comma before the decimals, dot every three digits, no space
            self.assertEqual(sp.fmt_num(5000, group=True), "5.000")
            self.assertEqual(sp.fmt_num(1234567.891, 2, group=True), "1.234.567,89")
            self.assertEqual(sp.fmt_num(-0.5, 1), "-0,5")

    def test_money(self):
        expect = {"en": "€1.25", "pt-BR": "€1,25", "es": "1,25\u00a0€", "de": "1,25\u00a0€", "zh-CN": "€1.25",
                  "pl": "1,25\u00a0€", "ru": "1,25\u00a0€", "fr": "1,25\u00a0€", "tr": "€1,25"}
        for lang, text in expect.items():
            with Language(lang):
                self.assertEqual(sp.fmt_money(1.25, "EUR"), text, lang)
        with Language("fr"):
            self.assertEqual(sp.fmt_money(12.5, "CHF"), "12,50\u00a0CHF")
        with Language("tr"):   # the sign comes before the amount, as in English: "€1,25"
            self.assertEqual(sp.fmt_money(1234.5, "USD"), "$1234,50")
            self.assertEqual(sp.fmt_money(12.5, "CHF"), "CHF 12,50")

    def test_lists_and_sentences(self):
        with Language("de"):
            self.assertEqual(sp._join(["#1", "#2", "#3"]), "#1, #2 und #3")
            self.assertEqual(sp._sentences(["A.", "B."]), "A. B.")
        with Language("zh-CN"):
            self.assertEqual(sp._join(["#1", "#2", "#3"]), "#1、#2 和 #3")
            self.assertEqual(sp._sentences(["甲。", "乙。"]), "甲。乙。")
            self.assertEqual(sp.fit_text("甲" * 30 + "。" + "乙" * 30 + "。", 50), "甲" * 30 + "。（另有 1 条，见日志）")
        with Language("tr"):
            self.assertEqual(sp._join(["#1", "#2", "#3"]), "#1, #2 ve #3")
            self.assertEqual(sp._join(["#1", "#2"]), "#1 ve #2")
            self.assertEqual(sp._sentences(["A.", "B."]), "A. B.")


class MessageTest(unittest.TestCase):
    SLOT = {"preset": "", "vendor": "Acme", "material": "PLA", "colour": "111111", "sub_type": "", "n": 2,
            "grams": 100, "ams": True}

    def short(self):
        spool = {"id": 1, "remaining_weight": 20, "initial_weight": 1000, "location": "", "extra": {},
                 "filament": {"id": 5, "name": "Black", "material": "PLA", "color_hex": "111111",
                              "vendor": {"name": "Acme"}}}
        return sp.check_group({"slot": self.SLOT, "pool": 1, "used": [self.SLOT]}, [spool], 10)

    def test_plate_notice_in_each_language(self):
        expect = {
            "en": "Spooler: not enough filament loaded in the AMS. Slot 2 (Black) needs 100.0 g of filament but the spool has 20.0 g.",
            "pt-BR": "Spooler: filamento insuficiente carregado no AMS. Slot 2 (Black) precisa de 100,0 g de filamento, mas a bobina tem 20,0 g.",
            "es": "Spooler: no hay suficiente filamento cargado en el AMS. La ranura 2 (Black) necesita 100,0 g de filamento, pero el carrete tiene 20,0 g.",
            "de": "Spooler: nicht genug Filament im AMS geladen. Slot 2 (Black) braucht 100,0 g Filament, aber die Spule hat 20,0 g.",
            "zh-CN": "Spooler：AMS 中装入的耗材丝不足。槽位 2（Black）需要 100.0 g 耗材丝，但料盘有 20.0 g。",
            "pl": "Spooler: za mało filamentu załadowanego w AMS. Slot 2 (Black) potrzebuje 100,0 g filamentu, ale szpula ma 20,0 g.",
            "ru": "Spooler: в AMS загружено недостаточно филамента. Слот 2 (Black) требует 100,0 g филамента, но на катушке 20,0 g.",
            "fr": "Spooler\u00a0: pas assez de filament chargé dans l’AMS. Emplacement 2 (Black) nécessite 100,0 g de filament, mais la bobine en a 20,0 g.",
            "tr": "Spooler: AMS’de yeterli filament yüklü değil. Yuva 2 (Black) 100,0 g filament gerekiyor, ancak makarada 20,0 g var.",
        }
        for lang, text in expect.items():
            with Language(lang):
                kind, notice = sp.plate_notice([self.short()])
                self.assertEqual((kind, notice), ("warning", text), lang)

    def test_no_spool_sentence_in_chinese(self):
        unknown = sp.check_group({"slot": self.SLOT, "pool": 0, "used": [self.SLOT]}, [], 10)
        with Language("zh-CN"):
            kind, notice = sp.plate_notice([unknown])
        self.assertEqual((kind, notice), ("info", "Spooler：未找到槽位 2（Acme PLA 111111）的料盘，因此未检查。"))

    def test_polish_day_counts(self):
        # Polish plurals (CLDR one/few/many): "1 dzień", then "dni" for every other whole count.
        r = {"slot": self.SLOT, "slots": [2], "name": "Black"}
        with Language("pl"):
            texts = [sp.dry_part({**r, "dry": {"days": n}}) for n in (1, 2, 5, 12, 22)]
        want = [f"Black (slot 2) suszono ostatnio {n} {'dzień' if n == 1 else 'dni'} temu." for n in (1, 2, 5, 12, 22)]
        self.assertEqual(texts, want)

    def test_polish_rows(self):
        with Language("pl"):
            row = sp.plate_rows([self.short()])[0]
            self.assertEqual(sp.stage_text(26), "Pauza: utracono AMS")
            self.assertEqual(sp.tr("Spool {spool} moved to {location}.", spool="Acme PLA", location="Półka A"),
                             "Przeniesiono szpulę Acme PLA do: Półka A.")
        self.assertEqual((row["slots"], row["headline"]), ("Slot 2", "Za mało"))
        self.assertEqual(row["detail"], "Potrzeba 100,0 g · zostało 20,0 g")

    def test_russian_day_counts(self):
        # Russian has one/few/many (1 день, 2 дня, 5 дней); the Python texts use "дн." so every count reads right.
        r = {"slot": self.SLOT, "slots": [2], "name": "Black"}
        with Language("ru"):
            texts = [sp.dry_part({**r, "dry": {"days": n}}) for n in (1, 2, 5, 21)]
        self.assertEqual(texts, [f"Black (слот 2) последний раз сушили {n} дн. назад." for n in (1, 2, 5, 21)])

    def test_russian_rows(self):
        with Language("ru"):
            row = sp.plate_rows([self.short()])[0]
            self.assertEqual(sp.stage_text(26), "Пауза: потеряна связь с AMS")
            self.assertEqual(sp._join(["#1", "#2", "#3"]), "#1, #2 и #3")
        self.assertEqual((row["slots"], row["headline"]), ("Слот 2", "Недостаточно"))
        self.assertEqual(row["detail"], "Нужно 100,0 g · осталось 20,0 g")

    def test_french_rows(self):
        unknown = sp.check_group({"slot": self.SLOT, "pool": 0, "used": [self.SLOT]}, [], 10)
        with Language("fr"):
            row = sp.plate_rows([self.short()])[0]
            self.assertEqual(sp.stage_text(26), "En pause\u00a0: AMS perdu")
            self.assertEqual(sp._join(["#1", "#2", "#3"]), "#1, #2 et #3")
            self.assertEqual(sp.plate_notice([unknown]),
                             ("info", "Spooler\u00a0: emplacement 2 (Acme PLA 111111)\u00a0: aucune bobine trouvée, il n’a donc pas été vérifié."))
            self.assertEqual(sp.account_text({"user": "a@b.c", "region": "china"}), "Connecté en tant que a@b.c (Chine)")
        self.assertEqual((row["slots"], row["headline"]), ("Emplacement 2", "Insuffisant"))
        self.assertEqual(row["detail"], "100,0 g nécessaires · 20,0 g restants")

    def test_turkish_rows(self):
        unknown = sp.check_group({"slot": self.SLOT, "pool": 0, "used": [self.SLOT]}, [], 10)
        with Language("tr"):
            row = sp.plate_rows([self.short()])[0]
            self.assertEqual(sp.stage_text(26), "Duraklatıldı: AMS bağlantısı koptu")
            self.assertEqual(sp.plate_notice([unknown]),
                             ("info", "Spooler: yuva 2 (Acme PLA 111111) için makara bulunamadı, bu yüzden denetlenmedi."))
            self.assertEqual(sp.account_text({"user": "a@b.c", "region": "china"}), "a@b.c olarak oturum açıldı (Çin)")
            self.assertEqual(sp.dry_part({"slot": self.SLOT, "slots": [2], "name": "Black", "dry": {"days": 3}}),
                             "Black (yuva 2) en son 3 gün önce kurutuldu.")
            self.assertEqual(sp.dry_part({"slot": self.SLOT, "slots": [2], "name": "Black", "dry": {"days": None}}),
                             "Black (yuva 2) için kurutma tarihi yok.")
        self.assertEqual((row["slots"], row["headline"]), ("Yuva 2", "Yeterli değil"))
        self.assertEqual(row["detail"], "100,0 g gerekiyor · 20,0 g kaldı")

    def test_plate_rows_and_spool_data_stay_as_spoolman_has_them(self):
        with Language("de"):
            row = sp.plate_rows([self.short()])[0]
        self.assertEqual((row["slots"], row["headline"], row["name"]), ("Slot 2", "Nicht genug", "Black"))
        self.assertEqual(row["detail"], "100,0 g benötigt · 20,0 g übrig")

    def test_auto_language_matches_the_page(self):
        # The same cases as ui/tests/unit/i18n.test.ts (AUTO_CASES): an unsupported OrcaSlicer language is English in both.
        cases = [("pt_BR", "pt-BR"), ("es_ES", "es"), ("de", "de"), ("zh_CN", "zh-CN"), ("zh_TW", "zh-CN"), ("pl_PL", "pl"),
                 ("ru_RU", "ru"), ("fr_FR", "fr"), ("fr-CA", "fr"), ("tr_TR", "tr"), ("tr-TR", "tr"), ("tr", "tr"),
                 ("en_GB", "en"),
                 ("ja_JP", "en"), ("ko", "en"), ("", "en"), (None, "en")]
        with Language("en"), mock.patch.object(sp, "ui_language", return_value="auto"):
            for host, want in cases:
                with mock.patch.object(sp, "host_language", return_value=host):
                    self.assertEqual(sp.text_language(fresh=True), want, host)

    def test_action_results_and_stages(self):
        with Language("zh-CN"):
            self.assertEqual(sp.tr("Spool {spool} moved to {location}.", spool="Acme PLA", location="Shelf A"), "料盘 Acme PLA 已移至 Shelf A。")
            self.assertEqual(sp.stage_text(26), "暂停（AMS 断开）")
        with Language("es"):
            self.assertEqual(sp.stage_text(2), "Precalentamiento de la cama")
            self.assertIsNone(sp.stage_text(999))
            self.assertEqual(sp.account_text({"user": "a@b.c", "region": "china"}), "Sesión iniciada como a@b.c (China)")
        with Language("de"):
            self.assertTrue(sp.tr(sp.AUTO_KEEP_REFUSED).startswith("OrcaSlicer hat eine Filament-Slot-Änderung"))


if __name__ == "__main__":
    unittest.main()
