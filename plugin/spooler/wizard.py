"""The start wizard shared by the Orca plugins: a short setup guide in a window of its own, opened once right after a
plugin is installed (on activation) and again from Plugins > Run or the plugin's Settings.

Standard library only, no `orca` import: the plugin passes OrcaSlicer's `orca.host.ui`, its steps and its actions. It
ships in @orca-plugins/ui-foundation as python/wizard.py; each plugin's build copies it (with mesh.py when the guide has
a companions step). The page is plain HTML, CSS and JavaScript (no Vue, no PrimeVue, no font file): it costs the
plugin's page nothing.

A guide is a JSON-able spec:
  {"id": "u1control", "version": 1, "title": "Set up U1 Control", "steps": [step, ...]}
Each step has an "id", a "kind" and a "title" (in the page's language: the plugin words everything itself), "body"
(text or a list of paragraphs), and by kind:
  info        nothing else
  form        "fields": [{"key", "label", "kind": text | number | select | switch, "value"?, "options"?: [{"value",
              "label"}], "required"?, "placeholder"?, "help"?}], "load"?: action giving {"values"}, "save": action
              called with {"values"} on Next, "action"?: (another action than save) opens a link: the load answer may
              carry data.link = {"url" (https), "open", "copy", "copied", "manual": the plugin's own texts}; the page then
              shows Open (runs "action" with {}, no url or values), Copy (local) and the url in a read-only field; an
              action answer carrying "link" (an object or null) replaces or removes it, its "text" is shown as feedback
  scan        "action": gives {"items": [{"id", "label", "detail"?}]}, "save": action called with {"item"} or
              {"typed"} on Next, "manual"?: {"label", "placeholder"} (an address typed in instead)
  check       "action": gives {"rows": [{"label", "ok", "detail"?}]}, "optional"?: true (continue without passing)
  permission  "action": asks for the permission (OrcaSlicer's own prompt), "button"?: its label
  companions  "ids"?: companion ids (default: the catalog's), "needs"?: {id: {capability: version}}
  done        nothing else; the last step's Finish marks the guide done
Any info, scan or check step may carry "heads": [{"colour": "#RRGGBB" or None, "label"}], drawn as toolheads with their
filament in that colour (with `art`, see toolhead_art(); else a colour dot); a scan or check action may answer
{"data": {"heads": [...]}} too.
open_companions() shows the companions step alone, as a panel with Close (for a plugin whose page has no room for the
OuiCompanions component); it records nothing.
An action is a function of the plugin, named in the spec and given in `actions`; it runs on a thread the wizard starts
(the plugin's own thread, never another plugin's) and returns {"ok": bool, "text": str, "data": {...}} or raises.

When it shows: once per guide version. Finishing writes {"done": true, "version"}; Skip or closing the window writes
{"skipped": true, "version"}; either way it opens by itself again only when the spec's version goes up. The state is
the file `state_path` (in the plugin's storage folder), written by path, and never before ready().
"""

import base64
import json
import os
import re
import subprocess
import sys
import threading
import time

KINDS = ("info", "form", "scan", "check", "permission", "companions", "done")
FIELD_KINDS = ("text", "number", "select", "switch")
ACTION_KEYS = ("load", "save", "action")
STEP_ID = re.compile(r"[a-z][a-z0-9_]{0,31}")
TEXT_MAX = 2000
READY_WAIT = 300.0              # s activate() waits for ready() before giving up
OPEN_DELAY = 1.0                # s after ready() before the window opens: OrcaSlicer finishes loading the plugin first
ACTION_WAIT = 120.0             # s the page waits for an action's answer before it counts as failed (Back works again)
LISTING = "https://cloud.orcaslicer.com/p/"
LOCAL_PAGE = re.compile(r"http://(127\.0\.0\.1|localhost)(:\d+)?/[^\s]*")   # a companion's own page
HEADS_MAX = 32
# The toolhead art (assets/toolhead in the package; a plugin copies these three files next to its code): original
# illustrations made for this project from the owner's photo of the printer, not Snapmaker's or SnapSend's art.
ART_FILES = {"dark": "toolhead-dark-256.webp", "light": "toolhead-light-256.webp", "mask": "toolhead-filament-mask-256.webp"}

# The guide's own words, in the plugins' languages (the steps come worded from the plugin).
LANGUAGES = {"en": "en", "pt": "pt-BR", "es": "es", "de": "de", "zh": "zh-CN", "pl": "pl", "cs": "cs", "ru": "ru", "it": "it", "fr": "fr"}
TEXT = {
    "en": {"close": "Close", "back": "Back", "next": "Next", "skip": "Skip setup", "finish": "Finish", "step": "Step {n} of {m}",
           "again": "Check again", "rescan": "Search again", "anyway": "Continue without checking", "allow": "Allow", "allowed": "Allowed",
           "open": "Open", "get": "Get", "sent": "Asked {name} to open.", "unopened": "Couldn't open the browser. The address: {url}", "tab": "Open the {name} tab.",
           "working": "Working…", "none": "Nothing found. Type it in instead.", "required": "Fill this in.",
           "running": "Running", "stale": "Not answering", "other_process": "In another window",
           "update": "Update needed", "newer": "Newer",
           "absent": "Not running here", "on": "On", "incompatible": "Can't share data", "stopped": "Turned off", "retry": "Try again",
           "timeout": "This is taking too long. Try again.", "passed": "Passed", "failed": "Failed", "nocompanions": "No companion plugins found.", "unsent": "Couldn't ask {name} to open."},
    "pt-BR": {"close": "Fechar", "back": "Voltar", "next": "Avançar", "skip": "Pular configuração", "finish": "Concluir",
              "step": "Etapa {n} de {m}", "again": "Verificar de novo", "rescan": "Buscar de novo", "anyway": "Continuar sem verificar",
              "allow": "Permitir", "allowed": "Permitido", "open": "Abrir", "get": "Obter",
              "sent": "{name} foi chamado para abrir.", "unopened": "Não foi possível abrir o navegador. O endereço: {url}", "tab": "Abra a aba {name}.", "working": "Trabalhando…",
              "none": "Nada encontrado. Digite em vez disso.", "required": "Preencha este campo.",
              "running": "Em execução", "stale": "Sem resposta", "other_process": "Em outra janela",
              "update": "Precisa atualizar", "newer": "Mais novo",
              "absent": "Não está em execução aqui", "on": "Ligado", "incompatible": "Não compartilha dados", "stopped": "Desligado", "retry": "Tentar de novo",
           "timeout": "Isso está demorando demais. Tente de novo.", "passed": "Aprovado", "failed": "Falhou", "nocompanions": "Nenhum plugin complementar encontrado.", "unsent": "Não foi possível pedir a {name} que abra."},
    "es": {"close": "Cerrar", "back": "Atrás", "next": "Siguiente", "skip": "Omitir configuración", "finish": "Terminar",
           "step": "Paso {n} de {m}", "again": "Comprobar de nuevo", "rescan": "Buscar de nuevo", "anyway": "Continuar sin comprobar",
           "allow": "Permitir", "allowed": "Permitido", "open": "Abrir", "get": "Obtener",
           "sent": "Se pidió a {name} que se abra.", "unopened": "No se pudo abrir el navegador. La dirección: {url}", "tab": "Abre la pestaña {name}.", "working": "Trabajando…",
           "none": "No se encontró nada. Escríbelo.", "required": "Rellena este campo.", "running": "En marcha",
           "stale": "No responde", "other_process": "En otra ventana", "update": "Hay que actualizar",
           "newer": "Más reciente", "absent": "No está en marcha aquí",
           "on": "Activado", "incompatible": "No comparte datos", "stopped": "Desactivado", "retry": "Reintentar",
           "timeout": "Esto está tardando demasiado. Inténtalo de nuevo.", "passed": "Correcto", "failed": "Falló", "nocompanions": "No se encontraron plugins complementarios.", "unsent": "No se pudo pedir a {name} que se abra."},
    "de": {"close": "Schließen", "back": "Zurück", "next": "Weiter", "skip": "Einrichtung überspringen", "finish": "Fertig",
           "step": "Schritt {n} von {m}", "again": "Erneut prüfen", "rescan": "Erneut suchen", "anyway": "Ohne Prüfung fortfahren",
           "allow": "Erlauben", "allowed": "Erlaubt", "open": "Öffnen", "get": "Holen",
           "sent": "{name} wurde gebeten, sich zu öffnen.", "unopened": "Der Browser ließ sich nicht öffnen. Die Adresse: {url}", "tab": "Öffne den Tab {name}.", "working": "Läuft…",
           "none": "Nichts gefunden. Gib es stattdessen ein.", "required": "Bitte ausfüllen.", "running": "Läuft",
           "stale": "Antwortet nicht", "other_process": "In einem anderen Fenster", "update": "Update nötig",
           "newer": "Neuer", "absent": "Läuft hier nicht",
           "on": "An", "incompatible": "Teilt keine Daten", "stopped": "Ausgeschaltet", "retry": "Erneut versuchen",
           "timeout": "Das dauert zu lange. Versuche es erneut.", "passed": "Bestanden", "failed": "Fehlgeschlagen", "nocompanions": "Keine Begleit-Plugins gefunden.", "unsent": "{name} konnte nicht gebeten werden, sich zu öffnen."},
    "zh-CN": {"close": "关闭", "back": "上一步", "next": "下一步", "skip": "跳过设置", "finish": "完成", "step": "第 {n} 步，共 {m} 步",
              "again": "重新检查", "rescan": "重新搜索", "anyway": "不检查直接继续", "allow": "允许", "allowed": "已允许", "open": "打开",
              "get": "获取", "sent": "已请求 {name} 打开。", "unopened": "无法打开浏览器。地址：{url}", "tab": "请打开 {name} 标签页。", "working": "处理中…",
              "none": "未找到。请直接输入。", "required": "请填写此项。", "running": "运行中", "stale": "无响应",
              "other_process": "在另一个窗口中", "update": "需要更新", "newer": "版本较新", "absent": "未在此运行", "on": "开", "incompatible": "无法共享数据", "stopped": "已关闭", "retry": "重试",
           "timeout": "耗时过长，请重试。", "passed": "通过", "failed": "失败", "nocompanions": "未找到配套插件。", "unsent": "无法请求 {name} 打开。"},
    "pl": {"close": "Zamknij", "back": "Wstecz", "next": "Dalej", "skip": "Pomiń konfigurację", "finish": "Zakończ",
           "step": "Krok {n} z {m}", "again": "Sprawdź ponownie", "rescan": "Szukaj ponownie", "anyway": "Kontynuuj bez sprawdzania",
           "allow": "Zezwól", "allowed": "Dozwolone", "open": "Otwórz", "get": "Pobierz",
           "sent": "Poproszono {name} o otwarcie.", "unopened": "Nie udało się otworzyć przeglądarki. Adres: {url}", "tab": "Otwórz kartę {name}.", "working": "Trwa…",
           "none": "Nic nie znaleziono. Wpisz ręcznie.", "required": "Uzupełnij to pole.", "running": "Działa",
           "stale": "Nie odpowiada", "other_process": "W innym oknie", "update": "Wymaga aktualizacji",
           "newer": "Nowsza", "absent": "Nie działa tutaj",
           "on": "Wł.", "incompatible": "Nie udostępnia danych", "stopped": "Wyłączona", "retry": "Spróbuj ponownie",
           "timeout": "To trwa zbyt długo. Spróbuj ponownie.", "passed": "Zaliczone", "failed": "Niepowodzenie", "nocompanions": "Nie znaleziono wtyczek towarzyszących.", "unsent": "Nie udało się poprosić {name} o otwarcie."},
    "cs": {"close": "Zavřít", "back": "Zpět", "next": "Další", "skip": "Přeskočit nastavení", "finish": "Dokončit",
           "step": "Krok {n} z {m}", "again": "Zkontrolovat znovu", "rescan": "Hledat znovu", "anyway": "Pokračovat bez kontroly",
           "allow": "Povolit", "allowed": "Povoleno", "open": "Otevřít", "get": "Získat",
           "sent": "{name} byl požádán o otevření.", "unopened": "Prohlížeč se nepodařilo otevřít. Adresa: {url}", "tab": "Otevřete kartu {name}.", "working": "Pracuji…",
           "none": "Nic nenalezeno. Zadejte to ručně.", "required": "Vyplňte toto pole.", "running": "Běží",
           "stale": "Neodpovídá", "other_process": "V jiném okně", "update": "Nutná aktualizace", "newer": "Novější", "absent": "Zde neběží", "on": "Zap.", "incompatible": "Nesdílí data", "stopped": "Vypnuto", "retry": "Zkusit znovu",
           "timeout": "Trvá to příliš dlouho. Zkuste to znovu.", "passed": "Úspěch", "failed": "Selhalo", "nocompanions": "Nenalezeny žádné doprovodné pluginy.", "unsent": "Nepodařilo se požádat {name} o otevření."},
    "ru": {"close": "Закрыть", "back": "Назад", "next": "Далее", "skip": "Пропустить настройку", "finish": "Готово",
           "step": "Шаг {n} из {m}", "again": "Проверить снова", "rescan": "Искать снова", "anyway": "Продолжить без проверки",
           "allow": "Разрешить", "allowed": "Разрешено", "open": "Открыть", "get": "Получить",
           "sent": "{name}: запрос на открытие отправлен.", "unopened": "Не удалось открыть браузер. Адрес: {url}", "tab": "Откройте вкладку {name}.", "working": "Выполняется…",
           "none": "Ничего не найдено. Введите вручную.", "required": "Заполните это поле.", "running": "Работает",
           "stale": "Не отвечает", "other_process": "В другом окне", "update": "Нужно обновление",
           "newer": "Новее", "absent": "Здесь не запущен",
           "on": "Вкл.", "incompatible": "Нет обмена данными", "stopped": "Выключен", "retry": "Повторить",
           "timeout": "Это занимает слишком много времени. Повторите попытку.", "passed": "Пройдено", "failed": "Ошибка", "nocompanions": "Сопутствующие плагины не найдены.", "unsent": "{name}: не удалось отправить запрос на открытие."},
    "it": {"close": "Chiudi", "back": "Indietro", "next": "Avanti", "skip": "Salta la configurazione", "finish": "Fine",
           "step": "Passo {n} di {m}", "again": "Controlla di nuovo", "rescan": "Cerca di nuovo", "anyway": "Continua senza controllare",
           "allow": "Consenti", "allowed": "Consentito", "open": "Apri", "get": "Ottieni",
           "sent": "Chiesto a {name} di aprirsi.", "unopened": "Impossibile aprire il browser. L'indirizzo: {url}", "tab": "Apri la scheda {name}.", "working": "In corso…",
           "none": "Nessun risultato. Inseriscilo a mano.", "required": "Compila questo campo.", "running": "In esecuzione",
           "stale": "Non risponde", "other_process": "In un'altra finestra", "update": "Aggiornamento necessario",
           "newer": "Più recente", "absent": "Non in esecuzione qui",
           "on": "Attivo", "incompatible": "Non condivide dati", "stopped": "Disattivato", "retry": "Riprova",
           "timeout": "Ci sta mettendo troppo. Riprova.", "passed": "Superato", "failed": "Non riuscito", "nocompanions": "Nessun plugin complementare trovato.", "unsent": "Impossibile chiedere a {name} di aprirsi."},
    "fr": {"close": "Fermer", "back": "Retour", "next": "Suivant", "skip": "Passer la configuration", "finish": "Terminer",
           "step": "Étape {n} sur {m}", "again": "Vérifier à nouveau", "rescan": "Rechercher à nouveau", "anyway": "Continuer sans vérifier",
           "allow": "Autoriser", "allowed": "Autorisé", "open": "Ouvrir", "get": "Obtenir",
           "sent": "Ouverture de {name} demandée.", "unopened": "Impossible d'ouvrir le navigateur. L'adresse\u00a0: {url}", "tab": "Ouvrez l'onglet {name}.", "working": "En cours…",
           "none": "Rien trouvé. Saisissez-le à la main.", "required": "Remplissez ce champ.", "running": "En cours d'exécution",
           "stale": "Ne répond pas", "other_process": "Dans une autre fenêtre", "update": "Mise à jour nécessaire",
           "newer": "Plus récent", "absent": "Pas lancé ici",
           "on": "Activé", "incompatible": "Ne partage pas de données", "stopped": "Désactivé", "retry": "Réessayer",
           "timeout": "Cela prend trop de temps. Réessayez.", "passed": "Réussi", "failed": "Échec", "nocompanions": "Aucun plugin compagnon trouvé.", "unsent": "Impossible de demander à {name} de s'ouvrir."},
}


def toolhead_art(folder):
    """{"dark", "light", "mask"} as data: URLs of the toolhead art in folder (the three ART_FILES, read by path), or
    None when one is missing."""
    art = {}
    for key, name in ART_FILES.items():
        try:
            with open(os.path.join(folder, name), "rb") as f:
                art[key] = "data:image/webp;base64," + base64.b64encode(f.read()).decode("ascii")
        except (OSError, TypeError):
            return None
    return art


def _heads(heads, where):
    if not isinstance(heads, list) or len(heads) > HEADS_MAX or not all(isinstance(h, dict) for h in heads):
        raise SpecError("%s: heads is a list of at most %d {\"colour\", \"label\"}" % (where, HEADS_MAX))
    out = []
    for h in heads:
        colour = h.get("colour")
        if colour is not None and not isinstance(colour, str):
            raise SpecError("%s: a head's colour is \"#RRGGBB\" or null" % where)
        out.append({"colour": colour or "", "label": _text(h.get("label", ""), where + " head")})
    return out


class SpecError(ValueError):
    """A guide spec the wizard can't show; the message names the step and the problem."""


def language(tag):
    """The family language a tag names ('pt_BR' -> 'pt-BR', 'de-AT' -> 'de'), else 'en'."""
    return LANGUAGES.get(str(tag or "").strip().lower().replace("_", "-").split("-")[0], "en")


def _text(value, where):
    if isinstance(value, list) and all(isinstance(v, str) for v in value):
        value = "\n\n".join(value)
    if not isinstance(value, str) or len(value) > TEXT_MAX:
        raise SpecError("%s: text of at most %d characters" % (where, TEXT_MAX))
    return value


def validate(spec, actions=None):
    """The spec as the page reads it (bodies joined into text); raises SpecError naming the first problem. With
    `actions`, every action the spec names must be one of them."""
    if not isinstance(spec, dict) or not isinstance(spec.get("steps"), list) or not spec["steps"]:
        raise SpecError("a guide is {\"id\", \"version\", \"title\", \"steps\": [...]}")
    if not isinstance(spec.get("version"), int) or isinstance(spec["version"], bool) or spec["version"] < 1:
        raise SpecError("version: a whole number from 1")
    out = {"id": str(spec.get("id") or ""), "version": spec["version"], "title": _text(spec.get("title", ""), "title"),
           "steps": []}
    seen = set()
    for i, step in enumerate(spec["steps"]):
        where = "step %d" % (i + 1)
        if not isinstance(step, dict) or not isinstance(step.get("id"), str) or not STEP_ID.fullmatch(step["id"]):
            raise SpecError("%s: an id of lower case letters, digits and _" % where)
        where = "step %s" % step["id"]
        if step["id"] in seen:
            raise SpecError("%s: the id is used twice" % where)
        seen.add(step["id"])
        kind = step.get("kind")
        if kind not in KINDS:
            raise SpecError("%s: kind is one of %s" % (where, ", ".join(KINDS)))
        clean = {"id": step["id"], "kind": kind, "title": _text(step.get("title", ""), where + " title"),
                 "body": _text(step.get("body", ""), where + " body")}
        needed = {"form": ("save",), "scan": ("action", "save"), "check": ("action",), "permission": ("action",)}
        for key in ACTION_KEYS:
            name = step.get(key)
            if name is None:
                if key in needed.get(kind, ()):
                    raise SpecError("%s: needs \"%s\"" % (where, key))
                continue
            if not isinstance(name, str) or (actions is not None and name not in actions):
                raise SpecError("%s: %s names no action of the plugin: %r" % (where, key, name))
            clean[key] = name
        if kind == "form":
            clean["fields"] = _fields(step.get("fields"), where)
        if step.get("heads") is not None:
            clean["heads"] = _heads(step["heads"], where)
        if kind == "scan" and step.get("manual") is not None:
            manual = step["manual"]
            if not isinstance(manual, dict):
                raise SpecError("%s: manual is {\"label\", \"placeholder\"}" % where)
            clean["manual"] = {"label": _text(manual.get("label", ""), where + " manual"),
                               "placeholder": _text(manual.get("placeholder", ""), where + " manual")}
        if kind == "check":
            clean["optional"] = step.get("optional") is True
        if kind == "permission":
            clean["button"] = _text(step.get("button", ""), where + " button")
        if kind == "companions":
            ids, needs = step.get("ids"), step.get("needs", {})
            if ids is not None and (not isinstance(ids, list) or not all(isinstance(x, str) for x in ids)):
                raise SpecError("%s: ids is a list of plugin ids" % where)
            if not isinstance(needs, dict):
                raise SpecError("%s: needs is {id: {capability: version}}" % where)
            clean["ids"], clean["needs"] = ids, needs
        out["steps"].append(clean)
    return out


def _fields(fields, where):
    if not isinstance(fields, list) or not fields:
        raise SpecError("%s: a form needs fields" % where)
    out, keys = [], set()
    for f in fields:
        if not isinstance(f, dict) or not isinstance(f.get("key"), str) or not f["key"] or f["key"] in keys:
            raise SpecError("%s: every field has its own key" % where)
        keys.add(f["key"])
        if f.get("kind", "text") not in FIELD_KINDS:
            raise SpecError("%s field %s: kind is one of %s" % (where, f["key"], ", ".join(FIELD_KINDS)))
        field = {"key": f["key"], "kind": f.get("kind", "text"), "label": _text(f.get("label", ""), where),
                 "placeholder": _text(f.get("placeholder", ""), where), "help": _text(f.get("help", ""), where),
                 "required": f.get("required") is True, "value": f.get("value")}
        if field["kind"] == "select":
            options = f.get("options")
            if not isinstance(options, list) or not options or not all(
                    isinstance(o, dict) and isinstance(o.get("value"), str) for o in options):
                raise SpecError("%s field %s: a select needs options [{\"value\", \"label\"}]" % (where, f["key"]))
            field["options"] = [{"value": o["value"], "label": _text(o.get("label", o["value"]), where)} for o in options]
        out.append(field)
    return out


def open_in_browser(url):
    """The system browser: OrcaSlicer would load a link in the guide's own window, navigating the guide away."""
    if sys.platform.startswith("win"):
        os.startfile(url)   # noqa: S606 (an Orca Cloud listing or a 127.0.0.1 page, checked by the caller)
    else:
        # An AppImage's own libraries break the system's xdg-open: it gets the environment without them.
        env = {k: v for k, v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "LD_PRELOAD")} if "APPIMAGE" in os.environ else None
        subprocess.Popen(["open" if sys.platform == "darwin" else "xdg-open", url], env=env,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def html_for(spec, lang="en", theme="light", art=None):
    """The guide page with its spec and words inside (any '<' in them escaped, so text can't end the script).
    theme: "light", "dark", or "auto" (the page follows the system's prefers-color-scheme: for a plugin with no host
    call for OrcaSlicer's dark mode). art: toolhead_art(), to draw heads as toolheads (without it, colour dots)."""
    boot = {"spec": spec, "text": TEXT[language(lang)], "listing": LISTING, "wait": int(ACTION_WAIT * 1000)}
    data = json.dumps(boot, ensure_ascii=False).replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    mode = theme if theme in ("dark", "auto") else "light"
    css = ""
    if art:   # data: URLs only (the page's CSP allows img-src data:)
        light, dark, mask = (str(art.get(k, "")) for k in ("light", "dark", "mask"))
        if not all(re.fullmatch(r"data:image/webp;base64,[A-Za-z0-9+/=]+", v) for v in (light, dark, mask)):
            raise ValueError("art is toolhead_art()'s data: URLs")
        css = ("<style id=\"art\">.th{background-image:url(%s)}.dark .th{background-image:url(%s)}"
               "@media (prefers-color-scheme:dark){.auto .th{background-image:url(%s)}}"
               ".fl{-webkit-mask:url(%s) center/contain no-repeat;mask:url(%s) center/contain no-repeat}</style>"
               % (light, dark, dark, mask, mask))
    return PAGE.replace("__LANG__", language(lang)).replace("__THEME__", mode).replace("__ART__", css).replace("__BOOT__", data)


class Wizard:
    """One plugin's guide. theme: "light", "dark" or "auto" (follows the system's colour scheme). ui: orca.host.ui (create_window); state_path: a file in the plugin's storage folder;
    actions: {name: function(args) -> {"ok", "text", "data"}}; mesh: the plugin's mesh.Mesh, for the companions step
    and to publish wizard {"done", "version"}. before: {action name: function(args)} run first on the thread that
    delivers the page's message (OrcaSlicer's UI thread, the only one where it can ask for a permission); raising
    stops the action and the page shows the error, so a search step can be run again."""

    def __init__(self, spec, ui, state_path, actions=None, mesh=None, lang="en", theme="light", title="",
                 log=None, width=640, height=560, art=None, before=None, open_url=None):
        self.actions = dict(actions or {})
        self.spec = validate(spec, self.actions)
        self.before = dict(before or {})
        if any(name not in self.actions for name in self.before):
            raise SpecError("before names an action the guide doesn't have")
        self.ui, self.state_path, self.mesh = ui, state_path, mesh
        self.lang, self.theme, self.title = lang, theme, title or self.spec["title"]
        self.art = art
        self.log = log or (lambda text: None)
        self.open_url = open_url or open_in_browser
        self.size = (width, height)
        self.window = None
        self._ready = threading.Event()
        self._woken = threading.Condition()   # ready() or close(): a waiting activate() looks again
        self._cancel = threading.Event()      # set by close(): a pending activate() opens nothing
        self._lock = threading.Lock()
        self._ended = False
        self._named = {s[k] for s in self.spec["steps"] for k in ACTION_KEYS if k in s}

    # State

    def ready(self):
        """The plugin finished loading and asked for its permissions: the guide may write its state and open."""
        self._ready.set()
        with self._woken:
            self._woken.notify_all()

    def state(self):
        """{"done", "skipped", "version"} as stored ({} before the first run or when unreadable)."""
        try:
            with open(self.state_path, encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError, TypeError):
            return {}
        return data if isinstance(data, dict) else {}

    def should_show(self):
        """True until this version of the guide was finished or skipped."""
        seen = self.state().get("version")
        return not (isinstance(seen, int) and seen >= self.spec["version"])

    def _record(self, **flags):
        if not self._ready.is_set() or not self.state_path:
            self.log("wizard: state not saved (before ready)")
            return False
        old = self.state()
        if flags.get("skipped") and old.get("done") is True and old.get("version") == self.spec["version"]:
            return True   # a finished guide opened again and closed: still finished, nothing to write or publish
        state = {"done": False, "skipped": False, **flags, "version": self.spec["version"], "at": int(time.time())}
        folder = os.path.dirname(self.state_path)
        tmp = os.path.join(folder, ".%s.%d.%d.tmp" % (os.path.basename(self.state_path), os.getpid(),
                                                       threading.get_ident()))
        try:
            os.makedirs(folder or ".", exist_ok=True)
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(state, f)
            _replace(tmp, self.state_path)
        except OSError as e:
            self.log("wizard: state not saved (%s)" % e)
            try:
                os.remove(tmp)
            except OSError:
                pass
            return False
        if self.mesh is not None:
            try:
                self.mesh.update(wizard={"done": state["done"], "version": state["version"]})
            except (RuntimeError, TypeError, ValueError) as e:   # not joined: nothing to publish
                self.log("wizard: mesh not told (%s)" % e)
        return True

    # Opening

    def activate(self, needs_setup=None, wait=READY_WAIT, delay=OPEN_DELAY):
        """Right after install: on a thread of its own, wait for ready(), then open the guide when this version
        wasn't finished or skipped and needs_setup() (the plugin's own test, e.g. no printer saved yet) is true.
        Returns the thread. Call it at activation (register_capabilities or on_load). close() (on_unload) cancels it."""
        self._cancel.set()   # one pending activation at a time: a newer one replaces it
        cancel = self._cancel = threading.Event()
        def run():
            with self._woken:
                if not self._woken.wait_for(lambda: self._ready.is_set() or cancel.is_set(), wait):
                    self.log("wizard: not opened (the plugin never became ready)")
                    return
            if cancel.wait(delay):
                return
            try:
                if self.should_show() and (needs_setup is None or needs_setup()):
                    self.open(cancel)
            except Exception as e:
                self.log("wizard: not opened (%r)" % (e,))
        thread = threading.Thread(target=run, name="%s-wizard" % (self.spec["id"] or "plugin"), daemon=True)
        thread.start()
        return thread

    def open(self, _cancel=None):
        """Show the guide (Plugins > Run, Settings, activate()). False when it is already open."""
        with self._lock:
            if self.window is not None and _is_open(self.window) or _cancel is not None and _cancel.is_set():
                return False
            self._ended = False
            window = self.window = self._create(self.spec, self.title)
        if _cancel is not None and _cancel.is_set():   # close() ran while the window was being made: close only this one
            self._ended = True
            try:
                window.close()
            except Exception as e:
                self.log("wizard: close failed (%r)" % (e,))
            return False
        return True

    def open_companions(self, title=""):
        """Show only the guide's companions step, as a panel with a Close button (a plugin whose page has no room for
        OuiCompanions: a Plugins > Run entry or a page button). Opening and closing it changes nothing in the state.
        False when the guide or a panel is already open, or the spec has no companions step."""
        step = next((s for s in self.spec["steps"] if s["kind"] == "companions"), None)
        if step is None:
            return False
        with self._lock:
            if self.window is not None and _is_open(self.window):
                return False
            self._ended = True   # closing a panel is not a skip
            spec = {**self.spec, "panel": True, "title": title or step["title"] or self.spec["title"], "steps": [step]}
            self.window = self._create(spec, title or step["title"] or self.title)
            return True

    def _create(self, spec, title):
        style = getattr(self.ui, "WINDOW_MODELESS", None)
        kwargs = {"title": title, "width": self.size[0], "height": self.size[1],
                  "on_message": self._on_message, "on_close": self._on_close}
        if style is not None:
            kwargs["style"] = style
        return self.ui.create_window(html_for(spec, self.lang, self.theme, self.art), **kwargs)

    def close(self):
        """Close the guide from the plugin (on_unload, OrcaSlicer quitting): not a skip, it opens again next time."""
        self._ended = True
        self._cancel.set()
        with self._woken:
            self._woken.notify_all()
        window = self.window
        if window is not None:
            try:
                window.close()
            except Exception as e:
                self.log("wizard: close failed (%r)" % (e,))

    # The page's messages (on OrcaSlicer's UI thread: nothing slow here)

    def _post(self, message, window=None):
        """To the open window; with `window`, only while it is still the open one: a worker's answer never reaches a
        window opened after the one that asked (its request ids start again at 1)."""
        if window is not None and window is not self.window:
            return
        window = self.window
        if window is not None:
            try:
                window.post({"wizard": message})
            except Exception as e:
                self.log("wizard: post failed (%r)" % (e,))

    def _on_close(self, *args):
        if not self._ended:   # closed with the window's own button: skipped
            self._ended = True
            self._record(skipped=True)

    def _on_message(self, msg):
        msg = msg.get("wizard") if isinstance(msg, dict) else None
        if not isinstance(msg, dict):
            return
        op = msg.get("op")
        if op == "run" and msg.get("name") in self._named:
            name, args = msg.get("name"), msg.get("args") if isinstance(msg.get("args"), dict) else {}
            if name in self.before:   # on the thread that delivered the message: OrcaSlicer asks for permissions there
                try:
                    self.before[name](args)
                except Exception as e:
                    self._post({"op": "result", "id": msg.get("id"), "ok": False,
                                "text": str(e)[:TEXT_MAX] or e.__class__.__name__, "data": {}})
                    return
            threading.Thread(target=self._run, args=(msg.get("name"), msg.get("args"), msg.get("id"), self.window),
                             name="wizard-action", daemon=True).start()
        elif op == "close":   # the companions panel
            self.close()
        elif op in ("finish", "skip"):
            self._ended = True
            self._record(**({"done": True} if op == "finish" else {"skipped": True}))
            self.close()
        elif op == "companions":
            threading.Thread(target=self._companions, args=(msg.get("step"), self.window), name="wizard-companions",
                             daemon=True).start()
        elif op == "open_companion" and self.mesh is not None and isinstance(msg.get("id"), str):
            sent = False
            try:
                sent = self.mesh.send(msg["id"], "open_window")
            except ValueError as e:
                self.log("wizard: %s" % e)
            self._post({"op": "opened", "id": msg["id"], "ok": bool(sent)})
        elif op == "open_url" and isinstance(msg.get("url"), str):
            url = msg["url"]
            if not (url.startswith(LISTING) or LOCAL_PAGE.fullmatch(url)) or len(url) > TEXT_MAX or not re.fullmatch(r"[!-~]+", url):
                self.log("wizard: not opened (not a listing or a local page)")
                return
            try:
                self.open_url(url)
            except Exception as e:   # OrcaSlicer may refuse it (its sandbox), or no xdg-open: the page shows the address
                self.log("wizard: %s not opened (%r)" % (url, e))
                self._post({"op": "unopened", "url": url})

    def _run(self, name, args, rid, window=None):
        try:
            result = self.actions[name](args if isinstance(args, dict) else {})
            result = result if isinstance(result, dict) else {"ok": bool(result)}
            out = {"ok": result.get("ok") is not False, "text": str(result.get("text") or "")[:TEXT_MAX],
                   "data": result.get("data") if isinstance(result.get("data"), dict) else {}}
            json.dumps(out)
        except Exception as e:   # the plugin's action failed, or answered with something the page can't read
            self.log("wizard: action %s failed (%r)" % (name, e))
            out = {"ok": False, "text": str(e)[:TEXT_MAX] or e.__class__.__name__, "data": {}}
        self._post({"op": "result", "id": rid, **out}, window)

    def _companions(self, step_id, window=None):
        step = next((s for s in self.spec["steps"] if s["id"] == step_id and s["kind"] == "companions"), None)
        rows = []
        if step is not None and self.mesh is not None:
            try:
                rows = self.mesh.companions(step.get("ids"), step.get("needs"))
            except Exception as e:
                self.log("wizard: companions not read (%r)" % (e,))
        self._post({"op": "companions", "step": step_id,
                    "rows": [{k: r.get(k) for k in ("id", "name", "state", "version", "url", "open", "page_url")}
                             for r in rows]}, window)


def _replace(src, dst, tries=20):
    """os.replace, retried briefly: on Windows it is refused while another window reads or replaces the same file."""
    for n in range(tries):
        try:
            return os.replace(src, dst)
        except PermissionError:
            if n == tries - 1 or os.name != "nt":
                raise
            time.sleep(0.025)


def _is_open(window):
    try:
        return bool(window.is_open())
    except Exception:
        return False


PAGE = """<!doctype html><html lang="__LANG__" class="__THEME__"><head><meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; img-src data:">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>Setup</title><style>
:root{--bg:#f0f0f0;--sf:#fff;--in:#eee;--tx:#262e30;--mu:#5c5f61;--pr:#008172;--ph:#00675b;--op:#fff;--bd:#7c8282;
--ct:#dfdfdf;--ch:#d4d4d4;--ok:#0b6b3a;--okb:#d9f2e3;--er:#b42318;--erb:#fde4e1;--wa:#7a4f00;--wab:#fdefc4;--ps:#bfe1de}
.dark{--bg:#242428;--sf:#2d2d31;--in:#27272a;--tx:#efeff0;--mu:#b2b3b5;--pr:#00675b;--ph:#008172;--bd:#818183;
--ct:#3e3e45;--ch:#4d4d54;--ok:#7fdbab;--okb:#17392a;--er:#ffaaa4;--erb:#4a2320;--wa:#f3cc70;--wab:#40321a;--ps:#223c3c}
@media (prefers-color-scheme:dark){.auto{--bg:#242428;--sf:#2d2d31;--in:#27272a;--tx:#efeff0;--mu:#b2b3b5;--pr:#00675b;--ph:#008172;--bd:#818183;
--ct:#3e3e45;--ch:#4d4d54;--ok:#7fdbab;--okb:#17392a;--er:#ffaaa4;--erb:#4a2320;--wa:#f3cc70;--wab:#40321a;--ps:#223c3c}.auto a,.auto button.lk{color:#5eead4}}
*{box-sizing:border-box}html,body{margin:0;height:100%}body{background:var(--bg);color:var(--tx);
font:14px/1.45 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Noto Sans","PingFang SC","Microsoft YaHei",sans-serif;
display:flex;flex-direction:column}header{padding:16px 20px 8px}header small{color:var(--mu)}
h1{font-size:18px;margin:2px 0 0}main{flex:1;overflow:auto;padding:8px 20px 16px}main p{margin:0 0 10px;white-space:pre-line}
footer{display:flex;gap:8px;align-items:center;padding:12px 20px;background:var(--sf);border-top:1px solid var(--ct)}
footer .sp{flex:1}button{font:inherit;padding:6px 14px;border-radius:6px;border:1px solid var(--bd);background:var(--ct);
color:var(--tx);cursor:pointer}button:hover{background:var(--ch)}button.pr{background:var(--pr);border-color:var(--pr);
color:var(--op)}button.pr:hover{background:var(--ph)}button.ln{border:0;background:none;color:var(--mu);padding:6px 4px}
button:disabled{opacity:.5;cursor:default}button:focus-visible,input:focus-visible,select:focus-visible,a:focus-visible{
outline:2px solid var(--pr);outline-offset:2px}label.f{display:block;margin:0 0 12px}label.f>span{display:block;margin-bottom:4px}
input[type=text],input[type=number],select{font:inherit;width:100%;padding:6px 8px;border-radius:6px;border:1px solid var(--bd);
background:var(--sf);color:var(--tx)}label.sw{display:flex;gap:8px;align-items:center;margin:0 0 12px}
.hint{color:var(--mu);font-size:12px;margin-top:3px}.list{border:1px solid var(--ct);border-radius:8px;background:var(--sf);
margin:0 0 12px}.row{display:flex;gap:10px;align-items:center;padding:8px 12px;border-top:1px solid var(--ct)}
.row:first-child{border-top:0}.row .g{flex:1;min-width:0}.row small{display:block;color:var(--mu)}
.chip{font-size:12px;padding:1px 8px;border-radius:10px;background:var(--in);color:var(--mu);white-space:nowrap}
.chip.ok{background:var(--okb);color:var(--ok)}.chip.er{background:var(--erb);color:var(--er)}
.chip.wa{background:var(--wab);color:var(--wa)}.msg{padding:8px 12px;border-radius:6px;margin:0 0 12px}
.msg.er{background:var(--erb);color:var(--er)}.msg.ok{background:var(--okb);color:var(--ok)}.mu{color:var(--mu)}
a,button.lk{color:var(--pr)}.dark a,.dark button.lk{color:#5eead4}button.lk,button.lk:hover{border:0;background:none;padding:6px 4px;text-decoration:underline}
.heads{display:flex;flex-wrap:wrap;gap:12px;margin:0 0 12px}.hd{position:relative;width:64px;text-align:center}
.th,.fl{width:64px;height:64px;background:center/contain no-repeat}.fl{position:absolute;left:0;top:0}.hd small{display:block;color:var(--mu)}
.dot{display:inline-block;width:18px;height:18px;border-radius:50%;border:1px solid var(--bd);margin:6px 0}
#st{padding:0 20px 8px;color:var(--mu)}#st:empty{display:none}
.vh{position:absolute;width:1px;height:1px;overflow:hidden;clip:rect(0 0 0 0);white-space:nowrap}
.lb{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin:0 0 12px;padding:10px 12px;border:1px solid var(--ct);border-radius:8px;background:var(--sf)}
.lb input{flex:1 1 14em;width:auto;min-width:0;background:var(--in);font:12px ui-monospace,Menlo,Consolas,monospace}.msg.wa{background:var(--wab);color:var(--wa)}
</style>__ART__</head><body><header><small id="n"></small><h1 id="t"></h1></header><main id="m"></main>
<div id="st" role="status" aria-live="polite"></div><footer><button class="ln" id="skip"></button><span class="sp"></span><button id="back"></button>
<button class="pr" id="next"></button></footer><script>
(function(){
var B=__BOOT__,S=B.spec.steps,T=B.text,i=0,busy=false,ok={},vals={},pick={},seq=0,wait={},cmp={},sel={},lnk={},lf={};
var $=function(id){return document.getElementById(id)},m=$("m");
function post(o){try{window.orca.postMessage({wizard:o})}catch(e){}}
function el(tag,cls,text){var e=document.createElement(tag);if(cls)e.className=cls;if(text!=null)e.textContent=text;return e}
function fmt(s,o){return s.replace(/\\{(\\w+)\\}/g,function(_,k){return o[k]})}
function run(name,args,cb){var id=++seq;wait[id]=cb;busy=true;paint();post({op:"run",name:name,args:args||{},id:id});
 // No answer in time: a failure, so the step shows its error and its way to try again, and Back works again.
 setTimeout(function(){if(wait[id]){delete wait[id];busy=false;cb({ok:false,text:T.timeout,data:{}})}},B.wait)}
var note="";
function msg(cls,text){if(text){var d=el("div","msg "+cls,text);if(cls==="er")d.id="err";m.appendChild(d);if(cls==="er")note=text}}
function body(s){if(s.body)m.appendChild(el("p",null,s.body));if(s.heads)heads(s.heads)}
var ART=!!$("art");
function heads(list){var w=el("div","heads");list.forEach(function(h){var d=el("div","hd"),c=/^#?[0-9a-fA-F]{6}/.test(h.colour||"")?"#"+(h.colour||"").replace("#","").slice(0,6):"";
 if(ART){d.appendChild(el("div","th"));var f=el("div","fl");if(c)f.style.backgroundColor=c;d.appendChild(f)}
 else{var o=el("span","dot");if(c)o.style.backgroundColor=c;d.appendChild(o)}
 d.appendChild(el("small",null,h.label||""));w.appendChild(d)});m.appendChild(w)}
function step(){return S[i]}
function next(){var s=step();if(busy)return;
 if(s.kind==="form"){if("load" in (ok[s.id]||{}))return;var miss=s.fields.filter(function(f){return f.required&&(vals[s.id][f.key]===""||vals[s.id][f.key]==null)});
  if(miss.length){ok[s.id]={err:T.required,miss:miss.map(function(f){return f.key})};return show()}
  var v={values:vals[s.id]},k=JSON.stringify(v);return run(s.save,v,function(r){if(r.ok){delete ok[s.id];saved(s,k);fwd()}else{ok[s.id]={err:r.text};show()}})}
 if(s.kind==="scan"){var p=pick[s.id]||{};var a=p.item?{item:p.item}:{typed:p.typed||""},k=JSON.stringify(a);
  return run(s.save,a,function(r){if(r.ok){if(ok[s.id])ok[s.id].err="";saved(s,k);fwd()}
   else{var o=ok[s.id]||{};ok[s.id]={asked:true,err:r.text,items:o.items,heads:o.heads};show()}})}
 fwd()}
// A step's saved input changed: the checks and permissions after it run again, and forms after it that load their values
// (they may depend on it) load again.
function saved(s,k){if(k===sel[s.id])return;sel[s.id]=k;
 for(var j=i+1;j<S.length;j++){var x=S[j];if(x.kind==="check"||x.kind==="permission"||x.kind==="form"&&x.load){delete ok[x.id];if(x.kind==="form"){delete vals[x.id];delete lnk[x.id]}}}}
function fwd(){if(i===S.length-1){post({op:B.spec.panel?"close":"finish"});return}go(1)}
function go(d){i=Math.max(0,Math.min(S.length-1,i+d));show()}
function can(){var s=step(),o=ok[s.id]||{};if(busy)return false;
 if(s.kind==="form")return !("load" in o);if(s.kind==="check")return !!(o.pass||o.anyway);if(s.kind==="permission")return !!o.pass;
 if(s.kind==="scan")return !!((pick[s.id]||{}).item||((pick[s.id]||{}).typed||"").trim());return true}
function paint(){$("back").disabled=i===0||busy;$("next").disabled=!can();$("st").textContent=busy?T.working:note;$("st").className=busy?"":"vh";if($("lo"))$("lo").disabled=busy;
 $("next").textContent=B.spec.panel?T.close:i===S.length-1?T.finish:T.next}
function field(s,f){var v=vals[s.id],w;
 if(f.kind==="switch"){w=el("label","sw");var c=el("input");c.type="checkbox";c.checked=!!v[f.key];
  c.onchange=function(){v[f.key]=c.checked};w.appendChild(c);w.appendChild(el("span",null,f.label));}
 else{w=el("label","f");w.appendChild(el("span",null,f.label));var c;
  if(f.kind==="select"){c=el("select");f.options.forEach(function(o){var op=el("option",null,o.label);op.value=o.value;c.appendChild(op)});
   // A loaded value that is no longer an option (a model a newer version removed) becomes the first option, as shown.
   if(!f.options.some(function(o){return o.value===v[f.key]}))v[f.key]=f.options[0].value}
  else{c=el("input");c.type=f.kind==="number"?"number":"text";c.placeholder=f.placeholder||""}
  // A required field left empty: invalid, and described by the error under the form (msg's #err).
  if(((ok[s.id]||{}).miss||[]).indexOf(f.key)>=0){c.setAttribute("aria-invalid","true");c.setAttribute("aria-describedby","err")}
  c.value=v[f.key]==null?"":v[f.key];c.oninput=c.onchange=function(){v[f.key]=f.kind==="number"&&c.value!==""?Number(c.value):c.value};
  w.appendChild(c)}
 if(f.help)w.appendChild(el("div","hint",f.help));return w}
function rows(list,mk,group){var l=el("div","list");if(group){l.setAttribute("role","radiogroup");l.setAttribute("aria-label",group)}list.forEach(function(r){l.appendChild(mk(r))});m.appendChild(l)}
var keep=false;
// Focus that was in the step goes back into it after a redraw, also one that first waits on an answer.
function show(){var s=step(),o=ok[s.id]||{},at=document.activeElement;keep=m.contains(at)||keep&&(!at||at===document.body);m.textContent="";note="";$("t").textContent=s.title||B.spec.title;
 $("n").textContent=B.spec.panel?"":fmt(T.step,{n:i+1,m:S.length});body(s);
 if(s.kind==="form"){if(!vals[s.id]){vals[s.id]={};s.fields.forEach(function(f){vals[s.id][f.key]=f.value==null?(f.kind==="switch"?false:f.kind==="select"?f.options[0].value:""):f.value});
   delete lnk[s.id];
   if(s.load){return run(s.load,{},function(r){if(!r.ok){ok[s.id]={load:r.text||""};return show()}
    var d=r.data||{},x=d.values||{};Object.keys(x).forEach(function(k){if(k in vals[s.id])vals[s.id][k]=x[k]});if(s.action&&s.action!==s.save)lset(s,d.link);show()})}}
  if("load" in o){msg("er",o.load);var a=el("button","again",T.retry);a.onclick=function(){if(busy)return;delete vals[s.id];ok[s.id]={};show()};
   m.appendChild(a)}
  else{lrender(s);s.fields.forEach(function(f){m.appendChild(field(s,f))});msg("er",o.err)}}
 if(s.kind==="scan"){if(!o.items&&!o.asked){o.asked=true;ok[s.id]=o;return run(s.action,{},function(r){o.items=(r.data||{}).items||[];o.heads=(r.data||{}).heads;o.err=r.ok?"":r.text;
   var p=pick[s.id];if(r.ok&&p&&p.item)p.item=o.items.filter(function(x){return x&&x.id===p.item.id})[0]||null;show()})}
  var p=pick[s.id]=pick[s.id]||{};if(o.items&&!o.items.length)m.appendChild(el("p","mu",T.none));
  if(o.heads)heads(o.heads);if(o.items&&o.items.length)rows(o.items,function(it){var r=el("label","row"),c=el("input"),g=el("span","g",it.label);
   c.type="radio";c.name="pick";c.checked=p.item&&p.item.id===it.id;c.onchange=function(){p.item=it;p.typed="";if(mi)mi.value="";paint()};
   if(it.detail)g.appendChild(el("small",null,it.detail));r.appendChild(c);r.appendChild(g);return r},s.title||B.spec.title);
  var mi=null;if(s.manual){var w=el("label","f"),c=mi=el("input");w.appendChild(el("span",null,s.manual.label));c.type="text";
   c.placeholder=s.manual.placeholder;c.value=p.typed||"";c.oninput=function(){p.typed=c.value;if(c.value){p.item=null;
    m.querySelectorAll("input[name=pick]").forEach(function(r){r.checked=false})}paint()};
   w.appendChild(c);m.appendChild(w)}msg("er",o.err);
  if(o.asked&&(o.items||o.err)){var a=el("button","again",T.rescan);a.onclick=function(){if(busy)return;ok[s.id]={};show()};m.appendChild(a)}}
 if(s.kind==="check"){if(!o.rows&&!o.asked){o.asked=true;ok[s.id]=o;return check(s)}
  if(o.heads)heads(o.heads);if(o.rows)rows(o.rows,function(x){var r=el("div","row"),g=el("span","g",x.label);if(x.detail)g.appendChild(el("small",null,x.detail));
   r.appendChild(g);var ch=el("span","chip "+(x.ok?"ok":"er")),gl=el("span",null,x.ok?"✓":"✕");gl.setAttribute("aria-hidden","true");
   ch.appendChild(gl);ch.appendChild(el("span","vh",x.ok?T.passed:T.failed));r.appendChild(ch);return r});
  msg("er",o.err);var a=el("button",null,T.again);a.onclick=function(){if(busy)return;check(s)};m.appendChild(a);
  if(s.optional&&!o.pass){var w=el("label","sw"),c=el("input");c.type="checkbox";c.checked=!!o.anyway;
   c.onchange=function(){o.anyway=c.checked;paint()};w.appendChild(c);w.appendChild(el("span",null,T.anyway));m.appendChild(w)}}
 if(s.kind==="permission"){var b=el("button",o.pass?null:"pr",o.pass?T.allowed:(s.button||T.allow));b.disabled=!!o.pass;
  b.onclick=function(){if(busy)return;run(s.action,{},function(r){o.pass=r.ok;o.err=r.ok?"":r.text;ok[s.id]=o;show()})};m.appendChild(b);msg("er",o.err)}
 if(s.kind==="companions"){if(!cmp[s.id]){cmp[s.id]={rows:null};post({op:"companions",step:s.id})}
  var c=cmp[s.id];if(!c.rows)m.appendChild(el("p","mu",T.working));else if(c.rows.length)rows(c.rows,companion);
  else m.appendChild(el("p","mu",T.nocompanions));if(c.note)msg("ok",c.note);msg("er",c.fail);
  if(c.rows){var a=el("button","again",T.again);a.onclick=function(){cmp[s.id]=null;show()};m.appendChild(a)}}
 if(keep){keep=false;var f=m.querySelector("button:not(:disabled),input:not(:disabled)");if(!f){m.tabIndex=-1;f=m}f.focus()}
 paint()}
function hs(u){try{var x=new URL(u);return u.indexOf("https://")===0&&u.length<=2e3&&/^[!-~]+$/.test(u)&&!!x.hostname&&!x.username&&!x.password}catch(e){return false}}
function lset(s,o){var K=["url","open","copy","copied","manual"],L={};delete lnk[s.id];
 if(o&&K.every(function(k){L[k]=o[k];return typeof o[k]==="string"&&o[k]&&o[k].length<=2e3})&&hs(o.url))lnk[s.id]=L}
function fm(c,t){var d=el("div","msg "+c,t);d.id="lf";return d}
function lopen(s,L){if(busy)return;run(s.action,{},function(r){var d=r.data||{},t=r.text||(r.ok?"":T.failed);
 if(lnk[s.id]===L){if("link" in d)lset(s,d.link);if(t)lf[s.id]=[r.ok?"ok":"er",t]}
 if(step()===s)show();else paint()})}
function lrender(s){var L=lnk[s.id],f=lf[s.id];delete lf[s.id];
 if(L){var b=el("div","lb"),x=el("input"),o=el("button",null,L.open),c=el("button",null,L.copy);b.id="lb";o.id="lo";
  o.onclick=function(){lopen(s,L)};x.type="text";x.readOnly=true;x.value=L.url;x.setAttribute("aria-labelledby","lo");x.onclick=x.onfocus=function(){x.select()};
  c.onclick=function(){var n=L.n=(L.n||0)+1,d=function(g){if(L.n!==n||!x.isConnected)return;if(!g){x.focus();x.select()}
   var q=$("lf");if(q)q.remove();var t=g?L.copied:L.manual;b.after(fm(g?"ok":"wa",t));note=t;paint()};
   try{navigator.clipboard.writeText(L.url).then(function(){d(1)},function(){d(0)})}catch(e){d(0)}};
  b.appendChild(o);b.appendChild(c);b.appendChild(x);m.appendChild(b)}
 if(f){note=f[1];m.appendChild(fm(f[0],f[1]))}}
function link(text,url){var b=el("button","lk",text);b.onclick=function(){post({op:"open_url",url:url})};return b}
function companion(x){var r=el("div","row"),g=el("span","g",x.name),st=x.state;
 if(x.version)g.appendChild(el("small",null,x.version));r.appendChild(g);
 r.appendChild(el("span","chip "+(st==="running"?"ok":st==="absent"?"":"wa"),T[st]||st));
 if(x.open==="window"){var b=el("button",null,T.open);b.onclick=function(){post({op:"open_companion",id:x.id})};r.appendChild(b)}
 else if(x.open==="url"&&/^http:\\/\\/(127\\.0\\.0\\.1|localhost)(:\\d+)?\\//.test(x.page_url))r.appendChild(link(T.open,x.page_url))
 else if(x.open==="tab")r.appendChild(el("span","mu",fmt(T.tab,{name:x.name})));
 else if((st==="absent"||st==="update")&&x.url&&x.url.indexOf(B.listing)===0)r.appendChild(link(T.get,x.url))
 return r}
function check(s){var o=ok[s.id]=ok[s.id]||{};run(s.action,{},function(r){o.rows=(r.data||{}).rows||[];o.heads=(r.data||{}).heads;
 o.pass=r.ok&&o.rows.every(function(x){return x.ok});o.err=r.ok?"":r.text;show()})}
window.orca&&window.orca.onMessage(function(d){var x=d&&d.wizard;if(!x)return;
 if(x.op==="result"&&wait[x.id]){var cb=wait[x.id];delete wait[x.id];busy=false;cb(x)}
 else if(x.op==="companions"&&cmp[x.step]){cmp[x.step].rows=x.rows||[];if(step().id===x.step)show()}
 else if(x.op==="unopened"){var s=step();if(cmp[s.id]){cmp[s.id].fail=fmt(T.unopened,{url:x.url});show()}}
 else if(x.op==="opened"){var s=step();if(cmp[s.id]){var n=(cmp[s.id].rows||[]).filter(function(r){return r.id===x.id})[0];
  cmp[s.id].note=x.ok&&n?fmt(T.sent,{name:n.name}):"";cmp[s.id].fail=x.ok?"":fmt(T.unsent,{name:n?n.name:x.id});show()}}});
$("skip").textContent=T.skip;$("back").textContent=T.back;$("skip").onclick=function(){post({op:"skip"})};
$("back").onclick=function(){go(-1)};if(B.spec.panel){$("skip").hidden=true;$("back").hidden=true}$("next").onclick=next;document.title=B.spec.title;show();post({op:"shown"});
})();
</script></body></html>"""
