# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Texts of the presets made from Spoolman (orca_settings keys skipped, G-code from Spoolman), in the page's
languages (pt-BR, es, de, zh-CN, pl, ru). Merged into i18n's table; its own file keeps i18n.py under 150 kB."""

TEXT_ROWS = {
    "Spooler: {key} in the orca_settings of {name} is not applied: {why}": (
        "Spooler: {key} no orca_settings de {name} não é aplicado: {why}",
        "Spooler: {key} en el orca_settings de {name} no se aplica: {why}",
        "Spooler: {key} im orca_settings von {name} wird nicht angewendet: {why}",
        "Spooler：{name} 的 orca_settings 中的 {key} 未应用：{why}",
        "Spooler: {key} w orca_settings filamentu {name} nie jest stosowane: {why}",
        "Spooler: {key} в orca_settings филамента {name} не применяется: {why}",
    ),
    "it is not a setting Spooler applies": (
        "não é um ajuste que o Spooler aplica",
        "no es un ajuste que Spooler aplique",
        "das ist keine Einstellung, die Spooler anwendet",
        "这不是 Spooler 会应用的设置",
        "to nie jest ustawienie, które Spooler stosuje",
        "это не настройка, которую применяет Spooler",
    ),
    "the value is not one OrcaSlicer takes for it": (
        "o valor não é um que o OrcaSlicer aceita para ele",
        "el valor no es uno que OrcaSlicer acepte para él",
        "der Wert ist keiner, den OrcaSlicer dafür annimmt",
        "该值不是 OrcaSlicer 接受的值",
        "ta wartość nie jest taka, jaką OrcaSlicer przyjmuje",
        "это значение OrcaSlicer для него не принимает",
    ),
    "G-code from Spoolman is turned off in Settings > Presets": (
        "o G-code do Spoolman está desligado em Ajustes > Perfis",
        "el G-code de Spoolman está desactivado en Ajustes > Perfiles",
        "G-Code aus Spoolman ist unter Einstellungen > Profile ausgeschaltet",
        "来自 Spoolman 的 G-code 已在“设置 > 预设”中关闭",
        "G-code ze Spoolmana jest wyłączony w Ustawienia > Profile",
        "G-code из Spoolman выключен в «Настройки > Профили»",
    ),
    "the parent preset's G-code could not be read to add to, so the inherited G-code is kept": (
        "o G-code do perfil pai não pôde ser lido para acrescentar, então o G-code herdado é mantido",
        "no se pudo leer el G-code del perfil padre para añadirle, así que se mantiene el G-code heredado",
        "der G-Code des übergeordneten Profils konnte zum Anhängen nicht gelesen werden, daher bleibt der geerbte G-Code",
        "无法读取父预设的 G-code 以追加内容，因此保留继承的 G-code",
        "nie udało się odczytać G-code profilu nadrzędnego, do którego miał być dopisany, więc zostaje odziedziczony G-code",
        "G-code родительского профиля не удалось прочитать для дополнения, поэтому сохраняется унаследованный G-code",
    ),
    "it is not G-code text Spooler takes (text up to 4000 characters)": (
        "não é um texto de G-code que o Spooler aceita (texto de até 4000 caracteres)",
        "no es un texto de G-code que Spooler acepte (texto de hasta 4000 caracteres)",
        "das ist kein G-Code-Text, den Spooler annimmt (Text bis 4000 Zeichen)",
        "这不是 Spooler 接受的 G-code 文本（最多 4000 个字符的文本）",
        "to nie jest tekst G-code, który Spooler przyjmuje (tekst do 4000 znaków)",
        "это не текст G-code, который принимает Spooler (текст до 4000 символов)",
    ),
    "Spooler: the presets of {name} now run G-code from Spoolman ({key}).": (
        "Spooler: os perfis de {name} agora executam G-code do Spoolman ({key}).",
        "Spooler: los perfiles de {name} ahora ejecutan G-code de Spoolman ({key}).",
        "Spooler: Die Profile von {name} führen jetzt G-Code aus Spoolman aus ({key}).",
        "Spooler：{name} 的预设现在会运行来自 Spoolman 的 G-code（{key}）。",
        "Spooler: profile filamentu {name} uruchamiają teraz G-code ze Spoolmana ({key}).",
        "Spooler: профили {name} теперь выполняют G-code из Spoolman ({key}).",
    ),
}
