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
    "Spooler: the {key} field of {name} in Spoolman is not applied: {why}": (
        "Spooler: o campo {key} de {name} no Spoolman não é aplicado: {why}",
        "Spooler: el campo {key} de {name} en Spoolman no se aplica: {why}",
        "Spooler: das Feld {key} von {name} in Spoolman wird nicht angewendet: {why}",
        "Spooler：Spoolman 中 {name} 的 {key} 字段未应用：{why}",
        "Spooler: pole {key} filamentu {name} w Spoolmanie nie jest stosowane: {why}",
        "Spooler: поле {key} филамента {name} в Spoolman не применяется: {why}",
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
    "Spooler: {name} has preset changes waiting for you. Open Spooler to save them to Spoolman or skip them.": (
        "Spooler: {name} tem alterações de perfil esperando por você. Abra o Spooler para salvá-las no Spoolman ou ignorá-las.",
        "Spooler: {name} tiene cambios de perfil esperándote. Abre Spooler para guardarlos en Spoolman u omitirlos.",
        "Spooler: {name} hat Profiländerungen, die auf Sie warten. Öffnen Sie Spooler, um sie in Spoolman zu speichern oder zu überspringen.",
        "Spooler：{name} 有等待您确认的预设更改。打开 Spooler 将其保存到 Spoolman，或跳过。",
        "Spooler: {name} ma zmiany profilu czekające na ciebie. Otwórz Spooler, aby zapisać je w Spoolmanie albo pominąć.",
        "Spooler: у {name} есть изменения профиля, ожидающие вас. Откройте Spooler, чтобы сохранить их в Spoolman или пропустить.",
    ),
    "Also sent them to {n} other colours of {group}: {names}.": (
        "Também enviados para {n} outras cores de {group}: {names}.",
        "También se enviaron a {n} colores más de {group}: {names}.",
        "Auch an {n} weitere Farben von {group} gesendet: {names}.",
        "也已发送到 {group} 的其他 {n} 种颜色：{names}。",
        "Wysłano je też do {n} innych kolorów {group}: {names}.",
        "Также отправлено в {n} других цветов {group}: {names}.",
    ),
    "Not sent to {names}: Spoolman could not be read or changed for them; see the log.": (
        "Não enviados para {names}: não foi possível ler ou alterar esses filamentos no Spoolman; veja o log.",
        "No se enviaron a {names}: no se pudieron leer ni cambiar en Spoolman; consulta el registro.",
        "Nicht an {names} gesendet: Sie konnten in Spoolman nicht gelesen oder geändert werden; siehe Protokoll.",
        "未发送到 {names}：无法在 Spoolman 中读取或更改它们；请查看日志。",
        "Nie wysłano do {names}: nie udało się ich odczytać ani zmienić w Spoolmanie; zajrzyj do logu.",
        "Не отправлено в {names}: не удалось прочитать или изменить их в Spoolman; см. журнал.",
    ),
    "Spooler: some filament settings in this project differ from Spoolman. Open the Spooler tab and choose Review changes to see them; nothing changes until you apply.": (
        "Spooler: algumas configurações de filamento deste projeto diferem do Spoolman. Abra a aba Spooler e escolha Revisar mudanças para vê-las; nada muda até você aplicar.",
        "Spooler: algunos ajustes de filamento de este proyecto difieren de Spoolman. Abre la pestaña Spooler y elige Revisar cambios para verlos; nada cambia hasta que apliques.",
        "Spooler: Einige Filamenteinstellungen dieses Projekts weichen von Spoolman ab. Öffnen Sie den Spooler-Tab und wählen Sie „Änderungen prüfen“, um sie zu sehen; nichts ändert sich, bevor Sie übernehmen.",
        "Spooler：此项目的部分耗材丝设置与 Spoolman 不同。打开 Spooler 标签页并选择“查看更改”即可查看；在你应用之前不会有任何更改。",
        "Spooler: niektóre ustawienia filamentu w tym projekcie różnią się od Spoolmana. Otwórz kartę Spooler i wybierz Przejrzyj zmiany, aby je zobaczyć; nic się nie zmieni, dopóki ich nie zastosujesz.",
        "Spooler: некоторые настройки филамента в этом проекте отличаются от Spoolman. Откройте вкладку Spooler и выберите «Просмотреть изменения»; ничего не изменится, пока вы не примените их.",
    ),
}
