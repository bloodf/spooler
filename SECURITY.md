# Security

## Reporting a problem

Please report security problems privately, through
[GitHub's private vulnerability reporting](../../security/advisories/new), not in a public issue.
Say what can happen, how to reproduce it, and which Spooler version you used. You'll get an answer
within a week, and a fix is released as soon as it is ready.

## What Spooler can reach

Knowing this helps judge a report:

- **Your Spoolman server**, at the address you enter. Spooler reads spools, filaments, locations
  and the server version. It writes:
  - by itself, each time it reads the spool list: the extra fields it needs, if missing (the
    calibration fields on the filament form, `orca_settings` when a setting is first sent, and
    `dried` on the spool form). When you save an RFID spool, a filament preset link or a "use with"
    note, it also creates the text fields `tag` (RFID tag, on spools), `orca_filament_preset` and
    `use_with` (on spools and filaments) the first time they are needed. It never deletes a field.
  - when a Spooler preset is sent (Send to Spoolman, the automatic send of preset edits, or Save
    on a Spooler preset; the last two can be turned off): the filament's `orca_settings` field and
    its density, diameter and price. On Spoolman 0.26 or newer only `orca_settings` is sent in the
    extra map; on older versions the whole map goes back as just read.
  - when you act on a spool card or in the Add Spool and Edit Spool editor: the scale weight,
    used grams, archive state, location (Move), the spool's comment, the `dried` date, a new spool
    of the same filament (Add), and, in the editor, a new vendor, a new filament, or changes to a
    filament's own fields. Spoolman merges individual spool fields such as `dried` from 0.22
    and filament fields from 0.26. Earlier versions receive the latest map of extra fields
    with the requested edits. Spooler refuses to replace a map it could not read. An edit by
    another client between the last read and the replacement can still be lost.
  - when you assign a spool to a printer slot, or unassign it: the spool's location.
  - when a print is booked: the used grams, and the same grams back on Undo (Spoolman 0.18 or
    newer only). Spooler books prints from a Bambu Live Link, and prints on PrusaLink, OctoPrint
    and Klipper printers, which it always asks you about first; for Klipper it does so only when
    Moonraker's own Spoolman integration is not set up, so a print is never counted twice. Prints
    on the Snapmaker U1 are booked by U1 Control and prints on an Anycubic Kobra by Kobra Control,
    never by Spooler; Spooler only lists the Kobra prints in its history.
  Each write goes to the Spoolman the operation started with; if the address or source changes
  meanwhile, Spooler stops before writing more.
- **Your printers on the local network**, found from the host address on your OrcaSlicer printer
  presets: Moonraker over HTTP (with the API key you enter, or the one in the printer preset, when
  the printer needs a login), PrusaLink over HTTP with the username and password you enter (sent
  as an API key when there is no username), OctoPrint over HTTP with the application key you
  enter, Anycubic LAN mode over MQTT/TLS (its credentials request goes over plain HTTP on port
  18910), Elegoo Centauri Carbon 2 over MQTT with the access code you enter (found by a UDP probe),
  Elegoo Centauri Carbon over a WebSocket with no password, and Bambu Live Link over MQTT/TLS and
  FTPS with the access code you enter. Spooler reads them and asks them for status reports. Each
  secret is sent only to the printer it belongs to and is kept in `printer_codes.json`, a file
  only your user account can read, in Spooler's data folder.
  The one setting it changes is Moonraker's active spool, when you use Change Spool or Clear on a
  single-extruder Klipper printer. The TLS links to Bambu and Anycubic printers use the printers'
  self-signed certificates, so Spooler trusts a certificate the first time it sees it and keeps it
  in `printer_pins.json`. The first connection to a printer is therefore not verified, so it
  trusts your local network at that moment. After that, a printer that shows a different
  certificate is refused until you choose **Printer replaced – trust new certificate** on its card.
  The links to Elegoo printers are not encrypted, which is all the printers offer: the Centauri
  Carbon 2's access code crosses your network in the clear. On that printer Spooler also receives
  the replies sent to its other clients.
- **Open Filament Database** (`https://api.openfilamentdatabase.org`), a free community list of
  filament presets. Spooler contacts it only after you click **Find a community preset** in Add
  Spool and allow it; from then on Add Spool looks up by itself until you press **Revoke** in
  Settings > Presets. A lookup is a plain GET of the database's index and of the one preset you
  choose. Nothing about your spools, vendors, printers or account is sent. The index is kept for a
  day in the `ofd` folder in Spooler's data folder.
- **Bambu Cloud**, only when you pick it as the spool source and sign in. The token is kept in
  `bambu_auth.json` in Spooler's data folder.
- **GitHub**, to check for a newer release.
- **Files**: its presets in OrcaSlicer's user folder, its settings, log and history in
  `<OrcaSlicer data folder>/spooler/`. There it also keeps the printer access codes and keys
  (`printer_codes.json`), the pinned printer certificates (`printer_pins.json`), the last spool
  list it read (`spool-list.json`), its usage and booking records (`usage.json`), the presets it built for
  companion plugins (`profiles.json`, `keep_slots.json`), the filament matches you confirmed
  (`matches.json`), the setup guide's state (`wizard.json`), the Open Filament Database cache (`ofd`), CSV exports (`exports`) and, for
  Bambu Cloud, the sign-in token (`bambu_auth.json`). It also keeps `presence.json` (that
  Spooler runs, its version and Spoolman address without credentials) and, only while a companion
  plugin asks for it, `stock.json` (the live spool list). It reads `presence.json` and, when available,
  `prints.json` from the `u1control` and `kobracontrol` folders in OrcaSlicer's data directory.
  Prints that U1 Control and Kobra Control booked are also copied into `history.json` (see
  **Print history from U1 Control and Kobra Control**). Plugins also find each
  other through OrcaSlicer's in-memory plugin
  list, which holds the same kind of information as `presence.json`. Every plugin can read that
  folder. Printer access codes are kept there, never sent anywhere
  but the printer. The log never holds what the pages send (passwords, codes); addresses have
  any `user:password@` removed and secret-looking values masked, so it can be attached to a
  bug report.

- **Print history from U1 Control and Kobra Control**: Spooler copies prints that those plugins
  already booked into `history.json`, in Spooler's data folder. It never books them and has no
  undo for them, so importing changes no spool balance. Who debits Spoolman: U1 Control for
  the Snapmaker U1, Kobra Control for an Anycubic Kobra, and Spooler only for the printers listed
  under Spoolman above. The history is local: this import sends nothing anywhere.
  - **What is kept.** Per print: the file name without its folder, the printer name the companion
    reports (for a Kobra, its model when there is no name), the finish time (U1 prints also the
    start time), the Spoolman address and each spool's ID and grams. The address is stored in
    normalized form (scheme, host, port and path) without user name or password. The name is cut
    from the first 80 characters of the file path before the folder is dropped, so a very long
    path can shorten it. A Kobra slot with no linked spool is kept only as its position and
    grams, and only together with at least one confirmed slot. A one-way digest also identifies
    the job (U1: printer address and job path, made by U1 Control; Kobra confirmed prints: file,
    printer, model and Spoolman address, made by Spooler). It only tells two records apart and
    does not replace the stored address. The printer address and the file's folder are not kept.
    A CSV export from Stats (the Spoolman in Settings, for the period you choose) holds the print
    name as stored, never the full path, plus printer, finish time, result, spool ID, spool name,
    material, colour, grams, cost and waste figures. It has neither the Spoolman address nor the
    digest.
  - **Where the label, material, colour and cost come from.** The history origin is the Spoolman
    the companion booked in. The companion's file holds only spool IDs and grams, so Spooler adds
    the rest when it imports, from the spool list it has already loaded. This works only when
    the print's Spoolman is the one in Settings and the spool is active (not archived) and has
    a unique ID. Otherwise label, material, colour and cost stay empty.
  - **Cost is separate and is an estimate.** It is the spool's price divided by its weight and
    multiplied by the grams, using the filament's price and weight when the spool has none. It
    is not what you paid, and a price saved in history is not updated when Spoolman's price
    changes. A missing price or weight leaves only the cost empty: the label, material and colour
    stay. A price of 0 is valid and gives a cost of 0. A negative price or a weight of 0 or less
    gives no cost.
  - **Which Spoolman is imported.** U1 receipts carry a digest of their server and are imported
    only when it is the Spoolman Spooler uses now (never with Bambu Cloud as the source), and
    only while booking is not set to off. Kobra prints are imported whatever Spoolman they name,
    and without a setting; for another Spoolman they keep that address but get no label,
    material, colour or cost. Stats shows only the Spoolman currently in Settings, plus entries
    that never recorded one.
  - **The 200 limit is a reading window, not retention.** Each companion lists its last 200
    prints and Spooler reads at most those. It ignores a U1 file over 1 MiB (the Kobra file has
    no size check). Spooler adds no row limit to `history.json`. A print that left the window
    before Spooler read it is not recovered. Importing makes no request to printers or Spoolman,
    so it cannot fill that gap.
  - **Confirmation per position (Kobra).** A confirmed Kobra print can gain slots later. Spooler
    accepts the new list only when the print's identity and every earlier slot, linked or not,
    match exactly and at least one slot is new; otherwise it keeps what it has. Earlier rows and
    prices are never recalculated, even when a cost was unknown. A print with no confirmed
    slot is not saved yet. Older unmarked Kobra records are final on first sight, and a print
    whose ID appears twice in the file, or collides with an unreadable history entry, is skipped.
  - **Late data depends on the source.** A U1 print is imported at once, even before the spool
    list is loaded. If the receipt later lists more toolheads under the same receipt ID, Spooler
    adds them, and it can fill a missing label or cost on a toolhead it saved without one, while
    the receipt is still in the window. It never changes a saved toolhead's spool or grams. For
    a print on Spooler's own Spoolman, a confirmed Kobra print is not saved until the spool list
    is loaded and each of its spool IDs matches exactly one active spool.
  - **Retries.** An unreadable `prints.json` or `history.json`, or a busy booking lock, is tried
    again on the next check. A U1 retry list holds at most 200 prints in memory only, and is
    dropped when the Spoolman or the data folder changes, booking is turned off, or Spooler
    restarts.

- **G-code from Spoolman** (off by default, Settings > Presets > G-code from Spoolman): when on,
  `filament_start_gcode` and `filament_end_gcode` from a filament's `orca_settings` field go into
  its OrcaSlicer presets and so run on your printer. Anyone who can edit your Spoolman can then put
  commands in your prints. Spooler caps each text at 4000 characters, removes control and invisible
  formatting characters, writes it only into those two keys, says in OrcaSlicer's notifications
  which filament's presets carry it, and never sends G-code back to Spoolman. It doesn't judge
  what the G-code does: leave the setting off unless you trust everyone who can edit your Spoolman.

Spooler downloads no code and starts no programs, except your web browser when you open a link. It declares its folder, threads and fixed addresses
to OrcaSlicer when it loads, and OrcaSlicer asks before it reaches anything else.

## Supported versions

Only the latest release gets fixes.
