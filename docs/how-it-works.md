# How Spooler works

A tour for contributors. The code is the package `plugin/spooler/`, one module per domain (`__init__.py` lists
them), and the compiled page sits next to it as `plugin/spooler/app.html`. The modules and their section comments
(`# --- ... ---`) follow the same order as this page.


## The page

The tab, the spool window and the Settings window show one Vue 3 page (the shared Orca UI
foundation, the `@orca-plugins/ui-foundation` dependency pinned by tag in `ui/package.json` to a release of github.com/bloodf/orca-ui-foundation, with its licences, Lucide icons and the Manrope font included). `ui/` builds it into a single offline HTML file; `scripts/embed_ui.py`
writes it to `plugin/spooler/app.html`, which the wheel ships as `spooler/app.html` and `ui_page()` reads, and records
its hash, size and the bundled licences in `plugin/spooler/ui_build.py`. The page's script is served deflated and
base64-encoded and unpacked in the page by `scripts/page_loader.js`: the raw page is about 1.6 MB, over the 1.5 MB
OrcaSlicer's WebView2 shows on Windows, and the packed one is about 0.7 MB. `embed_ui.py` fails the build over 90% of
that limit. `page_html()` fills
the boot JSON: which surface (`tab`, `main`, `settings`), the saved settings, the host language and the
user's language choice (`ui_language` in the settings file). The message contract with the plugin is the
same as before: the Settings view tags its messages `view: "settings"` inside the tab.

## Presets from Spoolman

OrcaSlicer's plugin API can't create presets, so Spooler writes them as a **local preset bundle**
and asks OrcaSlicer to reload it:

1. `load_spools()` reads the spools from Spoolman (or Bambu Cloud).
2. `profile_files()` makes one preset per stocked filament per printer. Each one starts from the
   closest preset OrcaSlicer already has for that printer (`best_parent()`), and carries the
   filament's colour, vendor, temperatures, density, diameter, cost, Spooler's calibration fields
   and its `orca_settings`. `flat_preset()` writes it as a standalone copy: the parent's whole config
   (read on the UI thread by `parent_configs()`, once per parent and again on Sync Presets), Spooler's
   values on top, `"inherits": ""` and a `filament_id` of its own (`spooler_filament_id()`, `SPL` plus a
   hash of the preset's key). OrcaSlicer's "sync from AMS" only loads standalone presets
   (`PresetCollection::get_preset_base()`), matched by `filament_id`. A parent whose config wasn't read
   is still inherited. A filament no preset of the printer fits (`best_parent()` gives `""`) is left out
   on that printer; `profile_files(unmatched=...)` collects their names, and Sync Presets lists them
   after the count (`synced_text()`, five at most, all of them in the log).
3. `profile_sync()` writes them to `user/<account>/_local/spooler/` and calls
   `orca.host.preset.bundles.reload_local("spooler")`. A bundle OrcaSlicer refuses is retried
   only after `PROFILE_RETRY` seconds. The files of the last accepted bundle are read first and
   put back when writing or the reload fails (`bundle_files()`, `restore_bundle()`); its digest
   and `profiles.json` only change once OrcaSlicer took the new one.

Only keys that exist in OrcaSlicer's `PrintConfig.cpp` go into a preset: one unknown key makes
OrcaSlicer refuse the whole bundle.
`preset_problem()` checks each preset before the bundle is written (known keys only, every value a list
of text, number settings one finite number, percentage or `nil`); a preset that fails is left out and
logged instead of taking the bundle down.

Settings > Presets (`presets` in the settings file, `parse_presets()`) changes two things:

- **Per spool** (`per_spool`): `spool_profile_names()` makes one preset per spool not archived,
  `<filament> #<spool id> @<printer>`, for the printers `spool_targets()` gives it: the spool's
  `use_with` extra field (a JSON list of printer presets, or names typed in Spoolman's form), else the
  printer it is loaded on (`loaded_targets()`: Printer tab slots and Live Link trays, matched to a
  printer preset by host address), else every printer. Preset names are then keyed
  `(filament id, printer preset, spool id)`; `profiles.json` keeps one preset per filament and printer
  (the lowest-numbered spool's) under `"filaments"`, and each spool's own under `"spools"`. Send to Spoolman still writes to the filament, which every spool of it
  shares. Switching renames every preset: OrcaSlicer refuses a reload that removes or renames the
  selected preset while it has unsaved changes ("A modified selected preset was removed or renamed"),
  and the usual back-off retries it.
- **Advanced tuning** (`tuning`, `materials`): per material (`tuning_for()`, the longest row name the
  material starts with), the base preset to inherit (`tuned_parent()`, by the name before "@", on each
  printer that has it, else `best_parent()`) and `TUNING_KEYS` values, set before the filament's
  calibration fields and `orca_settings`, which win. Off, `profile_files()` makes exactly the presets
  it made before.

## Changes the other way

OrcaSlicer won't save over a plugin's preset, so edits reach Spoolman in two ways:

- **Unsaved edits** of a Spooler preset are read every 10 seconds while the tab is open
  (`auto_send()`), and sent once they have stayed the same for one tick. The calibration keys
  (`CALIBRATION_KEYS`) are held back and offered on the page unless `save_calibration` is `auto`.
  Opening a project is not an edit: OrcaSlicer selects the installed preset of the project's first
  filament and puts the project's values over it as unsaved changes. `project_opened()` (on
  `ProjectOpened` and `NewProject`) notes those values, and `auto_send()` leaves each one alone until it
  changes or is discarded; from `ProjectClosed` to `ProjectOpened` (`project_closing()`) nothing is sent by
  itself. Spooler loaded after the project counts what is unsaved at its first read as the project's.
- **A saved copy** of a Spooler preset (`PresetSaved`) has its changed settings offered on the
  page for Save to Spoolman or Skip (`send_saved_copy()`, `answer_calibration()`). The
  `save_calibration` setting can send them at once (`auto`) or never (`never`) instead.
- **Send to Spoolman** in a spool's detail (`start_send(chosen=...)`, `chosen_changes()`) acts on the
  preset picked there (`spool_presets()`): its unsaved edits when it is the preset open in the filament
  settings, else, for a linked preset of your own, its saved settings that differ from the preset
  Spooler would build (`build_preset()`). Presets are read on the UI thread, where the page's messages
  arrive; the write runs on a worker.

Unsaved edits are the edited copy against `get_selected_preset()`, the saved preset it was made from.
`find_preset()` can't be used for that: for the selected preset it returns the edited copy itself
(`PresetCollection::preset(idx, real=false)`), so the comparison would never show a change.

A spool linked to your own preset (`orca_filament_preset`, a text extra field on the spool, else on
its filament, JSON-encoded like every Spoolman extra value; `linked_preset()`) gets no Spooler preset
on the printers it fits (`link_fits()`: `is_compatible` for the selected printer, the preset's
compatible printers for another, both read with the snapshot on the UI thread; `profile_files()` skips
it there), and `profile_for_spool()` answers the linked name on those printers, so Load Printer
Filaments and Keep Slots Synced pick it. The editor offers your own filament presets
(`user_filament_presets()`, read with the snapshot on the UI thread) and adds the field to Spoolman the
first time one is saved.

`send_changes()` writes density, diameter and cost to Spoolman's own fields and everything else to
the filament's `orca_settings`, in the section for that printer. A value that changed in Spoolman
meanwhile is kept: the filament is read again just before the PATCH and the edit is merged
three-way (`merge_settings()`, removals included). From Spoolman 0.26 only `orca_settings`
is sent in the filament's extra fields. Earlier versions replace that entire map and receive
the latest fields with the changes applied. The spool editor uses the same rule for filaments.
Spools gained individual field updates earlier, in 0.22. Spoolman has no precondition for
a PATCH, so another change after the final read can still be overwritten.

## One source per operation

Spoolman ids are only unique inside one server. A send, a card action, a booking or a refresh
pins the source it started on (`pinned_origin()`): every request goes to that address, and once
the source or address in Settings changes (`current_origin()` bumps a generation and drops the
cached spools and preset names), it stops before its next request with `OriginChanged`. Lists
sent to the page carry the generation, and the page sends it back with card actions, bookings and
Change Spool, so ids picked from an old list are refused.

## Booking filament use

Bambu Live Link prints are booked here; PrusaLink, OctoPrint and Klipper printers without their own booking are asked first.
Prints on `auto-` printers that book themselves (u1control books the U1, Moonraker with its Spoolman
integration books other Klipper printers) are never sent to Spoolman: `usage_finish()` only notes
them in `history.json` (`_record()`), from the job file's grams, so the Stats tab shows them.
If the spool list is unavailable, the worker retries the same run. A write failure leaves the
run eligible for retry. The history write precedes the completed marker in `usage.json`.

For Moonraker jobs, Spooler compares per-tool weights with the total and the number of
materials, colours and preset names. Missing weights must keep their positions. When only
the total is available, or those fields disagree, Spooler checks the G-code footer. A total
by itself cannot identify the active spool in a multi-filament job. If the footer also
lacks a usable breakdown, Spooler leaves the slice plan or manual entry in place. It
applies the fraction printed before rounding grams for booking.

U1 Control can also share up to 200 confirmed prints in the local `u1control/prints.json` file.
While usage is enabled, `u1history.note_u1_prints()` reads receipts for the selected Spoolman on
the peer heartbeat. It needs neither a printer connection nor a new inventory request. A receipt
ID identifies one print across restarts and partial toolhead retries. Matching an independent
live estimate requires the same server, a digest of the printer address and job path, and print
times consistent with the same run. The confirmed weights take precedence in either arrival order.
Repeated uses of the same path remain separate prints. The cached spool list can supply names and
costs after a server outage. If two active spools share the same ID, Spooler keeps the
confirmed weight and waits for a unique record before filling in the name and price.
It never replaces a confirmed price. The receipt reader has no booking or Undo path.

Anycubic printers report no print state to Spooler; the Kobra prints Kobra Control books are noted
from its `prints.json` instead (see Presence). Each booked print records the Spoolman
it belongs to and is only booked there; prints recorded before that are left for booking by hand.
Each row is saved as `sending` before its request (`_send_row()`); a request that may have been
applied (timeout, dropped connection, server error) or a state that couldn't be saved leaves the
row `unknown`, which is never sent again by itself: the page asks you to check Spoolman and say
whether it was applied. Undo adds the grams back with `PUT spool/<id>/use` and a negative weight,
one SQL update on Spoolman's side, and is refused unless Spoolman reports 0.18 or newer.
Each file is replaced atomically. When `history.json` is missing or damaged, a valid
`history.json.bak` can restore the last saved list. Deleting only the primary file
therefore does not reset the history. Spooler preserves damaged bytes before repair
and refuses to replace an unrecognized format or a file it cannot read.

## Printers

Printers come from the host address on your OrcaSlicer printer presets (`auto_printers()`), plus
the ones added by hand for Bambu Live Link:

| Printer | How | Code |
|---|---|---|
| Snapmaker U1 | Moonraker `print_task_config` | `head_tray()` |
| Klipper filament changers | Moonraker `lane_data`, spool ids from same-named `AFC_lane` objects | `afc_lane_spools()`, `lane_units()` |
| Other Klipper | Moonraker's Spoolman integration | `moon_report()` |
| Anycubic Kobra X | LAN mode MQTT/TLS | `kx_report()` |
| Elegoo Centauri Carbon 2 | UDP probe, then MQTT with the access code | `elegoo.report()` |
| Elegoo Centauri Carbon | UDP probe, then SDCP over a WebSocket | `elegoo.report()` |
| Bambu Lab | Live Link, MQTT/TLS + FTPS | `live_apply()` |

Moonraker, Anycubic and Elegoo report every slot each time, so their reports replace the printer's units
(`live_apply(..., full=True)`); Bambu reports are deltas and are merged. MQTT packets over
`MQTT_MAX` bytes or with a malformed length are refused before their body is read, and a packet
must arrive whole within `PACKET_SECS`.

Each slot is matched to a spool in the same order: the spool id the printer reports, the location
u1control binds (U1 only), the RFID tag, then vendor, material and colour (`slot_tray()`). An
Anycubic slot is matched to the spool Kobra Control binds with the location `<printer> S<n>`
(n = unit × 4 + slot + 1, `spool_at_kx_slot()`; the unit is the ACE's firmware box id, the spool holder
(box -1) the unit after the last ACE, so ACE 1 and a holder are S1-S4 and S5-S7; each unit reaches the page
with its `source`, `ace` or `holder`), else by material and colour (`kx_tray()`). A material-and-colour
guess never names a spool linked by hand to a slot: one whose location is `<printer> T<n>`, `S<n>`, `C<n>`
or `A<n>` for a printer Spooler knows (`unbound()`), since that spool is in the slot it is linked to. A slot's
percentage is only ever the printer's own reading; a Spoolman spool's weight is shown as Spoolman's.
The ACE's `consumables_percent` counts only for a slot with no Spoolman spool, and only below 100:
the ACE answers 100 for every spool it can't measure.

A single-extruder Klipper printer whose Moonraker has no Spoolman integration (its active-spool
endpoint answers 404) and no MMU gets one extruder slot set by hand (`moon_entry()`, `found["solo"]`).
Happy Hare counts as an MMU only when its `mmu` object reports gates, or says it is enabled without
giving a gate count (`mmu_present()`).

**Assign spool** on a U1 toolhead, an ACE slot or a CANVAS slot (`slot_bind()`, the `bind` and
`unbind` card actions) writes the spool's Spoolman location: `<printer> T<n>` (read by U1 Control),
`<printer> S<n>` (Kobra Control) or `<printer> C<n>` (Spooler itself), and clears that location
from any other spool that holds it. Once U1 Control or Kobra Control publishes the other printers' names
(`"locations"`, below), only exact links are cleared (a U1's looser "<anything> U1 T<n>" form is read,
never cleared); without them every link that binds the slot is cleared, as before. For a U1 toolhead or an ACE slot the name is the one U1 Control or Kobra Control
publishes for that printer's address (`"locations"`, below), else the printer model, except for the
printer Kobra Control shows: there Kobra Control's presence names the printer (`"printer": {"host",
"name"}`), and Spooler writes and reads that name, so a printer renamed in Kobra Control still links
both ways (`location_names()`). A CANVAS slot links under the card's own name (the name given on the
Printer tab, else its preset's); it also reads links under the model name while no other card shares
that preset. On a Bambu or Flashforge printer on Live Link it writes `<card name> A<n>`, read by Spooler itself.
For a Flashforge card n is 1 to 16, and the slot must be one the printer reported on its last poll, loaded to
link (`ff_offers()`): anything else is refused before Spoolman is read. It writes nothing to the printer and is
refused for other printers.

**Several printers of one model.** U1 Control and Kobra Control publish in their presence every
printer they know and the name its slot links use:
`"locations": [{"host": "<address as typed: 10.0.0.5 or http://10.0.0.5:7125>", "name": "<printer name>"}]`.
Spooler reads at most 32 entries per plugin, each a short `host` and `name` string (others are
skipped), and compares addresses by host name and port, as it does for `"printers"` and Kobra's
`"printer"`: scheme, case and path are ignored, and the port counts when both addresses give one, so
two printers behind one host on different ports (two Moonraker instances on one Pi) stay apart. An
address with no port matches the same host on any port, because each plugin may reach a device on its
own port (Kobra Control's MQTT, Spooler's 18910). A plugin that publishes `"locations"` for several
printers on one host should therefore give each address its port.

Spooler checks both the publisher and the address when reading, writing or clearing slot links
(`slot_locations()`). A Kobra card uses the companion supplying its ACE or holder report, or Kobra
Control for a direct LAN connection. A U1 uses U1 Control. A CANVAS card uses its own name. Multiple
names from the same companion for the same printer remain valid. For example, while a Creality and
a Kobra share an address in the published lists, replacing `Workshop S1` on the Kobra leaves
`K2 Oficina S1` untouched, even before the next presence check.

The U1 plate check reads the current publications each time it verifies a toolhead. When two companions
claim the same name, a spool at that location still reserves the head but cannot confirm it. The plate
shows the quantity as unknown even if a matching spare sits on the shelf. Other heads without a link
or a matching toolhead location still use ordinary stock matching.

For an ACE or holder supplied by a companion, Spooler updates the trays, publisher, device ID (when
available) and names together. For U1 toolheads and Kobra slots, including direct LAN connections,
Spooler rechecks the card, address and current publications after reading from Spoolman, before
assigning or unassigning a spool and before clearing each previous occupant. This also protects
older links such as `Shed U1 T1` when another printer starts publishing that name.

If Spooler detects a handover before the first write, refresh the card and check the slot before trying
again. If Spoolman already accepted the link, Spooler stops the cleanup and asks you to check the
slot in Spoolman. Each write is a separate PATCH. Completed writes stay saved. A change after the
last check for a PATCH can still race that request. If two companions claim
every available name, give the printers different names and refresh before assigning a spool.

Kobra Control writes its presence file before it updates the mesh. The file's slot names take priority
over a mesh display name or explicit `link_name` for the same host and session. A file from a different
session can keep an MQTT connection reserved, but its names and trays do not override the new mesh.
When the addresses match unambiguously, Spooler reads a missing device ID from the presence file
without replacing the mesh report's slots or holder. Conflicting IDs keep the connection reserved and
block edits until the reports agree. Older companions that omit the ID still work. If a known ID changes
or disappears during an edit, refresh the card before trying again.

Spooler remembers which active addresses each companion has listed across presence checks. A U1 or
direct LAN Kobra that was never listed can still use its model even if the same companion lists
another printer under that model. Once listed, it loses that fallback while another host alone claims
the name. A companion can explicitly publish the same name for both hosts. A Kobra tray report
without names cannot claim another host’s model. A named U1 prefers its first published name over
the generic model when both have a spool at the same toolhead. Once the companion
names an ACE or holder, only its published names identify those slots. The model counts if explicitly
listed. This keeps a different printer's old model name from becoming a link when its companion leaves.
Upgrading Spooler does not rewrite existing locations. U1 Control and Kobra Control handle their own
renames. If an old location uses an unlisted model name, check the spool before assigning it again.

A spool can appear again as a material and colour suggestion once its location is no longer known
to belong to a printer. This does not link it to the slot or book any filament. Kobra Control handles
Kobra print usage. A slice plan books the printer it was sliced
for when that printer is linked; it stays for a reprint until the next slice. A loose U1 suffix cannot override another printer’s published name.
Spooler refreshes the names from running companions on each beat (`watch_peer_links()`).
When a companion stops, its aliases disappear. The history of listed addresses stays in memory
until the card leaves the active printer list or Spooler restarts.

**One rule for both sides:** the spool's Spoolman location is the only record of which spool is on a
slot. No plugin keeps links of its own, so a slot linked from two sides holds whichever location was
written last, and every tab shows that after its next read. Each plugin re-reads Spoolman every 30 s
while its tab is visible (10 to 300 s, or off, in its Spoolman settings), and right away when another
plugin says it changed a link (below).

Single-extruder Klipper printers can have their active spool changed from the Printer tab
(`moon_set_spool()`, which posts to Moonraker's `/server/spoolman/spool_id`). It checks the printer
again first and refuses the U1 and lane printers.

### Elegoo Centauri Carbon

`elegoo.py` reads both models, and `printer_kind()` finds them by their answer to a UDP probe. A
CANVAS slot is the spool at the location `<printer> C<n>` (n = unit × 4 + slot + 1), else it goes
through `slot_tray()` with the reported brand, or, when no spool of that brand fits, with the one
filament of that material in exactly that colour (`_any_brand()`). Their prints are shown but not
tracked (`live_apply(..., track=False)`): the printers report no filament used per slot. With no
CANVAS connected, `report()` gives one unit with `"source": "holder"` and one slot: the spool at
`<printer> C1`, else an empty slot. The card is marked `single`, so the page offers **Assign spool**
on that slot while it reads empty (#240). A single-nozzle Flashforge is marked `single` the same way.

The Centauri Carbon 2 serves few registered clients, but any connection to its broker may subscribe
to every client's replies. Spooler subscribes to `elegoo/<serial>/+/api_response` and `api_status`,
and registers only when the status or the CANVAS has gone unanswered for `CC2_QUIET` seconds, after
listening for `CC2_LISTEN`. Only the status (1002) and CANVAS (2005) reads are sent.

The first Centauri Carbon is polled for its status (command 0). The CANVAS command (324) is repeated
only on a printer that answered it, since its firmware can crash on repeated unknown commands.
Until that command is answered in a session, a printer never asked (it was printing) or one that
never answered shows the spool holder slot. A printer that answered before shows no slot until it
answers again, and the first answer of a session is waited for, so the card does not switch between
the spool holder and the CANVAS.

### Anycubic debug capture

Booking Anycubic prints needs their print-status messages, which aren't documented. Add
`"kx_capture": true` to Spooler's settings file (`spooler_settings.json` in Spooler's data folder; there
is no switch for it in Settings) and restart OrcaSlicer. Each Anycubic session then logs every
MQTT message type once (`kx_capture()`): its keys and a sample with serials, tokens, addresses and
credentials replaced (`kx_redact()`), and asks for the `info` report every 20 seconds. Remove the
key to stop. See [kobra-booking.md](kobra-booking.md).

## Keep Slots Synced

`KeepRun.step()` is one pass: read the printer's lanes, plan with `keep_plan()`, and select each
changed slot with `orca.host.preset.filament.begin_update()`. Two drivers share it, and
`_keep["run"]` holds the only one running:

- **Plugins > Run > Keep Slots Synced** (`SpoolerKeepSlots.execute()`) on OrcaSlicer's Script
  worker, waiting with `asyncio.sleep`. Running it again stops whichever loop is running.
- **Automatic** (`auto_keep_slots`, off by default): `auto_keep_check()` runs after every snapshot
  of the presets (`refresh_snapshot()`, on the UI thread) and when the setting is saved, and starts
  `KeepRun.run_auto()` on a daemon thread once a snapshot exists. The thread idles while no printer
  with a host is selected. Stopping it sets an event, so its wait ends at once. The manual action
  stops it for the rest of the session (`_keep["auto_off"]`); unticking the setting stops it and
  clears that, so ticking it again starts it.

OrcaSlicer's docs say `begin_update` is for the Script worker only, but 2.5.0's code marshals the
call to the UI thread without checking the caller. A slot change that fails on the automatic thread
is logged once per slot and error; one whose error says the thread is not allowed turns the
automatic loop off for the session with a notification pointing at Plugins > Run.

## Working with u1control

On the Snapmaker U1, [u1control](https://github.com/bloodf/u1control) can run next to Spooler. They
share files in `<OrcaSlicer data folder>/spooler/`:

- `profiles.json`: every Spooler preset by filament and printer, and with presets per spool by spool
  too, so u1control (and kobracontrol's printer agent) pick the same one; `"ids"` gives each preset's
  `filament_id`, which their printer agents report so OrcaSlicer's "sync from AMS" loads that preset.
- `keep_slots.json`: refreshed while Keep Slots Synced runs, so u1control leaves the slots alone.

u1control binds a toolhead's spool as the Spoolman location `<printer name> T<n>`. Spooler reads
locations and changes one only when you move a spool from its card (with a second click when
that unlinks a toolhead) or use Assign spool on a toolhead, and books no filament use on the U1:
u1control does that.

### Presence and the stock list

OrcaSlicer's plugin API can't list loaded plugins, pass messages between them or hide a tab; its
data folder is shared by all plugins. So from load to unload Spooler rewrites
`<OrcaSlicer data folder>/spooler/presence.json` every 5 seconds (`"state": "active"`, a new
`session` per load, the process id and the Spoolman address without user name or password), and
says `"stopped"` when it unloads. OrcaSlicer calls `on_load` even when the Spooler page is turned
off in its Plugins dialog, so presence keeps running then.

Each presence also carries `"links"`: the time (unix ms) that plugin last linked or unlinked a spool,
0 when it hasn't. Spooler moves its own on Assign / Unassign and on a typed Move; on every beat it reads
U1 Control's and Kobra Control's, and when one moved since the last beat, it tells the open page to
re-read Spoolman (`watch_peer_links()`). U1 Control and Kobra Control do the same with Spooler's.
Older plugins without `"links"` still sync on the timed refresh.

Spooler does not book the filament of Anycubic Kobra prints; Kobra Control does. If Spooler ever
books them, it must publish `"books": ["anycubic"]` under `provides` in `presence.json` in the same
change, so Kobra Control stops booking in that Spoolman and no print counts twice.
Kobra Control lists each print it booked in `<OrcaSlicer data folder>/kobracontrol/prints.json` (the
last 200: id, finish time, file, printer name and model, its Spoolman, grams and spool per slot). On
every beat, when that file changes, `note_kobra_prints()` imports new prints into `history.json`.
For version 1 records marked `confirmed_slots: true`, the same print ID can acquire more confirmed
slots after a retry. Spooler accepts additions only when the original identity and every earlier
slot agree. It preserves each recorded cost. Older unmarked records remain final. Slots without a
linked spool keep only their position and grams in `history.json`, with no cost or usage row, and Stats leaves them out. A print in Spooler's own Spoolman waits until Spooler has read its spools,
so its labels and costs are filled in. For confirmed slots, a repeated active spool ID
also delays the import until the catalogue identifies a single spool. Imported quantities keep the hundredths of a gram
reported by Kobra Control. Importing history does not change spool balances.

u1control does the same in `<OrcaSlicer data folder>/u1control/presence.json`, and
kobracontrol (Anycubic Kobra X) in
`<OrcaSlicer data folder>/kobracontrol/presence.json`. Only while one of those files is active,
fresh (20 s), of this OrcaSlicer process and asks for the stock (its tab shows it) does Spooler
write `stock.json` next to its presence: the live spools from its own Spoolman reads, with low
stock and "use first", at most every 30 s or when a peer asks for a refresh. One file serves both;
its `request` echoes u1control's request while u1control asks, else kobracontrol's. That read
creates no fields and writes nothing to Spoolman or a printer. Each peer links a spool with its own
commands and checks (kobracontrol as the Spoolman location `<printer name> S<n>`, which Spooler
never reads as a U1 toolhead); Spooler's role ends at the list. The full contract is in
u1control's `docs/spooler-contract.md`.

Each `spools` message to Spooler's page also carries `peers.u1control` (true only while U1 Control's
presence file is active in this OrcaSlicer process) and, when the list could not be read, an
`error_code` (`no_url`, `read_failed`). Spooler's "set the printer's spool" (Moonraker active spool)
refuses the U1: it has toolheads, so U1 Control's location binding is the only way a U1 spool is set.

## Testing without OrcaSlicer

`tests/plugin_loader.py` imports the plugin with a stand-in `orca` module and points its data folder
at a temporary one. `tests/fake_bundle.py` answers like OrcaSlicer's preset bundle. Printer and
Spoolman answers in `tests/fixtures/` were captured from real devices.
