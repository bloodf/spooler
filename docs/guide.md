# Spooler user guide

Every setting, rule and limit, in the order you meet them. The [README](../README.md) is the short
version; [install.md](install.md) has the install pictures.

## First run

Right after install, when no spool source is set up yet, Spooler opens a setup guide in a window of
its own, once OrcaSlicer has finished loading the plugin. It has five steps:

1. **Connect Spoolman.** Enter your Spoolman server address (for example
   `http://raspberrypi.local:7912`). **Next** saves it as your spool source. Nothing is sent to
   Spoolman yet.
2. **Check Spoolman.** Spooler asks Spoolman for its version and shows whether it answered at that
   address. Nothing is changed in Spoolman. You can continue without checking.
3. **Printers.** If U1 Control or Kobra Control is installed, it shows whether it is running.
   With one of them, Spooler shows that printer's slots and spool links, and that plugin shows
   Spooler's stock.
4. **Other printers.** Spooler also reads Klipper (Moonraker), Elegoo CANVAS, Anycubic in LAN mode,
   PrusaLink and OctoPrint printers from the addresses in your printer presets. You can check them,
   or add one, in the Printer tab.
5. **All set.** **Finish** closes the guide and your spools show in the Spooler tab.

**Next** and **Back** move between steps, and **Skip setup** closes the guide at any step. To see it
again, use **Plugins > Run > Spooler: Setup guide**, or **Open the setup guide** in the Settings
page. The guide appears by itself only when no source is set up yet, so it never shows for an
existing setup. The Settings page also holds the low-stock threshold, the cart button and how
weights are shown; open it any time from the **Settings** tab.

### Bambu Cloud as the source

In Settings, choose **Bambu Cloud** under **Choose your source**, enter your Bambu email and password, pick
Global or China, and enter the verification code if Bambu asks for one. Spooler never stores your
password, only the sign-in token Bambu returns, and **Sign out** removes it. See
[Bambu Cloud limits](#bambu-cloud-limits).

### Permissions

OrcaSlicer asks before a plugin does anything sensitive. Granting Spooler full access in the
permission dialog avoids repeated prompts; otherwise each new address it reads (Spoolman and each
printer) is approved once and remembered. Expect a prompt the first time the plugin connects to
Spoolman, Bambu Cloud or a printer, the first time it writes the filament presets into OrcaSlicer's
user folder, and the first time you click a reorder cart to open your browser.

## Filament presets

For each of your printers, every Spoolman filament with a spool in stock shows up under **User
presets** in the sidebar's filament dropdown, for example `3D Procer PLA Pérola @Snapmaker U1` and
`3D Procer PLA Pérola @Sovol SV06`. Pick it for a slot and OrcaSlicer sets the slot to the
filament's colour, so there are no colours to edit and no profiles to clone.

"Your printers" are the printers behind every printer preset with a host address (Printer settings >
Connection), plus the printer currently selected.

Each preset is a standalone copy of the closest preset OrcaSlicer already has for that printer, so
the printer's own tuning is kept (the copy is refreshed whenever Spooler rewrites the presets and on
Sync Presets, and its description says what it was copied from): Snapmaker SnapSpeed spools on the U1 get `Snapmaker PLA SnapSpeed @U1`, other
PLA gets `Generic PLA @U1 0.4 nozzle`, silk gets the silk preset, and so on. The vendor's own preset
wins when OrcaSlicer has one.

On top of that it carries the filament's colour, vendor, nozzle and bed temperatures (the bed
temperature on every plate type), density, diameter and cost from Spoolman (the filament's price,
else the mean price per kg of its spools in stock).

The presets follow Spoolman: new filaments appear, filaments whose spools are all archived
disappear, and changes are picked up on each refresh (every 30 seconds while the Spooler tab is
visible; Settings > **Source** > **Refresh Spoolman every** sets 10 to 300 seconds, or off). **Sync Presets** at the top of the Spools tab does it at once and rebuilds every preset, even when
nothing changed.

Spoolman spellings such as `PLA+`, `Silk PLA`, `HT-PLA`, `High Speed PLA` and `High Speed PETG` count
as the material OrcaSlicer's presets use (`PLA` or `PETG`). A filament whose material none of a
printer's presets has (`PEEK`, for example) gets no preset on that printer. Sync Presets then names
those filaments after the count, up to five, with the rest in the log. Give their material a base
preset in Settings > **Presets** > **Advanced tuning** (a row for the material with an Inherit from
preset) and the next sync makes them.

### Calibrated settings

Add a text extra field `orca_settings` to filaments in Spoolman (Settings > Extra Fields) and put a
JSON object of OrcaSlicer filament settings in it, either for every printer or in sections named
after part of a printer preset's name, `*` for all:

```json
{"*": {"filament_flow_ratio": "0.98"}, "Snapmaker U1": {"filament_max_volumetric_speed": 20}}
```

Supported: flow ratio, max volumetric speed, pressure advance, retraction length and speeds, Z hop,
ironing flow, speed, spacing and inset, nozzle and plate temperatures, the nozzle temperature range,
chamber temperature and minimal chamber temperature (`chamber_minimal_temperature`, a whole number
from 0 to 1500), fan speeds (also overhang and auxiliary fan, layers with the fan off and the
full-speed layer), the overhang fan threshold (`overhang_fan_threshold`: one of `0%`, `10%`, `25%`,
`50%`, `75%`, `95%`), the layer time the fan ramps up below (`fan_cooling_layer_time`, 0 to 1000 s),
slow-down settings (also `dont_slow_down_outer_wall`: `1`/`0` or `true`/`false`), the switches for
chamber temperature control, the overhang and bridge fan and slowing down for layer cooling
(`activate_chamber_temp_control`, `enable_overhang_bridge_fan`, `slow_down_for_layer_cooling`, also
`1`/`0` or `true`/`false`), minimal purge on
the wipe tower, shrinkage (also in Z), softening temperature, density, diameter, cost and notes.

The rest of the filament's **Setting Overrides > Retraction** are supported too:
`filament_z_hop_types` (one of `Auto Lift`, `Normal Lift`, `Slope Lift`, `Spiral Lift`),
`filament_retract_lift_above`, `filament_retract_lift_below`, `filament_retract_lift_enforce` (one of
`All Surfaces`, `Top Only`, `Bottom Only`, `Top and Bottom`), `filament_retract_restart_extra`,
`filament_retraction_minimum_travel`, `filament_retract_when_changing_layer` (`1`/`0` or
`true`/`false`), `filament_wipe` (`1`/`0` or `true`/`false`), `filament_wipe_distance`,
`filament_retract_before_wipe` and `filament_retract_after_wipe` (percentages, e.g. `"70%"`),
`filament_long_retractions_when_cut` (`1`/`0` or `true`/`false`),
`filament_retraction_distances_when_cut`, `filament_retract_length_toolchange` and
`filament_retract_restart_extra_toolchange`. Like the retraction length and speeds, Z hop and the
ironing settings, each of them also takes `"nil"`, which clears the override so the printer's own
value applies again. `"nil"` is refused for every other key.

Other keys are ignored, and so is a value OrcaSlicer doesn't take (text that isn't one number, say
`"0,95"`, for a number setting, a threshold not in the list, a number out of range). Spooler says
each one once, in OrcaSlicer's notifications and in its log, naming the filament and the key.

#### Filament start and end G-code

Version 0.43.0 added this option along with the four keys `dont_slow_down_outer_wall`,
`overhang_fan_threshold`, `fan_cooling_layer_time` and `chamber_minimal_temperature`.

`filament_start_gcode` and `filament_end_gcode` in `orca_settings` are used only when **Settings >
Presets > G-code from Spoolman** is on. It is off by default. Spoolman may be shared or reachable
by other people, and this text runs on your printer every time the filament is used, so turn it on
only if you trust everyone who can edit your Spoolman. Off, those keys are ignored and Spooler says
so once per filament. Changing the source or address turns the switch off. Testing the new connection
does not grant permission. Enable the switch again only if you trust the new server's editors.

```json
{"*": {"filament_start_gcode": "SET_PA_NONLINEAR OFFSET=0.11 VELOCITY=1.5 TIME_OFFSET=0"},
 "0.6 nozzle": {"filament_start_gcode": ["M400", "SET_PRESSURE_ADVANCE ADVANCE=0.03"],
                "filament_start_gcode_mode": "replace"}}
```

- A value is text or a list of lines (joined with line breaks), up to 4000 characters per key.
  Longer text, or anything else, is ignored. Control characters (other than tab and line breaks)
  and invisible formatting characters are removed.
- By default the text is added after the inherited preset's own G-code, so the vendor's lines stay.
  `"filament_start_gcode_mode": "replace"` (or `filament_end_gcode_mode`) replaces them instead.
  When Spooler couldn't read the parent's settings, the key is skipped (with a notice) and the inherited
  G-code stays, so the vendor's lines are never lost.
- Per-printer and per-nozzle sections work as for the other keys.
- The first time a preset gets G-code from a filament (or the text changes), Spooler says so in
  OrcaSlicer's notifications, naming the filament.
- G-code is only read from Spoolman. Editing it in OrcaSlicer never sends it back.

Spooler adds its calibration fields to Spoolman's filament form, for the values people calibrate
most. They apply to every printer; a value in `orca_settings` (for every printer or for one) wins
over them, and an empty field leaves the preset's own value. **Flow ratio**, **Pressure advance** and
**Max volumetric speed** are always added. The other six are added only after you turn on
**Settings > Presets > More calibration fields in Spoolman**, which is off by default: a field
added to Spoolman stays on that server's filament form for everyone who uses it, until someone
deletes it in Spoolman's settings. Turning the option off adds no more fields and removes none, and
values already typed into a field still go into the presets. Like **G-code from Spoolman**, the
option is turned on for one Spoolman address: after you change the address it is off, and shown off
in Settings, until you turn it on again for the new server, so no fields are added there before you
choose to. Fields that server already has are read either way.

| Field | OrcaSlicer setting | Takes |
|---|---|---|
| **Flow ratio** | `filament_flow_ratio` | a number |
| **Pressure advance** | `pressure_advance` (also turns pressure advance on) | a number |
| **Max volumetric speed** | `filament_max_volumetric_speed` | a number, mm³/s |
| **Adaptive pressure advance** | `adaptive_pressure_advance` | `true` (also turns pressure advance on), `false`, or empty |
| **Adaptive pressure advance measurements** | `adaptive_pressure_advance_model` | `PA,flow,acceleration` sets separated by `;` |
| **Static pressure advance for bridges** | `adaptive_pressure_advance_bridges` | a number with a point, up to 2 |
| **Retraction length** | `filament_retraction_length` | a number, mm |
| **Retraction speed** | `filament_retraction_speed` | a number, mm/s |
| **Deretraction speed** | `filament_deretraction_speed` | a number, mm/s (0: the retraction speed) |

**Adaptive pressure advance** is a text field rather than Spoolman's tick box, which can't be
emptied again once ticked. Type `true` to turn it on, `false` to turn it off even when the inherited
preset has it on, and empty the field to keep the inherited preset's value. When `orca_settings`
sets `adaptive_pressure_advance` for a printer, that value wins and the field doesn't turn pressure
advance on there.

**Static pressure advance for bridges** is a text field as well, so a value such as `0.0075` keeps
all its decimals. Spoolman's legacy number box rounds to 3 decimals; that also applies to
**Pressure advance**, so put a value with more decimals in `orca_settings` instead.

Spoolman's text field is a single line and drops line breaks, so type the measurements as sets
separated by `;`, for example `0.025,16,5000; 0.025,16,2000; 0.015,7.98,5000`. Each set needs three
plain numbers that pass OrcaSlicer's own check: PA under 2, flow over PA and acceleration over flow.
A value OrcaSlicer wouldn't take is left out, and Spooler says so once in OrcaSlicer's
notifications, naming the field and the filament.

The fields are read from Spoolman only. A change made in OrcaSlicer goes into `orca_settings` for
that printer (see below), which then wins over the field; the field itself keeps what you typed.

Cooling has no field of its own. Set the fan speeds per material under **Settings > Presets >
Advanced tuning** (**Fan speed, minimum** and **Fan speed, maximum**), or per filament in
`orca_settings`, for example `{"*": {"fan_min_speed": "60", "fan_max_speed": "100",
"fan_cooling_layer_time": "30"}}`. Editing the cooling settings of a Spooler preset in OrcaSlicer
sends them to `orca_settings` too.

### Sending a change back to Spoolman

Edit a Spooler preset in OrcaSlicer's filament settings and leave it a few seconds: while the
Spooler tab is open the change is sent to Spoolman by itself. To send at once, open the spool in the
Spools tab, pick the preset under **OrcaSlicer preset** in its detail (one per printer) and press
**Send to Spoolman**. It acts on the preset picked there, never on whichever preset was opened last,
and when that preset has no unsaved edits it says there is nothing to send rather than failing. Density, diameter and cost go to Spoolman's own fields; the other
settings go into the filament's `orca_settings` field, in the section for that preset's printer (the
field is created when Spoolman doesn't have it). The presets are then rebuilt, so the preset keeps
your change and shows no unsaved changes.

A setting changed in Spoolman meanwhile keeps Spoolman's value and stays unsaved in OrcaSlicer, for
you to send again or discard. Colour, vendor, material and name are changed in Spoolman. To send
only by hand, turn off **Send preset edits to Spoolman by themselves** in Settings > Source.

Opening a project doesn't count as an edit. OrcaSlicer shows a project's own filament settings as
unsaved changes of the Spooler preset when they differ from it (an older softening temperature or bed
temperature, say); Spooler doesn't send those, and doesn't ask about them with **Confirm before saving
preset changes to Spoolman** on either. A setting you change after opening the project is sent as
usual, and so is one of the project's values that you change. **Send to Spoolman** in a spool's detail
still sends everything the preset holds unsaved, the project's values included: discard them in
OrcaSlicer first if Spoolman should keep its own.

OrcaSlicer's Save on a Spooler preset makes a separate copy that no longer follows Spoolman, and it needs
a new name: OrcaSlicer suggests the Spooler preset's own name and refuses it ("The name cannot be the
same as a preset alias name"), so type another one. You don't need Save to keep a calibration (see
below). Spooler shows that copy's changed calibration settings at the top of the Spooler tab, with
Spoolman's value and the new one. Save to Spoolman writes them, so the Spooler preset has them after its next rebuild;
Skip leaves Spoolman alone and isn't asked again for the same values. Flow ratio, pressure advance
(the single value, and adaptive pressure advance with its switch, measurements and bridge value) and
max volumetric speed in unsaved edits wait in the same prompt; other unsaved edits are sent by
themselves. Settings > **Source** >
"Save calibrated values to Spoolman" can make this Automatically or Never instead.

To review every change before it reaches Spoolman, turn on **Confirm before saving preset changes to
Spoolman** in Settings > Source (off by default). Then nothing Spooler would send by itself is written
right away: unsaved edits and a saved copy's changes wait in the same prompt, which lists each setting
with the preset's value and the new one, until you press **Save to Spoolman** or **Skip** (the changes
stay in your preset). Calibrated values set to Never are still left out. **Send to Spoolman** in a
spool's detail is already your confirmation and works as before.

### Applying a change to every colour

Spoolman keeps each colour of a material as its own filament: Polymaker PLA Matte Red and Matte Blue
are two filaments. When other colours of the same manufacturer and material are in your spool list,
**Send to Spoolman** and the prompt show **Also apply to the other colours of <manufacturer>
<material> (n)**, with n the number of other colours. It is off each time until you tick it. Ticked,
the settings sent are also written into each of those filaments' `orca_settings` section for the
same printer (density and diameter into their own fields too). Each colour keeps its own colour,
name, comment, lot, price and spool weights, and its other settings. Manufacturer and material are
matched with case and extra spaces ignored; a filament with no manufacturer or material matches
nothing, and one whose manufacturer or material changed in Spoolman since the list was read is left
alone. The result says which colours got the settings and which could not be written.

### Using your own preset for a spool

If you already have a tuned filament preset of your own (pressure advance, flow, temperatures, cooling),
link it to the spool instead of using Spooler's preset. Open the spool's pencil (Edit Spool) and pick
the preset under **OrcaSlicer preset**: in the spool's part for that spool only, in the filament's part
for every spool of that filament. The list shows your own filament presets; you can also type a name.
Spooler stores the name in a Spoolman text extra field, `orca_filament_preset`, on the spool or the
filament (it adds the field the first time you save one). You can also fill that field in Spoolman
itself: the exact name of the preset as OrcaSlicer shows it under User presets.

- The spool's field wins over the filament's. Empty both to go back to Spooler's preset.
- The link is used on each printer your preset fits: for the selected printer, OrcaSlicer's own
  compatibility check; for another printer, the preset's compatible printers (a preset with none listed
  and no condition fits every printer). There Sync Presets makes no Spooler preset for the spool (with
  presets per filament: for the filament), and Load Printer Filaments and Keep Slots Synced pick yours.
  On a printer it doesn't fit, or when no preset of yours has that name, Spooler's own preset is kept.
- Limits of that check for a printer other than the selected one: Spooler can't evaluate a
  compatibility condition (such as `nozzle_diameter[0]==0.4`) there, so a preset that is limited only
  by a condition is used on the selected printer alone. And a preset's compatible printers are matched
  by the system printer preset's name (`Snapmaker U1 (0.4 nozzle)`), so one that lists only your own
  copy of a printer preset (`... - Copy`) is used on that printer only while it is selected. In both
  cases the spool keeps Spooler's preset on the other printers.
- A name starting with `_local/` (a plugin's preset, Spooler's own included) can't be linked.
- Send to Spoolman refuses a link set on the spool only: Spoolman keeps settings on the filament,
  which every spool of it shares. Link the filament, or keep the changes in your preset.
- Send to Spoolman works on a filament's linked preset too: unsaved edits are sent as usual; with none, the saved
  settings that differ from the preset Spooler would have made for the selected printer are written
  into the filament's `orca_settings` section for that printer.
- U1 Control and Kobra Control read the same field when they apply a toolhead's spool to the project.
  How OrcaSlicer's own "Sync filaments" treats a linked preset is up to each of them; see their docs.

## Spools tab

Each spool is one row: its drawn spool in the filament's colours, material, state chips and what is
left. Spools of the same filament (vendor, name and colour) fold into one row with their total;
click it to see each spool. Click a spool and its detail opens beside the list.

The search box matches name, location, lot number and comment, and `#12` finds spool 12. Beside it
sit a material filter and a colour filter that picks a colour family from swatches. **Filters**
opens the rest: manufacturer, grouping, sorting, **Show archived** (archived spools are listed
dimmed, and still never count for presets, the filament check or the printer slots) and **Closest
colour**, a picker that lists the 12 nearest spools.

Each row can show the spool's Spoolman comment, lot number and your own extra fields on a muted line
(hover for the full text). Settings > **Spool list** > **Display** switches each part of the spool list and of the
printer slots on or off; printer slots can show the loaded spool in full (manufacturer, grams left,
spool number, location, preset).

A spool added, changed, used or deleted in Spoolman shows on the Spools tab within a second or two,
over Spoolman's WebSocket; the timed refresh (30 seconds by default) stays as the fallback. It pauses
while Spooler is hidden and reads at once when it shows again; after a failed read it waits longer each
time, up to 5 minutes, and the bar says "Spoolman unreachable, retrying". It waits while a dialog or
picker is open.

### Spool detail and actions

The detail shows what is left, how long it lasts at the current rate, the prints that used the
spool, the grams and cost booked, and the weekly use over the last 8 weeks (the average is over the last 4). With Spoolman as the
source it also holds the actions:

| Action | What it does |
|---|---|
| **Update weight** | One form for the three ways to say how much is left. **On the scale**: weigh the spool and enter the gross weight (needs the spool's empty weight, or the filament's, in Spoolman). **Grams left**: type the filament left when you have no scale, 0 for an empty spool (needs the spool's initial weight, or the filament's). **Grams used**: subtract grams by hand. |
| **Move** | Pick one of Spoolman's locations or type a new one. |
| **Note** | The spool's Spoolman comment, say "dry before use"; empty removes it. |
| **More** > **Mark dried today** | Stores today's date in a Spoolman field (added on demand). **Clear dried date** shows once it is set. |
| **More** > **Add a spool of this filament** | 1 to 20 at once, for a multi-pack. |
| **More** > **Archive** / **Unarchive** | Takes the spool out of the stock, or brings it back. |
| **Edit**, **Open in Spoolman** | In the detail's header: the editor, and the spool's page in your browser. |

Archiving and adding ask for a second click; so does moving a spool off a U1 toolhead's location,
since that unlinks it in U1 Control.

### Table and Cards views

The **View** switch above the spool list shows it as a **Table** or as **Cards**. Settings >
**Show the list as** sets which one opens first.

### Add Spool and Edit Spool

**Add Spool** adds a new spool to Spoolman in two steps. First pick **Which filament**: an
**Existing filament** from Spoolman (a restock, so the new spool shares its colour, temperatures
and presets) or a **New filament**, which also creates the vendor when Spoolman doesn't have it.
Then fill in **This spool**: weights, price, location, comment and your own Spoolman fields.
**Edit**, in a spool's detail, opens the same form for an existing spool and can change the
filament's own fields too. A new filament can start from a community preset (see the next
section). **More > Add a spool of this filament** is the quick way to add several identical spools.

### Community presets (Open Filament Database)

With a new filament, **Find a community preset** looks the manufacturer and material up in the
[Open Filament Database](https://openfilamentdatabase.org), a free community list of filament
presets, and offers its preset as a starting point; the values are not tuned for your printer. The
first click asks for your consent. After that, Add Spool looks up by itself until you press
**Revoke** in Settings > **Presets**. Spooler contacts `api.openfilamentdatabase.org` only for this,
sends no information about your spools, vendors or printers, and keeps the downloaded list for a day
in its data folder.

### New RFID spools

When a printer reports a spool with an RFID tag that is not in Spoolman, Spooler offers it as **New
RFID spool in** that slot, with **Add** (opens Add Spool filled in from what the printer reports and
stores the tag on the spool, so later prints from that slot are booked to it) and **Skip**. A skipped
spool is not offered again for that printer; Settings lists **Skipped RFID spools** so you can let
Spooler ask again.

### Which OrcaSlicer preset a filament is based on

The **Based on** card shows which OrcaSlicer preset Spooler copies for a filament on each printer.
**Change** picks another one and Spooler remembers the choice (in `matches.json`, which U1 Control
and Kobra Control read too); **Automatic** forgets a choice made by hand.

### Low stock and Use first

A low-stock notification appears in OrcaSlicer when a spool crosses your threshold (once per
crossing, none at start-up). Opened spools of a filament with several spools get a **Use first**
chip on the oldest, to finish it first. Chip and notification each switch off in Settings >
**Spool list** > **Display**.

### Drying reminder

**Mark dried today** stores the date in a Spoolman field and the spool shows **Dried 12 d ago**,
amber once it is past the days set for that material in Settings > **Drying reminders** (PETG 30,
TPU 14, PA 7, PVA 7, PC 14 by default; PLA, ABS and ASA off). The after-slice notice mentions a
loaded spool of such a material that was dried too long ago or never. Spoolman only, and the notice
checks the fullest matching spool of each slot.

## Printer tab

The **Printer** tab sits beside **Spools** and shows a panel for each of your printers. Any printer
preset with a host address appears there with no further setup. It is named after your printer preset
that holds the address (or the printer model, when that preset is a system one); the pencil beside the
name renames it, and the name is kept with your settings by host address. Clearing it goes back to the
preset's name.

| Printer | What is shown | How spools are matched |
|---|---|---|
| Snapmaker U1 | All four toolheads | By the spool id the printer reports, else by RFID tag, else by vendor, material and colour |
| Klipper with a filament changer run by AFC, Happy Hare or another tool that writes Moonraker's `lane_data` (for example Elegoo Centauri Carbon with CANVAS on OpenCentauri) | Every lane | By the spool id the lane reports, else by vendor, material and colour. When Klipper also has an `AFC_lane` object of the lane's name (Z-Mod's AFC panel on a Flashforge AD5X, with HelixScreen writing `lane_data`), the spool set on that AFC lane wins |
| Single-extruder Klipper (for example Sovol SV06 with Klipper) | The spool Moonraker's Spoolman integration has marked as active | It is that spool |
| Anycubic Kobra X, and other Anycubic printers in LAN mode | Reported ACE slots and the spool holder | By assigned spool first, then by material and colour |
| Elegoo Centauri Carbon 2, and Centauri Carbon on Elegoo's firmware | Each slot of the CANVAS and the running print | By the spool you assigned to the slot, else by brand, material and colour (see [Elegoo Centauri Carbon](#elegoo-centauri-carbon)) |

For an Anycubic printer, turn on LAN mode on the printer and put its IP address in the printer
preset's host field. Hover a slot to see which OrcaSlicer preset matches it.

**Live via Kobra Control** means Kobra Control owns the connection in this OrcaSlicer window.
Spooler reads the slots it shares and leaves the printer connection alone. If no slots arrive within
45 seconds, check the printer in Kobra Control in the same window and select **Refresh** in Spooler.
When Kobra Control reports no feeder, Spooler says so. A holder material set by hand in Kobra Control
is labelled separately. It does not identify a physical spool or measure how much is left.

A PrusaLink or OctoPrint printer whose address is on a preset is added under Live Link with that
address. Its card then replaces the one found from the preset.

On a single-extruder Klipper printer, **Change spool** picks another non-archived spool and
**Clear** unsets it, so Moonraker books the next print to the right spool. While the printer prints
or is paused it asks first, since Moonraker would then book the rest of that print to the new spool.
Not offered on the U1 or on filament changers, which manage their own spools.

### Moonraker that needs a login

If Moonraker is set up to need an API key, the printer's card says "Moonraker needs login: add an API
key below" (or "Moonraker refused the API key: check it below" when the key is wrong). Enter the key
on the card. Spooler sends it only to that printer and keeps it on your computer, in the private
file `printer_codes.json`. It also uses the API key in the printer's OrcaSlicer preset when there is
one.

### MMU gates

A Klipper multi-material unit that doesn't report its gates (Happy Hare and AFC report their own,
and Spooler reads those) can be set up by hand on its card: **MMU gates set by hand** gives the
number of gates, and its slots are then named **Gate 1**, **Gate 2** and so on. **Fill from slice** then fills the gates from
the last slice for that printer, so filament n goes on gate n.

### Elegoo Centauri Carbon

Put the printer's IP address in the printer preset's host field. A Centauri Carbon 2 then asks for
its access code, shown on the printer's screen, on its card in the **Printer** tab; one with no
access code set needs nothing. The first Centauri Carbon has no code. It has not been tried on a
real printer yet, so connect it the first time while it is idle. Spooler only reads either printer.

Each CANVAS slot is matched to a spool by brand, material and colour. A slot often says ELEGOO for
another brand's filament, so when no spool of that brand fits, the one filament of that material in
exactly that colour is taken. With two such filaments Spooler picks neither.

With Spoolman as the source, **Assign spool** on a loaded slot settles which spool it is. The
spool's Spoolman location becomes `<printer model> C<slot>` (slots 1 to 4 on the first CANVAS, 5 to 8
on the second, and so on), replacing the location it had, and any other spool with that location
loses it. An assigned spool wins over what the printer reports until you change it or use
**Unassign**, which clears the location, so assign again after loading a different filament.

A printer with no CANVAS connected shows one slot, **Spool holder**, which takes a spool with
**Assign spool** even though the printer doesn't say what it holds. Its link is `<printer model> C1`,
the same as the first slot of a CANVAS, so a CANVAS connected later starts with that spool in slot 1.
A Centauri Carbon that was printing when Spooler connected shows the spool holder until the print
ends, since Spooler asks it about a CANVAS only while it is idle.

A Centauri Carbon 2 serves only a few clients at a time. Spooler first listens to the replies the
printer sends to OrcaSlicer or another app, and takes a connection of its own only for what nobody
else asks. If the card says the printer has no free connection, close another app connected to it.

A printer found in your presets that you don't want in Spooler can be removed with the bin button on
its panel. It stays removed, also after a restart or a preset change, until you pick it under
**Add printer > Add back**.

### Printers you add yourself

Click **Add printer**, then add an AMS or an external spool to match your setup, and assign which
of your spools is in each slot. This is stored in Spooler only and nothing is changed in Spoolman or
Bambu Cloud. With Bambu Cloud, spools your library has linked to a slot also show, but that can lag
behind what is physically loaded.

### Live Link

To read a Bambu printer directly, press **Live Link** on its panel and enter its IP address, its
serial number (optional, Spooler reads it from the printer's certificate when left blank) and its
access code, all found in the printer's network settings with LAN mode on. The slots then show what
the printer reports and how long ago it was updated. Spooler keeps the access code in a private file
on your computer and only reads from the printer. Removing a printer also removes its Live Link.

If a Bambu or Anycubic printer shows "This isn't the printer Spooler first connected to: its
certificate changed", the printer is now presenting a different certificate than it did the first
time Spooler connected (Spooler remembers the certificate it first sees, in `printer_pins.json`, and
refuses a different one). If you replaced or reset that printer, press **Printer replaced – trust
new certificate** on its card. Otherwise another device may be answering at the printer's address,
so leave it alone and check your network. The very first connection to a printer cannot be
verified this way.

Live Link also takes a PrusaLink printer (the address, username and password shown on the printer
under Settings > Network > PrusaLink) or an OctoPrint one (an application key). These report
progress but not their spools, so their toolheads stay assigned by hand.

A Flashforge printer (Creator 5 Pro, AD5X, Adventurer 5M and 5M Pro) is added the same way: choose
**Flashforge** as the printer type and enter its IP address, serial number and check code. Turn on
LAN-only mode in the printer's network settings to see the check code; the serial number is under
About. Spooler reads the printer's LAN API on port 8898 (`POST /detail`) and sends the serial number
and check code to the printer only; they never reach the page or the log. The card shows each
toolhead (Creator 5 Pro) or material station slot (AD5X) with the material and colour the printer
reports and the slot printing now, or the nozzle's material on a single-nozzle printer; assign a spool
to each slot by hand. With Spoolman as the source, **Assign spool** on a loaded slot sets the spool's
Spoolman location to `<card name> A<slot>` (A1 to A16: the toolheads, or the material station slots
in order), and any other spool with that location loses it; **Unassign** clears it. Spooler links only
a slot the printer reported on its last poll, so a slot it doesn't have or reports empty is refused
and nothing changes in Spoolman. A refused serial number or check code shows on the card and stops polling until
you save new ones. Flashforge prints are always asked before booking: the printer doesn't report how
much filament each slot used, so the grams come from the last slice for that printer, and a cancelled
print books the share it reached.

### Putting the loaded filament on the plate

**Plugins > Run > "Spooler: Load Printer Filaments"** puts the preset for the filament each toolhead
or lane holds into the plate's filament slots, for the printer currently selected.

**Plugins > Run > "Spooler: Keep Slots Synced"** does the same and keeps doing it. When it starts,
and whenever a lane's spool changes, the lane's slot gets the Spooler preset. A slot that gets a
system preset (OrcaSlicer's own Sync filaments assigns those) gets the Spooler preset back; one of
your own presets stays until the lane's spool changes. Each change goes through OrcaSlicer's normal
preset selection, so it can ask about unsaved changes in the filament settings. Run it once per
OrcaSlicer session; run it again to stop it.

Off by default: Settings > Printer > **Keep the plate's filament slots synced automatically**
(`auto_keep_slots`, also in Plugins > Spooler > Config) starts the same sync by itself once
OrcaSlicer has opened, so you don't run it every session. Running the action while it is on stops it
until OrcaSlicer restarts; untick the setting to turn it off for good.

## Filament check

After each slice, Spooler compares the filament the plate needs with what is left on your spools.
You get a short-lived notification when there is enough, and one that stays until you dismiss it
when there may not be enough filament loaded.

To use it, switch on **Spooler Filament Check** in your process settings, under **Others > Slicing
Pipeline Plugin**. The results also appear in a **This plate** panel on the Printer tab, where
**Check again** runs it with fresh data and **Dismiss** hides it until the next slice. You can hide
the notifications and the panel, or change the safety margin (10% by default), on the Settings page.

- On a Snapmaker U1, a toolhead linked by U1 Control can use a spool from another vendor.
  Give the spool or its filament the same explicit OrcaSlicer preset used for that slot.
  The printer, head, material and RGB colour must agree with the current Spoolman location.
  Ambiguous links or stale reports show **Not checked**. Refresh the printer and use **Check again**.
  After changing the Spoolman server, slice again. Checking the plate never adjusts inventory.
- Without a toolhead binding, Spooler checks possible spools by vendor, material and colour.
  On a Bambu printer with an AMS, slots that hold the same filament are treated as one supply, because the AMS
  moves on to the next spool of the same filament when one runs out: their use is added together and compared
  with the spools' combined weight. On other printers nothing switches spools, so each slot is checked against
  one spool. The check does not add the weight of spare spools to that individual supply.
- If a matching spool is too low to cover the print, and you have another spool of that filament
  besides the one that is loaded, you get a warning to make sure the right spool is loaded. Archive
  finished spools in Spoolman so they aren't counted.
- If no spool matches, or Spoolman can't be reached, you get a short note and nothing else.
- Slicer figures are estimates and real use can differ a little, so the safety margin gives you
  headroom.

The notice adds what the print costs in filament when prices are in Spoolman, and when a slot is
short it suggests an unloaded spool of the same filament with enough left and where it is. The swap
suggestion only knows spools loaded in your saved printers or reported live by them.

## Filament usage booking

With Spoolman as your source, Spooler can book the filament a print used on a printer with a Bambu
Live Link, and on PrusaLink, OctoPrint and Klipper printers (see below for which are asked first).
The rest of this section describes the Bambu case. When a print finishes, it works out which spool was in each slot from the RFID tag, matching
it to your Spoolman spools by the `tag` extra field on the spool (or the long serial Bambu uses for
RFID detection), and books the grams from the sliced G-code to that spool. Under **When a print
finishes** choose **Ask me before booking**, **Book automatically** or **Don't track**.

Slots whose spool can't be identified, and prints that were cancelled (where the grams are estimated
from the progress), always have to be booked manually, and nothing is booked twice. PrusaLink,
OctoPrint and Klipper prints are always asked before booking, and Klipper prints are booked here
only when Moonraker's own Spoolman integration isn't set up, otherwise the filament would count twice.
A set-up integration counts as booking even while it is disconnected from Spoolman, since Moonraker
sends its retained use once it reconnects; when Moonraker doesn't answer, Spooler doesn't book.
Bambu Cloud has no booking, as there is no way to write to its filament library.

In **Recent bookings**, enter the grams used in each slot. Use **0 g** for a slot that used
no filament. For a positive weight, choose a spool if Spooler has no saved tag or spool ID
to check. **Book** can record the ready slots while others stay pending. If a saved tag
still has no match, choose its spool and book again. Completed slots stay booked.

When two slots used the same spool, **Undo** shows their combined weight. Check that
total before confirming. If a change gets no reply, check the spool in Spoolman before
trying again. A timeout alone cannot tell you whether the weight changed.

## Refreshing a project from Spoolman

A project keeps the filament price (`filament_cost`), density (`filament_density`) and softening
temperature (`temperature_vitrification`) it was saved with, even after Spoolman changed. With Spoolman
as the source, **Refresh project from Spoolman** on the Spools tab compares them, slot by slot, with
what Spoolman gives each slot's Spooler preset now:

- A slot is matched by its Spooler filament id (`SPL...`), or by its preset name when exactly one
  Spooler preset has it. Anything else is listed under **Not refreshed** with the reason: not a Spooler
  preset, more than one preset matches, the preset is no longer made, or its filament has no spool in
  stock.
- A mixed slot (`filament_is_mixed`) takes the lowest softening temperature of its filaments. A fixed
  mix takes the ratio-weighted price and density (`filament_mixed_sublayer_ratios`); a gradient mix
  keeps its price and density. A mix with a filament that can't be matched is skipped whole.
- **Changed in this project** marks a value that differs from the slot's saved preset, so you can see
  what refreshing would replace.

Pick the settings to refresh and press **Save refreshed copy**. Spooler asks OrcaSlicer for a copy
of the open project, changes only those settings in `Metadata/project_settings.config` and in the
embedded presets of the slots that changed, and saves the copy as
`<project>-spoolman-<date>-<time>.3mf` in `<OrcaSlicer data folder>/spooler/refreshed/`. The project
open in OrcaSlicer is never written. OrcaSlicer 2.5.3 doesn't let a plugin open a project, so open
the copy with **File > Open Project** (**Show in folder** finds it).

**Display repairs**, under the slots, change only how OrcaSlicer shows a filament in the copy; each is
off until you tick it:

- **Restore multi-colour swatches** gives a slot the colours of its Spoolman filament
  (`multi_color_hexes`, in `filament_multi_colour`), for example `#3065CA #27A869 #8546BA` for a
  three-colour silk that OrcaSlicer showed only in blue. Only a slot with no colour list, or one that
  lists just its own colour, whose Spooler preset matches one filament and whose colour is that
  filament's first colour. Mixed slots, gradient slots and slots that already list several colours
  are left alone.
- **Readable preset names** renames a Spooler preset stored in the project as
  `_local/spooler/<name>` (a Spooler preset saved with changes made in this project, which OrcaSlicer
  lists by that raw name) to `<name>`, together with every slot that uses it. Its settings, such as a
  60 °C bed where the Spooler preset has 65 °C, its filament id and what it inherits stay as they are.
  A name that another preset already has, in the project or in OrcaSlicer, is kept and the preview says
  so. **Keep Slots Synced** leaves a slot holding such a renamed preset of the same filament, so the
  project's changes are not swapped for the Spooler preset. A renamed preset is the project's own:
  **Send to Spoolman** works on Spooler's presets, not on it.

The repairs never change a setting, the painting, the slots or Spoolman. OrcaSlicer gives plugins no
call to set a slot's colour list (its colour tool takes one colour) or to rename a preset stored in a
project, so they go into the same refreshed copy. Before the copy takes its name, Spooler reads it
back and checks that every renamed preset and colour list is in place; a copy that doesn't check out
is not saved, and an existing file is never replaced.

**Settings > Check opened projects against Spoolman** (off by default) compares each project you open
in the background and shows a banner, plus an OrcaSlicer notification, only when some of the chosen
settings differ. **Review changes** opens the same preview; nothing changes until you apply it.

## Stats tab

The Stats tab (from Spoolio) shows usage, cost and print history, and estimates how much of each
print went into supports and into purging and the prime tower: a **Wasted filament** tile, a
**Usage ratios** card with the three most wasteful prints, and a Waste column in **Print history**.
The estimate is read from the plate G-code in the job file on the printer, so it covers Bambu prints
booked after updating to 0.13.0.

It also has **On the shelf** (grams and money in stock, by material too; spools without a price
count as grams only), **Lost to failed prints** and an **Export to CSV** button on Print history,
which saves the selected period to an `exports` folder next to Spooler's settings and opens it.

Spool details, stock value and failed-print totals come from what Spooler booked, so they start
empty on a new install.

## Working with U1 Control

With [U1 Control](https://github.com/bloodf/u1control) installed, the Printer tab uses the spool
U1 Control bound to each toolhead (on stock firmware it is the spool's Spoolman location,
`Snapmaker U1 T1` and so on). Spooler publishes its preset names in
`<OrcaSlicer data folder>/spooler/profiles.json` so both pick the same preset, and while Keep Slots
Synced runs U1 Control leaves the plate's slots to it.

On stock firmware, U1 Control sends the weight change to Spoolman. With compatible versions of both
plugins, Spooler can read the confirmed weights even if it missed the print or could not read its file.
Look in **Stats** under **Print history**. A receipt makes no second deduction and adds no action to
Recent bookings. Both plugins must use the same Spoolman server. Under **When a print finishes**,
select **Ask me before booking** or **Book automatically**. The spool name and cost can appear
later when Spooler reads the inventory.
For a cancelled print or an uncertain response, check Spoolman before making any manual change.

The binding is found when U1 Control's printer name is Spooler's printer
label or model, or ends in "U1" (the default "Snapmaker U1", or for example "Workshop U1"); with two
U1s name them apart in U1 Control.

Kobra Control also shares completed Anycubic Kobra prints. Update both plugins together so that
a slot confirmed later can appear under the original print. Statistics counts the linked slots
as they are confirmed, keeps their earlier costs and never deducts the same usage from Spoolman.
Checking off an uncertain deduction in Kobra Control does not confirm it for Statistics.

## Currency and language

Settings > **Show filament costs in** takes the currency from Spoolman's own settings by default
(**From Spoolman**). Picking another one only changes the symbol; Spooler does not convert prices.

Settings > **Language** sets the language of Spooler's pages: English, Portuguese (Brazil), Spanish,
German, Simplified Chinese, Polish, Russian, French or Turkish. **Automatic** follows OrcaSlicer's language, or English
when Spooler doesn't have it. The choice is saved with Spooler's settings. Shared controls that come from Orca UI
Foundation (dialogs and the printer list, for example) don't have Turkish yet and keep their English texts under
Turkish.

## Settings in the plugin manager

The settings are also in OrcaSlicer's plugin manager (Plugins > Spooler > Config), with Restore
defaults.

## Limits

- Needs a current OrcaSlicer with the plugin preset APIs (`orca.host.preset.bundles.reload_local`
  and `orca.host.preset.filament.begin_update`); tested against OrcaSlicer 2.5.3.
- OrcaSlicer documents assigning presets to the plate's slots as something a **Plugins > Run**
  action does, and gives plugins no way to change a slot's colour. "Load Printer Filaments" and
  "Keep Slots Synced" therefore set the right presets but leave the slot colours as they were;
  picking the filament in the slot's dropdown, or OrcaSlicer's own Sync filaments, sets the colour.
  The automatic Keep Slots Synced changes the slots from Spooler's own background thread instead;
  OrcaSlicer's code accepts that, but it is new and not yet confirmed in daily use. If
  OrcaSlicer refuses it, Spooler turns it off for the session, says so, and the Plugins > Run action
  still works.
- Generated presets are owned by Spooler and are rewritten from Spoolman. OrcaSlicer can't save over
  them: Save makes a separate user preset that no longer follows Spoolman. Use **Send to Spoolman**
  in the spool's detail instead, or link your own preset to the spool (`orca_filament_preset`).
- Spool actions need Spoolman as the source; Bambu Cloud spools have none.
- Live list updates need Spoolman's WebSocket (`/api/v1/spool`) to be reachable from OrcaSlicer.
  Behind a reverse proxy, the proxy must pass the `Upgrade` and `Connection` headers (nginx:
  `proxy_set_header Upgrade $http_upgrade; proxy_set_header Connection "upgrade";`). Without it the
  list still refreshes every 30 seconds (or as set in Settings).
- Spooler does not book the filament of Anycubic Kobra prints. Kobra Control books them in Spoolman,
  and Spooler lists them in its history and Stats.
- Prints on either Elegoo Centauri Carbon running Elegoo's firmware are shown, but not booked and not
  added to the print history. A spool outside the CANVAS is not shown.
- The first Elegoo Centauri Carbon is built from the protocol's community documentation and tested
  against simulated answers, not a real printer yet.
- Filament usage on Klipper printers is best tracked by Moonraker's own
  [Spoolman integration](https://moonraker.readthedocs.io/en/latest/configuration/#spoolman).
- PrusaLink, OctoPrint and Klipper booking is built from the printers' API documentation and tested
  against simulated answers, not real printers yet.

### Bambu Cloud limits

- Unofficial and experimental. This uses Bambu's unofficial cloud service, which Bambu can change
  without notice. If it stops working, sign out and back in; if that still fails, please report it.
- The sign-in expires. Spooler keeps only the sign-in token, not your password, so when Bambu
  expires the token you'll be asked to sign in again from Settings.
- Spooler can only read your Bambu filament library, so nothing you do in Spooler changes your Bambu
  spools.
- Filament usage booking is only available with Spoolman. Spooler has no way to write used weight
  back to the Bambu library, and it is not verified whether being logged into Bambu Cloud tracks
  remaining weight itself for RFID spools.
- There is no live AMS through the cloud. A printer in LAN mode isn't bound to your account, so
  Bambu Cloud doesn't list it and sends no AMS data. Use **Live Link** (works with either source)
  for live slots, or assign spools by hand.
- The spools your library has linked to a slot are a representative view only and can differ from
  what is physically loaded.
- The Printer tab setup is local. Printers, AMS units and slot assignments you set up are stored in
  Spooler on your computer, not in your Bambu account.

### Live Link and booking limits

- Live Link needs the printer on the same network with LAN mode on, and only connects while the
  Printer tab is open or usage booking is on.
- The Stats tab's wasted-filament estimate needs the job file from a Bambu printer, so it only
  covers prints booked that way, made after updating to 0.13.0.
- Booking assumes the slicer's filament slots follow the order of the printer's slots (AMS 1 slots 1
  to 4, then the next AMS, and so on), so check the first few bookings if you use a different
  mapping.

## Acknowledgements

- [Spoolio](https://github.com/danm1989/spoolio-orcaslicer) by Dan J Moore, which this fork is built
  on, including its interface. Everything Spoolio already did is still there: the spool list, the
  Bambu Cloud source, Bambu Live Link, filament usage booking, the Stats tab and the after-slice
  filament check.
- [Spoolman](https://github.com/Donkie/Spoolman) by Donkie and contributors.
- [OrcaSlicer](https://github.com/OrcaSlicer/OrcaSlicer) by SoftFever and contributors.
- [q2-offload](https://github.com/cedbossneo/q2-offload), whose plugin showed the local preset
  bundle approach.

This is an independent project and is not affiliated with or endorsed by Spoolman, OrcaSlicer,
Snapmaker, Sovol, Anycubic, Elegoo or Bambu Lab.
