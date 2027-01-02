# Changelog

Spooler is a fork of [Spoolio](https://github.com/danm1989/spoolio-orcaslicer); entries before
0.9.0 are Spoolio's.

## [Unreleased]

### Added

- Turkish (`tr`) for the page and the texts worded in Python: language detection (`tr`, `tr_TR`, `tr-TR` and other Turkish variants), the language picker (**Türkçe**), number and money formatting (dot thousands, comma decimals, the sign before the amount: `€1,25`, `₺1.234,50`) and Turkish plural forms, where the noun stays singular after any number (`0 makara`, `1 makara`, `2 makara`, `21 makara`). Turkish writes its apostrophe as ’ (U+2019) and uses no no-break spaces (`Spoolman’a`, `AMS’de`). Choose it under Settings > **Language** > **Page language**, or leave **Automatic** to follow OrcaSlicer. The shared components of Orca UI Foundation 6.2.1 (dialogs, the printer list) don't have Turkish yet and keep their English default texts until the foundation adds `tr`.

## [0.52.0] - 2026-12-31

### Added

- **More calibration fields in Spoolman** (Settings > **Presets**, asked for on Orca Cloud), off by default. On, Spooler adds six fields to Spoolman's filament form next to **Flow ratio**, **Pressure advance** and **Max volumetric speed** (still always added): **Adaptive pressure advance**, **Adaptive pressure advance measurements**, **Static pressure advance for bridges**, **Retraction length**, **Retraction speed** and **Deretraction speed**, so a pressure advance or retraction calibration can be filled in Spoolman's own form. A field added to Spoolman stays on that server for everyone who uses it, so the option is turned on for one Spoolman address, as **G-code from Spoolman** is: after a change of address it is off (and shown off in Settings > Presets) and adds no fields there until you turn it on for the new server. Turning the option off adds no more and removes none, and values already filled in still apply. Each goes to every printer's preset, `orca_settings` still wins, and an empty field leaves the preset's own value.
  - **Adaptive pressure advance** is a text field: `true` turns it on (and pressure advance with it), `false` turns it off even when the inherited preset has it on, and emptying it goes back to the inherited value. Where `orca_settings` sets the switch for a printer, that value wins and the field doesn't turn pressure advance on there. Spoolman's own tick box can't be emptied again once ticked, so it isn't used.
  - **Static pressure advance for bridges** is a text field too, so `0.0075` keeps every decimal (Spoolman's legacy number box rounds to 3). It takes a plain number with a point, up to OrcaSlicer's own maximum of 2.
  - The measurements go in as `PA,flow,acceleration` sets separated by `;` (`0.025,16,5000; 0.02,3.99,2000`), since Spoolman's text field is a single line, and reach OrcaSlicer one set per line.
  - The retraction fields take any number OrcaSlicer takes.
  - A value OrcaSlicer wouldn't take (measurements that fail OrcaSlicer's own check, two lines pasted into the one-line field, `yes` for the switch, `0,0075` with a comma) is left out, and Spooler says so once in OrcaSlicer's notifications.

### Changed

- The adaptive pressure advance switch now follows **Save calibrated values to Spoolman** with its measurements and bridge value, so turning it on in OrcaSlicer no longer reaches Spoolman ahead of the measurements still waiting for Save or Skip.
- Turning on per-spool presets adds Spoolman's **Use with** field at the next spool list refresh, without restarting OrcaSlicer.

## [0.51.0] - 2026-12-30

### Added

- **Display repairs** in **Refresh project from Spoolman** (#243, thanks @AliTavsan). Each is off until ticked in the preview and goes into the refreshed copy; no setting, painting, slot or Spoolman value changes.
  - **Restore multi-colour swatches**: a slot whose colour list (`filament_multi_colour`) is empty or holds only its own colour gets its Spoolman filament's colours (`multi_color_hexes`), such as `#3065CA #27A869 #8546BA` for a three-colour silk that OrcaSlicer showed only in blue. Only when the slot's Spooler preset matches one filament and the slot's colour is that filament's first colour; mixed slots, gradient slots and slots with several colours already are left alone.
  - **Readable preset names**: a Spooler preset stored in the project as `_local/spooler/<name>`, which OrcaSlicer listed by that raw name, is renamed `<name>` together with every slot that uses it. Its settings (a 60 °C bed where the Spooler preset has 65 °C, say), filament id and parent stay. A name another preset already has, in the project or in OrcaSlicer, is kept and the preview says why.
- The refreshed copy is read back before it takes its name: a renamed preset or colour list that isn't in place stops the save, and an existing file is never replaced.

### Changed

- **Keep Slots Synced** leaves a slot holding the project's own copy of a Spooler preset of the same filament, renamed by the repair above, instead of swapping it for the Spooler preset and losing the project's changes.

## [0.50.2] - 2026-12-30

### Fixed

- A spool assigned to a Flashforge AD5X IFS slot in Z-Mod's AFC panel (Fluidd or GuppyScreen, with `AFC=1`) did not show in Spooler until the same spool was also picked in HelixScreen (#236, thanks @TMTYD). On that printer Moonraker's `lane_data` is written by HelixScreen, which keeps its own pick, while Z-Mod stores the AFC panel's choice only on Klipper's `AFC_lane` objects. Spooler now reads the spool id of each `AFC_lane` object named like a `lane_data` record (`lane1`, `lane2` and so on) and shows that spool on the slot. A lane the AFC panel leaves without a spool keeps what `lane_data` says, and the AFC add-on, which writes its own spool ids to `lane_data`, is read as before.

## [0.50.1] - 2026-12-30

### Fixed

- After an update OrcaSlicer could keep running an older Spooler, and the log named the older version, until its cached `.pyc` files were deleted. Every file in the wheel had the same fixed date in every release, and Python reuses a cached module while the source's date and size match, so a module whose size didn't change (`core.py` and `ui_build.py` from 0.46.0 to 0.50.0) kept the old code. The wheel's files now carry the date of the commit they were built from (`SOURCE_DATE_EPOCH` when set), so each release replaces the cached modules and the same sources still build the same bytes. Updating to this release clears the stale cache (#242).
- Saving a calibrated Spooler preset in OrcaSlicer looked impossible: OrcaSlicer's Save suggests the Spooler preset's own name and then refuses it with "The name cannot be the same as a preset alias name", for every preset from a profile bundle. A plugin can't change that dialog. The info next to Settings > **Save calibrated values to Spoolman**, the README and the guide now say that Save isn't needed (Spooler takes changed flow ratio, pressure advance and max volumetric speed from the unsaved preset and asks in its tab) and that a copy needs a new name (#241).
- The bug report form said Spoolman's version shows on the Settings page without saying where: it shows in Settings > **Source** once connected (**Connected: Spoolman v…**).

## [0.50.0] - 2026-12-29

### Added

- A Centauri Carbon or Centauri Carbon 2 without a CANVAS shows one slot, **Spool holder**, instead of waiting forever for slots. **Assign spool** works before any spool is linked, as on a CANVAS slot, and sets the spool's Spoolman location to `<printer name> C1`. **Change spool** and **Unassign** work the same way. The empty slot says **No spool assigned**. A CANVAS connected later replaces the slot with its trays, and `C1` is the first tray of CANVAS 1. A Centauri Carbon that started printing before Spooler could ask about a CANVAS shows the spool holder until the print ends. A printer that answered with a CANVAS before shows no slot until it answers again, so its card does not switch back and forth (#240).
- A single-nozzle Flashforge (Adventurer 5M, 5M Pro) on Live Link now offers **Assign spool** on its one slot even when the printer reports no filament type. The linked spool (`<card name> A1`) shows in its own colours and name. Material station slots that report empty still take no spool (#240).

## [0.49.0] - 2026-12-29

### Added

- French (`fr`) for the page and the texts worded in Python: language detection (`fr`, `fr_FR`, `fr-CA` and other French variants), the language picker (**Français**), number and money formatting (no-break space groups from 1,000, comma decimals, the sign after the amount: `1 234,50 €`) and French plural forms, where 0 takes the singular. The setup guide and the shared components get French through Orca UI Foundation 6.2.0. French punctuation uses a no-break space (U+00A0) before `:` `;` `?` `!` and inside « », and numbers are grouped with U+00A0 instead of the narrow no-break space (U+202F) that `Intl.NumberFormat` writes, which the page's Manrope font doesn't have. Choose it under Settings > **Language** > **Page language**, or leave **Automatic** to follow OrcaSlicer.

### Changed

- Orca UI Foundation 6.2.0 (from 6.1.1): French texts for the setup guide and the shared components, and the foundation's `filmatch.py`, `mesh.py` and `wizard.py` refreshed from that version.

## [0.48.6] - 2026-12-28

### Changed

- The Orca Cloud listing, OrcaSlicer tab and Spooler app bar now share the same pink spool icon.

### Fixed

- When Kobra Control and Creality Control both reported the same address, the Kobra card could show a Creality spool as linked. **Unassign** or **Change spool** could then clear its location in Spoolman. Spooler now uses the names from the companion that supplies the slot, even while both reports are present. A printer can still have several names. If different companions claim every available name, Spooler leaves the links alone and asks for distinct names.
- During a change of printer or companion at the same address, Kobra slots could use names from the previous report. Spooler now uses Kobra Control's published slot names even while the mesh still displays the old name. It updates slots and names together and checks the publisher, names and available device ID before each change in Spoolman. A named ACE or holder accepts the model as a link only if the companion lists it as a name. Removing a companion no longer turns its old model name into a link on that card.
- U1 toolheads and CANVAS slots also keep their own names when another companion reports the same address. The plate check now reads current names even between heartbeats. A disputed U1 location leaves that head unconfirmed, even when a spare spool matches. A match by material and colour remains a suggestion and does not create a link.
- A U1 or Kobra card could reclaim a model name after another printer took it. Spooler remembers which active cards a companion has listed and checks other printers from that companion before each write. A previous session’s presence file cannot override the new session’s names. A named U1 prefers its published name over the model when both have a spool.
- Assigning a spool and clearing previous occupants use separate Spoolman PATCH requests. If Spooler detects a handover during cleanup, it stops and reports the saved link. A change after the last check for a PATCH can still race that request.

## [0.48.5] - 2026-12-28

### Fixed

- A printer name published by a companion plugin outside U1 Control and Kobra Control (Flashforge Control or Creality Control, for example) stayed in Spooler after that plugin was turned off or removed its last printer, until OrcaSlicer restarted. A printer that later took over the same address then read the gone printer's slot links (`<name> A2`) as its own and wrote new links under that name, and the other printers' cards ignored links under it. Spooler now keeps only the names of the companions running and listing printers on each beat. Names from U1 Control, Kobra Control and other running companions stay. A spool linked under a gone printer's name counts as a free location again, as after a restart, unless the name is still a printer Spooler knows itself (a saved, found or live printer), which keeps it out of material-and-colour guesses (#236).
- **Assign spool** on a Flashforge card could link a slot the printer doesn't have. A crafted or outdated request for slot 17 of an AD5X wrote `<card name> A17`, and one for a slot the printer reports empty or a material station it doesn't have was written too. Spooler now links only A1 to A16, and only a slot the printer reported on its last poll that holds filament, as the card offers; anything else is refused before Spoolman is read, with nothing changed. **Change spool**, **Unassign** (also on a slot emptied since it was linked) and the links of Bambu, U1, Kobra and CANVAS cards work as before.
- A Flashforge card on Live Link showed the Bambu help under **How booking works** (AMS slots, RFID tags and automatic booking). It now has its own: toolheads or material station slots, `<card name> A1` to `A16`, and prints asked before booking. A spool assigned to a printer without Live Link was refused with a message that left out Flashforge; it now names Bambu or Flashforge printers on Live Link. Both in every language.
- The plugin file (`spooler_any.whl`) left out the MIT licence of Orca UI Foundation, which provides `filmatch.py`, `mesh.py`, `wizard.py` and the page's shared components, and the licences of the page's third-party parts (Vue, Reka UI, Tailwind CSS, Lucide, the Manrope font and others); NOTICE.md only pointed to the foundation's folder in a source checkout. The wheel now carries them in `spooler-0.48.5.dist-info/licenses/`, the foundation's as `Orca-UI-Foundation.txt`, from the pinned foundation version, and the build stops when one is missing or a shipped module differs from that version's copy. `LICENSE` and `NOTICE.md` ship as before.

## [0.48.4] - 2026-12-28

### Fixed

- Filaments with the Spoolman material `HT-PLA`, `High Speed PLA` or `High Speed PETG` got no preset (#237, thanks @rando-calrissian). OrcaSlicer's Polymaker HT-PLA presets have the material `PLA`, and the material names didn't count as PLA or PETG, so no preset fitted them and 0.48.3 listed them after **Sync Presets**. They now build on their own presets: Polymaker HT-PLA and HT-PLA Pro on `Polymaker HT-PLA @Snapmaker U1` (or `Polymaker HT-PLA @System` on other printers), High Speed PETG on a PETG preset and High Speed PLA on `Generic PLA High Speed`. Other materials keep the presets they had. A row in Settings > **Presets** > **Advanced tuning** that names a base still wins.

### Changed

- `@orca-plugins/ui-foundation` updated to 6.1.1: the material fix above, the setup guide in Italian and keeping keyboard focus inside a step when it redraws, and accessibility fixes in the shared controls.

## [0.48.3] - 2026-12-28

### Fixed

- **Sync Presets** didn't say when a filament got no preset (#237, thanks @rando-calrissian). A filament whose Spoolman material none of a printer's OrcaSlicer presets has, such as `HT-PLA` (OrcaSlicer's Polymaker HT-PLA presets have the material `PLA`), was left out on that printer with no message: 120 presets were made instead of 124, and the result only gave the count. Sync Presets now names those filaments after the count, up to five, with the rest in the log, and points to Settings > **Presets** > **Advanced tuning**, where a row for the material with a base preset (for example `HT-PLA` inheriting from `Polymaker HT-PLA`) makes them on the next sync.

## [0.48.2] - 2026-12-27

### Fixed

- A printer slot matched by material and colour could show a spool that is linked by hand to another printer's slot (#236, thanks @TMTYD). An AD5X with Z-Mod, which reports only each IFS slot's material and colour, showed the spool assigned to a Creator 5 Pro toolhead (Spoolman location `Drucker 2 A2`) in its first slot, and a print on the AD5X could have been booked to it. A spool whose location links it to a slot of a printer Spooler knows (`<printer> T<n>`, `S<n>`, `C<n>` or `A<n>`) is now never guessed for another slot, on Klipper lanes and MMU gates, Snapmaker U1 toolheads, Anycubic ACE slots and Elegoo CANVAS slots. The slot then shows the printer's own material and colour, and booking asks which spool. A spool the printer names itself (for example one set on a Z-Mod IFS slot through its AFC panel and Spoolman) still shows as before.

## [0.48.1] - 2026-12-27

### Fixed

- Opening a project could write its filament settings to Spoolman (#235, thanks @AliTavsan). When a project's settings differ from the Spooler preset of its first filament (an older softening temperature or textured plate temperature, for example), OrcaSlicer shows them as unsaved changes of that preset, and with **Send preset edits to Spoolman by themselves** on, Spooler sent them about 10 to 20 seconds after the project opened, as if they were edits: into the filament's `orca_settings` section for that printer, which **Refresh project from Spoolman** then also offered for the mixes made with that filament. Spooler now notes the values a project brings when it opens and doesn't send them, or ask about them with **Confirm before saving preset changes to Spoolman** on. A setting changed after opening is sent as before, and so is a project value you change. **Send to Spoolman** in a spool's detail still sends everything the preset holds unsaved, the project's values included.

## [0.48.0] - 2026-12-27

### Added

- **Refresh project from Spoolman** (#235). An older project keeps the filament price, density and softening temperature (`filament_cost`, `filament_density`, `temperature_vitrification`) it was saved with. The new action on the Spools tab compares each filament slot with what Spoolman gives its Spooler preset now, matched by the preset's `SPL...` filament id or by a preset name only one Spooler preset has, and lists every slot it skips with the reason. A fixed mix takes its filaments' ratio-weighted price and density and the lowest softening temperature; a gradient mix keeps its price and density; a mix with an unmatched filament is skipped whole. Values changed by hand in the project are marked. **Save refreshed copy** writes a new `.3mf` in `<OrcaSlicer data folder>/spooler/refreshed/` with only the chosen settings changed; the open project is never written. OrcaSlicer 2.5.3 can't open a project for a plugin, so the copy is opened with **File > Open Project**.
- **Settings > Check opened projects against Spoolman** (off by default): when an opened project's filament settings differ from Spoolman, a banner with **Review changes** opens the same preview. Nothing changes until you apply it.
- Flashforge printers on the local network (#236, thanks @TMTYD for the printer dumps): Creator 5 Pro, AD5X, Adventurer 5M and 5M Pro. Add one on the Printer tab with **Live Link**, printer type **Flashforge**, its IP address, serial number and check code. The card shows each toolhead or material station slot with its material and colour, the slot printing now and the print's progress; spools are assigned to the slots by hand. Prints are always asked before booking, from the last slice for that printer. The serial number and check code go only to the printer.

## [0.47.2] - 2026-12-25

### Fixed

- **Edit spool** showed the price in EUR while the spool details showed Spoolman's own currency, for example SEK (#233, thanks @AliTavsan). The editor now takes the currency set in Settings, else Spoolman's, and keeps the one the spool details and Stats report; until it is known, the price has no unit instead of a made-up EUR. Settings shows **From Spoolman** until the currency is read and picks it up from the connection test, without counting as an unsaved change.

## [0.47.1] - 2026-12-25

Not published: its release build failed on a test that depended on the build machine's uptime. Its fix ships in 0.47.2.

## [0.47.0] - 2026-12-25

### Added

- `orca_settings` takes the rest of OrcaSlicer's filament **Setting Overrides > Retraction** (thanks @Nitzowsky): `filament_z_hop_types` (`Auto Lift`, `Normal Lift`, `Slope Lift` or `Spiral Lift`), `filament_retract_lift_above`, `filament_retract_lift_below`, `filament_retract_lift_enforce` (`All Surfaces`, `Top Only`, `Bottom Only` or `Top and Bottom`), `filament_retract_restart_extra`, `filament_retraction_minimum_travel`, `filament_retract_when_changing_layer`, `filament_wipe`, `filament_wipe_distance`, `filament_retract_before_wipe`, `filament_retract_after_wipe`, `filament_long_retractions_when_cut`, `filament_retraction_distances_when_cut`, `filament_retract_length_toolchange` and `filament_retract_restart_extra_toolchange`. Each also takes `"nil"`, which clears the override so the printer's own value applies again, and Send to Spoolman writes them back.

### Fixed

- A cancelled Klipper print now books the millimetres actually extruded (Moonraker's `mc_filament_mm`) instead of the position reached in the file.
- **Load Printer Filaments** and **Keep Slots Synced** now need Spoolman as the source. With Bambu Cloud they ran against an empty Spoolman address; now they say why they can't run, and Settings hides the toggle.
- A **Printer** tab save, a found-printer removal or a slice map save whose settings couldn't be written now shows as failed: nothing is synced from the unsaved list, and the page redraws from what is stored.

### Changed

- `@orca-plugins/ui-foundation` updated to 6.1.0 and `vite` to 8.4.6.

## [0.46.1] - 2026-12-23

### Fixed

- A Bambu slot you assign a spool to on the **Printer** tab now keeps that spool's colour (#226, thanks @geeksmith). After **Change spool** the drawn spool and the colour strip flashed the new colour and then went back to the old one, because they followed the colour the printer's tray still reported for the spool loaded before. The slot now shows the assigned spool's colour, material and name, all of a multi-colour spool's colours, and the printer's own reading again once the spool is unassigned. A spool whose filament has no colour keeps the printer's colour instead of turning white.

## [0.46.0] - 2026-12-20

### Added

- `orca_settings` takes three more on/off filament settings: `activate_chamber_temp_control`, `enable_overhang_bridge_fan` and `slow_down_for_layer_cooling`. Without them a chamber temperature, an overhang fan speed or a slow-down layer time from Spoolman did nothing when the inherited preset had the switch off (#227, thanks @xtronets).

## [0.45.1] - 2026-12-20

### Fixed

- Changing the spool in one slot no longer brings back an earlier spool in another (#226, thanks @geeksmith). A spool list that Spooler had asked Spoolman for before the change could arrive after it and put the old assignments back until the next read.
- After **Assign**, **Change spool** or **Unassign**, the **Printer** tab asks for the slots again at once and always shows the answer. It used to hold back a report equal to the one before the change, which then appeared only when you changed the next slot.
- While a change is being saved, the slot no longer flips back to its old spool, and a spool moved to another slot leaves the slot it was in right away.

## [0.45.0] - 2026-12-18

### Added

- **Confirm before saving preset changes to Spoolman** in Settings > Source, off by default. When on, preset edits and a saved copy's changes that Spooler would send by itself wait in the Spooler tab, listing each setting's old and new value, until you choose **Save to Spoolman** or **Skip**. Send to Spoolman works as before (thanks @CroVlado).
- **Also apply to the other colours of <manufacturer> <material>** under Send to Spoolman and in the save prompt, off until ticked. It writes the sent settings to every other colour of the same manufacturer and material in your spool list, matched with case and spacing ignored, and keeps each colour's own colour, name, comment, lot, price and spool weights (thanks @orca_f04b73d023).

## [0.44.0] - 2026-12-16

### Added

- **Stats** can import confirmed toolhead weights from U1 Control even when the job file or spool list was unavailable. Spooler reconciles matching live totals without deducting filament again. This requires a U1 Control build that shares receipts (#270).

### Changed

- The pages are rebuilt on `@orca-plugins/ui-foundation` 6.0.0 (Tailwind CSS 4 and Reka UI), which makes the embedded page and the wheel smaller.
- The pages now need a WebView based on **Chrome 111, Safari 16.4 or newer**.

### Fixed

- Snapmaker U1 print history reads per-slot `filament_weight` and `filament_colour` from Moonraker without shifting unused toolheads when G-code footers are incomplete (#217, thanks @yanherlin).
- Plate check verifies an explicitly linked U1 Control toolhead spool across preset vendors (for example a third-party PETG spool linked to a Snapmaker preset) instead of reporting unknown (#218, thanks @yanherlin).
- **Stats** recovers interrupted deductions and credits from the local record, without repeating the change in Spoolman. A repeated slot waits for any uncertain result to be checked first.
- **Stats** keeps weekly dates and weights separate in narrow docks. The print history heading wraps above the totals and the table has a named keyboard scroll area.
- Settings save together and report a failed save. Changing spool source or Spoolman address turns off filament G-code until you enable it for the new server.
- **Show archived** and delayed replies no longer release a pending weight change. Each write waits for its own reply.
- Spool history ignores older replies, including those for the same spool number on a previous server. If the editor gets no answer, **Try again** requests the fields afresh.
- **Assign** and **Unassign** check current Spoolman locations before changing them. An uncertain assignment is marked for verification until the next printer report.
- Spooler keeps each Kobra Control connection reserved during partial updates. The printer card distinguishes a delayed report from an empty feeder and identifies manually configured holder material.
- **Book** explains which slots still need a spool. **Undo** shows and checks the combined weight when more than one slot used the same spool.
- Exporting history twice in a minute keeps both CSV files.
- **Add printer** stays in view in a narrow dock, including languages with longer labels.

## [0.43.0] - 2026-12-14

### Added
- `orca_settings` takes four more filament settings: `dont_slow_down_outer_wall`, `overhang_fan_threshold` (one of OrcaSlicer's choices, 0% to 95%), `fan_cooling_layer_time` and `chamber_minimal_temperature`, each checked for the values OrcaSlicer takes, also in per-printer and per-nozzle sections (GitHub #202, thanks @Anarhyst266).
- Filament start and end G-code from `orca_settings`, behind a new **Settings > Presets > G-code from Spoolman** toggle that is off by default. The text is added after the inherited preset's G-code (or replaces it with `"filament_start_gcode_mode": "replace"`), capped at 4000 characters and cleaned of control characters; a notification names the filament whose presets carry it. Turn it on only if you trust everyone who can edit your Spoolman (GitHub #202, thanks @Anarhyst266).

### Fixed
- Documentation and store text now match what Spooler does: the Open Filament Database and its privacy limits, which prints are booked and by whom, the printer certificate check (trusted on first use, then pinned), the current setup guide steps, the Printer tab, Add Spool, RFID offers, Based on, MMU gates, Moonraker API keys, currency and language (SPL-018 to SPL-021, SPL-024, SPL-082, SPL-131, SPL-132, SPL-137).
- The security notes, the in-app note about the extra fields Spooler adds to Spoolman, and the German name of Pressure advance in Settings > Presets now agree with the code.
- Removed eight page texts no screen uses, in all seven languages.
- U1 Control 0.33.0+ and Kobra Control 0.24.0+ get Spooler's stock list again, and a spool linked in either one shows in Spooler right away: Spooler now also reads what they keep in their presence file while they are on the plugin mesh (SPL-001).
- A Kobra printer held by Kobra Control 0.24.0+ shows its ACE slots in Spooler again, and the printer name Kobra Control shows still links both ways (SPL-002).
- A Spoolman address saved in the setup guide, or a setting changed by hand in `spooler_settings.json` while OrcaSlicer was closed, is no longer put back to its old value by the plugin manager's copy at the next start; Spooler now keeps the copy it last synced in its settings file (SPL-003).
- Spooler follows OrcaSlicer's language on released OrcaSlicer (2.5 and newer) again: it reads it from `orca.host.app_info()`, since `app_language()` exists only in pre-release builds. Before, the page and notices used the system's language or English (ORG-001).
- Grams typed on a spool card the way the page shows them ("1,250" in English, "1.250" in German) are 1250 g, not 1.25 g; the page sends the number it read in its language, and the plugin refuses text it can't read one way only (SPL-005).
- Add printer is disabled, with the reason, once 8 printers are added by hand (the most Spooler keeps); before, a ninth one vanished after the next refresh (SPL-008, page part).
- Bambu Cloud links in an AMS HT show under their own AMS HT heading instead of overwriting each other as "External spool" (SPL-071).
- The Stats tab asks for fresh figures each time it is opened and on Refresh (SPL-072).
- A Book, Undo, editor Save, stats export or spool history that gets no answer from the plugin gives its controls back after 30 s and says so, instead of waiting until the page is reloaded (SPL-073).
- A card action (a note, a location, grams) that fails keeps its form open with what you typed (SPL-074).
- A slot change or card action made while another one is still sending now says "Wait for the last change to finish." instead of doing nothing (SPL-075).
- An emptied Low stock field is no longer saved as the default: Save waits for a weight and says 0 turns the mark off (SPL-077).
- Open in Spoolman no longer holds the other card actions or re-reads the list (SPL-123).
- Small page fixes: the slice question no longer opens over the spool editor; a second quick Moonraker spool change is held until the first is answered; an editor Save waits for a card action still sending; "No changes" no longer ends another action's "Sending…"; Back from a spool keeps the keyboard in the list (SPL-124).
- The live printer polls pause while the page is hidden, and poll once when it shows again (SPL-125).
- Names, materials and manufacturers sort in the page language ("Ärmel" with A, "PLA 2" before "PLA 10") (SPL-120).
- The Undo dialog shows only the grams that come back for a spool that is not in the list, not "0 g + …" (SPL-119).
- Settings previews write their sample weight and time the way the page language does (SPL-121).
- Accessibility: "Match a colour" shows its keyboard focus; the spool list is no longer one big live region; slot Remove and Remove printer buttons name their slot and printer; calibration Save and Skip name their preset; the editor's error mark on a tab is also said in words; drying-table field ids no longer come from material names; the access code, API key and Bambu password fields carry their autocomplete hint on the input itself (SPL-078, SPL-079, SPL-080, SPL-122, SPL-127).
- `orca_settings` values OrcaSlicer would refuse no longer freeze every Spooler preset: `"nil"` is taken only for the per-filament overrides that allow it (retraction, z hop, ironing), the pressure advance switches take only on/off, and number text OrcaSlicer would read differently (`"1_000"`, `"1e3"`, `" 20 "`) is skipped with the usual notice (SPL-006, SPL-111).
- `"nan"` or `"inf"` in `orca_settings` skips that one key with a notice instead of dropping the filament's whole preset (SPL-064).
- One filament with malformed data (a G-code mode that is not text, a huge number) no longer stops every other preset from syncing (SPL-063).
- An `orca_settings` section with an empty name is ignored, not applied to every printer (SPL-112); `filament_notes` is capped at 4000 characters and cleaned of control characters (SPL-113).
- Printers whose model name is long (Flashforge Adventurer 5M Pro 0.4 / 0.6 / 0.8) get one preset each again: the label keeps the nozzle, and names are always unique (SPL-007); preset names are capped in bytes so a long Chinese name still fits a file name (SPL-114).
- A preset bundle written into an account folder OrcaSlicer doesn't use is removed again (SPL-065).
- Settings and preset choices are flushed to disk before they replace the old file (SPL-115).
- A "Based on" or Open Filament Database choice is remembered per Spoolman, so it no longer carries over to a different Spoolman whose filament has the same id (SPL-067).
- A printer added by hand is kept when the list also holds printers found from presets: only hand-added printers count toward the 8 (SPL-008).
- One refused read of the settings file by the system (a Windows sharing violation, antivirus) no longer turns every setting into its default until restart: the settings read last stand in and the file is read again next time (SPL-011).
- A Spoolman or printer host name with an underscore or a non-ASCII letter (`spool_man`, `müller.local`) is declared and asked about like any other (SPL-012).
- A spool edit, move or archive redirected by a reverse proxy (301/302) is no longer re-sent as a read and reported as done; it fails and says so. Only a POST follows such a redirect as a GET (SPL-026).
- A Spoolman address with a bad port or bracket fails as a connection error, not as an unreadable answer, and a booking is not marked "unknown" for it (SPL-027).
- Answers from Spoolman, Moonraker and Bambu Cloud are capped in size and time, so a server that never stops sending can't hold the refresh or fill memory (SPL-036).
- Raising the low-stock limit no longer sends one notification per spool now under it (SPL-030).
- A failed read of Spoolman's currency keeps the last one read and is retried after one refresh, instead of showing EUR for 10 minutes (SPL-031).
- A dried date set in Spoolman's own form no longer shows one day early east of UTC (SPL-035).
- With the Printer tab closed, a list refresh no longer logs in to an Anycubic or Elegoo printer and drops the connection again: the one pass with the tab closed is for a Klipper printer's booking rule only, the printer's kind is remembered, and Spooler says goodbye (MQTT DISCONNECT) when it leaves an Anycubic printer (SPL-013).
- A booking backlog from Kobra Control is read and written once instead of once per print, and the plugin heartbeat never waits for a booking in progress; an address spelled differently (`10.0.0.5` and `http://10.0.0.5/`) still counts as Spooler's own (SPL-028, SPL-043, SPL-044).
- A damaged entry in `usage.json` no longer stops booking, undo or the end of a print: odd prints and rows are left out, any unexpected error answers the page with a notice, and a print name with broken characters is still saved (SPL-029).
- Two OrcaSlicer windows saving calibration prompts at once no longer drop each other's prompt; the "save calibrated values?" notice only shows when the prompt was saved, and a prompt that can't be cleared sends nothing (SPL-032).
- Signing out of Bambu Cloud also forgets that account's last spool list, in memory and on disk (SPL-033).
- A Bambu Cloud timeout or a reply that isn't JSON now shows a plain message instead of Python's own error text (SPL-034).
- After the setup guide saves Spoolman's address, the open Spooler tab leaves the empty Settings form and lists the spools (SPL-038).
- A second OrcaSlicer window reads Spoolman for an older U1 Control or Kobra Control every 30 s, not every 5 s (SPL-039).
- A momentary failure to read `printer_codes.json` (another window replacing it) no longer stops every live printer link (SPL-040).
- Refresh tries once more a printer that refused its access code or serial, as the docs say; a wrong code is refused again at once (SPL-041).
- A Bambu printer that is switched off no longer writes a log line every 15 seconds: the failure is logged once, then its recovery (SPL-042).
- An error while preparing the setup guide no longer stops the Spooler tab and actions from loading (SPL-045).
- Live printer links start when the plugin loads, so with booking on a print started from the printer is followed before the Spooler tab is opened (SPL-046).
- PrusaLink and OctoPrint printers are asked directly, never through a system proxy (SPL-048).
- On an older Moonraker that only reports a print's total weight, a multi-filament print's grams come from the G-code per filament instead of all going on filament 1 (SPL-049).
- A booking sent while Spoolman's machine is switched off (connection timeout, no route) stays open with a plain error instead of turning into "unknown, check Spoolman": nothing was sent (SPL-054).
- Moonraker answers are read up to 4 MB and at most 16 toolheads are shown, as for the other printer kinds (SPL-055).
- A Centauri Carbon 2 link no longer drops when another app publishes a message with an odd `method` (SPL-056).
- Temporary job downloads and Anycubic key files left behind by a crash are removed when Spooler loads (SPL-057).
- Two printer hosts whose addresses give the same id keep their ids, saved slots and codes whatever the preset order (SPL-059).
- An Anycubic printer whose address contains "cert" connects again: its temporary key file names no longer carry the address (SPL-110).
- "Skipped N Bambu Cloud spools" is logged when the number changes, not on every refresh (SPL-099).
- The log filter also masks `access_code`, `X-Api-Key`, `Authorization: Basic` and `user:password@host` without a scheme (SPL-100).
- The kept spool list is filed under a hash of Spoolman's address without its user name and password (SPL-101).
- A Bambu report that arrives while its printer is removed no longer leaves the printer's live state behind (SPL-102).
- The Spoolman live-update socket waits up to 5 minutes between tries when a proxy keeps refusing it, instead of 15 seconds all session (SPL-103).
- The release link in Settings opens only Spooler's own GitHub release pages (SPL-104).
- A companion plugin's mesh entry of an odd shape can't raise out of Spooler's readers (SPL-105).
- The Kobra debug capture also hides print file names and printer names (SPL-107).
- Behind the scenes: the test network guard also refuses UDP and `sendto` off the machine, the Kobra kind tests no longer probe a real host, an editor test no longer depends on the test order, and a test's stand-in for `spawn` passes the thread's arguments (SPL-087, SPL-088, SPL-089, SPL-110).
- A print whose spool was matched by the spool id its toolhead or lane reports no longer says "Matched by RFID" (SPL-050).
- A cancel and restart of the same file between two polls (Moonraker, OctoPrint) books the cancelled attempt and starts a new run, instead of merging both into one print (SPL-052).
- A print that ends while Spoolman is unreachable keeps each slot's RFID tag and spool id, and is matched to its spool when it is booked once Spoolman answers (SPL-053).
- Edit Spool: when Spoolman's answer to a save is lost, the message says the change may have gone through, so a retry doesn't silently skip keeping the grams left (SPL-069).
- Assign spool clears the slot from every spool Spoolman has there now, not only from the spools in the last list read (SPL-109).
- The plugin file now carries the GPL licence and the fork notice (SPL-092).
- Behind the scenes: the store image scripts run again (the setup screen comes from the guide's own window) and are covered by a test; `install_guide.py` captures through the page tests' Chrome launcher (SPL-016, SPL-093); `check_version.py` also checks `ui/package.json`, its lockfile and the dated CHANGELOG section, with tests (SPL-095); a test that can't run without a page build is reported as skipped, and test runs leave no temp folder or warnings behind (SPL-133, SPL-134).
- A PrusaLink or OctoPrint printer can be added for an address that is on an OrcaSlicer printer preset: the card found from the preset, which can't link it, no longer blocks the address and goes once the printer is saved (SPL-014).
- Add Spool and Edit Spool ask "Discard your changes?" before Escape, the close button or Cancel throw away edits; with nothing changed they close at once (SPL-076).
- The filament colour takes a typed or pasted hex code next to the colour picker, and a single colour can be removed with No colour (SPL-081).
- The setup guide no longer shows a password kept in the Spoolman address: it is masked, and the saved one stays when the field is left as shown (SPL-116).
- Settings > Source has a switch for sending preset edits to Spoolman by themselves (on by default); before it could only be turned off in the settings file (SPL-118).
- Behind the scenes: the headless-Chrome page tests no longer run on every push, pull request, tag and release; they run in every local test run and on GitHub from the manual Page tests workflow (SPL-090).
- Behind the scenes: Orca Cloud now gets the release's own attested `spooler_any.whl`, verified before it is sent, instead of a second build; pre-releases are not published to Orca Cloud (SPL-091).
- The slice plan goes only to a print that starts within 30 minutes of the slice, and a print whose grams come only from the last slice is never booked by itself, even with Book automatically: it waits in Recent bookings marked "Grams from your last slice" (SPL-004).
- A print whose filament use can't be read is listed in Recent bookings, marked "Filament use unknown", with a grams field and a spool picker to book it by hand (SPL-009).
- G-code from Spoolman is turned on for one Spoolman address: after a move to another address it is off (and shown off in Settings > Presets) until you turn it on again (SPL-010).
- The Bambu Cloud spool list is read at most every 5 minutes by the timed refresh; the Refresh button and signing in read it at once (SPL-037).
- Settings Save needs a passed Test only when the source or the Spoolman address changes; with it unchanged, the other settings save even while Spoolman is unreachable. A refused Save writes nothing (SPL-047).
- A lane or ACE slot without a spool id that two or more spools of the same filament fit shows the filament without naming a spool, so booking asks which one (SPL-051).
- Only printer presets whose host type can be Klipper, Anycubic or Elegoo (OctoPrint-style, Elegoo Link, or none) are read; a PrusaConnect, Obico or other service host is never probed, and a preset's API key goes only to a Moonraker-style host (SPL-058).
- A Centauri Carbon whose CANVAS answer was lost is asked again after Refresh or a link edit, still only while it is idle (SPL-060).
- A cancelled Klipper print books the filament Klipper reports as extruded against the file's total, not the position in the file (SPL-061).
- The plate check adds identical slots together only on a Bambu printer with an AMS; on other printers each slot is checked against one spool (SPL-062).
- G-code from Spoolman in "append" mode is skipped with a notice, and the inherited G-code kept, when the parent preset's settings couldn't be read (SPL-066).
- The setup guide takes an address typed without `http://`, and leaves Bambu Cloud as the source for a Bambu Cloud user (SPL-068).
- Up to 16 printers can be added by hand (was 8) (SPL-008).
- Behind the scenes: both Settings hosts (the native tab and the separate window used by OrcaSlicer builds without plugin pages) now share one save path: the source check first, then one helper that writes the other setting groups (SPL-106, first part).
- Behind the scenes: every GitHub Action in the workflows is pinned to a commit SHA with its version in a comment, and Renovate keeps the pins current (`helpers:pinGitHubActionDigests`). `release.yml` and `publish-orcacloud.yml` each run in two jobs: npm, the tests and the build run with read-only rights, and only a second job that runs none of that code holds the write rights and the OIDC token; checkouts no longer keep the token (SPL-017).
- Behind the scenes: Dependabot's config is removed; Renovate alone updates the GitHub Actions, so one bump no longer arrives as two pull requests (SPL-135).
- Behind the scenes: the privacy check also looks for private network addresses outside the documented examples, MAC addresses, serial-like values, Windows home paths, tokens and private keys, and text metadata in tracked PNG and WebP images; on a pull request or push it reads the range's commit messages too and lists the binary files it adds (SPL-094).
- Two printers behind one host on different ports (two Moonraker instances on one Pi) keep their own slot link names: addresses from U1 Control and Kobra Control are compared by host and port when both give a port; an address without a port still matches its host, as Kobra Control publishes it (SPL-136). docs/how-it-works.md says so.
- When Spoolman refuses to keep a spool's grams left after a new starting weight, the message now says that in its own words (SPL-015 follow-up).
- Behind the scenes: the Spooler tab and the separate Settings window run the same Settings handlers instead of two copies that had drifted apart (SPL-106).

### Changed
- Shared Orca UI foundation 5.27.0: graded nylons (PA6, PA12, PAHT, PA12-CF) match their family's presets, a page that loses a message gets it again, and setup guide and settings fixes.
- An `orca_settings` key Spooler doesn't apply, or a value OrcaSlicer wouldn't take, is now said once in OrcaSlicer's notifications, naming the filament and the key, not only in the log (GitHub #202, thanks @Anarhyst266).
- Behind the scenes: unit tests check that every key the page uses exists in its texts; unused number helpers that wrote English units were removed (SPL-126, SPL-130).
- Behind the scenes: the translation table moved out of `i18n.py` into two data modules (`i18n_rows_a.py`, `i18n_rows_b.py`), so every module is far under Orca Cloud's 150 kB per-file limit; the wheel test now fails at 140,000 bytes to leave a margin (SPL-015).

### Please test
- Put the four new keys in a filament's `orca_settings` (also in a `"0.6 nozzle"` section) and check the generated preset shows them.
- With G-code from Spoolman off, add `filament_start_gcode` and check the notification says it is turned off; turn it on, sync, and check the preset's filament start G-code has the parent's lines followed by yours.
- Change a setting in the separate Settings window, then open the Spooler tab: it shows the same value.

## [0.42.0] - 2026-12-11

### Changed
- Shared Orca UI foundation 5.26.1: the setup guide no longer opens after the plugin is unloaded, and Spooler only treats an orca_plugins folder as OrcaSlicer's data folder when it really is one.
- AMS: when two trays match a print's filament equally (same material and colour), Spooler no longer guesses by slot position. The print waits in Recent bookings for you to pick the spool; nothing is booked until then.

### Fixed
- Card actions, bookings and printer slot changes go only to the Spoolman they were picked from, even when Settings move to another server while one runs or while a confirmation is open.
- A print is no longer booked twice after a restart whose first report names the print before its file, or when a window reconnects to a print another window already noted.
- A new starting weight no longer undoes filament use booked while the spool was saved.
- Another OrcaSlicer window's preset update is loaded in this window too.
- A just-added or archived RFID spool is no longer offered again before the list is re-read; a Klipper printer already printing at start keeps its link with the tab closed; Keep Slots Synced retries a slot it couldn't change; a switch to Bambu Cloud mid-refresh never rebuilds the Spoolman presets; a refused plugin-manager save no longer reverts settings.

### Please test
- AMS: load two spools of the same material and colour, start a print that uses that filament, and check Recent bookings asks you to pick the spool instead of booking one.
- Switch Settings to another Spoolman while a card action or a confirmation is open: the change goes only to the Spoolman you picked it from.
- Restart OrcaSlicer during a print: the print is booked once when it ends.
- With two OrcaSlicer windows open, update a preset in one: the other loads it too.

## [0.41.0] - 2026-12-10

### Added
- Russian translation: the page, the setup guide and every text Spooler words itself, with Russian plural forms and number formatting. Spooler follows OrcaSlicer's language (ru, ru_RU), or pick Русский in Settings > Language.

### Changed
- Shared Orca UI foundation 5.24.0, which adds Russian to its shared parts.
- Shared Orca UI foundation 5.25.0: the setup guide's Open and Get links and the Requirements install link open in the system browser instead of inside the plugin.
- Shared Orca UI foundation 5.26.0: a preset choice is never saved over a matches file Spooler couldn't read or a newer Spooler wrote; Change says the choice wasn't saved instead.
- Bambu and Anycubic printers on the local network: the printer's certificate is trusted on first use, and a printer showing a different one is refused until you choose Printer replaced – trust new certificate on its card.
- Open in Spoolman opens the plain address; the browser asks for the login.

### Fixed
- **Bookings:** an undone booking is never booked again, and undoing or resolving one slot of a print leaves its other slots bookable. Bookings still owed are kept and listed beyond the last five prints.
- **A print that ended while its result couldn't be saved** is finished again later instead of being lost, and a quick reprint of the same file is no longer taken for the same print.
- **A print started under one Spoolman and finished after you switched to another** is no longer booked on the new server.
- **Klipper printers with more than four toolheads:** toolheads past the fourth book to their own spools instead of the first one's.
- **A cancelled Moonraker print** counts the share it printed when the printer reports progress only through M73.
- **Settings, history and printer codes** are never saved over a file Spooler couldn't read.
- **When Spoolman's answer is lost**, Grams used and Add spool say the change may have gone through, instead of inviting a retry that would apply it twice.
- **The Spoolman user name and password** no longer appear in the log.
- **Settings:** with Bambu Cloud saved, the Spoolman banner no longer stays on Checking, and Low stock and Margin count while you type.

### Please test
- Bambu Lab and Anycubic printers on the local network: the first connection trusts the printer's certificate, and after a printer is replaced, **Printer replaced – trust new certificate** on its card connects to it again.
- **Open in Spoolman** with a Spoolman that needs a login: the browser asks for the user name and password.

## [0.40.0] - 2026-12-09

### Added
- **Assign a spool to a Bambu slot by hand** (asked for by Venari on Orca Cloud). With Live Link on, an AMS slot or the external spool of a Bambu printer now has Assign spool, for a spool without a Bambu RFID tag. Spooler sets the spool's Spoolman location to the printer's name and the slot, for example "My A1 mini A1" for the first AMS slot, and books that slot's prints to it when they end. A spool matched by its RFID tag always comes first, and its slot says "matched by RFID"; a slot you assigned says "assigned by you" and has Unassign. Recent bookings shows which spools were assigned by you. Nothing is sent to the printer.
- A Bambu slot whose RFID spool is in Spoolman now shows that spool's grams left from Spoolman, and with presets per spool that spool's presets are made for the Bambu printer it is loaded on, as for the other printers.

## [0.39.31] - 2026-12-08

### Changed
- Shared Orca UI foundation 5.23.0 and Vite 8.4.2, with the page rebuilt. Nothing you see in Spooler changes.

## [0.39.30] - 2026-12-07

### Added
- **Adaptive pressure advance syncs with Spoolman** (asked for by CroVlado on Orca Cloud). Besides the single pressure advance value, Spooler now keeps OrcaSlicer's adaptive pressure advance settings in the filament's Orca settings in Spoolman, both ways: the on/off switch, the measurements (PA, flow and acceleration, one set per line), adaptive pressure advance within features, and the pressure advance for bridges. Measurements and the bridge value are calibration values, so they follow "Save calibrated values to Spoolman" like pressure advance does. A filament with only the single value is unchanged, and measurements that aren't numbers are left out.

## [0.39.29] - 2026-12-07

### Fixed
- **Passwords and API keys stay with the address you gave.** A printer or Spoolman that redirected to another port, or from https to http, got the same login. Spooler now follows a redirect with a login only to the same address, port and scheme.
- **Passwords with an @ in them** are hidden in full in the log, and an address with only a login and no host is never shown back.
- **Filament check compares materials properly.** PE and PETG, PC and PCTG, PP and PPA-CF, and PLA and PLA-CF no longer count as the same material. PLA Matte, PLA+ and Silk PLA still count as PLA.
- **Printer access codes and keys follow your printers.** Removing a printer, or its key from OrcaSlicer's printer settings, stops Spooler sending the old key, and codes of printers no longer in OrcaSlicer are cleared.
- **A Moonraker printer that needs a login** says so on its card, instead of looking like a printer without lanes.
- **Spooler's own presets show their plain name** in the filament check and its notices, without the internal folder in front.
- **Booking ignores a bad spool number or weight** instead of sending it to Spoolman.
- **Ports must be between 1 and 65535.** A port like 99999 is refused when you type it, and Test Connection says the address is wrong instead of "answered, but not like Spoolman does".
- **Anycubic and Elegoo printers with an IPv6 address** connect.
- **File names with %, ? or &** are read correctly from OctoPrint and Moonraker when booking a print.
- **An unusual message from a Bambu printer** no longer drops its live link.
- **Two slots of one print on the same spool** each keep their own name and cost in the history and Stats.
- **A very large number in settings or a Bambu sign-in** is ignored instead of stopping Spooler.
- **Failed secure connections** close their network socket at once, an Anycubic or Elegoo printer that disconnects cleanly no longer slows down its next reconnect, and an Elegoo printer that closes first isn't shown as unreachable.
- **A printer you removed** no longer comes back on screen when a spool moves.
- **Moving a spool to another location** in Edit Spool now updates the slot links and Elegoo trays, as Move does.
- **Per-spool presets** follow a spool that moves to another printer without pressing Sync Presets.
- **Refresh asked for as a list read ends** is no longer lost, and automatic slot syncing or sending keeps working if a background task can't start.
- **Settings changed in two places at once** (another OrcaSlicer window, or the Open Filament Database consent) no longer undo each other.
- **The setup guide** follows the language you pick in Settings and closes with Spooler, and a slow server can't hold a Spoolman or Elegoo connection attempt open.
- **Spool list:** resizing the window across the wide layout no longer leaves spools far down the list blank.
- **Printer card:** while you rename a printer, its old name no longer shows next to the box.
- **Low-stock preview** in Settings leaves out archived spools.
- **Test Connection:** a slow failed test of an old address no longer replaces the result for the address you typed after it.
- **Bambu Cloud sign-in** starts fresh each time, without a two-step code left from an earlier attempt.
- **Usage:** a print with one undone spool shows only the booked total, and the undone row is struck through. A filament without a name shows as "Unnamed filament", not a number.
- **Anycubic printers** sending an odd model or device id are refused instead of used in messages, and two connection attempts to one printer no longer share key files.

## [0.39.28] - 2026-12-07

### Changed
- Shared Orca UI foundation 5.22.5, with fixes in parts Spooler ships:
  - Installing filament presets can no longer remove a preset it couldn't read when OrcaSlicer refuses the bundle, and refuses a preset file name that points outside the bundle.
  - Two plugin threads updating Spooler's shared status at once no longer lose one of the updates.
  - In the setup guide, an answer from a closed guide window never shows in a newly opened one. A form that fails to load says so and offers Try again. Picking another printer runs its checks again.

## [0.39.27] - 2026-12-07

### Fixed
- **Open Filament Database turned on only when OrcaSlicer allows it.** Pressing Find a community preset and then declining OrcaSlicer's question left the database switched on, so the next start asked again, and declining that stopped Spooler from loading. It now stays off when you decline.
- **Preset names are always valid file names.** A filament or spool id with characters like `|` or `/` (Bambu Cloud ids, for one) could end up in a preset's file name. Spooler now cleans them out, and refuses any preset file that would land outside its own folder.
- **A print noted twice from two OrcaSlicer windows.** For printers whose prints another plugin books (U1 Control, Kobra Control, Moonraker), two windows could each add the same print to Spooler's history. It is now noted once.
- **Undo after a part-booked print.** When only some slots of a print were booked, Undo did nothing. It now adds back what was booked, and the rest stays ready to book.
- **Your Spoolman password stays in Settings.** When the Spoolman address includes a user name and password, Spooler copied them into its booking and history files. It no longer does, and it cleans files written by earlier versions. The settings file is now readable by your user only.
- **Time left after a failed read or a re-upload.** If reading the printer's estimate failed once, Spooler stopped trying for that print; it now tries again a minute later. A file uploaded again under the same name gets its new estimate.
- **Comparing a linked preset with Spooler's own** now uses the parent you picked by hand, as preset sync does.
- **Bambu Cloud's filament list** is allowed for the whole Bambu Cloud address, so the paged list isn't refused.
- **A new Spoolman address** is asked about when you press Test (or save it in the setup guide), so the first test no longer fails without a prompt.
- **No Spoolman ids in messages.** A spool Spooler can't name is called "(no name)" or "Spool without a name", never by its number.
- **Booking notices** show as warnings unless Spooler had to stop; only a stop shows as an error.
- **Bambu Cloud regions** (Global, China) are translated.

## [0.39.26] - 2026-12-07

### Fixed
- **Time left matches the printer.** For a Klipper printer such as the Snapmaker U1, the printer card now shows the time left from the printer's own estimate for the file, the same one the U1's screen and U1 Control use. Before, Spooler guessed from the time printed so far, so the three could disagree by half an hour. When the printer has no estimate, Spooler still guesses as before.

## [0.39.25] - 2026-12-06

### Fixed
- **One print booked twice in Spoolman.** With two OrcaSlicer windows open, each window followed the printer on its own, saw the same print start, and booked it when it ended. The windows now share one record per print, so a print is booked once, whichever window sees it first. A reprint of the same file is still booked again.
- **Moonraker with logins turned on (#175).** A Moonraker that asks for a login was read as "not a Moonraker printer" and never checked again. Its card now says Moonraker needs a login and takes an API key, which Spooler sends only to that printer. When the printer's OrcaSlicer preset has an API key, Spooler uses that one. Printers that need a login, or weren't recognised, are checked again every few minutes and when you press Refresh.

### Added
- **Undo a booking from the spool.** A print in a spool's "Last prints" list can be undone there: Spooler adds its grams back to that spool in Spoolman, and only to that spool.

## [0.39.24] - 2026-12-06

### Changed
- Shared Orca UI foundation 5.22.3. The colour matcher now treats an unreadable colour as unknown instead of letting it slip past its checks. Nothing you see in Spooler changes.

## [0.39.23] - 2026-12-06

### Fixed
- If Spooler's settings file was damaged, OrcaSlicer could block or ask about several file writes while Spooler loaded. Spooler now reads the last good copy without writing anything at load, and repairs the file once OrcaSlicer has given its permissions.

## [0.39.22] - 2026-12-05

### Changed
- Shared Orca UI foundation 5.22.1, a small clean-up in the shared filament matcher. Nothing you see in Spooler changes.

## [0.39.21] - 2026-12-05

### Changed
- Shared Orca UI foundation 5.22.0: the setup guide's newer start wizard. Spooler's filament picks don't change.

### Fixed
- **No permission prompt per URL on OrcaSlicer 2.5.3 (#168).** Spooler now asks at load for the saved Spoolman address, the saved printers and the Klipper printers it found before, each as one host-wide permission, so no file name or spool id on them is asked about again, also after a restart.
- No "request_permissions() called outside plugin discovery context" error: turning on the Open Filament Database asks OrcaSlicer for its address once, for every lookup, instead of declaring it again outside plugin load.
- **One permission prompt per Spoolman or printer address, not one per file or spool.** OrcaSlicer matches a plugin's network grant against the full URL, so every new G-code file name (Moonraker's file metadata) and every spool id asked again, and the request failed while the prompt was open: a print could end with its filament use unknown. Spoolman and Moonraker requests now go through http.client, which OrcaSlicer asks about once per host, as the Anycubic requests already do.

## [0.39.20] - 2026-12-04

### Changed
- The setup guide follows your system's light or dark appearance, like Spooler's tab, instead of always opening light.
- Shared Orca UI foundation 5.21.4.

## [0.39.19] - 2026-12-04

### Fixed
- **No blocked-plugin warning, and the setup guide's Printers step shows U1 Control and Kobra Control correctly.** Spooler 0.39.17 and 0.39.18 tried to read OrcaSlicer's own install records, which OrcaSlicer refuses to plugins: every companion read "not installed". A companion that isn't running now reads "isn't running in this OrcaSlicer", with Get linking its Orca Cloud listing.
- An old presence file left by an earlier OrcaSlicer session no longer makes U1 Control or Kobra Control look like they run in another window.

### Changed
- Shared Orca UI foundation 5.21.3.

## [0.39.18] - 2026-12-04

### Changed
- **A new setup guide, in a window of its own.** It opens once right after Spooler is installed, only while nothing is set up, and walks through the Spoolman address (checked before you go on), the printer plugins Spooler works with (U1 Control and Kobra Control, shown as running, turned off or not installed), the other printers it reads on your network, and done. Run it again from Plugins > Run > Spooler: Setup guide, or Settings > Open the setup guide. It replaces the guide inside the Settings page; if you finished that one, the new guide doesn't open by itself.
- Shared Orca UI foundation 5.21.0.

## [0.39.17] - 2026-12-04

### Added
- **Spooler joins the plugin mesh** (shared Orca UI foundation 5.20.0). Plugins loaded in the same OrcaSlicer now find each other in memory instead of through files: Spooler publishes its spool source and stock there, and reads the printers U1 Control, Kobra Control or any other companion publishes. Older U1 Control and Kobra Control versions keep working through the presence and stock files as before.

### Fixed
- **Two OrcaSlicer windows no longer take turns over Spooler's presence.** Older U1 Control and Kobra Control saw Spooler flip between "running" and "running in another window" every few seconds, and their stock list flicker. Only one window writes the file now, and closing a window no longer marks Spooler stopped in the other.

### Changed
- Shared Orca UI foundation 5.20.0.

## [0.39.16] - 2026-12-04

### Fixed
- **A carbon- or glass-filled spool gets a filled parent preset.** A PLA-CF, PETG-CF or PA6-CF spool used to fall back to a plain preset of its brand (Polymaker PLA Pro, eSUN PLA-Basic, Generic PA); it now gets the filled one (Generic PLA-CF, PETG-CF, PA-CF).

### Changed
- Shared Orca UI foundation 5.19.9.

## [0.39.15] - 2026-12-04

### Fixed
- **A print is no longer lost or left half-tracked while another OrcaSlicer window books.** When the other window held the booking file, saving a print's progress, ending a print, noting it in the history or Kobra Control's prints could stop the printer's live connection for that poll, and a print ending at that moment was dropped. Each now logs and tries again later; a print that ended stays saved until it can be finished, and an automatic booking waits in Recent bookings.
- The "open this address yourself" message, and the log, no longer show a user name and password kept in the Spoolman address.

## [0.39.14] - 2026-12-04

### Fixed
- **Better parent presets for PET, PE and PC spools.** A PET or PET-CF spool no longer gets the PE preset, a PE spool no longer matches PETG, and a PC spool no longer matches PCTG. A PET-CF spool keeps a carbon-filled preset rather than plain PETG.

### Changed
- Shared Orca UI foundation 5.19.8.

## [0.39.13] - 2026-12-04

### Fixed
- **Two OrcaSlicer windows can no longer both book the same print.** When the other window held the booking lock for more than 10 seconds (it holds it while Spoolman answers), Spooler went ahead without it. It now waits, then says another window is booking and changes nothing. Settings and access codes likewise aren't saved without the lock, and Stats and the print tracker never wait for it.
- **No write before Spooler's permissions are declared.** The log used to be opened while the plugin loaded, before OrcaSlicer was told about Spooler's folder; it now starts right after.
- A printer access code saved in one window is no longer dropped when the other window tidies the codes.
- **Saving Settings during an automatic refresh** reads the spool list again, so the new low-stock limit shows at once.
- **Reopening Settings keeps the refresh interval** saved earlier in the session; saving another setting no longer puts the old interval back.
- A user name and password kept in the Spoolman address no longer appear in error messages or the source chip's tooltip.
- An Anycubic printer's credentials are only requested from the printer itself, never from an address another device on the network hands back.
- A Spoolman address behind a reverse proxy with a non-ASCII path now gets live updates.
- A booking that rounds to 0 g (0.04 g) is no longer sent to Spoolman.

## [0.39.12] - 2026-12-04

### Fixed
- **Remembered filament matches survive two OrcaSlicer windows.** The shared filament matcher now locks `matches.json` and the Open Filament Database install, so one window no longer overwrites a match the other just saved.

### Changed
- Shared Orca UI foundation 5.19.5.

## [0.39.11] - 2026-12-04

### Fixed
- **Two OrcaSlicer windows at once no longer lose each other's changes.** Settings, print bookings and history, and printer access codes are each read and written under a lock both windows honour; before, a save in one window could undo a save made a moment earlier in the other. Installing the Spoolman filament presets also waits for the other window, so one can't delete the presets the other just wrote.
- **A save while the other window reads the file goes through** on Windows, where it could fail and be lost.
- **A damaged settings, booking, history or access-code file no longer resets it.** Each keeps a last good copy (`<name>.bak`) that Spooler reads back instead of starting empty.
- Two windows reading the same Anycubic printer no longer delete each other's connection key files, and temporary files are now unique to each window, not only to each thread.
- `spooler.log` keeps logging on Windows while another window has it open; once full, both windows used to stop logging.

## [0.39.10] - 2026-12-04

### Fixed
- **The log starts on a fresh install.** Before OrcaSlicer grants Spooler its folder it refuses every write, so the first session after installing ran without `spooler.log`. Spooler now starts the log once its permissions are declared.
- **Load Filaments and Keep Slots with an AMS still starting.** A unit that reported no trays yet made the action fail; it now counts as empty.
- **A wrong access code no longer leaves a connection open** to a Bambu printer while Spooler reads the print's job file.
- **A Test pressed just as the previous one finishes always runs.** It could be lost, leaving Settings on "Testing…".
- **Restocking an RFID spool finds its filament** when Spoolman stores the colour with a `#` or an alpha (`FF0000FF`).
- **Elegoo CANVAS trays show** when the printer sends the tray number as text.
- **Signing out of Bambu Cloud always answers.** If Windows wouldn't let Spooler remove the saved sign-in, Settings stayed on "Signing out…"; it now says so.

## [0.39.9] - 2026-12-04

### Fixed
- **Printer tab actions in the native tab.** Removing or restoring an auto-found printer, answering a slice pick and saving the slice map did nothing in the Spooler tab; they worked only in the separate window.
- **A failed connection test no longer blocks the next one.** If the test itself broke, Settings stayed on "Testing…" and every later Test waited until a restart.
- **Prints are still booked when the job file can't be read.** A job file damaged in transfer, a download that broke off or a printer key changed mid-print stopped the print from being booked.
- **Bambu Cloud sign-in no longer hangs** on a timeout or a dropped connection; it says Bambu Cloud couldn't be reached.
- **Settings saved by a Windows editor are kept.** A settings file with a byte-order mark was treated as damaged and set aside, so every setting was lost.
- A hand-edited print history with a missing name, printer or result, or an odd time, no longer breaks the Stats tab.
- A partly typed Spoolman address, very large numbers in the settings or editor, and an unexpected saved calibration skip no longer raise errors.
- A Klipper or Anycubic printer found in the first minute after the computer starts gets its booking rule checked on the first poll, not a minute later.
- An Anycubic report with no box list keeps the ACE boxes on the card, and a Klipper print with an impossible duration no longer shows the printer as unreachable.
- Spools with an unreadable first or last used date sort last, and a unit added to a printer with MMU gates goes before the gates.

## [0.39.8] - 2026-12-03

### Fixed
- **No "open" permission prompt on activation.** OrcaSlicer 2.5.3 asked 'Plugin "Spooler" is requesting permission for the Python audit event "open"' with no file named, right after the declared permissions. Spooler wrote its settings, presence and preset files through a file descriptor, which the audit hook can't name; it now opens them by path in its own folder, which needs no prompt. Answering No to the old prompt stopped Spooler saving its settings. The printer key file and a printing job's download from a Snapmaker printer open by path too.

## [0.39.7] - 2026-12-03

### Changed
- Vue 3.5.47 (no visible change).

## [0.39.6] - 2026-12-03

### Fixed
- **Grams used counts in Stats.** Update weight > Grams used took the grams off the spool in Spoolman but left Stats and the spool's "Last prints" unchanged. It now counts there like a booked print (filament used, materials, cost, used per week, most used). Reported on Orca Cloud.

## [0.39.5] - 2026-12-02

### Fixed
- The spool search and the printer name, address, serial and username fields no longer autocorrect, capitalise or spell-check what you type. The search hint no longer mentions spool numbers; typing #12 still finds spool 12.

### Changed
- Shared Orca UI foundation 5.17.2.

## [0.39.4] - 2026-12-02

### Fixed
- A printer found in your OrcaSlicer printer presets can now be removed from the Printer tab, and it stays removed after a restart or a preset change. Add printer offers it back.
- Printer names and addresses are checked where you type them: a name or address another printer already has, or an address Spooler can't use, is refused with a message instead of being dropped.
- Messages, confirmations, slot cards and spool pickers name a spool by its maker and filament (or material and colour), never by its Spoolman number. The spool detail is titled Spool.
- The spool list no longer scrolls inside a scrolling page in a narrow window or the OrcaSlicer dock: the page is the one scroller there. Side by side with the spool detail, the list still scrolls in its own panel.
- On the Printer tab, the panels above the printers each keep their own height, so the plate check no longer leaves an empty block beside a long Filament usage panel.
- The plate check bars use the same level bar as the rest of the page (6 px, the shared radius), with what the plate needs striped over it.
- In the dark theme, the weekly chart shows black and near-black filament instead of an empty-looking bar.
- The list's cards and a stack's spools share one look for hover and keyboard focus.

### Changed
- Shared Orca UI foundation 5.17.1.
- README and Orca Cloud screenshots show the current page (with the Stats tab), in English and Portuguese.

## [0.39.3] - 2026-12-02

### Changed
- Shared Orca UI foundation 5.16.1. Recent bookings, Print history and the spool list's group headers use its shared open/close header, so all three look and work alike. The foundation's own Close, Details and Back labels now come in your language.

## [0.39.2] - 2026-12-02

### Fixed
- A printer removed while it was printing no longer leaves that print unbooked forever. The print waits in Recent bookings as Not booked, with its Book button, and when Spooler has no filament figures for it, an OrcaSlicer notification says so.
- Two printers found on your presets whose addresses differ only after the first 24 characters or only in punctuation each get their own card, slots and booking. A printer that already had its id keeps it, so nothing saved is lost.
- Two printers with the same name are told apart: the later one gets a number ("Prusa MK4 2"), and Add printer picks a name no other printer has. History entries now also keep which printer they came from.
- A Spoolman timeout or dropped connection during booking shows a sentence in your language instead of the system's own error text.

### Changed
- `@vitejs/plugin-vue` 6.1.1 (build tool update; no visible change on the page).

## [0.39.1] - 2026-12-02

### Changed
- Shared Orca UI foundation 5.15.3 (dependency update; no visible change on the page).

## [0.39.0] - 2026-12-01

### Added
- Release wheels carry a GitHub build provenance attestation, so you can check that a downloaded `spooler_any.whl` was built by this repository's release workflow: `gh attestation verify spooler_any.whl -R bloodf/spooler`.

### Fixed
- Two printers of one model (two Snapmaker U1, two Kobra, two Centauri Carbon) no longer read, link or clear each other's spools. Spooler uses the printer name U1 Control and Kobra Control publish for each address, a CANVAS slot links under its card's name, and linking a slot clears only that printer's exact links.
- A Kobra printer whose address Kobra Control has without `http://` is now matched to its card, so a renamed Kobra links under its new name.
- A slice's filament plan is booked only for the printer it was sliced for (a reprint there still uses it).
- Renaming a printer during a print no longer restarts its live link, so the print is still booked.
- A printer removed while a report was on its way no longer comes back as an empty card.

## [0.38.0] - 2026-12-01

### Added
- Elegoo Centauri Carbon 2: a printer found on your OrcaSlicer presets asks for its access code on its card, then shows its CANVAS slots and the running print. Spooler only reads it. Thanks to @luizcorreia (#141).
- Elegoo Centauri Carbon (first model): the same, with no code. Not yet tried on a real printer. Its CANVAS is asked for only while the printer is idle, since its firmware can stop on a command it doesn't know.
- CANVAS slots are matched to Spoolman spools by brand, material and colour. A tray often says ELEGOO for another brand's filament, so a single filament of that material in exactly that colour matches too.
- **Assign spool** on a loaded CANVAS slot (Spoolman only). The spool's location becomes "<printer model> C<slot>", replacing the one it had, and **Unassign** clears it. An assigned spool wins over what the printer reports until you change it.

### Changed
- The slot spool picker names a swatch after its spool (brand and name) when it holds one product; a swatch holding several keeps the colour's name.
- The page is built with ui-foundation 5.14.4 and @vitejs/plugin-vue 6.1.0.
- Spooler shares a Centauri Carbon 2 with OrcaSlicer and other apps: it reads the replies the printer sends them and takes one of its few client connections only for what nobody else asks.

### Fixed
- Saving the printers before OrcaSlicer's presets were read could drop the access code of a printer found on them.

## [0.37.0] - 2026-12-01

### Added
- Printers found from a printer preset's host address (Klipper through Moonraker) are named after your own preset that holds the address instead of the system printer model, so several printers built on "Generic Klipper Printer" no longer share one name (#132). The model is still used when no preset of yours holds it. The pencil beside the name renames such a printer in the Printer tab; the name is saved in `spooler_settings.json` by host address, so it survives updates, and wins over the preset's name. Clearing it goes back to the preset's name.

### Changed
- The spool detail shows **Send to Spoolman** only when there is something to send: a preset with unsaved edits, or your linked preset whose settings differ from Spooler's. It lists only those presets, and reads OrcaSlicer's presets again each time a spool opens, and after a send, so an edit made in the meantime counts.
- Shared UI foundation 5.14.2.

### Fixed
- A Klipper printer whose Moonraker has its Spoolman integration set up but disconnected, or that answered with a server error or not at all, could have its print offered for booking here too, and Moonraker books it again once Spoolman is back (#134). A set-up integration now always books its own prints, connected or not; only a Moonraker without it (no `/server/spoolman` endpoint) lets Spooler book, and an unclear answer keeps the last one, or books nothing.
- A Bambu printer without an AMS, such as the A2L, stayed on "Waiting for the printer to report its slots…" with Live Link on (#133). Newer Bambu firmware reports the external spool in `vir_slot` instead of `vt_tray`; Spooler now reads both, so the external spool shows as one slot and its prints can be booked. On a dual-nozzle printer the second holder (id 255) shows only when the first is not reported.

## [0.36.0] - 2026-11-28

### Changed
- Spooler no longer shows how it works inside. Edit Spool's **Based on** and Add Spool's community presets list each preset by its name, without the `Score 10` chips, the reasons ("material PLA · Generic preset · made for this printer"), the "Open Filament Database: Spooler puts its values…" sentence and the "Picked by hand" and "OFD, untuned" tags. Presets are named without the `@printer` part and without `_local/spooler/`: the spool detail's **Send settings from** lists the printer each preset is for, a printer slot names its preset only when it is not the one Spooler made of the loaded filament, and the calibration question names the preset alone. A pick Spooler was not sure of has a small warning mark ("Another preset is a close match. Worth a look.").
- Edit Spool is three tabs, **Spool**, **Filament** and **Presets**, instead of one long form. Presets holds your own preset for the spool and for every spool of its filament (two rows, each named for what it covers), the preset each printer's is based on, and **Use with**. Save opens the tab that holds a value to fix. Long explanations are behind an (i).
- Add Spool opens on a searchable list of your filaments (name, manufacturer, material) instead of a closed drop-down in a wide, empty dialog; a double click goes on. A new filament asks what it is first and folds diameter, density, temperatures and weights, which come from its material. An empty weight box says what it means ("1,000 g", "same as starting weight"), price shows Spoolman's currency, your own Spoolman fields sit under their own heading, a colour not chosen yet is hatched instead of grey, and **Archived** is only in Edit Spool. Both dialogs start with the keyboard in the form, not on Close.
- **Look up in OFD** is now **Find a community preset**, in a row named **Starting preset**. The Open Filament Database is still asked only from there, after your click. A lookup that fails says "Couldn't reach the Open Filament Database." and offers **Try again**, which asks at once.
- The spool detail has one row of actions: **Update weight** (one form for the spool on the scale, the grams left or the grams used), **Move**, **Note** and **More** (Mark dried today, Clear dried date, Add a spool of this filament, Archive). **Edit** is a labelled button in its header, a low spool has **Reorder** beside its level, facts with nothing to say are left out, and an empty spool offers Archive once.
- The spool list's column header stays at the top while the list scrolls, and a click on **Spool**, **Material**, **Location** or **Left** sorts by it. The State column is one line per spool (the level, one more fact, then "+2" with the rest in its tooltip), so every row is as tall as the next. **Filters** counts only what narrows the list, the sort direction is said in words, **Match a colour…** shows a swatch only once a colour is picked, and location is a sort order. The toolbar shows only when there is a list. The page header counts in thousands and kilograms ("2,000 spools · 999 kg left") with the low count as a chip; the pencil shows on the row under the pointer.
- In a narrow window or the 380 px dock the list takes the whole height, and a spool opens in its place with a link back, instead of sharing the fold with a detail nobody asked for.
- Settings has six pages instead of thirteen: **Source** (with Requirements), **Spool list** (weights, layout, display, reorder), **Printer** (with the filament check), **Drying**, **Presets** and **General** (stats, language, about). Display's switches are grouped (shown on each spool, badges, behaviour, printer slots). The longest explanations are one sentence, with the rest behind an (i). About has **Show log file** and **Send feedback** as labelled buttons.
- Settings > Presets shows whether community presets are allowed, with **Revoke**, and nothing about the list Spooler keeps of them (its date, its size and **Read again** are gone). A tuned material reads "PLA · tuned".
- The Printer tab shows what is happening now (the running print, the plate check, the prints to book) in a row of its own above the printers. A printer's units and the printer itself are added and removed from one **Edit layout** menu; a slot's remove is a button that says **Remove**, and the button that opened a spool picker says **Cancel** while it is open. A slot that holds a Spoolman spool shows one amount and one bar, Spoolman's, with "printer reports 64%" under it.
- The app bar says how fresh the list is ("Updated just now") instead of the Spoolman address and "read 0 s ago"; the address is the status chip's tooltip.
- Colour codes show only with their Display switch on, in the cards and the detail as in the table; on printer slots they are off by default.
- The slot spool picker names each colour under its swatch ("Black", "Red") and never shows a colour code. An empty printer slot is one light row instead of a card as tall as a loaded one.
- Messages appear at the bottom right, where they cover no button. Settings' **Save & close** is off until something changed, the requirements have one **Check again**, and settings controls start at one left edge instead of some hugging the right.
- Shared UI foundation 5.14.0.

### Fixed
- When Spoolman can't be reached the page says so in a sentence ("Spoolman isn't answering at http://… Is it running?", "… took too long to answer.", "… wasn't found on your network.") instead of the system's error text such as `[Errno 61] Connection refused`, which now goes to the log only. Bambu Cloud and the update check name the cause in words too. An error Spooler has no words for (an answer it can't read, presets OrcaSlicer refused) is one sentence, with the error's own text closed behind **Details**.
- Settings > Source showed an empty green box for a saved address that had not been tested yet in the session; it says the connection is being checked.
- The slot spool picker's (i) sat on top of its search box; the note is a line under the swatches.
- A slot whose printer and Spoolman disagreed showed a full green bar next to a Low stock chip.
- Stats left an empty cell in its tiles and an empty column under its cards.

## [0.35.1] - 2026-11-28

### Changed
- Shared UI foundation 5.13.1 with PrimeVue 5.0.6.

## [0.35.0] - 2026-11-27

### Changed
- The slot spool picker (Assign spool, Change spool, a Klipper printer's Change spool) asks for the colour first. It shows one swatch per colour, with a count when several spools share it, instead of a list of drawn spools. A colour with one spool picks it at once; with several, a dialog lists them fullest first, with grams, a fill bar, manufacturer, material, id and location. The search (brand, name, material, location, `#id`) and a material filter stay; the spool in the slot now is marked. With 2000 spools in 15 colours the open picker has 59 elements and no drawn spool, against 117 elements and 12 drawn spools before. Shared UI foundation 5.13.0.
- The Open Filament Database (OFD) is only in Add Spool, behind a **Look up in OFD** button. Spooler contacts OFD only after that click and remembers the consent, so later Add Spool dialogs look up by themselves. A proposal picked there is remembered for the new spool's filament on every printer it fits. Edit Spool no longer lists OFD presets and never contacts OFD; a preset already picked from OFD keeps working offline from the kept copy. Settings > Presets shows the consent instead of the on/off switch, with Read again and Revoke; the switch, if it was on, counts as consent.

### Fixed
- Without network and without a kept OFD index, every OFD lookup waited up to 10 s for the timeout. After a failed fetch Spooler now waits 15 minutes before it asks OFD again, unless you click Read again.

## [0.34.0] - 2026-11-27

### Changed
- Picking a spool is quick, also with a large Spoolman inventory. Spooler keeps the last spool list (in memory and in `spool-list.json` in its data folder, without the Spoolman address), so the page opens with it at once and reads Spoolman right after, as before. Assigning a spool to a U1 toolhead or an Anycubic Kobra slot, unassigning it, or moving it to a location shows in the slot the moment you pick it (and goes back if Spoolman refuses it), and the list the plugin already changed is shown without waiting for a full read. The presets are no longer built again for a list that changed only in a location, a weight or a date, and Spoolman's echo of Spooler's own write no longer triggers another full read. With 2000 spools and a 50 ms Spoolman, a refresh took 1.4 s and each assignment 3.4 s of reading (two full reads) before the slot updated; the page now opens with the kept list in 5 ms and an assignment shows at once.

## [0.33.7] - 2026-11-26

### Fixed
- A spool with several RFID chips in one field (the U1 stores both chips of a spool as `0463120E350289,048389EF360289`) was read as one invalid tag, so the spool showed no tags. The chip IDs are now split on commas, semicolons, pipes and new lines, and JSON lists are accepted, so any chip matches the spool.

## [0.33.6] - 2026-11-25

### Fixed
- The Spools page no longer freezes on each Spoolman refresh with a large inventory. The list drew every spool, in the table and in the cards, and redrew them all on every refresh even when nothing had changed (about 3 seconds each with 2000 spools). It now draws only the rows and cards near the view, a refresh that brings the same spools changes nothing, and one that changes a spool redraws only what is in view. Scrolling, search, filters, sort, groups and the detail reach every spool as before.

## [0.33.5] - 2026-11-25

### Fixed
- Spool lists no longer hold the page with a large Spoolman inventory. The slot spool picker drew up to 200 spools inside the printer card, which the page laid out again on every keystroke (most of a second each with 2000 spools); it now draws only the rows in view, reaches every spool by scrolling or the arrow keys, and sorts the spools once instead of on each key. The spool list of a print waiting to be booked was sorted and labelled again on every refresh and stopped at 300 spools; it is now built once per spool list, draws only the rows in view and lists every spool. The filament, preset and base preset lists of the editor and Settings draw only the rows in view once they are long. Shared UI foundation 5.12.0.

## [0.33.4] - 2026-11-24

### Fixed
- An Anycubic Kobra printer that Kobra Control is also connected to no longer drops Spooler's link ("Can't reach the printer") during prints. Kobra 3 and S1 printers accept one LAN connection at a time, and both plugins were opening one. While Kobra Control (0.12.4 or later) is connected to the printer, Spooler now shows the ACE and spool holder slots Kobra Control reports and doesn't connect to the printer itself; the card says "Live via Kobra Control". Without Kobra Control, or when it lets go of the printer, Spooler connects as before. The separate external spool slot isn't shown while Kobra Control holds the printer. Reported on Orca Cloud by @Er_Nando_Blando.

## [0.33.3] - 2026-11-24

### Fixed
- An Anycubic Kobra X (or Kobra S1) in LAN mode no longer floods OrcaSlicer with "Plugin permission request" windows. The printer's sign-in address carries a new signature every time, and OrcaSlicer asked again for each one; Spooler now asks once for the printer's address, as Kobra Control does. Reported on Orca Cloud by @Er_Nando_Blando.
- A printer whose address is this computer (127.0.0.1 or localhost, such as Kobra Control's upload bridge at 127.0.0.1:8765) now says so on its card and asks for the printer's own address, instead of "answers, but not as a Moonraker or Anycubic LAN-mode printer". Reported on Orca Cloud by @Er_Nando_Blando.

## [0.33.2] - 2026-11-23

### Fixed
- Correct the active-toolhead browser regression to inspect the slot card itself; keep checking that only the printing head is marked active. Browser-suite failures now include the failed scenario's diagnostics.

Version 0.33.1 did not pass its release gates and was not published to Orca Cloud. This release includes its fixes below.

## [0.33.1] - 2026-11-23

### Fixed
- A Kobra slot linked to a spool now shows that spool's colour, matching its name and number. It used to draw the colour the ACE read, so a spool named "Verde escuro" could show orange.
- A Sovol SV06 no longer shows 8 toolheads. Klipper answers `extruder1` to `extruder7` with a null temperature for extruders the printer doesn't have, and Spooler counted each as one; only an extruder reporting a temperature counts now. A filament config longer than the real extruders is cut to them too.
- A running print no longer vanishes from Print progress when its printer stops answering (for a Snapmaker U1, the last job stayed in memory but the panel hid it as soon as a poll failed). It stays greyed and marked "Not reachable" until the printer reports again, and "Not updated for 3 min" only when its reports are old. A printer removed from the list still leaves no print behind.
- A Snapmaker U1 print in progress now shows which toolhead is printing: Spooler asks Klipper for the active extruder.

### Changed
- Searching spools (Spools tab and the spool picker) finds words in any order, ignoring case and accents, across name, manufacturer, material, location, lot, comment and colour; letters may be missing ("plmk" finds Polymaker). A spool number (`12` or `#12`) finds exactly that spool, never a nearby one. Misspelled letters are not corrected.

### Added
- Kobra Control (for the Anycubic Kobra X) gets Spooler's stock list too: while its tab shows the stock, Spooler keeps the same `stock.json` fresh that U1 Control reads. Nothing changes for U1 Control, and nothing is written to Spoolman for it.

## [0.33.0] - 2026-11-22

### Added
- **See and change which OrcaSlicer preset a spool is based on.** Edit Spool shows, for each of your printers, the preset Spooler's preset of that filament is built from, with a score and the reasons (material, manufacturer, words in the name, made for this printer). A close call is marked so you can check it. **Change** picks another candidate and rebuilds the preset; **Automatic** goes back to Spooler's own pick. Your choice is kept in `matches.json` in Spooler's folder and shared with U1 Control and Kobra Control.
- **Open Filament Database presets (off by default).** Turn on **Open Filament Database** in Settings > Presets and Edit Spool's **Based on** list also offers the community presets from the [Open Filament Database](https://openfilamentdatabase.org) for that filament's manufacturer and material, marked "OFD, untuned". Picking one builds Spooler's preset from it, with your Spoolman values and calibration on top, so OrcaSlicer's sync from AMS (Kobra Control, U1 Control's printer agent) loads it instead of "Generic PLA". The list is read at most once a day and kept for offline use; while the option is off Spooler never contacts OFD. Nothing is written outside Spooler's own presets.

### Fixed
- Prints on a Snapmaker U1, or on a Klipper printer whose Moonraker books its own filament use in Spoolman, now show up in the print history and Stats tab. Spooler still never books them a second time.
- Kobra prints now show up in the print history and Stats tab too (with Kobra Control 0.12.0 or later), without being booked twice.

### Changed
- Shared Orca UI foundation 5.10.0. Internal: the filament matching code is now shared with U1 Control and Kobra Control; presets are picked exactly as before.

## [0.32.6] - 2026-11-21

### Fixed
- Spooler presets keep each build plate's own bed temperature. Spoolman's bed temperature used to replace every plate's, so a PLA preset made from "Snapmaker PLA SnapSpeed @U1" printed at 65 °C on the Cool Plate SuperTack (35 °C in the base preset). Now Spoolman's value goes to the plates that use the base preset's Smooth PEI / High Temp Plate temperature (usually Smooth and Textured PEI), and every other plate keeps the base preset's temperature, including 0 for a plate the filament can't print on. A plate temperature in the filament's `orca_settings` field still wins. Reported on Orca Cloud.
- The install steps say where OrcaSlicer's **Plugins** item is: on Windows and Linux in the small ▾ arrow next to **File** at the top left of the window, on macOS under **File** in the menu bar.

## [0.32.5] - 2026-11-21

### Fixed
- Settings: pressing **Test** while Spooler is still checking the saved address no longer leaves "Testing…" on screen with Save blocked; the address you typed is tested as soon as the first check ends.
- Print booking: a slot whose weight is empty or unreadable is skipped instead of being marked booked with nothing sent to Spoolman, and an absurdly large number no longer leaves the booking busy.
- A print history entry with a support share but no purge share no longer breaks the Stats tab; that split is ignored.

### Changed
- Shared Orca UI foundation 5.6.2; no visible change.

## [0.32.4] - 2026-11-21

### Fixed
- The Spooler tab no longer stays an empty grey panel: if building or starting the page fails for any reason, the tab says so in your language, with the error, where `spooler.log` is and a **Copy diagnostics** button. The page's own start-up errors are written to `spooler.log` too, and the page is now read once, while Spooler loads. Reported on Orca Cloud (Windows).
- Printer tab: a printer found from a printer preset's host stays listed when that host is neither Moonraker nor Anycubic, and its card says Spooler can't read it. It used to vanish after a few seconds, leaving "No printers yet".
- The Spoolman source settings and the setup guide say which extra fields Spooler adds to Spoolman when it reads it (Flow ratio, Pressure advance, Max volumetric speed, Dried), and that it never removes one.
- The spool list no longer stops refreshing until OrcaSlicer restarts when reading the printers fails just before a refresh.
- A low-stock threshold of "inf", "nan" or a number too large to hold no longer breaks the spool list or Settings Save; it falls back to the default.
- Pressing **Refresh** after a failed read no longer shows "Reading the spool list…" for 30 seconds when the read fails again with the same error.
- **Open in Spoolman** only opens a web (http or https) address, never a file or other kind of address set as Spoolman's.
- The Bambu Cloud sign-in file is private from the moment it is written, not made private just after.
- A damaged entry in the print history no longer breaks the whole Stats tab; it is skipped.
- "Could not reach Spoolman" no longer shows the user name and password of a Spoolman address that has them.
- Bambu Cloud spools: a reply item Spooler can't read no longer makes the next page skip or repeat spools.
- A job file with an endless or invalid gram count no longer books it; that slot is skipped.
- Live updates from a Spoolman whose address has non-English letters (an internationalised domain name) now connect.
- A Bambu printer address longer than 64 characters is refused instead of being cut short to a different address.
- **Use** with a weight that rounds to 0.0 g (0.04 g, say) is refused instead of reporting "Used 0.0 g".

### Changed
- Shared Orca UI foundation 5.6.1, taken from its own repository; no visible change.

## [0.32.3] - 2026-11-20

### Fixed
- Spooler's settings, log and other files now live in the data folder OrcaSlicer actually runs with. Started with `--datadir`, OrcaSlicer kept Spooler reading the settings of the default data folder, including its Spoolman address, every 5 seconds, which OrcaSlicer's sandbox refused each time. The folder above OrcaSlicer's `orca_plugins` is used now, as Kobra Control and U1 Control do; the default folder is only the fallback.
- A settings file OrcaSlicer's sandbox refuses is no longer read again on every refresh: it is skipped until OrcaSlicer restarts.

## [0.32.2] - 2026-11-20
### Changed
- The plugin's code is split into one module per area (settings, Spoolman and Bambu Cloud, filament profiles, each printer kind, the page bridge and so on) inside the `spooler_any.whl` wheel, instead of one large file. Orca Cloud's automated review timed out on the single 560 KB file and never published 0.32.1. Spooler works exactly as before, and the page is unchanged.

## [0.32.1] - 2026-11-20
### Changed
- Spooler now ships as one wheel, `spooler_any.whl`, instead of the single file `spooler_any.py`: the code is `spooler/__init__.py` and the page is a separate `spooler/app.html` next to it, instead of a compressed block at the end of the code. The page and everything Spooler does are unchanged. Installing from a file is now **File > Plugins > Install local plugin** with the wheel; if you installed `spooler_any.py` by hand, remove it first. Orca Cloud installs update as before.

## [0.32.0] - 2026-11-19
### Changed
- New look, on the shared Orca UI foundation 5.0.5: every page uses OrcaSlicer's own greys and its teal, so Spooler reads as a part of OrcaSlicer. Spooler's magenta stays on its mark and under the open tab. Colour elsewhere says something: a state, a level (green, amber when low, red when almost empty) or a filament's own colour.
- Each tab starts with one header line. **Spools** shows how many spools there are, the filament left, how many are low and the preset count, with **Sync Presets** (moved here from the top bar) and **Add Spool** on the right; **Printer** has **Add printer**; **Stats** has the period.
- Spool detail: the spool's picture on a neutral panel, the amount left as one large figure with its level bar, then its facts as a list ("Lasts about" is one of them). The detail column is narrower (320 px, 400 px from 1160 px wide), so three cards fit beside it at 1280 px.
- Spool cards are neutral, with the open one framed in teal; a slot card on the Printer tab has a thin strip of its filament's colour. **Table** and **Cards** are two icon buttons.
- Explanations moved behind an (i) instead of a paragraph under each block: how booking works and the U1 Control note (page header), the plate check's legend, skipping an RFID spool, the Live Link form, Klipper gates, a printer's presets and **Send to Spoolman**.
- Stats: the totals are one block, and each material keeps one colour across the charts.
- Printer tab: the panels pack into columns, each one directly under the one above it, so a short panel such as an empty Filament usage no longer leaves a tall empty block beside a tall printer.
- A finished or failed print is one line on the Printer tab (name, printer, when it finished) with a button to dismiss it, instead of the big progress block.
- The README and Orca Cloud pictures show the new look, in English and Brazilian Portuguese.
### Fixed
- In the narrow dock, a printer whose link failed no longer makes the Printer tab wider than the window (its long "Can't reach…" state is cut with an ellipsis, with the full text in its tooltip), its chip ("Set by hand", "Booked by U1 Control") goes under the state instead of out of sight, and a booked print's grams stay on one line.
- An Anycubic ACE slot no longer shows "100 % on the printer". The ACE reports 100 for every spool it can't measure, so 100 is now treated as no reading. A slot linked to a Spoolman spool shows Spoolman's amount only, as Kobra Control does.
- A single-extruder Klipper printer with no MMU and no Spoolman in Moonraker (a Sovol SV06, for example) gets one **Extruder** slot to assign by hand. It no longer shows "The printer hasn't reported its slots". A Happy Hare `mmu` object that reports 0 gates no longer counts as an MMU. The "hasn't reported" warning is now only for printers that have slots to report: U1 toolheads or a Happy Hare MMU.

## [0.31.0] - 2026-11-19
### Added
- The Spools list can show cards as well as the table: **Table** and **Cards** in the list's toolbar. Each card shows the spool filled to what is left, its name, manufacturer, material, colour, weight left with a bar, location and state (low stock, RFID, dried, in a printer, archived). Search, filters, sort, groups and stacks work the same in both, and a card opens the same detail as a row. Your pick is remembered; Settings > Spool list sets the default.
### Fixed
- An empty spool (0 g left) is never marked **Use first**: the next opened spool of its filament gets it, or none does.
- Opening a stack of spools of one filament (×n) no longer shows just its first spool, which could be an empty one: the detail lists the stack's spools with their total, and each opens with **Back to the n spools**. The ×n chevron still opens the stack in the list. When the list shows a stack's spool by itself, it shows the one in use, else the one with the most left.
- A spool at 0 g says **Empty** instead of "Almost empty", and its detail offers **Archive**. Stacks count their empty spools ("2 spools · 1 empty").
- A spool linked to a slot in U1 Control or Kobra Control shows in Spooler at once, and one assigned in Spooler shows in their open tabs at once. Spooler re-reads Spoolman every 30 s while it is visible (was 60 s; Settings > Spool source > **Refresh Spoolman every**: 10 to 300 s, or off), pauses while hidden, waits longer after failed reads (up to 5 minutes, "Spoolman unreachable, retrying") and never while a dialog or picker is open. An ACE slot of a printer renamed in Kobra Control is linked and read under that name.
- Spool cards are at least 260 px wide (two beside the open detail at 1280 px), the cards of a row share one height with the state chips at the bottom, and chips and manufacturer names wrap instead of being cut off.
- On Windows the Spooler tab stayed blank since 0.30.0: the page had grown past what OrcaSlicer can show there (1.5 MB). A page that would be too big now leaves out its embedded font and draws in the system font instead. Thanks to @xtronets (#75).
- The Spooler page is less than half its old size (about 690 KB instead of 1.58 MB) and keeps its own font on Windows: its script now ships compressed and unpacks when the page opens. The build fails if a page ever gets close to the 1.5 MB OrcaSlicer can show on Windows.

## [0.30.0] - 2026-11-18
### Added
- Assign a spool to a Snapmaker U1 toolhead or an Anycubic ACE slot from the Printer tab. Each slot card has **Assign spool** / **Change spool**, with a search that shows each spool in its colour with its material and weight, and **Unassign** for a linked spool. Spooler saves the link as the spool's Spoolman location, in the form U1 Control (`<printer> T<n>`) and Kobra Control (`<printer> S<n>`) read; the spool that held the slot before loses that location. Nothing is sent to the printer, and Spooler asks first while the printer is printing. Spooler also reads Kobra Control's `S<n>` links on ACE slots before matching by colour. Slots whose spool the printer reports itself (U1 extended firmware) and Bambu, Happy Hare and AFC slots stay read-only. Hand-set slots (added printers, Klipper toolheads and gates) get **Change spool** too.
### Changed
- Settings is split into pages: a list of pages beside the open one, or in a narrow window the list first and one page at a time with a Back button. Version, updates and the log file have their own About page. Settings opens on the page you used last, a page with a problem (such as a failed source test) is marked in the list, and Open Settings from an empty or failed spool list goes straight to the source page, also in the separate Settings window.
- The Printer tab uses the full width: printers, the plate check and the bookings sit in two columns from about 1160 px wide and in three from 1800 px.
- The notes about presets and booking show once, in a collapsible **How booking works** at the top of the Printer tab, with only the parts that apply to your printers. Each printer gets a one-line chip instead, such as "Booked by U1 Control".
- A printer that hasn't reported its slots yet shows a spinner, and after 45 seconds says it may not and what to check.
- Spools are drawn filled to what is left in more places: the spool pickers (assign a slot, pick after a slice), the RFID offers, and the Stats "Most used" and "Running low" lists. The weight and percentage text stay as they were.
- A printer slot's spool picture follows the real amount: Spoolman's weight, else the printer's percentage. When neither is known, a loaded slot shows a full reel in its colour with a small "?" badge instead of a made-up level (before, a slot with no reading was drawn full or at 60 %). An empty slot shows the bare reel.
- NOTICE.md credits Pablo Saura Sánchez (@saurasanchezpablo, #2: Klipper lanes from Moonraker's lane_data, plate slots kept on lanes, preset edits sent to Spoolman's orca_settings, other Spoolman fields kept) and Jefferson J. Raimon (@jeffersonraimon, #20: preset cost from spool prices), whose contributions were made under MIT.
### Fixed
- The Printer tab no longer shows "100 % on the printer" for a U1 toolhead or an ACE slot holding a Spoolman spool: that number was Spoolman's weight. A printer percentage shows only when the printer reports one (Bambu AMS, an Anycubic slot's own reading).
- Long preset and location lines on a slot card are cut short with an ellipsis (the full text shows on hover) instead of running past the card.
- The Happy Hare note no longer shows on a Snapmaker U1, or on a printer without reported gates.
- "Add printer" and "Assign spool" no longer show two plus signs in every language.

## [0.29.1] - 2026-11-17

### Added
- Settings has a Requirements section. It shows the spool source in use (a Spoolman server, or a Bambu Cloud sign-in) as found, missing, not reachable (it answered earlier, so no install steps) or not checked yet, with the reason, what needs it, and how to get it: for Spoolman a Docker command, a line each for macOS, Windows and Linux, and a button that opens Spoolman's install guide. Check again re-runs the connection test Settings already makes when it opens; no extra request is made at start-up.
- Polish (pl) translation. Thanks to @xtronets for asking (u1control#20).
- Use your own tuned filament preset for a spool. Edit Spool has an **OrcaSlicer preset** choice, for the spool and for its filament, listing your own filament presets. Spooler keeps the name in a Spoolman text field, `orca_filament_preset` (added to Spoolman the first time you save one; you can also fill it in Spoolman, and the spool's value wins over the filament's). A linked spool gets no Spooler preset; Load Printer Filaments and Keep Slots Synced pick your preset instead. U1 Control and Kobra Control read the same field. Thanks to @askpete for reporting it (#38).
### Changed
- The plugin icon is the new brand tile.
- Licence is GPL-3.0 again (GPL-3.0-only), as required by Spoolio's licence. The copyright notices of Dan J Moore and of Spooler's contributors are kept in NOTICE.md and at the top of `spooler_any.py`. Thanks to @danm1989 for raising it (#19).
- When the spool source fails two reads in a row, Sync Presets, Send Preset Edits, Add Spool and the spool actions in the detail panel are off, with a one-line reason, even when the last list is still shown. A single failed read is treated as a blip. They come back with the next good read. Automatic sending of preset edits also waits for that read instead of failing every few seconds.
- Spools are drawn with the photo spool again.
- Notifications appear bottom-left and each one can be closed; warnings and notices on the page can be dismissed.
- Notifications wait while OrcaSlicer is in another tab or app; errors stay until closed. A closed warning shows again if its problem goes away and later comes back.
- The page fills the whole tab at every height, also after the window is resized: no more grey under a short page.
- Settings are tabs: one section at a time, and the save bar stays on screen at any window height.
- Spooler's filament presets are now standalone copies: each one holds its parent preset's whole set of settings (with Spooler's values on top) instead of inheriting them, and has a `filament_id` of its own (`SPL` plus a short hash of its filament, printer and, with presets per spool, spool). OrcaSlicer's "sync from AMS" only loads standalone presets, so this is what lets Kobra Control and U1 Control have it load the Spooler preset of a linked spool. Copies are refreshed whenever Spooler rewrites its presets and on Sync Presets, which also re-reads the parent presets. Existing presets are converted the next time they are written and keep their names, so projects still find them. The preset's description says which preset it was copied from.

### Fixed

- The spool detail also lists Spooler's presets for the printers a linked preset doesn't fit, after the linked one, and Send is off, with the reason, for a link set on the spool alone.
- Changing or clearing a spool's or filament's OrcaSlicer preset link in Edit Spool no longer reports a conflict with Spoolman every time.
- Send to Spoolman on your own linked preset no longer mistakes your preset's saved values for changes made in Spoolman, and the spool detail now preselects the preset open in OrcaSlicer's filament settings, else the selected printer's.
- A linked preset is only used on the printers it fits (OrcaSlicer's compatibility for the selected printer, the preset's compatible printers for the others); elsewhere the spool keeps Spooler's preset. Names of a plugin's presets (`_local/...`) can't be linked.
- Send to Spoolman on a Spooler preset with no unsaved edits now just says so, and Spooler reads a parent preset's saved settings even when it is the one being edited.
- A preset linked to one spool only is no longer sent to Spoolman: its settings would land on the filament every spool of it shares. Link the filament instead, or keep the changes in your preset.
- Send to Spoolman always worked on the preset opened last in OrcaSlicer's filament settings and said it had no unsaved changes even after edits: it compared the edited preset with itself. It now compares it with the saved preset, which also makes the automatic sending of edits work. The button moved to the spool's detail, next to an **OrcaSlicer preset** choice of that spool's presets, and acts on the one picked there. With no unsaved edits it says there is nothing to send instead of failing, and for your own linked preset it sends the saved settings that differ from Spooler's (#38).
- With presets per spool, `profiles.json` also lists each spool's own preset under `"spools"`, so U1 Control and Kobra Control pick that spool's preset rather than the one of its filament's lowest-numbered spool. It also lists each standalone preset's `filament_id` under `"ids"` (OrcaSlicer's plugin API doesn't show it). The file keeps version 1 and its `"filaments"` map.

## [0.29.0] - 2026-11-17

### Added
- Add and edit spools without leaving OrcaSlicer. "Add Spool" above the spool list (and in the empty list) walks you through it: pick a filament Spoolman already has to restock it, or make a new one (manufacturer, name, material, one or several colours, diameter, density, nozzle and bed temperatures, filament and empty spool weight), then fill in the spool (starting weight, grams left, location, lot, price, note, archived). The density fills in for common materials.
- A pencil beside each spool's name, in the list and in its detail, opens Edit Spool. Changes to the spool are saved to that spool; changes to the filament (colour, temperatures, density and so on) are saved to the filament in Spoolman, and the editor says how many other spools share it.
- Your own Spoolman extra fields, for spools and filaments, can be filled in there with the input their type calls for: a switch for yes/no, a menu for a choice, a number box with its unit for numbers (two for a range), text otherwise. Spooler's own fields stay hidden.
- A live preview of the spool, drawn like the list's reels, shows its colours, name and amount left as you type.
- Only the fields you changed are sent, after reading the spool from Spoolman again: a field someone changed in Spoolman while you were editing keeps Spoolman's value, and the result says which. Spoolman's refusals show in the editor, which stays open; if a new filament was made but the spool was refused, trying again uses that filament instead of making a second one. Emptying an extra field needs Spoolman 0.26 or newer; older versions say so and nothing is written. Decimals typed or pasted with a point work in every language.
- Klipper printers with several toolheads (up to eight: extruder, extruder1 ... extruder7) show each toolhead on the Printer tab, and you choose the spool on each, as on a PrusaLink or OctoPrint printer. The Snapmaker U1 works as before.
- A Klipper printer whose MMU doesn't report its gates can have up to 16 gates set on the Printer tab, with the spool on each. Gates the printer reports are still read from it and can't be changed here: AFC and Happy Hare through Moonraker's lane_data, and Happy Hare's own gates too, which are never filled from a slice or booked here since Happy Hare books its spools to Spoolman itself. The toolheads and gates to set appear once Spooler has read the printer.
- After a slice for a Klipper printer, each filament's matching spool is put on its toolhead (or gate), as already done for PrusaLink and OctoPrint. A spool put on a slot is taken off any other slot it was on. Bambu printers and printer-reported gates are left alone.
- With two or more of these printers, each one on the Printer tab says which OrcaSlicer printer presets slice for it; a preset not chosen goes by its host address as before. Each Klipper printer has its own switch to turn the slice fill off.
- New Bambu RFID spools are offered for Spoolman. With Live Link on, a Bambu RFID spool in an AMS slot or the external spool holder that no Spoolman spool carries shows on the Printer tab ("New RFID spool in X1C · AMS 1 slot 3", with its colour and how much is left) with Add and Skip. Add opens Add Spool filled in from what the printer reports: Bambu Lab, the material and name, the colour or colours, the diameter, a nozzle temperature in the middle of the spool's range, the weight and the grams left. A Bambu Lab filament in Spoolman with the same material and colour is picked to restock, else a new filament is filled in. The spool's RFID tag is saved with it (in the spool's "tag" field, which Spooler adds to Spoolman when it is missing), so the printer's use is booked to it from then on. Skip stops asking about that spool in that printer; Settings > Printer shows how many you skipped and can ask again. A spool whose tag Spoolman already has, archived spools included, is not offered, and a tag is never stored on two spools. The offer shows with the next spool list read, within a minute. Spooler only reads what the printer reports and sends it nothing.
- The H2D's second external spool holder isn't offered yet: only the first external holder is read.
- Settings > Presets: OrcaSlicer filament presets can now be made per spool instead of per filament. Each is named with the spool's number, like "SUNLU PLA Black #12 @Snapmaker U1", so the name stays the same on every sync and no two clash; archived spools lose theirs and renamed ones leave no old preset behind. Per filament stays the default.
- Use with, in Edit Spool, picks the printers that get a spool's own preset. Left empty, a spool loaded in a printer slot (on the Printer tab or reported by Live Link) gets a preset for that printer only, and a spool on the shelf one for every printer. It is kept in a new "Use with" spool field, which Spooler adds to Spoolman only once presets are per spool or the field is first saved, and saving it follows the same Spoolman version rules as the other extra fields.
- Advanced tuning in Settings > Presets, off by default: per material, choose the OrcaSlicer preset to inherit from and set flow ratio, pressure advance, retraction length and speed, max volumetric speed and fan speeds. A filament's own values in Spoolman still win. Turned off, presets are made exactly as before.
- Settings > Presets says that OrcaSlicer won't reload renamed Spooler presets while the selected one has unsaved changes, and what to do.
- Every preset is checked against the settings and value types OrcaSlicer takes before the set is written. One that fails is left out and named in spooler.log, so it can't make OrcaSlicer refuse all the others.

### Changed
- When a sliced filament matches several spools, Spooler now asks which one is loaded instead of leaving the slot as it is, for PrusaLink, OctoPrint and Klipper printers.
- Saving a copy of a Spooler preset with changed calibration values (flow ratio, pressure advance and the others Spooler keeps in Spoolman) no longer writes them to Spoolman on its own. Spooler shows which filament it is, each setting's value in Spoolman and the new one, and writes nothing until you press Save to Spoolman. Skip leaves Spoolman as it is, and Spooler doesn't ask again about the same values for that filament until they change.
- Unsaved edits of a Spooler preset still reach Spoolman by themselves, except flow ratio, pressure advance and max volumetric speed: those wait in the same prompt. Send Preset Edits to Spoolman still sends everything at once.
- Settings > Spool source has "Save calibrated values to Spoolman": Ask first (the default), Automatically (the old behaviour) or Never. If you had turned off sending saved copies, in the settings file or in OrcaSlicer's plugin manager, it starts on Never.
- A prompt waiting for an answer is still there after OrcaSlicer restarts.

### Fixed
- A Settings save that happened while Spooler was writing a calibration prompt, a printer list or another setting could drop that write. Every settings write now updates only its own keys, one at a time.
- When Spooler can't read Spoolman's version, Send to Spoolman now says so and writes nothing, instead of sending every extra field of the filament back as read, which on a Spoolman that merges them could undo a change made in between.
- On Spoolman 0.22 to 0.25, Clear Dried Date did nothing: the spool kept its dried date while Spooler said it was cleared. These versions can't remove the date, so Spooler now says so and writes nothing; Spoolman 0.26 or newer removes it as before.
- On Spoolman 0.22 to 0.25, Mark Dried Today and Send to Spoolman sent back every extra field of the spool or filament, as read just before, instead of only the one they change, so a change made in Spoolman in between could be undone. They now send only their own field; only Spoolman older than 0.22, which replaces the whole map, still gets it whole.

## [0.28.0] - 2026-11-16

### Added
- Spooler now speaks Spanish, German and Simplified Chinese, next to English and Brazilian Portuguese. The page follows OrcaSlicer's language on its own (Traditional Chinese gets the Simplified texts, any other language English), and Settings > Language lets you pick Español, Deutsch or 简体中文 instead.
- The messages Spooler writes itself are in your language too: the filament check after slicing, the low-stock notice, spool action results, Bambu Cloud sign-in errors, Sync Presets, Send to Spoolman, and the Load Printer Filaments and Keep Slots Synced results. This now includes Brazilian Portuguese, where they were English before. Spool, filament, vendor and colour names stay as Spoolman has them.
- Numbers, weights, money and dates are written the way each language writes them, for example "1.380 g" and "41,20 €" in German, and Bambu print stages use OrcaSlicer's own wording.

### Fixed
- The grams of a print to book take "2.5" typed or pasted as 2.5 g in every language. With a German, Spanish or Portuguese system the "." was dropped and it became 25 g; the field now also writes its number the way the page's language does.

## [0.27.1] - 2026-11-15

### Fixed
- A spool's detail now updates its print history and "Lasts about" after one of its actions goes through and whenever the spool list is read again, instead of keeping what it showed when the spool was first picked.
- Switching the spool source between Spoolman and Bambu Cloud with the same spool number shown could leave the detail on "Loading…". The detail now treats it as a different spool and asks only Spoolman for a history.

## [0.27.0] - 2026-11-15

### Changed
- A new look for the whole page, shared with the other Orca plugins: a magenta bar on top with the Spooler mark, the spool source and when it was last read, and the tabs (Spools, Printer, Stats and Settings, which is now a tab instead of a button). Refresh and Sync Presets sit at the right of the bar. Panels have coloured headers with icons, states are coloured chips, and the page uses the Manrope font.
- Spools is now a list with a detail beside it. Each spool is one row with its drawn spool in the filament's colours, material, location, state chips and what is left; spools of one filament fold into one row with a ×n chip that opens to its spools. Picking a row shows that spool beside the list (under it in a narrow window): how much is left and about how long it lasts, its facts, its use per week, its last prints and every action that was in the card's menu (set weight from scale, use filament, set grams left, move, notes, mark dried, add spools of this filament, open in Spoolman, archive). Close the detail with its × button.
- The spool pictures are drawn instead of using fifteen images, so they stay sharp at any zoom and show multi-colour filaments side by side.
- Printer: each slot, toolhead and external spool is a card with its colour, spool and amount left; print progress is one block with the percentage, time left and finish time.
- Stats: tiles with icons for the totals, and the charts use the page's colour set instead of ten fixed colours, in both themes.
- Settings: an index of sections on the left that follows the scroll, the settings in two columns, and one bar at the bottom with Cancel and Save. The setup guide, the empty and error states and the stale-list warning use the same look; the empty states have the Spooler shelf illustration.
- New Spooler mark (a spool seen from the side) in the tab icon, the page and the README art.

- The licence texts of what the page bundles (Vue, PrimeVue, the Lucide icons and the Manrope font) now travel inside `spooler_any.py`.

### Fixed
- The actions panel of a spool card could draw outside its card. The actions now live in the spool's detail.

## [0.26.0] - 2026-11-14

### Added
- Three spool card actions (Spoolman): ***Set Grams Left*** sets the filament left without a scale (0 for an empty spool); ***Add a Note*** / ***Edit Note*** edits the spool's Spoolman comment (empty removes it); ***Add Spool of This Filament*** asks how many, 1 to 20, for a multi-pack. If Spoolman refuses one of several, the message names the spools that were added.

### Changed
- Changing a Klipper printer's active spool while it prints or is paused now asks first: Moonraker would book the rest of that print to the new spool. Idle printers change at once, as before.
- Stats, spool Details and the CSV export count only the prints booked on the Spoolman in Settings (prints booked before this version, which don't say which Spoolman they were on, still count). Nothing in `history.json` is rewritten.
- The weekly use in Details and Stats divides by the weeks Spooler has history for (one to four), so a new install no longer shows a fraction of the real rate and far too many weeks left.

### Fixed
- A print whose booking had a slot set to 0 g stayed "not booked" for good; such a slot is now settled without a request to Spoolman. The booking panel also stops at the 5,000 g per slot that is booked.
- The spool card offered weights and uses of 0 g and above 100,000 g, which Spoolman's side refused with a confusing message; it now checks the same range and says so.
- Setting the dried date or sending preset edits reads Spoolman's version again first, so a Spoolman downgraded below 0.26 while OrcaSlicer runs can't have its other extra fields wiped.
- A printer link that restarted could hide its status on the Printer tab until the next report.
- In the window build (no tab), a booking, undo or stats request made just before closing the window raised an error and the booking didn't run.
- Test Connection stopped answering for the rest of the session after testing an address that answered with something other than Spoolman's JSON (an empty page, a list, a router page), and Save stayed blocked with it. It now says the address didn't answer like Spoolman. A spool list that isn't a list of spools is a failed read instead of an error in the Spools tab.
- A Spoolman address with a user name and password (`http://user:password@host:7912`, for a Spoolman behind a proxy with basic auth) could never be reached. They are now sent as basic auth, on the live-updates connection too. Only `http://` and `https://` addresses are opened.
- The Bambu Cloud sign-in token and the Anycubic printer's client key are written readable only by you from the moment the file exists; a sign-in that can't be saved now says so instead of leaving Settings waiting.
- A PrusaLink or OctoPrint printer redirecting to another host no longer gets its API key sent there.
- Setting the active spool of a Klipper printer always gets an answer, also when Moonraker's reply is malformed.
- Spooler now declares the Bambu Cloud addresses it really calls (2FA and the filament list) to OrcaSlicer's permissions.

## [0.25.1] - 2026-11-14

### Changed
- Build tools: TypeScript 7.0.2 and the shared Orca UI foundation 3.1.0. vue-tsc type-checks the page on the TypeScript 6 compiler from `@typescript/typescript6`, because TypeScript 7 has no JS API yet. The page and plugin are unchanged.

## [0.25.0] - 2026-11-13

### Changed
- The page now runs on PrimeVue 5.0.5 and @primeuix/themes 3.1.1 through the shared Orca UI foundation 3.0.2 (Aura with the 4.x sizes and the same palette). No visible change is intended.
- PrimeVue 5 colours use CSS `light-dark()`, so OrcaSlicer's page view needs WebKit 17.5 or later on macOS and WebKitGTK 2.44 or later on Linux (Windows uses WebView2, which already supports it).
- PrimeVue 5 is under the PrimeUI License; Spooler ships the Community License key in the shared foundation, checked offline.

### Fixed
- The tab bar no longer shows a scroll arrow over the first tab when the Printer tab is open.

## [0.24.0] - 2026-11-13

### Added
- Keep Slots Synced can start by itself when OrcaSlicer opens: Settings > Printer > "Keep the plate's filament slots synced automatically" (`auto_keep_slots`, also in Plugins > Spooler > Config). It is new and off by default. Running Plugins > Run > Spooler: Keep Slots Synced while it is on stops it until OrcaSlicer restarts; untick the setting to turn it off. It changes the slots from Spooler's own thread, which OrcaSlicer 2.5.0 accepts in its code but which hasn't been confirmed in daily use: if OrcaSlicer refuses it, Spooler turns it off for the session and tells you to use Plugins > Run.

## [0.23.0] - 2026-11-13

### Added
- PrusaLink and OctoPrint printers on the Printer tab: pick the printer type when linking it (PrusaLink takes the username and password from the printer's PrusaLink settings, OctoPrint an application key). Spooler shows live print progress and the spools on each toolhead, and books the grams from the job's G-code to Spoolman. These printers don't report their spools, so you assign one to each toolhead ("Add toolhead").
- Klipper (Moonraker) printers show live print progress. Their prints are booked too when the printer is not a Snapmaker U1 (U1 Control books those) and Moonraker's own Spoolman integration is not connected, so nothing is counted twice. Grams come from Moonraker's file metadata.
- After a slice for a PrusaLink or OctoPrint printer, each filament that matches exactly one spool is put on its toolhead (and taken off any other slot). Several matches leave the toolhead as it was. Can be switched off per printer.
- Stats: calibration prints (flow rate, pressure advance, temperature and retraction towers, max volumetric speed, VFA, input shaping) are their own Calibration slice in Usage Ratios, with a chip in the history and a column in the CSV export. They no longer count as wasted filament or "most wasteful prints".

### Changed
- PrusaLink, OctoPrint and Klipper prints are always asked before booking, even with Book Automatically on.

### Fixed
- OrcaSlicer could freeze while a booking waited on a slow or offline Spoolman: the Printer tab's refresh waited for the booking. It now answers at once.
- After Spoolman answered the spool list with an error, the list could stop refreshing until OrcaSlicer was restarted.
- Errors in background tasks are written to `spooler.log`.
- Two refreshes at once could open two live connections to the same printer (two Bambu sessions knock each other off).
- The spool list is read from Spoolman once when several parts of Spooler ask for it at the same moment (after a slice).

### Known limitations
- PrusaLink, OctoPrint and the Klipper booking were built from the printers' API documentation and tested against simulated answers, not real printers yet. Reports welcome.
- Prusa binary G-code (`.bgcode`) is not read; those prints are booked from the last slice's grams.

## [0.22.2] - 2026-11-13

### Fixed
- Dark theme: a style meant for the spool picture and level bar was applied to the whole page (a faint glow filter and a different background on the page itself). The rules now reach only the reel and the bar.
- Near-black filament on the dark theme, and near-white on the light theme, got a clear edge on the level bar, so a full black spool no longer looks like an empty bar.
- Two-column list: cards in the same row share its height, so the columns read as rows instead of leaving gaps under shorter cards.
- Grouped (stacked) cards line up with single cards: same picture width, same title weight, and the colour dot next to the name.
- The card no longer shows a tooltip repeating its name and weight; it could float over the neighbouring card.
- Stats (same bug as fixed in Spoolio 0.10.1; fixed independently): a single-colour print could be counted entirely as purge when the printer's change-filament template, which OrcaSlicer copies into the G-code settings block, contained a flush marker. Only a bare `; FLUSH_START` / `; FLUSH_END` line counts now, and the settings block is skipped.
- Settings, booking state, stats history and printer codes that cannot be read (for example a file left half written by a crash) are kept as `<name>.bad` instead of being replaced by the next save, so the history can be merged back by hand. Printer codes are now written in one step, private (0600) before they take their real name.

## [0.22.1] - 2026-11-13

- Releases ship one file, `spooler_any.py`, for every OS instead of six identical per-OS copies (they differed only in the name and a log label). Orca Cloud's automated permission review kept failing on the six-file upload with SECURITY_SCAN_UNAVAILABLE; the other plugins publish one file and go through. Manual install: download `spooler_any.py`.
- Same plugin as 0.22.0 otherwise.

## [0.22.0] - 2026-11-13

- Spool cards show the spool itself: a render of the reel with the filament wound on it in the spool's own colour (multi-colour spools too), drawn fuller or emptier in eight steps from what is left. The colour dot stays next to the name.
- The weight left is the headline of the card ("530 g of 1,000 g", percentage on the right); below the low-stock threshold the number turns warning/danger and says "Low stock" or "Almost empty" in words.
- The level bar is thicker, uses the filament's colours, keeps a light edge for white or black filament in either theme, and marks the low-stock threshold with a notch.
- A stack of identical spools shows two reels with the count; printer slots (AMS, toolheads, external) show the loaded spool the same way.
- In narrow places (a printer slot, two columns on a small window) the reel and the number shrink instead of squeezing the name.
- The stock list U1 Control reads now gives each spool's full weight from the filament when the spool has none, so U1 Control can draw its fill.

## [0.21.2] - 2026-11-12

- Fix Spooler failing to load in OrcaSlicer 2.5 ("Plugin on_load failed: PermissionError … audited operation open"). The load log line called `platform.platform()`, which on macOS reads `/System/Library/CoreServices/SystemVersion.plist` and opens `/dev/null`; the host's audit blocks both. The log now uses `sys.platform` and `platform.machine()`, which read no files. A test loads the tab and the window with file access outside the data folder blocked.

## [0.21.1] - 2026-11-12

- Build tools only: shared Orca UI foundation 2.0.3 (Vite 8.3.8, @vitejs/plugin-vue 6.0.11). No change to spools, printers or the interface.

## [0.21.0] - 2026-11-12

- Browser tests disable Chrome extensions that could leave child processes holding the runner open. `WORKERS=1` runs scenarios sequentially; CI uses this mode.

### Changed
- The Spooler tab, the spool window and the Settings window are one Vue 3 + PrimeVue 4 page (shared Orca UI
  foundation 2.0.2), built from `ui/` and embedded in the single plugin file (`scripts/embed_ui.py`); no CDN,
  no remote font, no eval. English and Brazilian Portuguese, following OrcaSlicer's language unless you pick
  one in Settings. Every flow stays: spool list, filters, groups, card actions, plate check, printers, Live
  Link, Moonraker active spool, usage booking and undo, drying, statistics, Settings and the setup guide.
- An empty Spoolman, a missing address, a failed read and filters that match nothing each say so, with the
  next step (Settings, Try again, Clear filters); Sync and Send are off, with the reason, until the spool
  source works. "Send to Spoolman" is now "Send Preset Edits to Spoolman" and explains what it sends.
- Results and errors are announced; errors stay until dismissed instead of disappearing after 8 s, and an
  action without an answer after 30 s says its outcome is unknown.
- Archive, Add a spool, moving a spool linked to a U1 toolhead, removing a printer or unit and clearing the
  active spool ask in a dialog that names both answers. Leaving Settings with unsaved changes asks first.
- Low stock uses the theme's warning and danger colours (the previous amber text measured 2.05:1); colour
  code and diameter are off by default on spool rows (Settings > Display turns them back on).
- With U1 Control running, the Spools and Printer tabs say the U1 lives in the U1 Control tab and why there
  are two tabs (OrcaSlicer offers no way to hide one).

### Added
- u1control can show Spooler's stock in its U1 Control tab. Spooler writes a presence file in
  OrcaSlicer's data folder while it is loaded, and the live spool list only while u1control's tab
  asks for it. Nothing extra is written to Spoolman or a printer for it.
- The spool list message tells the page whether U1 Control runs in this OrcaSlicer (`peers`) and gives
  failed reads a stable `error_code` (`no_url`, `read_failed`), so the page can explain the state in its
  own language. Read from presence files only.

### Fixed
- Filament presets fall back to the mean price per kg of their non-archived spools when the
  filament has no usable price. A usable filament price still takes precedence. Thanks to
  @jeffersonraimon for the contribution in #20.
- Mark Dried Today and Clear Dried Date on Spoolman older than 0.26 replaced the spool's whole
  extra map, dropping its other extra fields (for example the RFID tag). Spooler now reads the
  fields again and sends them back with only the dried date changed; when it can't read Spoolman's
  version or the fields, it writes nothing and says why.
- Changing the Spoolman address (or the spool source) while a send, a card action, a booking or a
  refresh was running could write data and spool ids read from the old server to the new one.
  Each operation now stays on the server it started with and stops when Settings change; card
  actions and bookings from a list read before the change are refused until you refresh.
- Sending a preset to Spoolman could undo a change made in Spoolman meanwhile to another extra
  field or to orca_settings. Spooler now reads the filament again just before writing, merges your
  edit with what changed there, keeps Spoolman's value where both changed, and on Spoolman 0.26 or
  newer sends only orca_settings.
- A booking whose answer was lost, or whose state couldn't be saved, could be booked twice. Each
  row's state is now saved before it is sent; when Spooler can't tell whether Spoolman applied it,
  the row is marked for you to check in Spoolman and is never sent again by itself. Undo adds the
  grams back in one step on Spoolman's side (Spoolman 0.18 or newer), so use booked meanwhile is no
  longer lost, and usage and history files are written in one step.
- Cancelling Keep Slots Synced while it read the printer still changed slots afterwards; it now
  stops before touching a slot, also when the printer or project changed, and an old run no longer
  clears a newer run's marker. Unloading the plugin stops its live printer links.
- Empty spools (0 g) disappeared from the Bambu Cloud list and showed no percentage on Klipper
  printers.
- An error while handling a page message could write a Bambu password or code to spooler.log.
  Messages are no longer logged whole, and passwords in addresses and secret-looking values are
  masked in every log line.
- A printer could make Spooler read a huge MQTT message or trickle one in forever; an Anycubic
  printer that never sent a report after connecting kept the link waiting. Both now end the session
  and reconnect with the usual backoff.
- When OrcaSlicer refused a new preset bundle, the last accepted one was already overwritten on
  disk; it is now put back.
- A filament box or lane removed from a Klipper or Anycubic printer kept showing.
- Filtering the spool list after a failed refresh showed the old list as current. The error stays,
  and the old list is marked with the time it was read.
- Assign Spool and the spool picker on the Printer tab work with the keyboard (Tab, Enter, Space,
  Down, Escape), and focus returns to the slot.
- The Printer tab no longer redraws every card when only a printer's age changed.
- SECURITY.md now lists every write Spooler makes to Spoolman and printers.
- Settings in a filament's orca_settings field in Spoolman that Spooler didn't know were dropped
  without a word. The nozzle temperature range (nozzle_temperature_range_low and _high) is now
  applied to the presets, along with chamber temperature, overhang fan speed, the layers with the
  fan off, the layer with full fan speed, the auxiliary fan speed and the minimal purge on the wipe
  tower. Any other key is still left out, and Spooler's log now names it once.

## [0.20.0] - 2026-11-11

### Added
- Change Spool on the Printer tab for single-extruder Klipper printers such as the Sovol SV06.
  It opens the spool picker, and the spool you pick becomes Moonraker's active spool, so Moonraker
  books the next print's filament to it. Clear unsets the active spool (with a second click).
  Archived spools are not offered, and the result shows under the card. It is not offered on the
  Snapmaker U1 (u1control binds its toolheads) or on printers with AFC, Happy Hare or another
  filament changer (they manage their own spools), and Spooler refuses it for those printers even
  if asked directly.
- A debug capture for Anycubic printers, the first step toward booking their prints. With
  "kx_capture": true in Spooler's settings file, Spooler writes each kind of message the printer
  sends to its log once, with serial numbers, tokens, addresses and credentials removed, and asks
  the printer for its print status.
- A Sync Presets button in the Spools tab reads Spoolman at once and rebuilds every Spooler
  filament preset in OrcaSlicer, even when nothing changed or a refused set was waiting to be
  tried again, then says how many presets it synced or why it couldn't.

### Fixed
- Opening a group of spools in the two-column list no longer stretches it across both columns and
  leaves a hole beside the card before it. The group stays in its own column, its spools are
  listed under it as normal cards, and the other column keeps filling beside them.

### Not yet
- Booking the filament used by Anycubic Kobra prints. How the printer reports a print in progress
  is not documented, so it needs a capture from one real print first; docs/kobra-booking.md says
  how to make one and what happens next.

## [0.19.0] - 2026-11-11

### Added
- A Details item in a spool's menu opens a panel on the card: the prints that used the spool (date,
  print name, grams, cost), the total grams and cost booked, how many grams a week it has used over
  the last 4 weeks, and about how many weeks are left at that rate.
- Export to CSV in the Stats tab's Print History card. It saves one row per spool of every print in
  the selected period (date, print, printer, result, progress, spool, material, colour, grams, cost
  and the support and purge grams) to a history-YYYYMMDD-HHMM.csv file in Spooler's exports folder,
  opens that folder and shows the file path. The file opens cleanly in Excel, and cells that start
  like a formula are stored as plain text.
- A Stats tile "On the Shelf" with the grams and money left in your non-archived spools, and a card
  that splits it by material. Spools without a price count toward the grams only.
- A Stats tile "Lost to Failed Prints" with the grams and cost of cancelled or failed prints in the
  period. Failed prints in Print History also show the amount they lost.
- A "Closest colour" picker in the Filters panel. Pick a colour and the list shows the 12 spools
  nearest to it, closest first, using the same colour distance as the plate check. A multi-colour
  spool counts by its closest colour. Clear brings the normal list back.

### Fixed
- The store images' footer now also names Anycubic in the "Not affiliated with" line.

## [0.18.0] - 2026-11-11

### Added
- A drying tracker. A spool's menu on the Spools tab has "Mark Dried Today" and "Clear Dried Date",
  and the card shows a "Dried 12 d ago" chip. The date is kept in a Spoolman field Spooler adds
  by itself, so it is also visible and editable in Spoolman. Switch the chip off in Settings >
  Display.
- A drying reminder after slicing. Settings has a new Drying Reminders table with the days each
  material may go since it was dried (PETG 30, TPU 14, PA 7, PVA 7, PC 14; ABS, ASA and PLA are off;
  set 0 for no reminder, and add your own materials). A material also covers its variants, so PA
  covers PA-CF and PETG covers PETG HF. When a loaded spool of one of these materials was dried
  longer ago than that, or never, the notice adds a sentence such as "PETG Black (slot 2) was last
  dried 41 days ago." It comes after the filament-quantity sentences and before the cost, and it
  never turns an all-clear notice into a warning. The chip turns amber past the same number of days.

### Changed
- Spooler now also adds a "Dried" field to the spools in Spoolman, next to its filament
  fields. Spoolman's own extra-fields line on the cards skips it.

## [0.17.0] - 2026-11-11

### Added
- A notification in OrcaSlicer when a spool drops below your low-stock grams: "Spooler: <spool> is
  down to 82 g". It fires once per spool as it crosses, never for the spools that are already low
  when OrcaSlicer starts, and again if you refill the spool and it drops again. Archived spools are
  ignored. Switch it off in Settings > Display.
- The notice after slicing now ends with what the plate costs in filament, for example "About
  €1.23 of filament.", when the matching spools have prices in Spoolman. It uses the currency
  chosen for Stats, and is the first sentence dropped when the notice is too long.
- When a slot is short of filament, the notice suggests a spool of the same filament that is not
  loaded and has enough, with where it is kept: "Swap in spool #12 (Shelf A, 640 g)." It prefers
  the spool you should finish first, otherwise the one with the least left that still covers the
  print.
- A "Use First" chip on the opened spool of a filament that has two or more spools, the one with the
  earliest first use (else earliest registered), so you finish the oldest first. Switch it off in
  Settings > Display.

## [0.16.0] - 2026-11-11

### Added
- The spool list updates by itself when spools change in Spoolman: add, edit, use or delete a spool
  there (or have a printer book filament to it) and the Spools tab shows it within a second or two,
  instead of at the next 60 second refresh. Several changes in a row refresh the list once. When
  Spoolman can't be reached this way (some reverse proxies block it), the list keeps refreshing
  every 60 seconds as before, and the log says so once.
- Spool cards can show the spool's comment, lot number and your own Spoolman extra fields, on a
  muted line under the details. Long text is cut short on the card; hover it to read it all. The
  comment is shown by default; lot number and extra fields are switched on in Settings > Display.
  Spooler's own fields (the RFID tag and its calibration fields) are never listed.

### Changed
- The search box also finds spools by location, lot number and comment, and `#12` finds spool 12
  and only that one.

## [0.15.0] - 2026-11-11

### Added
- A setup guide for first use. The first time Settings opens, a six-step guide explains what
  Spooler does, takes your Spoolman address and tests it right there, and covers permissions, where
  the presets appear and how printers are found. Next unlocks once the connection test passes.
  Back, Skip and Escape work as expected, and the guide never uses browser pop-ups. It opens by
  itself only while no source is set up and it has not been finished or skipped, so existing
  setups never see it. ***Open the setup guide*** in Settings brings it back.
- Install pictures and a complete Orca Cloud listing text (docs/store-description.md), a store
  image of the setup guide, and the README now shows the install steps.

### Changed
- The "How It Works" steps in Settings are replaced by a short note and the setup guide button.
- The store images are redrawn for the spool card menu added in 0.14.0.

## [0.14.0] - 2026-11-11

### Added
- Each spool card has a ⋯ button with actions for that spool in Spoolman: set its weight from a
  scale reading, subtract grams used by hand, move it to another location (Spoolman's locations
  to pick from, or type a new one), archive or unarchive it, add another spool of the same
  filament, and open it in Spoolman. Numbers are typed into the card itself. Archiving and adding
  ask for a second click, and so does moving a spool off a U1 toolhead's location, which unlinks
  it from that toolhead. The result shows in the status line above the list. Not offered for the
  Bambu Cloud source.
- Show archived (in the filters, and in Settings > Display) lists archived spools too, dimmed.
  They still never count for the filament presets, the after-slice check, usage booking or the
  printer slots.

### Changed
- Spooler now changes a spool's location in Spoolman when you move it from its card. It still
  never does so on its own.

## [0.13.0] - 2026-11-11

### Added
- The Stats tab estimates wasted filament (from Spoolio 0.9.6): how much of each print went into
  supports and into purging and the prime tower. There is a new Wasted Filament tile, a Usage
  Ratios card with the three most wasteful prints, and a Waste column in Print History. The
  estimate is read from the plate G-code inside the job file on the printer, so it covers Bambu
  prints booked from the job file, and only prints made after this update.

### Changed
- Configure Stats is now the last card in Settings (from Spoolio 0.9.6).

## [0.12.2] - 2026-11-11

### Fixed
- With the list grouped by material, manufacturer or location, the weight on a group's header
  ("1,871 g of 2,000 g · 94%") no longer wraps onto two lines or runs past the edge of the card.
  It stays on one line with the bar underneath, and a long group name is shortened instead.

## [0.12.1] - 2026-11-10

### Changed
- Spool cards are redrawn: a group of spools of the same filament now looks exactly like a single
  spool's card (swatch, name, weight, bar and detail line), with the number of spools on its swatch
  and an arrow. Closed, it takes one cell of the grid like any spool; open, it spans the row and
  shows its spools inside one panel.
- The manufacturer is part of the card's detail line instead of a badge on top of the card.
- Cards in the same row of the two-column list have the same height.

## [0.12.0] - 2026-11-10

### Added
- Settings > Display switches every part of the Spools and Printer tabs on or off: grouping of
  spools of the same filament, where a spool is loaded, the manufacturer tag, material, colour
  code, diameter, RFID badge, remaining bar, Spoolman location, spool number and exact weights; and
  on each printer slot the manufacturer, material, colour code, grams left, remaining bar, spool
  number and location, OrcaSlicer preset and RFID badge.
- Printer slots (Snapmaker U1 toolheads, AMS slots, lanes) show the loaded spool in full: its
  manufacturer, material and colour, grams left of the spool's weight, spool number and location,
  whether u1control linked it, and its OrcaSlicer preset.
- A spool loaded in a printer shows where ("In Use · Snapmaker U1 · T1"), and inside a group the
  loaded spools come first.

### Changed
- Weights are exact (2,380 g, not 2.38 kg) unless Settings > Display says otherwise, and a group of
  spools shows what is left of the group's total ("1,380 g of 2,000 g").
- Grouped spools stand out as their own card, with the spools inside indented under it.

## [0.11.1] - 2026-11-10

Documentation only; the plugin is the same as 0.11.0.

### Added
- A contributor guide, security policy, code of conduct, a tour of the code
  (`docs/how-it-works.md`), and issue and pull request templates.

## [0.11.0] - 2026-11-10

### Added
- Saving a copy of a Spooler preset in OrcaSlicer (OrcaSlicer can't save over a plugin's preset)
  sends the copy's changed calibration settings to Spoolman, so the Spooler preset gets them on its
  next rebuild. An OrcaSlicer notification says what was sent. `"send_saved_copies": false` in the
  settings file turns it off.
- Spooler's settings show in OrcaSlicer's plugin manager (Plugins > Spooler > Config), with Restore
  defaults. A change made there is checked and saved like one made on the Settings page; the
  Spoolman address is kept on Restore defaults.
- Plugins > Run > "Spooler: Keep Slots Synced" stops when OrcaSlicer cancels it (Speed Dial or the
  Plugins dialog).
- `scripts/build.py` also builds a pure-Python wheel (`spooler-<version>-py3-none-any.whl`) that
  runs on every OS. It is not published yet; the per-OS files stay the release until it is tried
  in OrcaSlicer.

### Fixed
- OrcaSlicer notifications (the plate check after slicing) never showed: Spooler looked for the
  notification levels on `orca.host.ui` instead of `orca.host.ui.NotificationLevel`.
- Links on Windows open with the system's handler, as OrcaSlicer does, since Python's webbrowser
  can report success inside OrcaSlicer without opening anything.
- When OrcaSlicer refuses the preset bundle, the log names the bundles it offers.

## [0.10.0] - 2026-11-10

### Added
- Works with [u1control](https://github.com/bloodf/u1control) on the Snapmaker U1:
  - On stock firmware a toolhead's spool is the one u1control bound to it, read from the spool's
    Spoolman location `<printer name> T<n>`: Spooler's label, the printer model, or any name ending
    in "U1" (u1control's printer name, "Snapmaker U1" unless renamed; the oldest form is `U1 T<n>`).
    The order is the spool id
    the printer reports, then that location, then the RFID tag, then vendor, material and colour.
    Archived spools never match; when two spools claim one toolhead the last used wins and a
    warning is logged. The slot's tooltip says "Spool linked by u1control". Spooler still never
    changes a spool's location.
  - Spooler writes `profiles.json` to `<OrcaSlicer data folder>/spooler/`, listing the preset of
    every Spoolman filament on every printer, so u1control picks the same preset.
  - While Plugins > Run > "Spooler: Keep Slots Synced" runs it keeps `keep_slots.json` fresh, and
    marks it stopped when it stops or the plugin unloads; u1control then leaves slot sync to it.
  - When several spools match a toolhead's vendor, material and colour, the filament sub type
    u1control writes on the printer picks the one with that filament name.
  - Keep Slots Synced leaves a slot that holds a Spooler preset of the same filament, for any
    printer, so the two plugins don't take turns changing it.

### Changed
- Filament used on Moonraker and Anycubic printers is still not booked by Spooler (u1control books
  each U1 toolhead, Moonraker books other Klipper printers); this is now checked by a test.

## [0.9.5] - 2026-11-10

### Fixed
- 0.9.4 put OrcaSlicer's plugin marker on the wrong definition, so OrcaSlicer could not find the
  plugin class and Spooler didn't load. The marker is back on the plugin class.

## [0.9.4] - 2026-11-10

### Changed
- Spooler declares the access it needs when it loads: its data folder, its worker threads and the
  fixed addresses it calls (the GitHub release check and Bambu Cloud sign-in). OrcaSlicer asks
  once; Spoolman, Moonraker and printer addresses are still asked for on first use.

## [0.9.3] - 2026-11-10

Everything in 0.9.2, which never reached Orca Cloud.

### Fixed
- Publishing to Orca Cloud: release notes containing a semicolon no longer break the upload.

## [0.9.2] - 2026-11-10

### Added
- Calibrated settings per filament: a Spoolman extra field `orca_settings` on the filament holds
  OrcaSlicer filament keys (flow ratio, max volumetric speed, pressure advance, retraction,
  ironing, temperatures and others) as a JSON object, for every printer or per printer, and the
  generated presets carry them.
- Anycubic Kobra X (and other Anycubic printers in LAN mode): the multi-colour box slots and the
  external spool show in the Printer tab, matched to Spoolman spools by material and colour. The
  printer is found from its preset's host address, like Moonraker printers.
- Send to Spoolman on the Spools tab: the unsaved changes of a Spooler preset open in OrcaSlicer's
  filament settings go into the filament's `orca_settings` field, in the section for that preset's
  printer, and the presets are rebuilt. A setting changed in Spoolman meanwhile keeps Spoolman's
  value.
- `orca_settings` also takes Z shrinkage and notes.
- Preset edits made in OrcaSlicer are sent to Spoolman by themselves once they have stayed the same
  for a few seconds while the Spooler tab is open; `"auto_send": false` in the settings file turns
  this off. Density, diameter and cost are written to Spoolman's own filament fields.
- Spooler adds Flow ratio, Pressure advance and Max volumetric speed number fields to Spoolman's
  filament form; the presets take them for every printer.
- Spools of the same filament and colour fold into one accordion row showing their total weight.
- The name filter is always shown, next to a new colour filter with colour swatches.
- Klipper filament changers run by AFC, Happy Hare or anything else that writes Moonraker's
  `lane_data`: every lane shows in the Printer tab, matched to its Spoolman spool, and Load Printer
  Filaments fills the plate's slots lane by lane.
- Plugins > Run > "Spooler: Keep Slots Synced" keeps the plate's slots on the lanes' presets while
  it runs; run it again to stop it.
- A Stats tab (from Spoolio 0.9.5): filament used per week, per material and per spool, filament
  cost, spools running low with an estimate of how many weeks they last, and a print history.
  Prints are recorded in `history.json` as they are booked to Spoolman, even while the tab is
  hidden. Settings > Configure Stats shows or hides the tab and picks the currency: Spoolman's own
  setting, or a £, € or $ symbol.

### Fixed
- A printer reporting an absurd lane number no longer builds a huge lane list.

### Changed
- Publishing a GitHub release publishes it to Orca Cloud.
- The Spoolman bed temperature is set on every bed plate type, not only the smooth and textured
  PEI plates.
- In `orca_settings`, text that isn't one number (say `"0,95"`) is ignored for a number setting
  instead of reaching OrcaSlicer as several values.

### Fixed
- Live Link reads the printer's serial number from its certificate when the field is left blank,
  so printers that refused the wildcard status topic now report (from Spoolio 0.9.5). A printer
  that still refuses it shows "needs its serial number" instead of retrying.
- H2 printers: the tray feeding the print is read from the active extruder, so slots and the
  booked spools follow the real tray (from Spoolio 0.9.5).
- Klipper printers whose Moonraker answers missing objects with an empty one never showed the
  active spool.

## [0.9.1] - 2026-11-09

### Changed
- New Spooler brand: logo in the tab header, tab icon, banner and store images.
- Printer slot cards name the filament only, so names fit four to a row; the matching
  OrcaSlicer preset shows when you hover a slot.

### Fixed
- Preset names containing "conf", "cert" or "secret", which OrcaSlicer refuses to write.
- An offline printer no longer fills the log with a line per retry.

## [0.9.0] - 2026-11-09

First Spooler release: set your Spoolman address once and the rest is automatic.

### Added
- Spoolman filaments become OrcaSlicer filament presets, one per printer, hot-reloaded as a local
  preset bundle. Pick one for a slot in the sidebar and the slot takes the filament's colour.
  Each preset inherits the closest preset OrcaSlicer has for that printer (vendor line, then the
  printer's tuned generic, then the filament library) and carries Spoolman's colour, vendor,
  temperatures, density, diameter and cost.
- Klipper/Moonraker printers are found from the host address on your OrcaSlicer printer presets and
  shown in the Printer tab: Snapmaker U1 toolheads (matched by the spool id the printer reports,
  RFID tag, or colour) and single-extruder printers through Moonraker's Spoolman integration.
- Plugins > Run > "Spooler: Load Printer Filaments" assigns the matching presets to the plate's
  filament slots.
- Unit tests, run in CI on Windows, macOS and Linux.

## [0.8.4] - 2026-11-05

### Fixed
- Spoolio now notes which tray the printer reports as feeding and matches that tray’s RFID tag to the matching spools. Previously Spoolio assumed slicer filament 1 meant the first tray, which if using an AMS would be slot 1, so it read AMS slot 1’s tag and booked to that spool, effectively ignoring the source of where the spool was being fed from e.g. AMS 2 Slot 1. This then caused a booking inconsistency at the end of a print as the AMS 2 Slot 1 would be booked against AMS 1 Slot 1. 

## [0.8.3] - 2026-10-29

### Fixed
- Hide Print Progress now actually does what it says on the tin.  Bambu printers keep reporting “Finished” until the next print starts, and the Printer tab was counting a Finished (or Failed) job as a running print. That meant “Hide Print Progress” never kicked in and the 100% card just stayed there. 

### Changed
- Renamed the 'Show an Idle Line' option to 'Keep Print Progress Visible' to better describe what this was intended for.

## [0.8.2] - 2026-10-23

This update now introduces two major changes. The Spools tab can now show your spools in two columns, and a redesigned Recent Bookings list. Some users may prefer to showcase their spool list in a single column format, so a new option has been added to the Settings menu to choose between layouts.

### Added
- A new Configure Spool List card in Settings lets you choose Single Column or Two Columns for the Spools tab, with a preview beside it. Spool cards look the same in both layouts, and when you group spools, each group's spools are split across the two columns. 

- Filament Usage now has a collapsible Recent Bookings list, currently it only retains the last five prints, otherwise it begins to look a tad cluttered. A chip still persists on prints that still need booking.

- Once a print is booked, its Book button changes to Undo. Undo opens a popup that shows each spool's weight now, the amount being added back, and the new total. If you confirm, Spoolio adds the weight back to each spool in Spoolman. The print stays in the list marked as Undone, so you can book it again later.

### Changed
- Prints waiting to be booked are now shown in Recent Bookings. They have the same spool picker and grams boxes as before, and the Dismiss button has been removed.

- Each print in Recent Bookings is shown as its own card, with the printer, the result and when it ended (for example "Today 08:58" or "Yesterday 21:30").

- Removed the "Booked to Spoolman. Spools are matched by RFID tag." line from the Filament Usage header. The 'Matched by RFID' chip somewhat makes this self explanatory...I hope. 

### Known limitations
- Undo sets the spool's used weight in Spoolman back by the booked amount. If you have changed that spool's weight in Spoolman since it was booked, check it after undoing.
Prints that were waiting to be booked carry over when you update. The older "Booked x g to..." lines don't carry over, because they don't record which print they came from.

## [0.7.2] - 2026-10-20

Live Link now reconnects to your printer within seconds after your computer wakes from sleep, instead of taking a minute or two.  Bump for the OrcaSlicer 2.5.0 Alpha release.

### Fixed
- Faster reconnect after sleep. Spoolio now notices when your computer has woken from sleep and reconnects to the printer straight away, rather than waiting on the old connection until it timed out.

- Dropped connections are spotted sooner. Spoolio checks the printer is still answering every 15 seconds, and if it hasn't replied for 35 seconds, the Live Link is restarted. Previously a printer that went quiet could leave the link stuck until your operating system gave up on it.

- Quicker retries. If the printer can't be reached, Spoolio tries again after 2 seconds, then 5, then every 15, instead of always waiting 15 seconds.

## [0.7.1] - 2026-10-18

A small tidy-up of the Printer tab so the live status reads the same everywhere and the panels match the card style in Settings.

### Changed
- Live status is now consistent. The Print Progress heading and each linked printer show a green dot and "Live" instead of "Live from the printer" and "Live · updated just now". The dot still turns amber if a printer hasn't reported for a few minutes.

- Print Progress text sizes. The panel used a mix of text sizes; titles and job names are now one size, everything else is one smaller size, and the percentage is smaller.

- Removed the divider line under the Print Progress and printer card headings, to match the Settings cards.

## [0.7.0] - 2026-10-16

The Printer tab now includes print progress for each linked printer. The Settings page has been tidied up and follows the card theme throughout and includes a new section for the Printer tab.

### Added
- Print progress. This uses the connected printer(s) own MQTT messaging to draw a live progress bar. This is particularly useful for multiple printers that are connected on the same LAN and doesn't require separate numbers of OrcaSlicer instances for each sliced print to monitor the progress via the Device page.

- Configure Printer in Settings. If you don't have multiple printers then the print progress can be turned off if you wish. The print progress card can be further customised to show estimated finish time, slot in use and whether to show the printer if it's in an idle state.

### Changed
- The order of the Print tab has been changed.  Print Progress is now shown first, then your AMS system, followed by `This Plate`. The filament usage booking now sits underneath this, as it made more logical sense to be here as material is booked after the plate has finished printing.

- Settings page is now laid out in a card style format.  Each section is card with either a live preview or a guide. For narrow window device e.g. laptop, the two halves of each card stack.  Some notes have been removed, as some settings are quite self explanatory e.g. weights as grams or percentage of spools original weight.

## [0.6.0] - 2026-10-12

Filament usage booking now reads what was actually printed straight from the printer, rather than relying on your sliced G-code, and it no longer loses a print if the connection drops or OrcaSlicer is closed part way through. Multi-colour filaments also finally show their colours on the spool cards.

### Added
- Usage booking from the printer's job file (Spoolman source, with a Live Link). When a print starts, Spoolio downloads the job's `.3mf` from the printer over your local network (FTPS) and books the grams it lists for each slot to the matching spool in Spoolman. This means the amounts match the plate that is actually printing, even if it was sliced or sent from somewhere else. If the job file can't be read, Spoolio falls back to the grams from your sliced G-code as before.

- Booking survives link drops and restarts. The print Spoolio is tracking is saved on your computer, so if the Live Link drops or OrcaSlicer is restarted mid print, Spoolio picks it back up when it reconnects.

- Late cards for missed prints. If a print finishes while Spoolio wasn't connected, it shows a card for that print with a note to check the grams before booking. Late cards are never booked automatically, even with *Book Automatically* on.

### Changed
- Multi-colour spool swatches. Spools with more than one colour in Spoolman used to show a grey swatch. The circle now shows the colours, in segments for coaxial filaments and as a smooth gradient for longitudinal ones, on both the spool cards and the `+ Assign Spool` list. The ring and progress bar use one solid colour (the first colour of the spool) so they stay easy to read.

### Known limitations
- Job-file booking needs the printer on the same network, the same as Live Link. If Spoolio can't reach it or find the job file, the grams from your sliced G-code are used instead.

- The filament check and This Plate panel still match spools on their main colour only, so multi-colour spools may not match a slicer slot automatically.

## [0.5.0] - 2026-10-09

I'm excited to say that Spoolio can now read your spools from Bambu Cloud as well as Spoolman! (because variety is the spice of life) and it can also book the filament a print used back to Spoolman for a truly local live filament tracking solution.  This sadly cannot be done via Bambu Cloud due to what their API exposes, see more on the limitations section below.

### Added
- Bambu Cloud as a source. Choose `Spoolman` or `Bambu Cloud` under Choose Your Source in Settings. With Bambu Cloud, your Bambu filament library shows on the same spool cards, and the filament check and `This Plate` panel use it too.

- Sign in to Bambu Cloud inside Spoolio, with no other plugin needed. Enter your Bambu email and password and pick Global or China. Bambu 2FA will be required (emailed, or an authenticator app) ***<ins>Spoolio never stores your password</ins>***, only the sign-in token that Bambu returns, which can be removed with a quick Sign out. The Test Connection checks that you are online and that Bambu still accepts your sign-in. This uses Bambu's unofficial cloud service, so it is marked experimental.

- A Printer tab beside Spools, with a card for each of your printers. The `This Plate` panel now sits underneath, and the tab shows an amber dot when the plate needs attention.

- Set up your printers by hand or automatically. Add a printer, then add an AMS (4 slots), an AMS HT (1 slot) and an external spool. Several AMS units are numbered AMS 1, AMS 2 and so on. Every slot starts empty, and `+ Assign Spool` opens a searchable list of your spools. A spool can only sit in one slot, so once it is assigned it is hidden from the list, while two spools of the same filament are listed separately. The cards are the same as on the Spools tab, with a ✕ to clear a slot. This is stored in Spoolio only and works with either source, it's _only_ a representative view.

- Live AMS. The Printer tab can read what a printer reports for its connected AMS and external spool (material, colour and remaining percentage). Press **Live Link** on a printer and enter it's IP address, serial number (optional) and access code to read it directly over your local network, which works in LAN mode with either Bambu or Spoolman. The access code is kept in its own private file on your computer. Spoolio only connects while the Printer tab is open, or while usage booking is on.
    - With a Bambu Cloud connection, the spools within your library linked to a printer slot also show on the Printer tab. This can lag behind what is physically loaded, so the manual setup option is there to correct it.

- Book filament usage to Spoolman (Spoolman source, with a Live Link). When a print finishes, Spoolio works out which spool was in each slot from its RFID tag (matched against the `tag` extra field on the spool in Spoolman, the long serial Bambu uses for RFID detection if using Bambu filament, falling back to the spool's RFID tags and other extra fields) and books the grams from the sliced G-code to that spool in Spoolman. Choose *Ask Me Before Booking*, *Book Automatically* or *Do Not Track* under *When a Print Finishes*. Slots whose spool can't be identified are always booked by hand, and so are prints that were cancelled, where the grams are estimated from the progress. Nothing is booked twice.

Due to the changes, I've introduced two new tabs, aptly titled Spools and Printer.

### Known limitations
- ***Bambu Cloud is unofficial and experimental.*** Bambu can change it without notice, and your sign-in token expires after 90 days, so you will be asked to asked to sign in again after this time.
    - ***Bambu Cloud is read only.*** Spoolio can only read your Bambu filament library and never write to it.
    - ***No live AMS through Bambu Cloud.*** A printer in LAN mode isn't bound to your account, so the cloud doesn't list it. Use Live Link for live slots.
    - Bambu Cloud slot view can lag behind what is physically loaded, so treat it as **<ins>representative</ins>** only.

- ***Filament usage booking is Spoolman only***. With Bambu Cloud as the source the booking panel is off, because there is no way to write used weight back to the Bambu library. Whether Bambu tracks remaining weight itself for RFID spools is unverified if connected via the Cloud after a print - I'm assuming not if you have no printer connected to your Bambu account via the cloud.

- **Live Link** needs the printer on the same network with LAN mode on, and only connects while the Printer tab is open or usage booking is on.

- **Booking assumes slicer slot order** follows the printer's slots (AMS 1 slots 1 to 4, then the next AMS). Slicer weights are estimates and cancelled prints are estimated from progress, so booked amounts can differ slightly.

### Changed
- RFID badge on spool cards now reads the spool's `tag` extra field when present, failing back to the official Spoolman `tag` field if it cannot reconcile.  Required for the automatic consumption booking via Spoolman.

- Settings: the server section now has a `Choose Your Source` with an updated icon.

- Spool list error messages and the filament check say Bambu Cloud or Spoolman depending on what you use, and a missing or expired Bambu sign-in tells you to sign in from Settings.

## [0.4.0] - 2026-10-08

### Added
- `This Plate` panel on the spool list, shown after each slice (when filament check notifications are on). Each filament the plate uses gets a row with its colour, a progress bar showing what the plate needs against what the spool has left, and a result: Quantity OK, Barely enough, Not enough, Check the spool(s) or Not checked. Re-check runs it again against fresh Spoolman data, Dismiss hides it, and it clears itself on the next slice. 
    - `On this plate chip` on the matching spool cards, showing which slot or slots use that spool.
    - `Sort by: On this plate`, which becomes available while the panel is showing.

- Duplicate marker on cards where you hold more than one spool of the same filament, e.g. `x2 · 300 g together`.

- Spool weight display setting to show the remaining weight on the spool cards and group rows as grams, a percentage or both (the default), with a live sample card on the Settings page. The `This Plate` panel always uses grams.

- Low-stock weight colours: below your low-stock threshold the remaining weight turns amber, shading to red as the spool runs out (fully red at 20% of the threshold, so at 10 g with a 50 g threshold for example).

- Show cart button setting on the Settings page for the reorder cart.

### Changed
- The reorder cart button is now optional and off by default, because the weight colour now flags low stock. Tick `Show a cart button for reordering low-stock spools` in Settings to bring it back.

- Filters, sort and grouping are collapsible behind a Filters button, so the list looks cleaner.

- Settings page rearranged: Getting Started and Filament Reorder Preview now sit on the left, with the Spoolman server and reorder settings beside them. Spool Weights is a new section.

### Behind the scenes code clean up
- Shortened variable and function names across the plugin and tidied the comments and docstrings, with no change in behaviour.

- The filament check and This plate panel share one code path, so the notification and the panel always agree.

## [0.3.0] - 2026-10-06

### Added
- The Settings page now as filament check notification and a safety margin. Currently the safety margin defaults at 10% e.g. 20g of filament required, spool has 22g so is within the 10% but it can be adjusted to user preference, see updated README for a full explanation.

- Filament check at slicing, Spoolio compares the filament the plate needs with what is left on your matching spools and shows a notification in OrcaSlicer. A short-lived one when there's enough, and a persistent message that stays until you dismiss it when there may not be enough filament loaded. Slots holding the same filament are counted together. Switch on Spoolio Filament Check in your process settings, under `Others > Slicing Pipeline Plugin`, to use it.

## [0.2.0] - 2026-10-01

Spoolio now has its own tab in OrcaSlicer's top bar, and is built separately for all OS.

### Added
- Spoolio has migrated to OrcaSlicer's Pages window from the previous floating window method, and still falls back to the floating window on builds without Pages support.

- `Settings` inside the tab as a second page instead of a separate window. `Save & Close` or `Cancel` returns to the spool list, and Settings still opens first on first run.

- Filament Reorder Preview on the Settings page, showing which spools would get a reorder cart at the low-stock level you type in.

- A Diagnostics section with the plugin version, a Check for updates link and the path of the new log file (`spoolio.log`) to attach to bug reports, plus a feedback button on the Settings page.

- Builds for every platform: Windows, Linux and macOS, each for x86_64 and arm64, published as one file per system (`spoolio_win_x86_64.py`, `spoolio_macosx_arm64.py` and so on).

### Changed
- Two-column Settings page, with each setting beside its guide.

- A tidier Settings look.

- Larger remaining weight on the spool cards.

### Fixes
- Network requests (spool refresh, connection test and update check) now run in the background, so OrcaSlicer no longer freezes while waiting on Spoolman.

- If OrcaSlicer's data folder can't be found, settings and the log go to the operating system's standard config location instead of the plugin folder.

- The reorder cart tells you when no web browser could be opened and shows the address to open yourself.

- Swiping left or right on a trackpad no longer takes you to a blank page.

- Buttons and step titles on the Settings page now use the accent colour consistently.

## [0.1.0]

First public release: A Bambu Lab inspired spool card with filtering, sorting and grouping, RFID badges and a user configurable low stock reorder point. Ships as a single cross-platform `spoolio_any.py`.
