<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/spooler-hero-dark-en.png">
    <img alt="Spooler: Your Spoolman stock inside OrcaSlicer, with what is left on each spool." src="assets/readme/spooler-hero-light-en.png" width="100%">
  </picture>
</p>

<h1 align="center">🧵 Spooler</h1>
<p align="center"><b>Your Spoolman stock inside OrcaSlicer, with what is left on each spool.</b><br><sub>An OrcaSlicer plugin · by bloodf</sub></p>

<p align="center">
  <a href="https://cloud.orcaslicer.com/p/50c35dcbd6f3"><img alt="Install from Orca Cloud" src="https://img.shields.io/badge/Orca_Cloud-Install-a3247a?style=for-the-badge"></a>
  <a href="https://github.com/bloodf/spooler/releases/latest"><img alt="Latest release" src="https://img.shields.io/github/v/release/bloodf/spooler?style=for-the-badge&color=a3247a"></a>
  <img alt="OrcaSlicer 2.5+" src="https://img.shields.io/badge/OrcaSlicer-2.5%2B-555?style=for-the-badge">
  <a href="LICENSE"><img alt="License GPL-3.0-only" src="https://img.shields.io/badge/license-GPL--3.0--only-555?style=for-the-badge"></a>
</p>

<p align="center">
  <a href="#-install">Install</a> · <a href="#-features">Features</a> · <a href="#-how-to-use">How to use</a> · <a href="#-faq">FAQ</a> · <a href="README.pt-BR.md">Português</a>
</p>

## ✨ What it does

Spooler reads your spools from [Spoolman](https://github.com/Donkie/Spoolman) and lists them in a tab inside OrcaSlicer, each with its material, colour, location and grams left. Every filament with a spool in stock becomes an OrcaSlicer filament preset for each of your printers, already in its colour. The Printer tab shows which spool sits in each toolhead, lane or AMS slot, and after a slice Spooler compares what the plate needs with what is left.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/spooler-screen-spools-dark-en.png">
    <img alt="The Spools tab: twelve spools with material, state and grams left, and the detail of a PETG spool with 640 g left that lasts about 7.1 weeks" src="assets/readme/spooler-screen-spools-light-en.png" width="100%">
  </picture>
</p>

## 📦 Install

Open [Spooler on Orca Cloud](https://cloud.orcaslicer.com/p/50c35dcbd6f3) and subscribe, then in OrcaSlicer open **Plugins** (Windows and Linux: the small ▾ arrow next to **File** at the top left of OrcaSlicer's window; macOS: **File > Plugins** in the menu bar at the top of the screen), click **Refresh** and tick **Activate**. Updates arrive the same way.

From a file:

1. Download `spooler_any.whl` from the [latest release](https://github.com/bloodf/spooler/releases/latest). It is the same file on Windows, macOS and Linux.
2. In OrcaSlicer, open **Plugins** (as above) **> Install local plugin** and pick the file. If you installed an older `spooler_any.py` by hand, remove it first.
3. Tick **Activate** for Spooler. A **Spooler** tab appears in the top bar.

| Requirement | Detail |
|---|---|
| OrcaSlicer | 2.5.0 or later, for the plugin preset APIs |
| A spool source | A [Spoolman](https://github.com/Donkie/Spoolman) server you can reach, or a Bambu Cloud account (read-only, experimental) |
| Printers | Optional. Klipper/Moonraker, Snapmaker U1, Anycubic in LAN mode, Elegoo Centauri Carbon and Centauri Carbon 2, Bambu Lab in LAN mode, Flashforge, PrusaLink and OctoPrint are read |
| System | Windows, macOS or Linux |

[docs/install.md](docs/install.md) shows each step with a picture.

Spooler is a fork of [Spoolio](https://github.com/danm1989/spoolio-orcaslicer) by Dan J Moore that adds a setup guide, presets for each filament and printer, printer slots, usage booking and stats. It is an independent project, not affiliated with or endorsed by Spoolman, OrcaSlicer, Snapmaker, Sovol, Anycubic, Elegoo or Bambu Lab.

## 🧰 Features

<table>
  <tr>
    <td width="50%" valign="top">
      <img src="assets/orca-cloud/spooler-feature-01-stock-en.png" alt="The spool list: material, state chips and grams left for each spool" width="100%">
      <p><b>Every spool in one list</b><br>Material, colour, location and grams left, read from Spoolman and updated within a second or two.</p>
    </td>
    <td width="50%" valign="top">
      <img src="assets/orca-cloud/spooler-feature-02-presets-en.png" alt="The setup guide's step about presets: one per filament and printer, under User presets" width="100%">
      <p><b>Stock becomes filament presets</b><br>One preset per filament and printer under User presets, in the filament's colour and with its temperatures.</p>
    </td>
  </tr>
  <tr>
    <td width="50%" valign="top">
      <img src="assets/orca-cloud/spooler-feature-03-slots-en.png" alt="The Printer tab: the four toolheads of a Snapmaker U1, each with its spool and grams left" width="100%">
      <p><b>What each slot holds</b><br>Toolheads, lanes and AMS slots matched to your spools, with the preset each one gets.</p>
    </td>
    <td width="50%" valign="top">
      <img src="assets/orca-cloud/spooler-feature-04-check-en.png" alt="The This plate panel: two slots with enough filament and one that is 32 g short" width="100%">
      <p><b>A check after every slice</b><br>What the plate needs against what is left, with a notice that stays when a spool runs short.</p>
    </td>
  </tr>
</table>

| | Feature | What you get |
|---|---|---|
| | Presets per printer | Each preset is a standalone copy of the closest preset OrcaSlicer has for that printer (refreshed on Sync Presets) and adds colour, vendor, nozzle and bed temperatures, density, diameter and cost from Spoolman. Example: `3D Procer PLA Pérola @Snapmaker U1`. |
| | Calibrated settings | A JSON `orca_settings` field on the Spoolman filament, per printer or `*` for all, plus calibration fields on Spoolman's filament form: **Flow ratio**, **Pressure advance** and **Max volumetric speed**, plus adaptive pressure advance (switch, measurements, bridges) and retraction length and speeds once you turn on Settings > Presets > **More calibration fields in Spoolman**. |
| | Edits go back | Change a Spooler preset in OrcaSlicer and it is sent to Spoolman after a few seconds, or at once with **Send to Spoolman** in the spool's detail. |
| | Search and filters | Search matches name, location, lot number and comment, and `#12` finds spool 12. Material and colour filters, grouping, sorting, and **Closest colour**, which lists the 12 nearest spools. |
| | Spool actions | **Update weight** (from the scale, the grams left or the grams used), **Move**, **Note**, and under **More**: **Mark dried today**, **Add a spool of this filament** (1 to 20) and **Archive**; **Edit** and **Open in Spoolman** in the detail's header. |
| | Spool detail | What is left, how long it lasts, the prints that used the spool, grams and cost booked, and weekly use over the last 8 weeks. |
| | Low stock | A notification when a spool crosses your threshold (100 g by default), and a **Use first** chip on the oldest opened spool of a filament. |
| | Drying reminder | **Dried 12 d ago** on the spool, amber past the days set per material: PETG 30, TPU 14, PA 7, PVA 7, PC 14. |
| | Slots on the plate | **Plugins > Run > Spooler: Load Printer Filaments** puts each slot's preset on the plate. **Keep Slots Synced** keeps doing it when a spool changes. |
| | Usage booking | With Spoolman, the grams a print used on a Bambu Live Link, Flashforge, PrusaLink, OctoPrint or Klipper printer are booked to the spool in each slot: **Ask me before booking**, **Book automatically** or **Don't track**. |
| | Refresh project from Spoolman | An older project keeps the filament price, density and softening temperature it was saved with. **Refresh project from Spoolman** on the Spools tab shows each slot's value next to Spoolman's (a fixed mix takes its filaments' ratio-weighted price and density and the lowest softening temperature; a gradient mix keeps its price and density), and **Save refreshed copy** writes a new `.3mf` with only the settings you pick changed. Optional **Display repairs** restore a multi-colour filament's swatch from Spoolman and give a Spooler preset saved inside the project a readable name, keeping its project settings. The open project is never written. **Check opened projects against Spoolman** in Settings raises a banner when an opened project differs. |
| | Stats | Usage, cost and print history, filament lost to supports, purging and failed prints, the value on the shelf, and **Export to CSV**. |
| | Works with U1 Control | Both plugins pick the same preset for a toolhead, and U1 Control books the filament used on the U1. |

The [user guide](docs/guide.md) has every setting, the supported `orca_settings` keys and the limits.

<a id="-how-to-use"></a>

## 🛠️ How to use

1. On first run, the setup guide opens in a window of its own when OrcaSlicer loads Spooler. You can open it again with **Plugins > Run > Spooler: Setup guide**, or with **Open the setup guide** in Settings.
2. On **Connect Spoolman**, enter your Spoolman address, for example `http://raspberrypi.local:7912`, and click **Next**. The next step, **Check Spoolman**, asks Spoolman for its version and shows whether it answered; nothing is changed in Spoolman.
3. Allow the permission prompts. OrcaSlicer asks the first time Spooler reaches Spoolman or a printer and the first time it writes presets. Granting full access once avoids the repeats.
4. Go on through **Printers** and **Other printers** to **All set**, then click **Finish** (**Skip setup** closes the guide at any step). The **Spools** tab lists your stock.
5. In the sidebar's filament dropdown, pick a filament under **User presets**. The slot takes the filament's colour.
6. Open the **Printer** tab. Printers whose printer preset has a host address are already there. For a Bambu printer, click **Add printer** and **Live Link**.
7. Run **Plugins > Run > Spooler: Load Printer Filaments** to put what the printer holds on the plate.
8. To be warned before a print, switch on **Spooler Filament Check** in the process settings under **Others > Slicing Pipeline Plugin**. The result shows as a notification and in **This plate** on the Printer tab.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/spooler-screen-setup-dark-en.png">
    <img alt="An earlier version of the setup guide: the Spoolman address field, the Test button and the answer Connected: Spoolman v0.27.1" src="assets/readme/spooler-screen-setup-light-en.png" width="100%">
  </picture>
</p>

How each printer is read:

| Printer | What Spooler shows | Set up |
|---|---|---|
| Snapmaker U1 | Four toolheads, matched by spool id, else RFID tag, else vendor, material and colour | Host address in the printer preset |
| Klipper with AFC, Happy Hare or another tool that writes `lane_data` | Every lane, matched by spool id, else vendor, material and colour | Host address in the printer preset |
| Single-extruder Klipper, for example Sovol SV06 | Moonraker's active spool, with **Change spool** and **Clear** | Host address in the printer preset |
| Anycubic Kobra X and other Anycubic printers | ACE slots and the external spool, matched by material and colour | LAN mode on, IP address in the printer preset's host field |
| Elegoo Centauri Carbon 2 | CANVAS slots, matched by brand, material and colour or assigned with **Assign spool**; without a CANVAS, one spool holder slot assigned with **Assign spool**; print progress | IP address in the printer preset's host field, then the printer's access code on its card |
| Elegoo Centauri Carbon on Elegoo's firmware (not yet tried on a real printer) | The same | IP address in the printer preset's host field |
| Bambu Lab | AMS slots and the external spool as the printer reports them; a spool without an RFID tag can be assigned to a slot by hand | **Live Link** with IP address and access code, LAN mode on |
| Flashforge Creator 5 Pro, AD5X, Adventurer 5M and 5M Pro | Toolheads or material station slots with their material and colour, the slot printing now, and print progress; a spool is assigned to each slot by hand | **Live Link** with IP address, serial number and check code (LAN-only mode on) |
| PrusaLink, OctoPrint | Print progress; toolheads assigned by hand | **Live Link** with the printer's password or an application key |

## 🔒 Privacy and safety

Spooler has no telemetry and no account. It talks to the servers you point it at, and OrcaSlicer asks before it reaches a new address.

| Where | What Spooler reads | What Spooler writes |
|---|---|---|
| Your Spoolman server | Spools, filaments, locations and the server version | The extra fields it needs (`orca_settings`, `dried`, the calibration fields (six more only if you turn on Settings > Presets > More calibration fields in Spoolman), and `tag`, `use_with` and `orca_filament_preset` when you use RFID spools or preset links; it never deletes one), preset edits you send, spool actions you take and what you save in Add Spool and Edit Spool (assigning a spool to a slot sets its location), and booked grams |
| Your printers, on the local network | Status reports over Moonraker (with an API key if it needs a login), PrusaLink, OctoPrint, Flashforge's LAN API (port 8898; the serial number and check code go only to the printer), Anycubic LAN mode, the Elegoo Centauri Carbon protocols and Bambu Live Link | Only Moonraker's active spool, when you use **Change spool** or **Clear** |
| Open Filament Database, if you allow it | A free community list of filament presets at `api.openfilamentdatabase.org`, only after you click **Find a community preset** in Add Spool. Nothing about your spools or printers is sent | Nothing. Revoke it under Settings > Presets |
| Bambu Cloud, if you choose it | Your filament library | Nothing. The sign-in token is kept on your computer, never the password |
| GitHub | The latest release number, when checking for an update | Nothing |
| Your computer | OrcaSlicer's presets and the sliced plate's filament use | Its presets in OrcaSlicer's user folder, and settings, log, history, CSV exports and refreshed project copies in `<OrcaSlicer data folder>/spooler/` |

Printer access codes and keys stay in that folder and go nowhere but the printer. The links to Bambu and Anycubic printers use self-signed certificates: Spooler trusts a printer's certificate the first time it connects and refuses a different one afterwards, until you choose **Printer replaced – trust new certificate** on the printer's card. The links to Elegoo printers are not encrypted, so the Centauri Carbon 2's access code crosses your network in the clear. The reorder cart opens a web search for the filament in your browser, only when you click it. Spooler downloads no code and starts no programs. [SECURITY.md](SECURITY.md) has the full list and how to report a problem.

## ❓ FAQ

<details>
<summary>Does it work without Spoolman?</summary>

Yes, with Bambu Cloud as the source. It is read-only and uses Bambu's unofficial service, so there are no spool actions and no usage booking, and the sign-in expires from time to time.
</details>

<details>
<summary>Why did the slot colours not change after Load Printer Filaments?</summary>

OrcaSlicer gives plugins no way to change a slot's colour, so the action sets the right presets and leaves the colours as they were. Pick the filament in the slot's dropdown, or use OrcaSlicer's own Sync filaments, to set the colour.
</details>

<details>
<summary>I pressed Save on a Spooler preset. Why did it stop following Spoolman?</summary>

OrcaSlicer can't save over a preset a plugin owns, so Save makes a separate copy under a new name: OrcaSlicer suggests the Spooler preset's own name and refuses it ("The name cannot be the same as a preset alias name"), so type another one. Spooler shows that copy's changed calibration settings, old and new, and asks before saving them to Spoolman (Settings can make it save automatically or never); once saved, the Spooler preset has them after its next rebuild. You don't need Save to keep a calibration: flow ratio, pressure advance and max volumetric speed changed in a Spooler preset and left unsaved wait in the same prompt. To change a preset and keep it following Spoolman, edit it and use <b>Send to Spoolman</b> in the spool's detail. To keep a tuned preset of your own instead, link it to the spool (see below).
</details>

<details>
<summary>Which preset does Send to Spoolman send?</summary>

The one you pick under <b>OrcaSlicer preset</b> in the spool's detail, never whichever preset was opened last. If that preset is open in OrcaSlicer's filament settings with unsaved edits, the edits are sent. If it has none, there is nothing new for a Spooler preset (its saved settings come from Spoolman) and Spooler says so; for your own linked preset, its saved settings that differ from Spooler's are sent. Colour, vendor, material and name are changed in Spoolman.
</details>

<details>
<summary>Can a spool use my own tuned filament preset instead of Spooler's?</summary>

Yes. In Edit Spool, pick it under <b>OrcaSlicer preset</b>, for the spool or for its filament (every spool of it). Spooler keeps the name in a Spoolman text extra field, <code>orca_filament_preset</code>, which you can also fill in Spoolman: the preset's exact name, on the spool or on the filament (the spool's wins). Spooler then makes no preset for that spool and picks yours wherever it would pick its own, on the printers your preset is compatible with; on the others the spool keeps Spooler's preset. For a printer that isn't selected, Spooler goes by the preset's compatible printers list, so a preset limited only by a condition, or listing only your own copy of a printer preset, is used there only while that printer is selected. U1 Control and Kobra Control read the same field.
</details>

<details>
<summary>Why does the list not update live behind my reverse proxy?</summary>

Live updates use Spoolman's WebSocket at <code>/api/v1/spool</code>. The proxy must pass the <code>Upgrade</code> and <code>Connection</code> headers; in nginx, <code>proxy_set_header Upgrade $http_upgrade; proxy_set_header Connection "upgrade";</code>. Without it the list still refreshes every 30 seconds (Settings: 10 to 300 seconds, or off).
</details>

<details>
<summary>Which prints does Spooler book to Spoolman?</summary>

Bambu prints over Live Link. Klipper, Flashforge, PrusaLink and OctoPrint prints are always asked first, and Klipper only when Moonraker's own Spoolman integration isn't set up, so nothing counts twice. The Snapmaker U1 is booked by U1 Control. Anycubic Kobra prints are booked by Kobra Control, not by Spooler; Spooler lists them in its history. Prints on either Elegoo Centauri Carbon running Elegoo's firmware are not booked.
</details>

<details>
<summary>Why are Stats and the spool history empty after installing?</summary>

They are built from what Spooler booked, so they start empty and fill as prints are booked.
</details>

<details>
<summary>Why do I see a Spooler tab and a U1 Control tab?</summary>

Each plugin has its own tab. U1 Control runs the Snapmaker U1 and links spools to its toolheads; Spooler shows your whole stock and what it reads from every printer.
</details>

## 🌍 Languages

English, Brazilian Portuguese, Spanish, German, Simplified Chinese, Polish, Russian, French and Turkish. The page follows OrcaSlicer's language, and Settings > **Language** changes it.

## 🧩 More plugins by bloodf

| | Plugin | What it does | |
|:-:|---|---|---|
| <img src="https://raw.githubusercontent.com/bloodf/orca_organizer/main/assets/orca-cloud/orca_organizer-tile.png" alt="Organizer icon" width="40"> | 🧩 [Organizer](https://github.com/bloodf/orca_organizer) | Arrange parts by their real outline and fill a plate with more copies. | [Install](https://cloud.orcaslicer.com/p/5bf381fd42d4) |
| <img src="https://raw.githubusercontent.com/bloodf/embedder/main/assets/orca-cloud/embedder-tile.png" alt="Embedder icon" width="40"> | 🧲 [Embedder](https://github.com/bloodf/embedder) | Magnet and NFC pockets, with the pause at the right layer. | [Install](https://cloud.orcaslicer.com/p/58222d4f9e52) |
| <img src="https://raw.githubusercontent.com/bloodf/orca_print_calculator/main/assets/orca-cloud/orca_print_calculator-tile.png" alt="Print Calculator icon" width="40"> | 💰 [Print Calculator](https://github.com/bloodf/orca_print_calculator) | Price every plate: filament, energy, labour, fees and margin. | [Install](https://cloud.orcaslicer.com/p/521c07cf6de2) |
| <img src="assets/orca-cloud/spooler-tile.png" alt="Spooler icon" width="40"> | 🧵 **Spooler** · you are here | Your Spoolman stock inside OrcaSlicer, with what is left on each spool. | |
| <img src="https://raw.githubusercontent.com/bloodf/kobracontrol/main/assets/orca-cloud/kobracontrol-tile.png" alt="Kobra Control icon" width="40"> | 🟣 [Kobra Control](https://github.com/bloodf/kobracontrol) | Run the Anycubic Kobra X from OrcaSlicer over your LAN. | [Install](https://cloud.orcaslicer.com/p/59c786285255) |
| <img src="https://raw.githubusercontent.com/bloodf/u1control/main/assets/orca-cloud/u1control-tile.png" alt="U1 Control icon" width="40"> | 🔵 [U1 Control](https://github.com/bloodf/u1control) | Run the Snapmaker U1 from OrcaSlicer: toolheads, camera, files. | [Install](https://cloud.orcaslicer.com/p/55b8c347d443) |
| <img src="https://raw.githubusercontent.com/bloodf/flashforgecontrol/main/assets/orca-cloud/flashforgecontrol-tile.png" alt="Flashforge Control icon" width="40"> | 🟠 [Flashforge Control](https://github.com/bloodf/flashforgecontrol) | Monitor Flashforge prints, temperatures and filament slots over LAN. | [Install](https://cloud.orcaslicer.com/p/56f58e9e5a45) |
| <img src="https://raw.githubusercontent.com/bloodf/crealitycontrol/main/assets/orca-cloud/crealitycontrol-tile.png" alt="Creality Control icon" width="40"> | 🟢 [Creality Control](https://github.com/bloodf/crealitycontrol) | Follow Creality prints and check CFS slots on supported firmware. | [Install](https://cloud.orcaslicer.com/p/5074c5e93708) |

Each plugin works independently.

## 🤝 Contributing

Bug reports, printer data and pull requests are welcome: [report a bug](https://github.com/bloodf/spooler/issues/new?template=bug_report.yml) or [request a feature](https://github.com/bloodf/spooler/issues/new?template=feature_request.yml). [CONTRIBUTING.md](CONTRIBUTING.md) covers the setup, the tests and the build, [docs/](docs/) has a [tour of the code](docs/how-it-works.md) and the [release notes for maintainers](docs/release.md), and [NOTICE.md](NOTICE.md) lists the credits. Everyone taking part follows the [code of conduct](CODE_OF_CONDUCT.md).

## 📄 License

GPL-3.0-only. See [LICENSE](LICENSE).

When distributing code, preserve the required notices. Mark and date changes and provide corresponding source when required. This also applies to AI-assisted adaptations. For independent work inspired by the project, I appreciate the optional credit “Inspired by [Spooler](https://github.com/bloodf/spooler) by bloodf”. See [AGENTS.md](AGENTS.md).

<p align="center"><sub>by bloodf</sub></p>
