# Orca Cloud description

Listing text for Spooler on Orca Cloud (<https://cloud.orcaslicer.com/p/50c35dcbd6f3>). Paste the block into the English description. The listing is English only and stays under Orca Cloud's 4000 characters; the full description is [README.md](../README.md).

```markdown
Check how much filament is left before you print. See your Spoolman inventory, printer slots and sliced plate requirements inside OrcaSlicer.

[Read the full guide](https://github.com/bloodf/spooler/blob/main/README.md)

## Connect your stock

1. Subscribe and open **Plugins** in OrcaSlicer 2.5.0 or newer. Click **Refresh** and activate Spooler.
2. Open the **Spooler** tab, enter your Spoolman address and follow the setup guide. Review the selected server and permissions before enabling changes.
3. A printer connection is optional. You can also use the experimental Bambu Cloud library as a read-only source, with no stock deductions.

![Every spool in one list](https://raw.githubusercontent.com/bloodf/spooler/main/assets/orca-cloud/spooler-feature-01-stock-en.png)

**Spools.** Search by material, colour or location and check remaining grams. With Spoolman, add and edit spools, set locations and review stock changes.

![Stock becomes filament presets](https://raw.githubusercontent.com/bloodf/spooler/main/assets/orca-cloud/spooler-feature-02-presets-en.png)

**Presets.** Generate OrcaSlicer filament presets from stock or link an existing preset. Choose which preset changes to send back to Spoolman. Optionally turn on **Confirm before saving preset changes to Spoolman** in **Settings > Source** to review each change first, or tick the box that applies sent settings to the other colours of the same manufacturer and material.

![What each slot holds](https://raw.githubusercontent.com/bloodf/spooler/main/assets/orca-cloud/spooler-feature-03-slots-en.png)

**Printers.** Check reported or assigned toolheads, lanes and slots. A saved assignment alone cannot confirm a spool is physically loaded. With Kobra Control, check the selected printer, its LAN connection and the ACE report if slots are still loading.

Printer support varies across Klipper/Moonraker, Snapmaker U1, Anycubic, Elegoo Centauri Carbon, Bambu Lab LAN, PrusaLink and OctoPrint. See the guide for connection requirements.

![Filament check after a slice](https://raw.githubusercontent.com/bloodf/spooler/main/assets/orca-cloud/spooler-feature-04-check-en.png)

**After slicing.** Compare each filament requirement with remaining stock. Review usage in Statistics. Compatible U1 Control and Kobra Control versions handle their own Spoolman deductions. Spooler can display that history without charging those spools again.

## Privacy

No telemetry or separate Spooler account. Spooler contacts your configured servers and printers, GitHub for release checks and Bambu Cloud if you choose it. Use a trusted network. Keep access codes and local data private.

English, Brazilian Portuguese, Spanish, German, Simplified Chinese, Polish, Russian, French and Turkish.

Spoolman writes include setup fields, stock changes, preset edits you send and booked usage. The **Find a community preset** action in Add Spool contacts the Open Filament Database (openfilamentdatabase.org) only with your permission. Reorder searches open in your browser when you click them.

## More plugins by bloodf

[Organizer](https://cloud.orcaslicer.com/p/5bf381fd42d4) · [Embedder](https://cloud.orcaslicer.com/p/58222d4f9e52) · [Print Calculator](https://cloud.orcaslicer.com/p/521c07cf6de2) · [U1 Control](https://cloud.orcaslicer.com/p/55b8c347d443) · [Kobra Control](https://cloud.orcaslicer.com/p/59c786285255)

[Flashforge Control](https://cloud.orcaslicer.com/p/56f58e9e5a45) · [Creality Control](https://cloud.orcaslicer.com/p/5074c5e93708)

[Source code](https://github.com/bloodf/spooler) · GPL-3.0-only. Based on Spoolio by Dan J Moore. Not affiliated with Spoolman, OrcaSlicer or any printer maker.
```
