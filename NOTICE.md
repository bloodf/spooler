# Notice

Spooler is built on [Spoolio](https://github.com/danm1989/spoolio-orcaslicer) by Dan J Moore.

Copyright (C) 2026 Dan J Moore
Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors

Spooler is free software, licensed under the GNU General Public License version 3 (GPL-3.0-only), the licence of the Spoolio versions it is derived from. The full text is in [LICENSE](LICENSE). The page's shared components and the Python modules `filmatch.py`, `mesh.py` and `wizard.py` (unmodified copies; the build checks them against the package) come from [Orca UI Foundation](https://github.com/bloodf/orca-ui-foundation), at the version `ui/package.json` pins, MIT License, Copyright (c) 2026 bloodf. The third-party parts bundled in the page (Clsx, Lucide icons, Manrope font, Reka UI, Tailwind CSS, Tailwind Merge and Vue under their own terms, and Floating UI, VueUse, TanStack Virtual, aria-hidden and ohash under the MIT licence) keep their own licences. The plugin file (`spooler_any.whl`) carries the full texts in `spooler-<version>.dist-info/licenses/`: this licence and notice, the foundation's MIT licence as `Orca-UI-Foundation.txt` and each third-party part's licence under its name (for example `Vue.txt`), taken from that foundation version's `licenses/` (`ui/node_modules/@orca-plugins/ui-foundation/licenses/` in a checkout).

It owes thanks to [Spoolman](https://github.com/Donkie/Spoolman), [OrcaSlicer](https://github.com/OrcaSlicer/OrcaSlicer) and [q2-offload](https://github.com/cedbossneo/q2-offload).

Spooler is an independent project, not affiliated with or endorsed by Spoolman, OrcaSlicer, Snapmaker, Sovol, Anycubic, Elegoo or Bambu Lab.

## Contributors

- Pablo Saura Sánchez ([@saurasanchezpablo](https://github.com/saurasanchezpablo)), #2: reading Klipper lanes from Moonraker's `lane_data`, keeping the plate's filament slots on the printer's lanes, sending OrcaSlicer preset edits to Spoolman's `orca_settings` field, and keeping Spoolman's other fields when sending.
- Jefferson J. Raimon ([@jeffersonraimon](https://github.com/jeffersonraimon)), #20: taking a preset's cost from its spool prices when the filament has none.

Both contributions were made under the MIT licence, while Spooler was MIT-licensed (before 0.29.1). Their copyright stays with their authors; they are part of Spooler under GPL-3.0-only, which the MIT licence allows. The MIT licence text follows.

> Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:
>
> The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

## Open Filament Database

After you click **Find a community preset** in Add Spool and allow it (you can revoke that under Settings > Presets), Spooler reads preset data from the [Open Filament Database](https://openfilamentdatabase.org) at run time. None of it ships with Spooler. That data is Copyright © 2025 OpenFilamentCollective, under the MIT licence: <https://github.com/OpenFilamentCollective/open-filament-database/blob/main/LICENSE>.
