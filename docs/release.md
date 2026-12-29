# Releases and the Orca Cloud listing

## Cutting a release

1. Bump the version in the PEP 723 block of `plugin/spooler/__init__.py`, `PLUGIN_VERSION` in `plugin/spooler/core.py`, and `ui/package.json` and its lockfile, date the CHANGELOG section, and rebuild the page with `npm --prefix ui run build` (it writes `plugin/spooler/app.html`). `python scripts/check_version.py v<version>` checks all five places and the dated section.
2. Push a `v<version>` tag. `release.yml` runs the tests, builds `spooler_any.whl` and opens a draft GitHub release with the notes from CHANGELOG.md.
3. Publish the draft. `publish-orcacloud.yml` then downloads the release's own `spooler_any.whl`, verifies its attestation (`gh attestation verify spooler_any.whl -R bloodf/spooler`) and publishes that file to Orca Cloud. A pre-release (a `v1.0.0-rc1` tag) is not published to Orca Cloud.

Both workflows run in two jobs: the one that runs npm, the tests and the build (or the version check) has read-only rights, and only the second one, which runs none of that code, holds the write rights and the OIDC token: in `release.yml` it attests the wheel and creates the draft, in `publish-orcacloud.yml` it sends the checked wheel to Orca Cloud. Every action is pinned to a commit SHA with its version in a comment; Renovate (`helpers:pinGitHubActionDigests`) keeps them current.

The release and CI runs skip the headless-Chrome page tests; run the manual **Page tests** workflow on the release commit before tagging.

The draft release also carries the 512 px store tile, copied from `assets/orca-cloud/spooler-tile.png`.

## The listing

Paste the English block from [orca-cloud-description.md](orca-cloud-description.md) into the description. The listing is English only, well under 4000 characters, and links to [README.md](../README.md) for the full description. The four gallery images are also embedded in the description.

| Slot | File | Size |
|---|---|---|
| Store tile | `assets/orca-cloud/spooler-tile.png` | 512 x 512 |
| Main image | `assets/orca-cloud/spooler-main-en.png` | 1600 x 900 |
| Square image | `assets/orca-cloud/spooler-main-square-en.png` | 900 x 900 |
| Gallery 1: every spool in one list | `assets/orca-cloud/spooler-feature-01-stock-en.png` | 1600 x 900 |
| Gallery 2: stock becomes filament presets | `assets/orca-cloud/spooler-feature-02-presets-en.png` | 1600 x 900 |
| Gallery 3: what each slot holds | `assets/orca-cloud/spooler-feature-03-slots-en.png` | 1600 x 900 |
| Gallery 4: check filament before a print | `assets/orca-cloud/spooler-feature-04-check-en.png` | 1600 x 900 |
| GitHub social preview (Settings > Social preview) | `assets/social/spooler-social-preview-en.png` | 1280 x 640 |
| README hero, dark | `assets/readme/spooler-hero-dark-en.png` | 1600 x 900 |
| README hero, light | `assets/readme/spooler-hero-light-en.png` | 1600 x 900 |

The generator exports both English and Brazilian Portuguese images for the two READMEs. It copies the 512 px store tile unchanged so its transparent corners survive.

Every export is under 2 MB. `assets/marketing/asset-manifest.json` records each one with its source, operation, size, bytes and date. The generated originals are in `assets/marketing/source/`; `python scripts/store_images/render.py` rebuilds the exports from them with screenshots of the real page.

The install pictures used by [install.md](install.md) are in `assets/orca-cloud/install/` and come from `python scripts/store_images/install_guide.py`.
