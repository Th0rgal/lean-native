# lean-native static dashboard (`site/`)

Derived, zero-database public performance and verification dashboard for `lean-native`
(`TASK-G6-009`). Everything here is generated from the repository's versioned JSON evidence;
`site/**` is never a competing source of truth.

## What is rendered

| Section | Source artifacts |
| --- | --- |
| 01 Compiler & verification overview | `observatory/evidence/verification_observatory.json` (`coverage_dimensions.stage_contracts`, `composed_workloads`, `declaration_census`, `axiom_audit`) |
| 02 G3 hardware capability matrix | `verification_observatory.json` `hardware_targets` (10 targets x 8 distinctions) |
| 03 Unverified regions & trust assumptions | `verification_observatory.json` `open_gaps`, `trusted_base`, `external_bridges` |
| 04 Benchmark laboratory | `benchmarks/lab/results/baseline.json` + `benchmarks/lab/results/WL-*.json` |
| 05 Optimization catalog, candidates & queue | `registry/optimizations`, `registry/candidates`, `registry/tasks`, `registry/workloads`, `registry/benchmark_results`, `registry/coverage` |
| 06 Provenance & manifest | `site/data/manifest.json` (SHA-256 of every consumed upstream JSON + measured revisions) |

The page is honest by construction: verified, partial, unsupported, not-measured, simulator-only and in-flight
states have distinct badges; unverified regions and open proof gaps are listed in full; no end-to-end or overall
verification percentage is computed, summed or averaged. Stage levels (L0-L4) are per stage with their own
denominators, and the pure-kernel theorem count is labelled as a hygiene inventory, not a correctness measure.

## Provenance: measured revision vs artifact link

A revision recorded inside an upstream JSON (`git_revision`, `git_head`, `base_commit`, `frozen_revision`,
`pinned_revision`) is the revision at which that figure was *measured*. It is shown as monospace metadata and,
for a commit id, as a `https://github.com/lfglabs-dev/lean-native/commit/<rev>` link labeled `measured at <short>`
(or `frozen at <short>`). Artifact file links always resolve against the branch
(`https://github.com/lfglabs-dev/lean-native/blob/main/<path>`) and are pinned to the exact `sha256` in
`site/data/manifest.json`; no link ever embeds a measured SHA in its blob/tree path, because that commit may
predate the file's own location or bytes.

## Determinism without `.git`

The generator never invokes `git` and never reads `.git`. Inputs are only the versioned JSON files under
`observatory/`, `benchmarks/lab/results/` and `registry/`, so a plain `git archive` export or shallow clone
regenerates byte-identical `site/**` outputs (`--check` passes inside a tree with no `.git` directory).

## View offline

Open `site/index.html` directly in a browser (`file://`). There are no external scripts, fonts, stylesheets or
network requests; the stylesheet is `site/assets/style.css`, light (alabaster) and dark (obsidian) themes follow
`prefers-color-scheme` and can be switched with the top-bar button (stored in `localStorage`).

## Regenerate and verify

Requires Python 3.11+ (standard library only), run from the repository root:

```sh
python3 -B site/build_site.py --write      # regenerate site/index.html, site/assets/style.css, site/data/manifest.json, site/README.md
python3 -B site/build_site.py --check      # regenerate in memory and byte-compare; fails closed on drift or CRLF
python3 -B site/build_site.py --self-test  # determinism, honesty, fallback, hygiene and structure checks (< 5 s, offline)
python3 -B site/build_site.py              # print a compact summary without writing
```

`--check` reads the committed bytes of `site/` and compares them against a fresh in-memory regeneration; any
upstream JSON change (or CRLF drift) fails closed until `--write` is run and the diff reviewed.

## Publishing with GitHub Pages

In repository Settings -> Pages choose "Deploy from a branch", branch `main`, folder `/ (root)` or configure a
workflow that publishes the `site/` directory as the Pages artifact (for example `actions/upload-pages-artifact`
with `path: site`). No build step is needed because `site/index.html`, `site/assets/style.css` and
`site/data/manifest.json` are committed. The page uses only relative paths, so it also works from any subpath or
from `file://`.

## Files

- `site/build_site.py` -- deterministic stdlib-only generator.
- `site/index.html` -- generated dashboard (inline SVG chart, no external assets).
- `site/assets/style.css` -- generated stylesheet.
- `site/data/manifest.json` -- generated SHA-256 manifest and measured revisions (no timestamps).
- `site/README.md` -- generated from this text.
