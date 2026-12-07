# automap-rs

Rust port of automap (the Python BML map-pack generator). Same algorithm,
same thresholds, same output format; one static binary, about 15x faster.
The Python original lives in the fatyzzz-tools repository (`automap/README.md`); it explains how the matching, the chain and the verifying
mod resolver work. This file covers what differs: building, the commands, and
how the port was checked.

## Build

```sh
cargo build --release                 # target/release/automap
cargo test --release                  # unit tests + cache-jar integration test
```

Pure Rust (zip + flate2 with the miniz_oxide backend, rayon, sha2, serde_json,
indexmap); no C dependencies. Cross builds that were checked:

| target | how | checked |
|---|---|---|
| aarch64-apple-darwin | `cargo build --release` | all runs below |
| x86_64-apple-darwin | `cargo build --release --target x86_64-apple-darwin` | builds (no Rosetta on the test machine to run it) |
| x86_64-unknown-linux-musl | `cargo zigbuild --release --target x86_64-unknown-linux-musl` | static ELF; run in `docker --platform linux/amd64`, pack byte-identical to the macOS one |
| x86_64-pc-windows-gnu | `cargo build --release --target x86_64-pc-windows-gnu` (mingw linker) | builds; not run |

The jars are always read in memory (never extracted: obfuscated class names
collide on case-insensitive file systems).

## Commands

### `automap build` (for the launcher)

```
automap build --maps <BML maps dir> --jar <installed bitwig.jar> --target <build key> --out <dir>
              [--mods <BML mods dir>]... [--source-jar <jar of the source build>]
              [--source <build key>] [--id <pack id>] [--confidence] [--quiet]
```

- `--target`: build key of the installed jar, `<platform>-<version>`, e.g. `macos-6.1.8`.
- Source pack: the official pack in `--maps` with the same platform and the
  newest version below the target (or the oldest above it if none is below).
  `--source <key>` picks one explicitly.
- Build A (the source build) is either
  - **rebuilt from the packs** (default): class names, hierarchy (H rows),
    member names and descriptors from the *source columns* of every
    `<source>__*` remap in `--maps` (except remaps into the target), as
    Python's `cross --a <build key>`. There is no bytecode on this side, so
    only kept names, descriptors, member shapes and the hierarchy can match; or
  - **the real jar** with `--source-jar` (bytecode on both sides: full recall).
- Writes `<out>/<target>-auto1/` (bml-map-pack-v2: `map.json` with
  `file_sha256`, `builds.json`, `remap/<S>__<target>.tsv.gz` for every source S
  of the source pack plus the source itself), `<out>/report.json`,
  `<out>/log.txt`. If an official pack for the target exists in `--maps`, the
  generated rows are scored against it (`score_vs_official`).
- **Re-packed jar of a known build** (same version and revision as an official
  build, different SHA, a few classes patched). When nearly every class of A
  (>= 90%) is in the jar under its own name with all its members, the match
  keeps every same-named class and member as itself first (`same-build`), and
  the source pack's rows are laid over the jar instead of re-composed: a row
  whose target class/member is in the jar as it is (same name and descriptor;
  a member whose name the source build shares counts as a JDK/library member)
  is copied verbatim, only the others go through the match, and a row it can't
  carry is dropped alone (the mods using it are flagged). Needs no data beyond
  the official pack and the user's jar. Blind spots: a patched method body with
  the same signature, and members the pack never names.
  `--source X --target X --id <pack id>` builds such an overlay of the official
  pack X itself (the launcher's `<id>-local` pack); `report.json` `identical`
  is true when the jar holds all of A unchanged.
- Rows are written with confidence >= 0.5 (`--confidence` adds a 4th column).
  A mod reference is accepted only when it passes BML's offline checks and its
  evidence wins clearly (best >= 0.5 and margin >= 0.15, or the single
  candidate >= 0.35, ...); otherwise it is flagged with a reason. Never a guess.

stdout: one JSON object per line, flushed, for a progress bar:

```
{"stage":"start","pct":0.0,"elapsed":0.0,"msg":"reading packs"}
{"stage":"model","pct":15.0,"elapsed":3.9,"msg":"models loaded"}
{"stage":"match","pct":60.0,"elapsed":5.6,"msg":"matched 28404 classes, 252736 members"}
{"stage":"mods","pct":70.0,"elapsed":6.0,"msg":"checking installed mods"}
{"stage":"write","pct":85.0,"elapsed":7.3,"msg":"writing the pack"}
{"stage":"done","pct":100.0,"elapsed":8.5,"msg":"/out/macos-6.1.8-auto1"}
```

On failure the last line is `{"stage":"error","pct":100.0,"code":N,"msg":"..."}`.
`--quiet` turns all stdout lines off. stderr gets the human log (same text
as `log.txt`).

Exit codes: `0` ok, `1` error (unreadable jar/pack, I/O), `2` bad arguments,
`3` no usable source pack for the target platform.

`report.json`:

| key | meaning |
|---|---|
| `target`, `source`, `source_model` | build keys; `"pack"` or `"jar"` for how A was built |
| `pack`, `jar_sha256` | the written pack and the target jar hash |
| `matched` | classes/members matched A→B, class counts of both sides |
| `rows` | rows per `remap/<source>__<target>` |
| `coverage` | `mods_checked`, `mods_complete` (no flagged ref), `refs_accepted`, `refs_flagged`, `accepted_pct` |
| `mods[]` | per mod: `mod`, `source`, `refs`, `accepted`, `flagged`, `flags` (`[ref, reason]`), plus `ok`/`wrong`/`false_flag` when an official pack is there to score against |
| `mods_skipped[]` | installed mods the pack does not serve, with the reason (built against the target, or against a build the source pack has no remap from) |
| `score_vs_official` | per source, C/F/M precision/recall vs the official pack (only if it exists) |

### `automap chain` (same as Python)

```
automap chain --build <KEY> <JAR> [--build <KEY> <JAR>]... --out <dir>
              [--maps <dir>] [--official <pack dir>]... [--mods <dir>]...
              [--branch KEY KEY...]... [--start-pack <dir>] [--confidence]
```

Walks the builds in order, one auto pack per step, each step starting from
the previous pack (the official one for the first build). Output layout,
`chain-report.json` and `log.txt` are the Python ones, so
`scripts/compare.py <python out> <rust out>` compares two runs row by row.

## Equivalence with Python

Same inputs, same machine (Apple M5 Pro, 15 cores), Python 3 run of
`python3 -m automap chain` vs `automap chain`. Mods: the installed BML mods
each step can serve (55, 66, 55). Scores are against the official pack where
one exists (precision / recall of the written rows), shown for the step's own
source remap.

| step | rows | C P / R | F P / R | M P / R | mod refs accepted / flagged / wrong | wall time Python | wall time Rust |
|---|---|---|---|---|---|---|---|
| macos 6.1.4 → 6.1.7 (vs official 6.1.7) | 8 remaps, identical except +1 row | 0.9940 / 0.9920 both | 0.9903 / 0.9772 both | 0.9910 / 0.9872 both | 6013 / 0 / 0 both | 137 s | 7.9 s |
| macos 6.1.7 → 6.1.8 (no official pack) | 9 remaps, identical except +1 row in 2 | – | – | – | 7194 / 0 / 0 both | 108 s | 6.9 s |
| windows 6.1.4 → 6.1.7 (vs derived windows-6.1.7) | 8 remaps, identical except +1 row | 0.9921 / 0.9920 both | 0.9868 / 0.9773 both | 0.9885 / 0.9872 both | 6564 / 0 / 0 both | 111 s | 7.7 s |

All 8 sources of each step score the same to 4 decimals. The extra row is
`H C xqK` (class `C` extends `xqK`): the official pack has it, Python drops it
because its row dict keys an H row by `(src, parent)`, which collides with the
C row of class `xqK` (`("C", "xqK")`). Rust keeps both.

`build` without the source jar vs Python `cross --a macos-6.1.4` (6.1.4 → 6.1.7):

| | C P / R | F P / R | M P / R | mods (4 built against 6.1.4) accepted / flagged / wrong | time |
|---|---|---|---|---|---|
| Python cross, compose 6.1.3→6.1.7 | 0.9998 / 0.8972 | 0.9957 / 0.5582 | 0.9988 / 0.6251 | 622 / 331 / 0 | 25 s (no pack written) |
| Rust build, macos-6.1.3 remap | 0.9998 / 0.8954 | 0.9955 / 0.5603 | 0.9989 / 0.6295 | 622 / 331 / 0 (same per mod) | 9.4 s |
| Rust build `--source-jar` | 0.9996 / 0.9919 | 0.9941 / 0.9774 | 0.9958 / 0.9873 | 6013 / 0 / 0 (all 55 mods) | 8.3 s |

So **without the source jar recall drops** to ~0.90 classes, ~0.56 fields,
~0.63 methods (no bytecode on the A side: only names kept by the obfuscator,
descriptors, hierarchy and unique shapes match). Precision stays >= 0.995 and
no mod ref is wrong, but most mods get flagged refs: on 6.1.4 → 6.1.7, 11 of
55 mods complete, 68% of refs accepted; on 6.1.7 → 6.1.8, 13 of 66 mods pass
`validate_mods.py`. With `--source-jar` it is the full chain result. The
launcher should pass the previous Bitwig's jar when it still has it (e.g. kept
before an update).

BML checks on Rust packs:

- `../automap/PR/validate_mods.py`: 65/66 mods available on the Rust
  `macos-6.1.7`, `macos-6.1.8` (chain and `build --source-jar`) and
  `windows-6.1.7` packs, same as the Python packs. The missing one is
  platform-only each time: `plugin-space-for-transport` (Windows
  `Win32Display`) on macOS, `fatyzzz-trackpad` (macOS) on Windows.
- `../automap/offline_check.sh` (BML `prepare-mod.sh` in a /tmp loader root)
  against 6.1.8 with the Rust packs, `SKIP_MODS="bte-theme-loader
  plugin-space-for-transport"` (needs installed themes / Windows only):
  `PREPARE_OK ... runtime_build=macos-6.1.8 mods=64 transforms=666
  replacement_classes=312` for both the `build --source-jar` and the chain pack.

## Limits

- Not ported: Python's `self`, `cross`, `derive`, `jardiff`, `summary`
  commands (research tools); `build` and `chain` cover pack generation.
- `build` without `--source-jar` has the lower recall above; mods built
  against a build the source pack does not list get no remap (listed in
  `mods_skipped`).
- The Windows and macOS x86_64 binaries were built but not run here.
