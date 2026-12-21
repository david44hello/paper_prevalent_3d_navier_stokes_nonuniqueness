# Comparator Verification

This directory provides the `lake comparator` challenge (`Challenge.lean`), workspace configuration (`lakefile.toml`), and theorem manifest (`comparator.json`) matching the 15 statements in `lean/NavierStokesPrevalence/Paper/Statements.lean`.

## Staging a Comparator Run

Create a fresh temporary directory combining the Lean library and the comparator files:

```bash
STAGE="$(mktemp -d)"
cp -a lean/NavierStokesPrevalence lean/NavierStokesPrevalence.lean \
      lean/lean-toolchain lean/lake-manifest.json "$STAGE/"
cp -a comparator/Challenge.lean comparator/lakefile.toml \
      comparator/comparator.json "$STAGE/"
cd "$STAGE"
```

If using a pre-populated offline package cache, materialize `.lake/packages` inside `$STAGE` as a real directory (not a symlink pointing outside `$STAGE`, since `lake comparator` sandboxes builds with `bwrap`).

## Checker Modes

1. **Default comparator check** (uses unchanged `comparator.json` with `enable_nanoda: true`, resolving `nanoda_bin` from `PATH`, plus Lean's default kernel):

```bash
lake comparator
```

2. **Paranoid comparator check** (uses unchanged `comparator.json` and runs Lean's default kernel plus all bundled external checkers: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`):

```bash
lake comparator --paranoid
```

3. **Standalone `nanoda` (`0.4.32`) check** (without `--paranoid`, so only the named standalone `nanoda_bin` and Lean's default kernel run): copy `comparator.json` to `standalone.json`, delete `"enable_nanoda"`, add `"external_kernels": {"nanoda": ["/absolute/path/to/nanoda_bin"]}`, and run:

```bash
lake comparator --config=standalone.json
```

All three commands exit `0` and print `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
