# Checking the 15 statements

The [mathematical guide](WHAT_TO_READ.md) separates the three unconditional deductions from the twelve conditional theorems and documents every explicit external hypothesis (`CIJPProfileData`, `BrouwerNoRetraction`, `GeneralHeatAndFredholmInputs`, and `GeneralMollifiedNSInputs`). The external self-similar profile and textbook PDE/Fredholm inputs are not constructed jointly in Lean.

## Build and compare

Run the following commands from this directory using Lean `v4.35.0`, the revisions in [lake-manifest.json](lake-manifest.json), Python 3, and the Lean toolchain binaries on `PATH`. The initial build may fetch packages and the Mathlib cache.

```bash
./scripts/check.sh --test
./scripts/check.sh
lake env lean PrintAxioms.lean
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

The first command runs the audit parser and challenge-opening self-tests. The second verifies the [frozen statement checksums](FROZEN_STATEMENTS_SHA256SUMS), scans all `.lean` sources (allowing the 15 ordered proof openings only in [RegistryChallenge.lean](RegistryChallenge.lean) while retaining forbidden-declaration checks everywhere), builds `NavierStokesPrevalence`, `RegistrySolution`, and `RegistryChallenge`, and checks Lean's axiom reports for every [mapped declaration](CLAIM_MAP.tsv) against [AUDIT.md](AUDIT.md).

[RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib, declares the shared definitions matching the first 825 lines (`82,029` bytes) of [Unified.lean](NavierStokesPrevalence/Defs/Unified.lean) byte-for-byte (re-exported by `EnergySpace.lean`, `NavierStokes.lean`, `CitedCIJP.lean`, and `TextbookInputs.lean`), and lists the 15 comparison statements. [RegistrySolution.lean](RegistrySolution.lean) publicly imports `NavierStokesPrevalence`, which exports [Statements.lean](NavierStokesPrevalence/Paper/Statements.lean); all proof modules enter `Statements.lean` solely through private imports. `RegistrySolution.lean` does not import `RegistryChallenge.lean`.

`lake comparator` verifies that the elaborated types and definitions of all 15 theorems match and use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), printing `Your solution is okay!`. For an independent check with standalone `nanoda` `0.4.32` and `con-ron`, copy [comparator.json](comparator.json) to a temporary file, set `enable_nanoda` to `false`, supply `external_kernels` pointing to the `nanoda_bin` and `con-ron` executables, and pass `--config <copy>` to `lake comparator`.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](../LICENSE).
