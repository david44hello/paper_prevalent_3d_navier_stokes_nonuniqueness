# Unforced 3D Navier-Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Release:** `v5` (December 22, 2026, 11:00 UTC). Lean 4 proofs completed: the cited self-similar profile is now their only outside input. All text of the paper except the version lines and Footnote 2 is unchanged from v4. First version: December 20, 2026, 19:45 UTC.
**Preprint:** [Zenodo (`v5`): 10.5281/zenodo.25522505](https://doi.org/10.5281/zenodo.25522505) · [Latest version (Zenodo): 10.5281/zenodo.25461556](https://doi.org/10.5281/zenodo.25461556) · [Hexagon 2612.05263](https://hexagonmath.org/2612.05263)
**GitHub release tag:** [`v5`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/v5) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps)

[Read the `v5` paper](paper/prevalent_3d_navier_stokes_nonuniqueness_v5.pdf) · [`v5` LaTeX source](paper/prevalent_3d_navier_stokes_nonuniqueness_v5.tex)

## Abstract

We prove that uniqueness of Leray–Hopf solutions of the unforced incompressible Navier–Stokes equations on three-dimensional Euclidean space fails for almost every initial velocity of finite energy. We mean “almost every” in the sense of prevalence, an analogue of the Lebesgue notion in infinite dimensions. For Leray–Hopf solutions without force, earlier work gave nonuniqueness only for special initial velocities. We fix one compactly supported field, with energy and support as small as we like, and add it to any divergence-free velocity of finite energy. For almost every choice of its center, we have a continuum of global suitable Leray–Hopf solutions, and any two of them differ on every initial time interval. For a prevalent set of initial velocities, the set of solutions has infinite Hausdorff dimension in the space-time $L^2$ metric on every finite initial time interval. We start from the unstable self-similar profile of Cadiot, Ionescu, Jia, and Palasek. The added field is singular at its center, so our theorem is about rough initial velocities.

## Lean 4 Verification

Lean 4 source: [`lean/`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/v5/lean) (checked with `lake comparator` using `nanoda` 0.4.32). 3 of 15 checked statements are proved unconditionally (the Section 2 curl identity, the Section 6 strong initial attainment from the weak limit and norm bound, and the Section 6 almost-everywhere centered bound), and 12 (the Section 2 localization and defect bound, the Section 3 spectral split and expanding norm, Lemma 3.1, Lemma 4.1, Proposition 5.1, the Section 6 passage to suitable Leray–Hopf solutions, four statements for Theorem 1.1 and its consequences covering every qualifying center, almost every center, Haar nullity, and density, the Section 7 separation and Hausdorff-dimension lower bound, and Corollary 7.1) are proved from one cited result (the self-similar profile of Cadiot, Ionescu, Jia, and Palasek (2026), Proposition 1.2, Lemma 2.10, formulas (2.89)–(2.91), and Section 2.5) passed as a theorem input (not formalized in Lean, and not a custom Lean axiom).

## How to Check the Lean Files

The instructions are in [`lean/README.md`](lean/README.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) lists the Lean name of each checked statement. The section, theorem, and equation numbers in these files are the same in all versions since `v2`.

## Contents

- `paper/prevalent_3d_navier_stokes_nonuniqueness_v5.pdf`: the paper (`v5`, 18 pages; MD5 `e9c964691600bb7726d949b8d19138e0`)
- `paper/prevalent_3d_navier_stokes_nonuniqueness_v5.tex`: complete LaTeX source in one file (`v5`; MD5 `f8753d96e9ce986c59b580b3993aba40`)
- `lean/`: the Lean 4 (`v4.35.0`) files, with the challenge (`RegistryChallenge.lean`) and configuration (`comparator.json`) for `lake comparator`
- `CITATION.cff`: citation metadata
- `SHA256SUMS`: SHA-256 checksums for the `v5` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 19:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980976** (`2026-12-20 20:06:08 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v2/SHA256SUMS.txt) (65 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 04:43:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981019** (`2026-12-21 05:07:04 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v3/SHA256SUMS.txt) (65 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 05:27:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981139** (`2026-12-22 06:17:24 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v4/SHA256SUMS.txt) (65 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 07:30:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981148** (`2026-12-22 08:45:20 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v5/SHA256SUMS.txt) (190 files: PDF, TeX source, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-22 11:05:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981167** (`2026-12-22 11:27:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
