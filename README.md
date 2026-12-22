# Unforced 3D Navier-Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Release:** `v4` (December 22, 2026, 07:30 UTC). Footnote 2 and the matching Lean 4 scope texts corrected: they now name the steps argued in the paper that the Lean 4 files take as inputs. Scope of earlier work made precise in the abstract and Figure 1; one limitation and one credit added. Theorems, proofs, and Lean 4 code are unchanged from v3. First version: December 20, 2026, 19:45 UTC.
**Preprint:** [Zenodo (`v4`): 10.5281/zenodo.25516692](https://doi.org/10.5281/zenodo.25516692) · [Latest version (Zenodo): 10.5281/zenodo.25461556](https://doi.org/10.5281/zenodo.25461556) · [Hexagon 2612.05263](https://hexagonmath.org/2612.05263)
**GitHub release tag:** [`v4`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/v4) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps)

[Read the `v4` paper](paper/prevalent_3d_navier_stokes_nonuniqueness_v4.pdf) · [`v4` LaTeX source](paper/prevalent_3d_navier_stokes_nonuniqueness_v4.tex)

## Abstract

We prove that uniqueness of Leray–Hopf solutions of the unforced incompressible Navier–Stokes equations on three-dimensional Euclidean space fails for almost every initial velocity of finite energy. We mean “almost every” in the sense of prevalence, an analogue of the Lebesgue notion in infinite dimensions. For Leray–Hopf solutions without force, earlier work gave nonuniqueness only for special initial velocities. We fix one compactly supported field, with energy and support as small as we like, and add it to any divergence-free velocity of finite energy. For almost every choice of its center, we have a continuum of global suitable Leray–Hopf solutions, and any two of them differ on every initial time interval. For a prevalent set of initial velocities, the set of solutions has infinite Hausdorff dimension in the space-time $L^2$ metric on every finite initial time interval. We start from the unstable self-similar profile of Cadiot, Ionescu, Jia, and Palasek. The added field is singular at its center, so our theorem is about rough initial velocities.

## Lean 4 Verification

Lean 4 source: [`lean/`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/v4/lean) (checked with `lake comparator` using `nanoda` 0.4.32). 3 of 15 checked statements are proved unconditionally (the Section 2 curl identity, the Section 6 strong initial attainment from the weak limit and norm bound, and the Section 6 almost-everywhere centered bound), and 12 (the Section 2 localization and defect bound, the Section 3 spectral split and expanding norm, Lemma 3.1, Lemma 4.1, Proposition 5.1, the Section 6 passage to suitable Leray–Hopf solutions, four statements for Theorem 1.1 and its consequences covering every qualifying center, almost every center, Haar nullity, and density, the Section 7 separation and Hausdorff-dimension lower bound, and Corollary 7.1) are proved from explicit hypotheses, namely the self-similar profile of Cadiot, Ionescu, Jia, and Palasek (2026), standard theorems (Brouwer's no-retraction theorem, the Riesz-transform formula and Calderón–Zygmund bounds for the pressure, Gagliardo–Nirenberg interpolation, and density of solenoidal test fields), several steps argued in this paper rather than formalized in Lean (two short deductions from the cited profile, the compact drift kernel, Volterra semigroup, Fredholm–Riesz decomposition behind the spectral split, and weak-to-mild uniqueness for the linearized flow, the local-to-global recovery in the proof of Lemma 3.1, the well-posedness and local energy identity of the mollified equations, local compactness and the final Leray–Hopf limit passage, and the extension of the energy inequalities to time zero), and the joint measurability of the solutions in time and space, which the paper takes for granted, all passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

## How to Check the Lean Files

The instructions are in [`lean/README.md`](lean/README.md) and [`comparator/README.md`](comparator/README.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) lists the Lean name of each checked statement. The section, theorem, and equation numbers in these files are the same in `v2`, `v3`, and `v4`.

## Contents

- `paper/prevalent_3d_navier_stokes_nonuniqueness_v4.pdf`: the paper (`v4`, 18 pages; MD5 `b3cef6bfa77a83730b810ab145aedb96`)
- `paper/prevalent_3d_navier_stokes_nonuniqueness_v4.tex`: complete LaTeX source in one file (`v4`; MD5 `8b0e817f48cc6577219248e3a682be54`)
- `lean/`: the Lean 4 (`v4.35.0`) files; code unchanged from `v2`, scope notes in the guides corrected in `v4`
- `comparator/`: the `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide
- `CITATION.cff`: citation metadata
- `SHA256SUMS`: SHA-256 checksums for the `v4` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 19:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980976** (`2026-12-20 20:06:08 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v2/SHA256SUMS.txt) (65 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 04:43:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981019** (`2026-12-21 05:07:04 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v3/SHA256SUMS.txt) (65 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 05:27:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981139** (`2026-12-22 06:17:24 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps/v4/SHA256SUMS.txt) (65 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 07:30:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981148** (`2026-12-22 08:45:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
