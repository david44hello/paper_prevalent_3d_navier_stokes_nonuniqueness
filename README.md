# Unforced 3D Navier-Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026 — Zenodo draft reserved 2026-12-21, 04:26 UTC; adds Lean 4 formalization, mathematics unchanged from `v1`; first version December 20, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25471314](https://doi.org/10.5281/zenodo.25471314) · [Latest version (Zenodo): 10.5281/zenodo.25461556](https://doi.org/10.5281/zenodo.25461556)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/v2) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/main/timestamps)

[Read the `v2` paper](paper/prevalent_3d_navier_stokes_nonuniqueness_v2.pdf) · [`v2` LaTeX source](paper/prevalent_3d_navier_stokes_nonuniqueness_v2.tex)

## Abstract

For every divergence-free initial velocity of finite kinetic energy on three-dimensional Euclidean space, adding one fixed compactly supported field centered at almost any point produces a continuum of global suitable Leray–Hopf solutions of the unforced incompressible Navier–Stokes equations. The field can have arbitrarily small energy and support. The solutions differ on every initial time interval. In particular, the set of initial velocities with a unique Leray–Hopf solution is Haar null in the full energy space. In fact, for prevalent data the solution set has infinite Hausdorff dimension in the space-time $L^2$ metric on every finite initial interval. We use an unstable self-similar profile of Cadiot, Ionescu, Jia and Palasek. A centered energy bound and finite-dimensional shooting allow an arbitrary rough exterior without requiring its evolution to be unique. The added field is singular at its center. These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) given the stated hypotheses, checked with `lake comparator` using `nanoda 0.4.32` ([`lean/`](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/v2/lean), `15` compared statements):
- **3 of 15** checked statements are proved unconditionally: the Section 2 curl identity, Section 6 strong initial attainment from the weak limit and norm bound, and Section 6 almost-everywhere centered bound.
- **12 of 15** checked statements (Section 2 localization and defect bound, Section 3 spectral split and Lyapunov norm, Lemma 3.1, Lemma 4.1, Proposition 5.1, Section 6 switched-limit suitable Leray–Hopf construction, four statements for Theorem 1.1 and its consequences [branching at every qualifying center, almost-everywhere branching, Haar nullity, and density], Section 7 multi-center separation and Hausdorff-dimension lower bound, and Corollary 7.1) are proved from explicit cited self-similar profile (Cadiot–Ionescu–Jia–Palasek, 2026) and standard textbook hypotheses (Brouwer's no-retraction theorem, heat/Volterra/Fredholm spectral and weak-to-mild theory, mollified Navier–Stokes well-posedness, Calderón–Zygmund pressure, local energy, Gagliardo–Nirenberg, and Aubin–Lions/Leray–Hopf compactness) passed as theorem inputs rather than custom Lean axioms.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Contents

- `paper/prevalent_3d_navier_stokes_nonuniqueness_v2.pdf` — Preprint PDF (`v2`, 11 pages; MD5 `156497c97d6465a0348d2acd7f2e61d1`)
- `paper/prevalent_3d_navier_stokes_nonuniqueness_v2.tex` — Complete standalone LaTeX source (`v2`; MD5 `393d08b728f4e205984b83965b629a8a`)
- `lean/` — Lean 4 (`v4.35.0`) formalization (`15` compared statements: `3` unconditional + `12` from explicit theorem inputs)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 19:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980976** (`2026-12-20 20:06:08 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (65 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 04:43:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981019** (`2026-12-21 05:07:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
