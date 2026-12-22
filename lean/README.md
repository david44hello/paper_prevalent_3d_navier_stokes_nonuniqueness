# Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness).

This directory contains the Lean 4 (`v4.35.0`) formalization of the main results of *Unforced 3D Navier-Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions* (Theorem 1.1, Lemma 3.1, Lemma 4.1, Proposition 5.1, Corollary 7.1, and supporting section deductions), proved from explicit hypotheses: the cited self-similar profile of Cadiot–Ionescu–Jia–Palasek (Proposition 1.2, Lemma 2.10, (2.89)–(2.91)), standard theorems, several steps argued in the paper and not formalized here, and one measurability fact that the paper takes for granted. They are listed in [AUDIT_NOTES.md](AUDIT_NOTES.md), Section 2.

For the full scope and the claim map, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 (`v4.35.0`) via `elan`, then run from `lean/`:

```bash
./scripts/check.sh
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
