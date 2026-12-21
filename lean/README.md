# Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness).

This directory contains the Lean 4 (`v4.35.0`) formalization of the main results of *Unforced 3D Navier-Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions* (Theorem 1.1, Lemma 3.1, Lemma 4.1, Proposition 5.1, Corollary 7.1, and supporting section deductions), proved given the cited self-similar profile of Cadiot–Ionescu–Jia–Palasek (Proposition 1.2, Lemma 2.10, (2.89)–(2.91)) and explicitly stated standard textbook topology and three-dimensional PDE primitives.

For the full scope, claim map, and exact list of given inputs, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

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
