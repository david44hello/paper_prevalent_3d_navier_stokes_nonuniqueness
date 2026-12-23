# Lean 4 formalization: Unforced 3D Navier–Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions

This folder proves the main results of the paper for actual global suitable Leray–Hopf solutions on $\mathbb{R}^3$.

- **Theorem 1.1** (a continuum of solutions after adding one small field at almost any point, Haar-null exceptions, density): proved from the cited profile.
- **Corollary 7.1** (infinite Hausdorff dimension of the solution set for prevalent initial velocities): proved from the cited profile.
- **Lemma 3.1, Lemma 4.1, Proposition 5.1** and the steps of Sections 2, 3, 6 and 7: proved from the cited profile, except three statements that do not need it.

The only outside result that is assumed is `CIJPProfileData`, the self-similar profile of Cadiot, Ionescu, Jia and Palasek (2026). It asks only for consequences of what their paper states. All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the fifteen compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The comparator checks that the library proves exactly the statements of the challenge.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
