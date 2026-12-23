# Unforced 3D Navier–Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25461556](https://doi.org/10.5281/zenodo.25461556)).

The paper is about the incompressible Navier–Stokes equations in $`\mathbb{R}^3`$ without a force. $`H`$ is the space of divergence-free velocity fields of finite energy. To every field in $`H`$ one can add one fixed small field, centred at almost any point, and the new initial velocity has a continuum of global suitable Leray–Hopf solutions. Any two of them differ on every initial time interval.

## What is assumed

The only outside result that is assumed is `CIJPProfileData`, and twelve of the fifteen theorems have it as an argument. It is the unstable self-similar solution found by Cadiot, Ionescu, Jia and Palasek ([arXiv:2611.27984](https://arxiv.org/abs/2611.27984)), and the hypothesis asks only for consequences of what their paper states: Proposition 1.2, Lemma 2.10, formulas (2.89) to (2.91), and the remark at the end of Section 2.5 that the unstable velocity is not zero. Everything else is proved here, including the facts on the heat equation, the pressure, compactness and the mollified equations that the paper uses.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and fifteen theorems. It imports Mathlib only. The library in `lean/NavierStokesPrevalence/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

1. **Immediate branching** (Theorem 1.1): `theorem_1_1a`, `theorem_1_1b`, `theorem_1_1c`, `theorem_1_1d`. For every $`\eta > 0`$ there is one field $`\psi \in H`$ of norm less than $`\eta`$, supported in the ball of radius $`\eta`$, such that for every $`g \in H`$ and almost every $`x \in \mathbb{R}^3`$ the initial velocity $`g + \psi(\cdot - x)`$ has a continuum of global suitable Leray–Hopf solutions that are pairwise different on every interval $`(0, T)`$ with $`T > 0`$. The initial velocities without this property form a Haar-null set, and so do those with at most one such solution. The initial velocities with this property are dense.
2. **Infinite Hausdorff dimension** (Corollary 7.1): `corollary_7_1`. For prevalent initial velocities the set of solutions on $`(0, T)`$ has infinite Hausdorff dimension in $`L^2((0, T) \times \mathbb{R}^3)`$ for every $`T > 0`$.
3. **The steps of the proof:** `sec2_curl_cross_eq_self`, `sec2_localized_field_and_defect`, `sec3_spectral_split_and_lyapunov`, `lemma_3_1`, `lemma_4_1`, `proposition_5_1`, `sec6_strong_initial_trace`, `sec6_ae_centered_bound`, `sec6_switched_limit_to_suitable_LH`, `sec7_holder_and_dimH_lower_bound`.

"Prevalent" and "Haar null" are meant in the sense of Hunt, Sauer and Yorke. The theorems do not say that a random initial velocity has this property with probability one for every given distribution, and they say nothing about smooth initial velocities.

Start with the [README of the `lean` folder](lean/README.md). It links to a guide that explains the definitions, the structure of the proofs and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
