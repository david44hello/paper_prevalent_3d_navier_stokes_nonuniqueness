# Notes on scope

## The one outside result

Twelve of the fifteen compared theorems have the argument `c : CIJPProfileData`. It stands for the unstable self-similar solution of Cadiot, Ionescu, Jia and Palasek (arXiv:2611.27984) and asks only for consequences of Proposition 1.2, Lemma 2.10, formulas (2.89) to (2.91), and the remark at the end of their Section 2.5 that the unstable velocity is not zero. The form (2.89) of the two velocities and their axial symmetry are not part of it. WHAT_TO_READ.md lists all fields. Lean does not construct this profile. The other three theorems, `sec2_curl_cross_eq_self`, `sec6_strong_initial_trace` and `sec6_ae_centered_bound`, have no such argument.

No other outside result is assumed. Brouwer's no-retraction theorem, the bound for the Riesz transforms on $L^{5/3}$, the interpolation inequalities and the compactness theorems are proved in `Analysis/`.

Lemma 3.1, Lemma 4.1, Proposition 5.1, `sec6_switched_limit_to_suitable_LH` and `sec7_holder_and_dimH_lower_bound` also take an exponent `a` and a splitting `sp : SpectralSplitAt c a`. The splitting is a step of the paper, and `sec3_spectral_split_and_lyapunov` proves that such a pair exists for every profile. Theorem 1.1 and Corollary 7.1 do not have these arguments.

## Reading the main theorems

- `theorem_1_1a` to `theorem_1_1d` belong to Theorem 1.1. The labels (a) to (d) are those of the Lean files. The paper prints the theorem undivided and states density in the text after it. The field $\psi$ is chosen before the background $g$ and the point $x$.
- "At most one solution" in part (c) refers to global suitable Leray–Hopf solutions. If there is at most one Leray–Hopf solution from an initial velocity, there is at most one suitable one. So the initial velocities with a unique Leray–Hopf solution are Haar null as well. This remark is not a statement in Lean.
- `theorem_1_1c` names a witness for the initial velocities without a continuum, and `corollary_7_1` for the complement of its prevalent set: the image of Lebesgue measure on the unit cube under translation of the field (`translationCubeMeasure`). For the initial velocities with at most one solution the statement names no witness.
- Corollary 7.1 uses the Hausdorff dimension of Mathlib (`dimH`) for the set of solutions in $L^2((0, T) \times \mathbb{R}^3)$.
- The results are not statements about probability one for a given distribution of initial velocities, about Baire category, or about smooth initial velocities.

## Conventions

- At each time the velocity of a solution is an element of `Lp` with values in `EuclideanSpace ℝ (Fin 3)`. The profile and the local solutions of Lemma 3.1 are functions. Weak derivatives, the pressure and the equations are tested against smooth functions with compact support.
- `CIJPProfileData` contains no pressure. The equations (2.91) are stated with the Leray projection.
- `F` in Section 3 contains only the modes that grow faster than $e^{a\tau}$. The unstable mode of the profile has the smaller rate $\lambda < a$ and is not in `F`. `F = {0}` is allowed. In that case Proposition 5.1 does not need Brouwer's theorem.
- A solution of (8) in Lemma 4.1 and Proposition 5.1 (`IsRegularizedSolution`) satisfies the energy identity (9) by definition. The library proves (9) for the solutions that it constructs (`HeatSol.energy_drift`).
- `sec7_holder_and_dimH_lower_bound` gives a family of solutions for each $T$. It does not say that the family is the same for all $T$.
- Lemma A.1 is not a compared theorem of its own. The inclusion of $F$ in $H^1$ and the action of $L$ are fields of `SpectralSplitAt`. The compactness of $T(1) - T_0(1)$ is proved in `Analysis/Volterra.lean`.
- Statements such as "for all small $t$" are written with a threshold that exists, for example `∃ T_str`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
