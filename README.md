# Prevalent Nonuniqueness and Infinite-Dimensional Solution Sets for Unforced 3D Navier–Stokes

Dave Goel

This Lean 4 development compares all **15 declarations** from [Unforced 3D Navier-Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions](https://doi.org/10.5281/zenodo.25461556) (second edition, [v2](https://doi.org/10.5281/zenodo.25471314)). Three supporting statements are proved unconditionally from Mathlib (`sec2_curl_cross_eq_self`, `sec6_strong_initial_trace`, and `sec6_ae_centered_bound`). Twelve statements — including Theorem 1.1 (a)–(d), Lemma 3.1, Lemma 4.1, Proposition 5.1, the Section 6 switched-approximation global suitable Leray–Hopf construction, the Section 7 multi-center space-time `L^2` Holder separation and finite Hausdorff-dimension lower bound, and Corollary 7.1 — are proved conditionally from explicit theorem parameters with zero custom Lean axioms.

Given an unstable self-similar Navier–Stokes profile and eigenmode (`CIJPProfileData`, from Cadiot, Ionescu, Jia and Palasek, 2026) together with strictly profile-independent textbook inputs (`BrouwerNoRetraction`, `GeneralHeatAndFredholmInputs`, and `GeneralMollifiedNSInputs`), the Lean proofs establish:

- Cutoff localization of the singular degree `-1` core inside an arbitrarily small ball `B_eta(0)` with arbitrarily small energy and uniform `L^2` defect bounds (`Section 2`).
- Existence of a spectral gap exponent `a` in `(lambda, 1/4)`, Lyapunov norm equivalence and nonincrease under `e^{-tau A}` for `tau >= 0` on the fast subspace `F` (permitting `F = {0}`), and global recovery from local `L^2(B_R)` bounds, continuous test pairings, and prescribed weak initial trace on the linearized equation (`Section 3`, `Lemma 3.1`).
- Compactness and strictness of the centered energy functional under both bootstrap bounds (`supCenteredEnergy <= M^2` and `lyapNorm(rescaledProjCoord) <= 1`) on spatially mollified equations with `m >= 1` separated centers (`Section 4`, `Lemma 4.1`) and finite-dimensional shooting (`Section 5`, `Proposition 5.1`).
- Switched-approximation global suitable Leray–Hopf solutions with strong initial attainment, a single small localized field `psi` fixed before the background giving continuum immediate branching at every qualifying center and almost every center for every `g` in `H = L^2_sigma(R^3)`, Haar nullity of failure and of at-most-one suitable velocity witnessed by a compactly supported translation measure, and density in `H` (`Section 6`, `Theorem 1.1`).
- Multi-center space-time `L^2` Holder separation with a common `m`-independent exponent and a single small field `Psi` whose translation measure witnesses prevalence of infinite Hausdorff dimension of `S_T(v)` for every `0 < T < infty` (`Section 7`, `Corollary 7.1`).

## Scope and explicit assumptions

Read [the guide](lean/WHAT_TO_READ.md) for the exact boundary between proved paper deductions and explicit external inputs, and [the claim map](lean/CLAIM_MAP.tsv) for the 15 declaration names. The external self-similar profile and textbook PDE/Fredholm theorems are passed strictly as explicit theorem hypotheses and are not constructed jointly in Lean; `NonVacuity.lean` checks seven individual structural ingredients only. Prevalence does not imply probability one under arbitrary preassigned distributions on initial velocities, Baire genericity, or nonuniqueness for smooth initial data.

## Checking the proofs

Start in [lean](lean/README.md) with Lean and Mathlib `v4.35.0`. [The comparison statements](lean/RegistryChallenge.lean) import only Mathlib and contain one intentional proof opening per compared theorem. [The solution](lean/RegistrySolution.lean) exports the library proofs. The [configuration](lean/comparator.json) permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and lists no unspecified definitions.

This package builds on the [published v2 proof library](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/commit/e78db961f92341e1a1028371d9da199a3d5c8e7d). It splits `Section6Switched.lean` (`15,977` lines) into `Section6SwitchedSetup.lean` and `Section6Switched.lean` (both well below the 10,000-line per-file source limit), consolidates the shared definitions in `NavierStokesPrevalence/Defs/Unified.lean` (matching the definition prefix of `lean/RegistryChallenge.lean` byte-for-byte, re-exported by the four original definition modules) while preserving all 15 theorem statements and proofs, and packages the self-contained registry challenge and [metadata](lean/formalization.yaml).

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).
