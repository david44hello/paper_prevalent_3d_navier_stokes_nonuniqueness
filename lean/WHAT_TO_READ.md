# What to read

This guide explains what the Lean files prove about *Unforced 3D Navier–Stokes Splits Almost Every Finite-Energy Flow Into Infinitely Many Solutions* and where to look. Section and equation numbers are those of version 4 of the paper ([doi:10.5281/zenodo.25516692](https://doi.org/10.5281/zenodo.25516692)). Footnote 2 of version 4 describes an earlier state of the Lean files, which had more hypotheses.

## The short version

1. The main results are Theorem 1.1 and Corollary 7.1, in `NavierStokesPrevalence/Paper/Statements.lean`. They speak about actual global suitable Leray–Hopf solutions with initial velocities in $H = L^2_\sigma(\mathbb{R}^3)$.
2. One outside result is assumed: the unstable self-similar profile of Cadiot, Ionescu, Jia and Palasek (arXiv:2611.27984). It is the structure `CIJPProfileData`, and it appears as the argument `c` of twelve of the fifteen theorems. It asks only for consequences of what their paper proves. They are listed below.
3. To trust the result you need to read the statements in `Paper/Statements.lean`, the definitions in `Defs/Unified.lean`, and the structure `CIJPProfileData`. Lean checks the rest.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `Defs/Unified.lean` with the same text and states the fifteen theorems with open proofs. It imports Mathlib only. `RegistrySolution.lean` imports the library, which proves the same statements under the same names.

| Paper | Lean, in `Paper/Statements.lean` | Uses the profile |
| --- | --- | --- |
| Section 2, curl identity | `sec2_curl_cross_eq_self` | no |
| Section 2, localized field and defect | `sec2_localized_field_and_defect` | yes |
| Section 3, spectral splitting and expanding norm | `sec3_spectral_split_and_lyapunov` | yes |
| Lemma 3.1 | `lemma_3_1` | yes |
| Lemma 4.1 | `lemma_4_1` | yes |
| Proposition 5.1 | `proposition_5_1` | yes |
| Section 6, strong attainment of the initial velocity | `sec6_strong_initial_trace` | no |
| Section 6, condition (2) at almost every point | `sec6_ae_centered_bound` | no |
| Section 6, passage to suitable solutions | `sec6_switched_limit_to_suitable_LH` | yes |
| Theorem 1.1 | `theorem_1_1a`, `theorem_1_1b`, `theorem_1_1c`, `theorem_1_1d` | yes |
| Section 7, separation and lower bound for the dimension | `sec7_holder_and_dimH_lower_bound` | yes |
| Corollary 7.1 | `corollary_7_1` | yes |

## The hypothesis

`CIJPProfileData` contains the following and nothing else.

| Field | In arXiv:2611.27984 |
| --- | --- |
| `U`, `Phi`, `lam`, `lam_bounds` | the velocities of the profile and of the unstable mode: (2.89). The eigenvalue between 0.23 and 0.24: Proposition 1.2 |
| `U_smooth`, `U_div_free`, `Phi_smooth`, `Phi_div_free` | Lemma 2.10. Zero divergence follows from the form (2.89) |
| `Phi_ne_zero` | the mode is not zero: end of Section 2.5 |
| `diff_decay_all`, `Phi_decay_all` | the decay (2.90) of all derivatives. `cijpU0` is the explicit leading field of (2.89) |
| `U_equation`, `Phi_equation` | the stationary equations (2.91), with the Leray projection on $L^2$ |

The equations for the pressure, the equation in physical time and the properties of the leading field are consequences. They are proved in `Analysis/Profile.lean`.

## The definitions

All are in `Defs/Unified.lean`.

1. **Space and prevalence.** `EnergySpace` is $H$. `tauH` is translation, `CenteredBound` is condition (2) at a point, and `IsHaarNull` and `IsPrevalent` follow Hunt, Sauer and Yorke.
2. **Solutions.** `IsGlobalSuitableLerayHopfSolution` asks for the equation in distributions, the energy inequality from time zero and from almost every later time, the local energy inequality, strong convergence to the initial velocity, weak continuity at positive times, bounded energy on finite intervals, and a gradient in $L^2$ and a pressure in $L^{5/3}$ on finite time strips. `HasContinuumSolutions v` says that a family indexed by $[-1, 1]$ starts from `v` and that any two members differ on every $(0, T)$ with $T > 0$. `HasUniqueSolution v` says that at most one velocity of this kind starts from `v`.
3. **The construction.** `uStar`, `XMode`, `approxProfile` and `defectTensor` are the objects of Section 2. `SpectralSplitAt` is the splitting of Section 3, `IsRegularizedSolution` is equation (8) with the energy identity (9), and `centeredEnergy` is (10).

`SmoothRadialCutoff` asks for a smooth function that is 0 on the ball of radius 1/2 and 1 outside the unit ball. It does not ask for rotational symmetry, because no proof needs it.

## From the estimate to the main theorems

Take $m$ separated centres at which $g$ satisfies condition (2). `sec6_switched_limit_to_suitable_LH` gives, for every $b \in [-1, 1]^m$, a global suitable solution $u_b$, and all of them start from the same initial velocity. In the ball of radius $R\sqrt t$ around a centre, $u_b(t)$ differs in $L^2$ from its explicit approximation by at most a constant, which depends on $R$, times $t^{a + 1/4}$ for small $t$. Around the centre where $|b_i - b'_i|$ is largest, the approximations for $b$ and $b'$ differ by at least a constant times $|b - b'|\, t^{\lambda + 1/4}$, for a fixed large $R$ and small $t$. Here $|b - b'|$ is the maximum norm. Since $\lambda < a$, this difference is larger at small times, so $u_b \ne u_{b'}$ on every interval $(0, T)$ if $b \ne b'$. With one centre this gives the continuum in Theorem 1.1. Condition (2) holds at almost every point, so for each $g$ almost every translate of $\psi$ has this property. The translates of $\psi$ are therefore a witness for the Haar-null set in part (c).

For Corollary 7.1, $m \ge 1$ such centres give $m$ parameters, and the same comparison bounds the dimension of the solution set from below by $m\alpha$, where $\alpha > 0$ does not depend on $m$. The field $\Psi$ is a sum of countably many small fields with disjoint supports. For almost every translate, condition (2) holds at all its centres, so this holds for every $m$ and the dimension is infinite.

## How the proofs are organized

The files in `Proofs/` follow the paper section by section. `Paper/Statements.lean` derives the fifteen theorems from them.

| Paper | Files in `Proofs/` |
| --- | --- |
| Section 2 | `DyadicShells`, `Section2Curl`, `Section2Cutoff` |
| Section 3 | `Section3Lyapunov`, `Section3Lemma31`, `Section3Lemma31Full`, `Section3Spectral` |
| Section 4 | the files `Section4...` |
| Section 5 | `Section5Shooting`, `Section5Prop51` |
| Section 6 and Theorem 1.1 | `Section6SwitchedSetup`, `Section6Switched`, `Section6StrongTrace`, `LebesgueDiff`, `EnergySpaceProps`, `HaarNullPrevalence` |
| Section 7 | `HausdorffDim`, `MultiCenterDim` |

They use analytic facts through two structures and the statement `BrouwerNoRetraction` in `Defs/AnalyticFacts.lean`. The folder `Analysis/` constructs the constants and the pressure map and proves all other fields. No compared theorem takes them as a hypothesis.

| Fact | File in `Analysis/` |
| --- | --- |
| The Fourier transform on $L^2$ fields, multipliers, the Leray projection | `Fourier` |
| Pressure, equations in physical time and leading field of the profile | `Profile` |
| Heat semigroup in similarity variables with compact drift | `HeatDrift` |
| Volterra equation for the perturbed semigroup | `Volterra` |
| Spectral splitting of the semigroup at time one | `FredholmRiesz` |
| Liouville theorem for fields orthogonal to all solenoidal tests, uniqueness for the heat equation | `HeatTests` |
| Recovery of a solution in $H$ from local bounds | `ForcedHeat`, `Recovery`, `Separation` |
| Mollified equations: existence, uniqueness, continuous dependence, global solutions | `Mollified` |
| Pressure from the Riesz transforms, and the bound of the Riesz transforms on $L^{5/3}$ | `RieszPressure`, `RieszBound` |
| Local energy identity | `LocalEnergy` |
| Interpolation inequalities on balls and on the whole space | `BallInterpolation`, `Interpolation` |
| Local compactness in space and time | `AubinLions` |
| Compactness of suitable solutions, extension of the energy inequality to time zero | `LerayHopf`, `EnergyExtension` |
| Brouwer's no-retraction theorem | `Brouwer` |

`Proofs/NonVacuity.lean` shows that some of the smaller structures can be realized. It does not construct the profile.

## Where the Lean proof differs from the paper

1. **The perturbed semigroup (Section 3.1).** The paper solves the integral equation on a short time interval and iterates. The Lean proof uses one contraction on $[0, N]$, for each $N$, in a norm with an exponential weight in time. For the compactness of the drift kernel it approximates in $L^2$ by simple functions where the paper uses Hilbert–Schmidt operators.
2. **Recovery from local bounds (Lemma 3.1).** The paper identifies the solution with the heat integral through the curl, the backward heat evolution of Schwartz functions and the mean value inequality. The Lean proof pairs the difference with translated solenoidal tests. The pairing solves the heat equation classically, starts at zero and grows at most linearly, so it vanishes by the maximum principle. A Liouville theorem for divergence-free fields of growth $R^d$, $d < 1$, that are orthogonal to all solenoidal tests finishes the proof.
3. **The forced heat equation.** The paper writes the solution with the heat kernel. The Lean proof cuts off high frequencies, solves linear equations with bounded operators, and passes to the limit with the energy identity.
4. **Compactness in space and time (Section 4 and Appendix B).** The paper approximates the inclusion of $H^1$ into $L^2$ on a ball by projections and extracts a diagonal sequence. The Lean proof bounds the $L^2$ norm on a ball by a small multiple of the $H^1$ norm on a larger ball plus finitely many pairings, and it uses weak compactness in one weighted space.
5. **Interpolation.** The estimate of the $L^{10/3}$ norm on balls is proved by an extension across the sphere by inversion and the Sobolev inequality of Mathlib.
6. **Brouwer's theorem (Proposition 5.1).** The paper cites it. The Lean proof uses the change of variables formula for $x + F(x)$ and the fact that the determinant is a polynomial in the size of $F$.
7. **Local energy identity (Section 4).** The paper smooths in time. The Lean proof tests the equation with the sum of the solution and its shift in time, averages, and lets the shift go to zero.
8. **The regularized equations (Section 4).** The paper solves on short time intervals and continues with Gronwall's inequality. The Lean proof cuts the mollified velocity off at a large norm, solves on the whole interval with one fixed point, and removes the cutoff with the energy bound.
9. **The pressure far from its source (Appendix B).** The paper uses the kernel bound $C|y|^{-3}$. The Lean proof derives this bound from a dyadic sum of smooth pieces of the symbol.
10. **The bound of the Riesz transforms on $L^{5/3}$ (Appendix B).** The paper cites it. The Lean proof writes a Riesz transform as an average of Hilbert transforms along lines and bounds those with Cauchy's theorem.
11. **The spectral splitting (Section 3.1).** The paper cites analytic Fredholm theory and the spectral radius formula. The Lean proof shows directly that the spectrum of $T(1)$ outside a disk of radius larger than $e^{-1/4}$ is finite, defines the projection as a contour integral of the resolvent, and reads the growth bounds from the contours.

None of these changes a statement of the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
