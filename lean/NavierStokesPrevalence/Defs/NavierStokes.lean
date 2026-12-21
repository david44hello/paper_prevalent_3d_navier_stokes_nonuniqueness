-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! ## Global Suitable Leray--Hopf Solutions and Space-Time Solution Sets -/

/-- Space-time Lebesgue measure on `(0, T) × ℝ³`. -/
noncomputable def SpaceTimeMeasure (T : ℝ) : Measure (ℝ × Space3) :=
  (volume.restrict (Set.Ioo (0 : ℝ) T)).prod (volume : Measure Space3)

/-- The space-time Hilbert/metric space `L²((0, T) × ℝ³; ℝ³)`. -/
abbrev SpaceTimeL2 (T : ℝ) : Type :=
  MeasureTheory.Lp Space3 2 (SpaceTimeMeasure T)

/-- Time derivative `∂_t φ(t, x)` of a scalar space-time test function. -/
noncomputable def timeDerivScalar (φ : ℝ × Space3 → ℝ) (t : ℝ) (x : Space3) : ℝ :=
  deriv (fun s : ℝ => φ (s, x)) t

/-- Time derivative `∂_t η(t, x)` of a vector space-time test function. -/
noncomputable def timeDerivVec (η : ℝ × Space3 → Space3) (t : ℝ) (x : Space3) : Space3 :=
  deriv (fun s : ℝ => η (s, x)) t

/-- Weak spatial gradient compatibility: for a common conull set of positive times `t > 0`,
for every coordinate `i : Fin 3` and every compact smooth vector test `η`,
`∫ ⟨∂_i u(t, x), η(x)⟩ dx = - ∫ ⟨u(t, x), ∂_i η(x)⟩ dx`. -/
def IsWeakSpatialGrad (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
    ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
        -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))

/-- Spatial gradient energy density `|∇u(t, x)|² = ∑_i ‖∂_i u(t, x)‖²`. -/
noncomputable def gradNormSq (gradU : ℝ → Space3 → Fin 3 → Space3) (t : ℝ) (x : Space3) : ℝ :=
  ∑ i : Fin 3, ‖gradU t x i‖ ^ 2

/-- Distributional unforced 3D Navier--Stokes equation (1) on `(0, ∞) × ℝ³`:
`∂_t u - Δu + div(u ⊗ u) + ∇p = 0`, `div u = 0`. -/
def SatisfiesDistributionalNS (u : ℝ → EnergySpace) (p : ℝ → Space3 → ℝ) : Prop :=
  ∀ η : ℝ × Space3 → Space3,
    ContDiff ℝ ∞ η →
    HasCompactSupport η →
    tsupport η ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd ((u t).1 x) ((u t).1 x) i k *
              partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) = 0

/-- Global energy inequality for `s = 0` and Lebesgue-almost every `s > 0`, for all `t ≥ s`. -/
def SatisfiesGlobalEnergyInequality
    (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (u_in : EnergySpace) : Prop :=
  (∀ t : ℝ, 0 < t →
    ‖u t‖ ^ 2 + 2 * ∫ q in Set.Ioo (0 : ℝ) t, (∫ x : Space3, gradNormSq gradU q x) ≤
      ‖u_in‖ ^ 2) ∧
  (∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ t : ℝ, s ≤ t →
    ‖u t‖ ^ 2 + 2 * ∫ q in Set.Ioc s t, (∫ x : Space3, gradNormSq gradU q x) ≤
      ‖u s‖ ^ 2)

/-- Local energy inequality in distributions, including compactly supported nonnegative tests
reaching `t = 0`:
`(∂_t - Δ)(½ |u|²) + |∇u|² + div((½ |u|² + p) u) ≤ 0`. -/
def SatisfiesLocalEnergyInequality
    (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
    (p : ℝ → Space3 → ℝ) (u_in : EnergySpace) : Prop :=
  ∀ φ : ℝ × Space3 → ℝ,
    ContDiff ℝ ∞ φ →
    HasCompactSupport φ →
    (∀ t : ℝ, 0 ≤ t → ∀ x : Space3, 0 ≤ φ (t, x)) →
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
          (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq gradU t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
            inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤
      (1 / 2 : ℝ) * ∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φ (0, x)

/-- Local energy inequality on open positive times `(0, ∞) × ℝ³` (for tests vanishing near `0`). -/
def SatisfiesLocalEnergyInequalityPos
    (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
    (p : ℝ → Space3 → ℝ) : Prop :=
  ∀ φ : ℝ × Space3 → ℝ,
    ContDiff ℝ ∞ φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
    (∀ t : ℝ, 0 < t → ∀ x : Space3, 0 ≤ φ (t, x)) →
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
          (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq gradU t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
            inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤ 0

/-- A global suitable Leray--Hopf solution of the unforced 3D Navier--Stokes equations (1)
with initial datum `u_in ∈ H`. -/
structure IsGlobalSuitableLerayHopfSolution
    (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
    (p : ℝ → Space3 → ℝ) (u_in : EnergySpace) : Prop where
  weakContinuous : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)
  strongInitialTrace : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in)
  locallyBoundedEnergy : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M
  gradMemLp2 :
    ∀ T : ℝ, 0 < T → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)
  weakGrad : IsWeakSpatialGrad u gradU
  pressureMemLp53 :
    ∀ T : ℝ, 0 < T →
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)
  distributionalNS : SatisfiesDistributionalNS u p
  globalEnergy : SatisfiesGlobalEnergyInequality u gradU u_in
  localEnergy : SatisfiesLocalEnergyInequality u gradU p u_in

/-- `S_T(v)`: restrictions to `(0, T)` of all global suitable Leray--Hopf solutions from `v`,
viewed inside the metric space `L²((0, T) × ℝ³)` via iterated a.e. section equality. -/
def SolutionSetOn (T : ℝ) (v : EnergySpace) : Set (SpaceTimeL2 T) :=
  { U : SpaceTimeL2 T |
      ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        IsGlobalSuitableLerayHopfSolution u gradU p v ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
          ∀ᵐ x : Space3, U (t, x) = (u t).1 x }

/-- Initial datum `v ∈ H` admits a single continuum-indexed family (`b ∈ [-1, 1]`) of global
suitable Leray--Hopf solutions that are pairwise distinct on every initial interval `(0, T)`. -/
def HasContinuumSolutions (v : EnergySpace) : Prop :=
  ∃ (u : Set.Icc (-1 : ℝ) 1 → ℝ → EnergySpace)
    (gradU : Set.Icc (-1 : ℝ) 1 → ℝ → Space3 → Fin 3 → Space3)
    (p : Set.Icc (-1 : ℝ) 1 → ℝ → Space3 → ℝ),
    (∀ b, IsGlobalSuitableLerayHopfSolution (u b) (gradU b) (p b) v) ∧
    (∀ T : ℝ, 0 < T → ∀ b b' : Set.Icc (-1 : ℝ) 1, b ≠ b' →
      ∃ t ∈ Set.Ioo (0 : ℝ) T, u b t ≠ u b' t)

/-- Initial datum `v ∈ H` admits at most one global suitable Leray--Hopf velocity.
Uniqueness among all Leray--Hopf solutions implies `HasUniqueSolution v`, so showing
`{ v | HasUniqueSolution v }` is Haar null immediately implies uniqueness of Leray--Hopf
solutions is Haar null. -/
def HasUniqueSolution (v : EnergySpace) : Prop :=
  ∀ (u₁ : ℝ → EnergySpace) (gradU₁ : ℝ → Space3 → Fin 3 → Space3) (p₁ : ℝ → Space3 → ℝ)
    (u₂ : ℝ → EnergySpace) (gradU₂ : ℝ → Space3 → Fin 3 → Space3) (p₂ : ℝ → Space3 → ℝ),
    IsGlobalSuitableLerayHopfSolution u₁ gradU₁ p₁ v →
    IsGlobalSuitableLerayHopfSolution u₂ gradU₂ p₂ v →
    ∀ t : ℝ, 0 < t → u₁ t = u₂ t

/-- Initial datum `v ∈ H` has infinite Hausdorff dimension of `S_T(v)` in `L²((0, T) × ℝ³)`
for every finite initial interval `(0, T)`. -/
def HasInfiniteDimSolutions (v : EnergySpace) : Prop :=
  ∀ T : ℝ, 0 < T → dimH (SolutionSetOn T v) = ⊤

end NavierStokesPrevalence
