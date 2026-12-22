-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import NavierStokesPrevalence.Analysis.FredholmRiesz.Assembly
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Spectral split of a compact perturbation of a contraction -/

private lemma isClosed_solenoidalSubmodule_aux :
    IsClosed (SolenoidalSubmodule : Set L2Field) := by
  have hset : (SolenoidalSubmodule : Set L2Field) =
      ⋂ (φ : { φ : Space3 → ℝ // IsSmoothCompactScalar φ }),
        { u : L2Field | ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = 0 } := by
    ext u
    simp [SolenoidalSubmodule, IsWeaklyDivFree]
  rw [hset]
  refine isClosed_iInter fun φ => ?_
  have hg : MemLp (gradScalar φ.1) 2 (volume : Measure Space3) :=
    (continuous_gradScalar_of_smooth φ.2.1).memLp_of_hasCompactSupport
      (hasCompactSupport_gradScalar φ.2)
  let gLp : L2Field := hg.toLp (gradScalar φ.1)
  have hfn : ∀ u : L2Field,
      ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = inner ℝ u gLp := by
    intro u
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  rw [show { u : L2Field | ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = 0 } =
      (fun u : L2Field => inner ℝ u gLp) ⁻¹' {0} by ext u; simp [hfn u]]
  exact isClosed_singleton.preimage (continuous_id.inner continuous_const)

/-- For a strongly continuous semigroup `T` with `T(1) - T0` compact and `‖T0‖ ≤ e^{-1/4}`: countable exceptional set `specRadii` such that every `a > -1/4` with `exp a ∉ specRadii` gives a split. -/
theorem analytic_fredholm_riesz_proved : ∀ (T : ℝ → EnergySpace →L[ℝ] EnergySpace) (T0 : EnergySpace →L[ℝ] EnergySpace), T 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) → (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) →
      ‖T0‖ ≤ Real.exp (-(1 : ℝ) / 4) → IsCompactOperator (T 1 - T0) → ∃ specRadii : Set ℝ, specRadii.Countable ∧
        ∀ a : ℝ, -(1 : ℝ) / 4 < a → Real.exp a ∉ specRadii → ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
            (_ : FiniteDimensional ℝ F) (embed : F →ₗᵢ[ℝ] EnergySpace) (Q : EnergySpace →L[ℝ] F) (L : F →L[ℝ] F) (C_slow delta0 C_exp gamma_exp : ℝ),
            0 < C_slow ∧ 0 < delta0 ∧ 0 < C_exp ∧ 0 < gamma_exp ∧ (∀ f : F, Q (embed f) = f) ∧
            (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace, T τ (embed (Q u)) = embed (Q (T τ u))) ∧ (∀ (n : ℕ) (u : EnergySpace),
              ‖T (n : ℝ) (u - embed (Q u))‖ ≤ C_slow * Real.exp ((a - delta0) * (n : ℝ)) * ‖u‖) ∧
            (∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F), T τ (embed f) = embed (NormedSpace.exp (τ • L) f)) ∧ (∀ (r : ℝ), 0 ≤ r → ∀ f : F,
              ‖NormedSpace.exp ((-r) • (L - a • ContinuousLinearMap.id ℝ F)) f‖ ≤ C_exp * Real.exp (-gamma_exp * r) * ‖f‖) := by
  have : CompleteSpace EnergySpace := isClosed_solenoidalSubmodule_aux.completeSpace_coe
  exact FredholmRiesz.abstract_analytic_fredholm_riesz EnergySpace

end NavierStokesPrevalence
