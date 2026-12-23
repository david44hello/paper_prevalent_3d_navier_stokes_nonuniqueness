-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.HeatTests
public import NavierStokesPrevalence.Analysis.ForcedHeat
public import NavierStokesPrevalence.Analysis.Recovery.Semigroup
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology
open Recovery

/-! # Recovery of a global solution from local bounds -/

theorem exists_forced_heat_liouville : ∃ C_heat : ℝ, 0 < C_heat ∧ (∀ (σ S d C_poly : ℝ) (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (z : ℝ → Space3 → Space3) (z_init : EnergySpace),
      0 ≤ σ → σ < S → S ≤ 1 → 0 < d → d < 1 → 0 ≤ C_poly → (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) →
      SatisfiesForcedHeatEq σ S G z → (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
        ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2) →
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
        ∫ y : Space3, inner ℝ (z σ y) (η y) = ∫ y : Space3, inner ℝ (z_init.1 y) (η y)) →
      ∃ (zH : ℝ → EnergySpace) (gradZ : ℝ → Space3 → Fin 3 → Space3), ContinuousOn zH (Set.Icc σ S) ∧ zH σ = z_init ∧
        (∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s) ∧ (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
              -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) ∧
        (∀ s ∈ Set.Icc σ S, ‖zH s‖ ^ 2 + ∫ r in Set.Ioo σ s, ∫ y : Space3, gradNormSq gradZ r y ≤
            ‖z_init‖ ^ 2 + C_heat * ∫ r in Set.Ioo σ s, ∫ y : Space3, tensorNormSq (G r y))) := by
  refine ⟨1, one_pos, fun σ S d C_poly G z z_init hσ hσS _ hd hd1 hC hG hz hgrow hcont => ?_⟩
  simp only [one_mul]
  exact forced_heat_recovery hσ hσS hd hd1 hC hG hz hgrow hcont

/-- Weak-to-mild semigroup representation `X(s) = T(log(s/r)) X(r)` for `0 < r ≤ s` with `σ ≤ r, s ≤ S`. -/
theorem linearized_mild_uniqueness_proved : ∀ (U : Space3 → Space3) (T : ℝ → EnergySpace →L[ℝ] EnergySpace),
      ContDiff ℝ ∞ U → (∃ C_U : ℝ, 0 < C_U ∧ ∀ y : Space3, ‖U y‖ ≤ C_U / (1 + ‖y‖)) → T 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) → (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) →
      (∀ (u : EnergySpace) (S : ℝ), 1 < S → SatisfiesForcedHeatEq 1 S (fun s y i k =>
            outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) i k +
            outerProd ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
          (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x))) →
      ∀ (σ S : ℝ) (zH : ℝ → EnergySpace), 0 ≤ σ → σ < S → S ≤ 1 → ContinuousOn zH (Set.Icc σ S) → SatisfiesForcedHeatEq σ S (fun s y i k =>
            outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) ((zH s).1 y) i k +
            outerProd ((zH s).1 y) ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
          (fun s y => (zH s).1 y) →
        ∃ (X : ℝ → EnergySpace), (∀ s ∈ Set.Icc σ S, 0 < s → ((X s).1 : Space3 → Space3) =ᵐ[volume] fun y => Real.sqrt s • (zH s).1 (Real.sqrt s • y)) ∧
          (∀ r s : ℝ, σ < r → r ≤ s → s ≤ S → X s = T (Real.log (s / r)) (X r)) ∧ (0 < σ → ∀ s ∈ Set.Icc σ S, X s = T (Real.log (s / σ)) (X σ)) := by
  classical
  intro U T hUs ⟨C_U, hCU, hUb⟩ hT0 _ hTc hTe σ S zH hσ _ hS hzc hzE
  have hU : ∀ y, ‖U y‖ ≤ C_U := fun y =>
    (hUb y).trans (div_le_self hCU.le (le_add_of_nonneg_right (norm_nonneg y)))
  choose D hD using fun (c : ℝ) (hc : 0 < c) (u : EnergySpace) => exists_dilateH hc u
  -- the curve in similarity variables
  let X : ℝ → EnergySpace := fun s => if h : 0 < s then D (Real.sqrt s) (Real.sqrt_pos.2 h) (zH s) else 0
  have hX : ∀ s : ℝ, 0 < s → ((X s).1 : Space3 → Space3) =ᵐ[volume] fun y => Real.sqrt s • (zH s).1 (Real.sqrt s • y) := by
    intro s hs
    have hXs : X s = D (Real.sqrt s) (Real.sqrt_pos.2 hs) (zH s) := dite_eq_left hs
    rw [hXs]
    exact hD _ _ _
  have key : ∀ r s : ℝ, 0 < r → σ ≤ r → r ≤ s → s ≤ S → X s = T (Real.log (s / r)) (X r) := by
    intro r s hr hσr hrs hsS
    rcases hrs.eq_or_lt with rfl | hlt
    · rw [div_self hr.ne', Real.log_one, hT0, ContinuousLinearMap.id_apply]
    · have hs : 0 < s := hr.trans hlt
      have hc : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
      have hrep := semigroup_representation hUs.continuous hU hT0 hTc hTe hr (hlt.trans_le hsS) hS
        (hzc.mono (Set.Icc_subset_Icc_left hσr)) (hzE.restrictLeft hσr) (hX r hr) s ⟨hrs, hsS⟩
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [hX s hs, ae_dilate hrep hc] with y h1 h2
      rw [h1, ← h2, simImage, smul_inv_smul₀ hc.ne', inv_smul_smul₀ hc.ne', div_eq_inv_mul]
  exact ⟨X, fun s _ hs => hX s hs, fun r s hr hrs hsS => key r s (hσ.trans_lt hr) hr.le hrs hsS,
    fun h0 s hs => key σ s h0 le_rfl hs.1 hs.2⟩

end NavierStokesPrevalence
