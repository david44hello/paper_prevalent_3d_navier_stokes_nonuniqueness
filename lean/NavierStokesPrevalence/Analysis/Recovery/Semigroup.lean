-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Recovery.Rescale
public import NavierStokesPrevalence.Analysis.Recovery.Linearized
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Recovery

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The self-similar image of a curve in `H` -/

/-- The physical field `s^{-1/2} v(s)(y / √s)` of a curve `v` in similarity variables. -/
noncomputable def simImage (v : ℝ → EnergySpace) (s : ℝ) (y : Space3) : Space3 :=
  (Real.sqrt s)⁻¹ • (v s).1 ((Real.sqrt s)⁻¹ • y)

lemma memLp_simImage (v : ℝ → EnergySpace) {s : ℝ} (hs : 0 < s) : MemLp (simImage v s) 2 (volume : Measure Space3) := by
  have h1 : MemLp (fun y : Space3 => ((v s).1 : Space3 → Space3) ((Real.sqrt s)⁻¹ • y)) 2 (volume : Measure Space3) :=
    memLp_dilate (Lp.memLp (v s).1) (inv_pos.2 (Real.sqrt_pos.2 hs))
  exact h1.const_smul (Real.sqrt s)⁻¹

/-- Pairings of the physical field, written in similarity variables. -/
lemma integral_inner_simImage (v : ℝ → EnergySpace) {s : ℝ} (hs : 0 < s) (η : Space3 → Space3) :
    ∫ y : Space3, inner ℝ (simImage v s y) (η y) =
      s * ∫ y : Space3, inner ℝ ((v s).1 y) (η (Real.sqrt s • y)) := by
  have hc : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h1 : ∀ y : Space3, inner ℝ (simImage v s y) (η y) =
      (fun x => (Real.sqrt s)⁻¹ * inner ℝ ((v s).1 x) (η (Real.sqrt s • x))) ((Real.sqrt s)⁻¹ • y) := by
    intro y
    simp only [simImage, real_inner_smul_left, smul_inv_smul₀ hc.ne']
  rw [integral_congr_ae (Eventually.of_forall h1),
    integral_dilate (fun x => (Real.sqrt s)⁻¹ * inner ℝ ((v s).1 x) (η (Real.sqrt s • x))) (inv_pos.2 hc),
    integral_const_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  calc (((Real.sqrt s)⁻¹) ^ 3)⁻¹ * (Real.sqrt s)⁻¹ = Real.sqrt s * Real.sqrt s := by
        generalize Real.sqrt s = c at hc
        field_simp
    _ = s := Real.mul_self_sqrt hs.le

lemma isEnergyCurve_simImage {v : ℝ → EnergySpace} {r S M : ℝ} (hr : 0 < r) (hS : S ≤ 1)
    (hv : ContinuousOn v (Set.Icc r S)) (hM : ∀ s ∈ Set.Icc r S, ‖v s‖ ≤ M) : IsEnergyCurve r S M (simImage v) := by
  have hpos : ∀ s ∈ Set.Icc r S, 0 < s := fun s hs => hr.trans_le hs.1
  refine ⟨fun s hs => memLp_simImage v (hpos s hs), fun s hs => ?_, fun η hη => ?_⟩
  · have hc : 0 < Real.sqrt s := Real.sqrt_pos.2 (hpos s hs)
    have h1 : ∫ y : Space3, ‖simImage v s y‖ ^ 2 = Real.sqrt s * ‖v s‖ ^ 2 := by
      simpa [simImage] using integral_norm_sq_dilate (inv_pos.2 hc) (v s)
    have h2 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.2 (hs.2.trans hS)
    have h3 : ‖v s‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM s hs) 2
    rw [h1]
    nlinarith [sq_nonneg ‖v s‖]
  · have h1 := continuousOn_inner_dilate (c := Real.sqrt) Real.continuous_sqrt.continuousOn (Real.sqrt_pos.2 hr)
      (fun s hs => Real.sqrt_le_sqrt hs.1) hv hη.1.1.continuous hη.1.2
    exact (continuousOn_id.mul h1).congr fun s hs => integral_inner_simImage v (hpos s hs) η

lemma isEnergyCurve_coe {v : ℝ → EnergySpace} {r S M : ℝ} (hv : ContinuousOn v (Set.Icc r S))
    (hM : ∀ s ∈ Set.Icc r S, ‖v s‖ ≤ M) : IsEnergyCurve r S M fun s => ((v s).1 : Space3 → Space3) := by
  refine ⟨fun s _ => Lp.memLp (v s).1, fun s hs => ?_, fun η hη => ?_⟩
  · rw [← norm_sq_eq_integral]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM s hs) 2
  · exact continuousOn_inner_curve hv hη.1.1.continuous hη.1.2

/-! ## Scaling of the starting time -/

lemma sqrt_inv_mul {r s : ℝ} (hr : 0 < r) : Real.sqrt (r⁻¹ * s) = (Real.sqrt r)⁻¹ * Real.sqrt s := by
  rw [Real.sqrt_mul (inv_pos.2 hr).le, Real.sqrt_inv]

/-- Parabolic scaling of a self-similar field `s^{-1/2} f(y / √s)`. -/
lemma simField_rescale (f : Space3 → Space3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (y : Space3) :
    simField f (r⁻¹ * s) ((Real.sqrt r)⁻¹ • y) = Real.sqrt r • simField f s y := by
  have hr' : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hs' : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have e1 : ((Real.sqrt r)⁻¹ * Real.sqrt s)⁻¹ = Real.sqrt r * (Real.sqrt s)⁻¹ := by rw [mul_inv, inv_inv]
  have e2 : Real.sqrt r * (Real.sqrt s)⁻¹ * (Real.sqrt r)⁻¹ = (Real.sqrt s)⁻¹ := by field_simp
  simp only [simField, sqrt_inv_mul hr, e1, smul_smul, e2]

/-- A solution on `(1, S / r)` in similarity variables gives a solution on `(r, S)`. -/
lemma simImage_rescale {U : Space3 → Space3} {v : ℝ → EnergySpace} {r S : ℝ} (hr : 0 < r) (hrS : r < S)
    (h : SatisfiesForcedHeatEq 1 (S / r) (simFlux U (simImage v)) (simImage v)) :
    SatisfiesForcedHeatEq r S (simFlux U (simImage fun s => v (r⁻¹ * s))) (simImage fun s => v (r⁻¹ * s)) := by
  have hc : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hcc : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have h1S : 1 ≤ S / r := ((one_lt_div hr).2 hrS).le
  have hsc := h.paraRescale h1S hc hcc fun s hs => memLp_simImage v (one_pos.trans_le hs.1)
  rw [mul_one, mul_div_cancel₀ S hr.ne'] at hsc
  have hz : ∀ s : ℝ, 0 < s → ∀ y : Space3, simImage v (r⁻¹ * s) ((Real.sqrt r)⁻¹ • y) =
      Real.sqrt r • simImage (fun s => v (r⁻¹ * s)) s y := fun s hs y =>
    simField_rescale ((v (r⁻¹ * s)).1 : Space3 → Space3) hr hs y
  refine hsc.congrSlices (fun s hs => Eventually.of_forall fun y => ?_) fun s hs => Eventually.of_forall fun y => ?_
  · change (Real.sqrt r)⁻¹ • simImage v (r⁻¹ * s) ((Real.sqrt r)⁻¹ • y) = _
    rw [hz s (hr.trans_le hs.1), inv_smul_smul₀ hc.ne']
  · funext i k
    change r⁻¹ * simFlux U (simImage v) (r⁻¹ * s) ((Real.sqrt r)⁻¹ • y) i k = _
    simp only [simFlux, hz s (hr.trans hs.1), simField_rescale U hr (hr.trans hs.1), outerProd, PiLp.smul_apply,
      smul_eq_mul]
    rw [show ∀ a b c d : ℝ, Real.sqrt r * a * (Real.sqrt r * b) + Real.sqrt r * c * (Real.sqrt r * d) =
      r * (a * b + c * d) from fun a b c d => by linear_combination (a * b + c * d) * hcc, inv_mul_cancel_left₀ hr.ne']

/-- The representation by the semigroup from a positive starting time `r`. -/
theorem semigroup_representation {U : Space3 → Space3} (hUc : Continuous U) {B : ℝ} (hU : ∀ y, ‖U y‖ ≤ B)
    {T : ℝ → EnergySpace →L[ℝ] EnergySpace} (hT0 : T 0 = ContinuousLinearMap.id ℝ EnergySpace)
    (hTc : ∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))
    (hTe : ∀ (u : EnergySpace) (S : ℝ), 1 < S → SatisfiesForcedHeatEq 1 S
      (simFlux U (simImage fun s => T (Real.log s) u)) (simImage fun s => T (Real.log s) u))
    {r S : ℝ} (hr : 0 < r) (hrS : r < S) (hS : S ≤ 1) {zH : ℝ → EnergySpace} (hzc : ContinuousOn zH (Set.Icc r S))
    (hzE : SatisfiesForcedHeatEq r S (simFlux U fun s => ((zH s).1 : Space3 → Space3)) fun s => ((zH s).1 : Space3 → Space3))
    {u : EnergySpace} (hu : (u.1 : Space3 → Space3) =ᵐ[volume] fun y => Real.sqrt r • (zH r).1 (Real.sqrt r • y)) :
    ∀ s ∈ Set.Icc r S, simImage (fun s => T (Real.log (r⁻¹ * s)) u) s =ᵐ[volume] ((zH s).1 : Space3 → Space3) := by
  have hc : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hvc : ContinuousOn (fun s => T (Real.log (r⁻¹ * s)) u) (Set.Icc r S) := by
    refine (hTc u).comp (t := Set.Ici 0) ?_ ?_
    · exact (continuousOn_const.mul continuousOn_id).log fun s hs =>
        (mul_pos (inv_pos.2 hr) (hr.trans_le hs.1)).ne'
    · intro s hs
      refine Real.log_nonneg ?_
      rw [← div_eq_inv_mul]
      exact (one_le_div hr).2 hs.1
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc
  have hrmem : r ∈ Set.Icc r S := Set.left_mem_Icc.2 hrS.le
  have hM : 0 ≤ max M₁ M₂ := (norm_nonneg _).trans ((hM₁ r hrmem).trans (le_max_left _ _))
  refine linearized_unique hUc hU hr hrS hM
    (isEnergyCurve_simImage hr hS hvc fun s hs => (hM₁ s hs).trans (le_max_left _ _))
    (isEnergyCurve_coe hzc fun s hs => (hM₂ s hs).trans (le_max_right _ _))
    (simImage_rescale (v := fun s => T (Real.log s) u) hr hrS (hTe u (S / r) ((one_lt_div hr).2 hrS))) hzE ?_
  filter_upwards [ae_dilate hu (inv_pos.2 hc)] with y hy
  simp only [simImage]
  rw [inv_mul_cancel₀ hr.ne', Real.log_one, hT0, ContinuousLinearMap.id_apply, hy, smul_inv_smul₀ hc.ne',
    inv_smul_smul₀ hc.ne']

end NavierStokesPrevalence.Recovery
