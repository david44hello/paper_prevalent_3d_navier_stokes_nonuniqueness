-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Recovery.Forced
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Recovery

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Uniqueness for the linearized equation in the energy class -/

/-- Gronwall's inequality in integral form, with zero datum. -/
lemma eq_zero_of_le_integral {r S K : ℝ} {φ : ℝ → ℝ} (hK : 0 ≤ K) (hφ : ContinuousOn φ (Set.Icc r S))
    (h0 : ∀ s ∈ Set.Icc r S, 0 ≤ φ s) (hle : ∀ s ∈ Set.Icc r S, φ s ≤ K * ∫ q in Set.Ioo r s, φ q) :
    ∀ s ∈ Set.Icc r S, φ s = 0 := by
  intro s hs
  have hrS : r ≤ S := hs.1.trans hs.2
  set ψ : ℝ → ℝ := Set.IccExtend hrS ((Set.Icc r S).domRestrict φ) with hψ
  have hψc : Continuous ψ := (continuousOn_iff_continuous_domRestrict.1 hφ).Icc_extend'
  have hψe : ∀ q ∈ Set.Icc r S, ψ q = φ q := fun q hq => by rw [hψ, Set.IccExtend_of_mem hrS _ hq]; rfl
  set Φ : ℝ → ℝ := fun u => ∫ q in r..u, ψ q with hΦ
  have hder : ∀ u : ℝ, HasDerivAt Φ (ψ u) u := fun u => (hψc.integral_hasStrictDerivAt r u).hasDerivAt
  have hΦe : ∀ u ∈ Set.Icc r S, Φ u = ∫ q in Set.Ioo r u, φ q := by
    intro u hu
    rw [hΦ, ← integral_Ioc_eq_integral_Ioo]
    simp only
    rw [intervalIntegral.integral_of_le hu.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun q hq => hψe q ⟨hq.1.le, hq.2.trans hu.2⟩
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := Φ) (f' := ψ) (δ := 0) (K := K) (ε := 0) (a := r) (b := S)
    (fun u _ => (hder u).continuousAt.continuousWithinAt) (fun u _ => (hder u).hasDerivWithinAt) (by simp [hΦ])
    (fun u hu => by
      have hu' := Set.Ico_subset_Icc_self hu
      rw [hψe u hu', Real.norm_of_nonneg (h0 u hu'), add_zero, hΦe u hu']
      exact (hle u hu').trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK)) s hs
  rw [gronwallBound_ε0_δ0] at hgr
  have h1 : ∫ q in Set.Ioo r s, φ q = 0 := by rw [← hΦe s hs]; exact norm_le_zero_iff.1 hgr
  refine le_antisymm ?_ (h0 s hs)
  simpa [h1] using hle s hs

/-- The self-similar field `s^{-1/2} U(y / √s)`. -/
noncomputable def simField (U : Space3 → Space3) (s : ℝ) (y : Space3) : Space3 := (Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)

/-- The flux `u_* ⊗ z + z ⊗ u_*` of the linearized equation. -/
noncomputable def simFlux (U : Space3 → Space3) (z : ℝ → Space3 → Space3) (s : ℝ) (y : Space3) (i k : Fin 3) : ℝ :=
  outerProd (simField U s y) (z s y) i k + outerProd (z s y) (simField U s y) i k

lemma simField_bound {U : Space3 → Space3} {B : ℝ} (hU : ∀ y, ‖U y‖ ≤ B) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (y : Space3) : ‖simField U s y‖ ≤ (Real.sqrt r)⁻¹ * B := by
  have h1 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h2 : (Real.sqrt s)⁻¹ ≤ (Real.sqrt r)⁻¹ := inv_anti₀ h1 (Real.sqrt_le_sqrt hrs)
  rw [simField, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg s))]
  exact mul_le_mul h2 (hU _) (norm_nonneg _) (inv_nonneg.2 h1.le)

lemma measurable_simField {U : Space3 → Space3} (hU : Continuous U) :
    Measurable fun tx : ℝ × Space3 => simField U tx.1 tx.2 := by
  have h1 : Measurable fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹ := (Real.continuous_sqrt.measurable.comp measurable_fst).inv
  exact h1.smul (hU.measurable.comp (h1.smul measurable_snd))

lemma abs_apply_le_norm (v : Space3) (i : Fin 3) : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i

lemma memLp_simFlux {U : Space3 → Space3} (hUc : Continuous U) {B : ℝ} (hU : ∀ y, ‖U y‖ ≤ B) {r S : ℝ} (hr : 0 < r)
    {z : ℝ → Space3 → Space3} (hz : MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2 (stripMeasure r S)) (i k : Fin 3) :
    MemLp (fun tx : ℝ × Space3 => simFlux U z tx.1 tx.2 i k) 2 (stripMeasure r S) := by
  have hc : ∀ j : Fin 3, Continuous fun v : Space3 => v j := fun j => (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).continuous
  have hu : ∀ j : Fin 3, AEStronglyMeasurable (fun tx : ℝ × Space3 => simField U tx.1 tx.2 j) (stripMeasure r S) :=
    fun j => ((hc j).measurable.comp (measurable_simField hUc)).aestronglyMeasurable
  have hzj : ∀ j : Fin 3, AEStronglyMeasurable (fun tx : ℝ × Space3 => z tx.1 tx.2 j) (stripMeasure r S) :=
    fun j => (hc j).comp_aestronglyMeasurable hz.aestronglyMeasurable
  refine hz.of_le_mul (c := 2 * ((Real.sqrt r)⁻¹ * B)) (((hu i).mul (hzj k)).add ((hzj i).mul (hu k))) ?_
  have hae : ∀ᵐ tx ∂(stripMeasure r S), tx.1 ∈ Set.Ioo r S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hae] with tx htx
  have hb := simField_bound hU hr htx.1.le tx.2
  have hB : 0 ≤ (Real.sqrt r)⁻¹ * B := (norm_nonneg _).trans hb
  have e1 : ‖simField U tx.1 tx.2 i * z tx.1 tx.2 k‖ ≤ (Real.sqrt r)⁻¹ * B * ‖z tx.1 tx.2‖ := by
    rw [norm_mul]
    exact mul_le_mul ((abs_apply_le_norm _ i).trans hb) (abs_apply_le_norm _ k) (norm_nonneg _) hB
  have e2 : ‖z tx.1 tx.2 i * simField U tx.1 tx.2 k‖ ≤ (Real.sqrt r)⁻¹ * B * ‖z tx.1 tx.2‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul ((abs_apply_le_norm _ k).trans hb) (abs_apply_le_norm _ i) (norm_nonneg _) hB
  calc ‖simFlux U z tx.1 tx.2 i k‖ ≤ ‖simField U tx.1 tx.2 i * z tx.1 tx.2 k‖ + ‖z tx.1 tx.2 i * simField U tx.1 tx.2 k‖ :=
        norm_add_le _ _
    _ ≤ 2 * ((Real.sqrt r)⁻¹ * B) * ‖z tx.1 tx.2‖ := by linarith

lemma tensorNormSq_sym_le (a w : Space3) :
    tensorNormSq (fun i k => outerProd a w i k + outerProd w a i k) ≤ 4 * ‖a‖ ^ 2 * ‖w‖ ^ 2 := by
  have h1 : ∀ i k : Fin 3, (outerProd a w i k + outerProd w a i k) ^ 2 ≤
      2 * ((a i) ^ 2 * (w k) ^ 2) + 2 * ((w i) ^ 2 * (a k) ^ 2) := by
    intro i k
    simp only [outerProd]
    nlinarith [sq_nonneg (a i * w k - w i * a k)]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k).trans (le_of_eq ?_)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  ring

/-- A family of slices that is bounded in `L²`, weakly divergence free, and weakly continuous against solenoidal tests. -/
structure IsEnergyCurve (r S M : ℝ) (z : ℝ → Space3 → Space3) : Prop where
  memLp : ∀ s ∈ Set.Icc r S, MemLp (z s) 2 (volume : Measure Space3)
  bound : ∀ s ∈ Set.Icc r S, ∫ y : Space3, ‖z s y‖ ^ 2 ≤ M ^ 2
  cont : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
    ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc r S)

/-- A jointly measurable version of an energy curve, with its equation. -/
lemma IsEnergyCurve.exists_version {U : Space3 → Space3} {r S M : ℝ} {z : ℝ → Space3 → Space3}
    (h : IsEnergyCurve r S M z) (hr : 0 ≤ r) (hrS : r < S) (hM : 0 ≤ M) (heq : SatisfiesForcedHeatEq r S (simFlux U z) z) :
    ∃ zm : ℝ → Space3 → Space3, (∀ s ∈ Set.Icc r S, zm s =ᵐ[volume] z s) ∧
      MemLp (fun tx : ℝ × Space3 => zm tx.1 tx.2) 2 (stripMeasure r S) ∧ SatisfiesForcedHeatEq r S (simFlux U zm) zm := by
  obtain ⟨zm, hm, he⟩ := weyl_liouville_joint_measurable_proved r S (1 / 2) M z hr hrS (by norm_num) (by norm_num) hM
    heq.1 heq.2.1 (fun s hs R hR => setIntegral_ball_norm_sq_le (h.memLp s hs) hM (h.bound s hs) hR) h.cont
  refine ⟨zm, he, memLp_strip_of_slices (M := M ^ 2) hm (fun s hs => (h.memLp s hs).ae_eq (he s hs).symm) ?_, ?_⟩
  · intro s hs
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.bound s hs)
    filter_upwards [he s hs] with y hy
    rw [hy]
  · refine heq.congrSlices (fun s hs => (he s hs).symm) fun s hs => ?_
    filter_upwards [he s (Set.Ioo_subset_Icc_self hs)] with y hy
    funext i k
    simp [simFlux, hy]

lemma simFlux_sub (U : Space3 → Space3) (z₁ z₂ : ℝ → Space3 → Space3) (s : ℝ) (y : Space3) (i k : Fin 3) :
    simFlux U z₁ s y i k - simFlux U z₂ s y i k = simFlux U (fun s y => z₁ s y - z₂ s y) s y i k := by
  simp only [simFlux, outerProd, PiLp.sub_apply]
  ring

/-- Two energy curves that solve the linearized equation and agree at the initial time are equal. -/
theorem linearized_unique {U : Space3 → Space3} (hUc : Continuous U) {B : ℝ} (hU : ∀ y, ‖U y‖ ≤ B) {r S M : ℝ}
    (hr : 0 < r) (hrS : r < S) (hM : 0 ≤ M) {z₁ z₂ : ℝ → Space3 → Space3}
    (h₁ : IsEnergyCurve r S M z₁) (h₂ : IsEnergyCurve r S M z₂)
    (e₁ : SatisfiesForcedHeatEq r S (simFlux U z₁) z₁) (e₂ : SatisfiesForcedHeatEq r S (simFlux U z₂) z₂)
    (hin : z₁ r =ᵐ[volume] z₂ r) : ∀ s ∈ Set.Icc r S, z₁ s =ᵐ[volume] z₂ s := by
  obtain ⟨v₁, hv₁, m₁, f₁⟩ := h₁.exists_version hr.le hrS hM e₁
  obtain ⟨v₂, hv₂, m₂, f₂⟩ := h₂.exists_version hr.le hrS hM e₂
  set w : ℝ → Space3 → Space3 := fun s y => v₁ s y - v₂ s y with hw
  have hwm : MemLp (fun tx : ℝ × Space3 => w tx.1 tx.2) 2 (stripMeasure r S) := m₁.sub m₂
  have hflux := memLp_simFlux hUc hU hr hwm
  have hwE : SatisfiesForcedHeatEq r S (simFlux U w) w := by
    have := f₁.subJoint f₂ (memLp_simFlux hUc hU hr m₁) (memLp_simFlux hUc hU hr m₂) (locStrip_of_memLp m₁)
      (locStrip_of_memLp m₂)
    simpa only [simFlux_sub] using this
  have hv₁L : ∀ s ∈ Set.Icc r S, MemLp (v₁ s) 2 (volume : Measure Space3) := fun s hs =>
    (h₁.memLp s hs).ae_eq (hv₁ s hs).symm
  have hv₂L : ∀ s ∈ Set.Icc r S, MemLp (v₂ s) 2 (volume : Measure Space3) := fun s hs =>
    (h₂.memLp s hs).ae_eq (hv₂ s hs).symm
  have hgrow : ∀ s ∈ Set.Icc r S, ∀ R : ℝ, 0 < R →
      ∫ y in Metric.ball (0 : Space3) R, ‖w s y‖ ^ 2 ≤ (2 * (M + M) * (1 + R ^ (1 / 2 : ℝ))) ^ 2 := by
    intro s hs R hR
    refine growth_sub hM hM ((hv₁L s hs).restrict _) ((hv₂L s hs).restrict _) ?_ ?_
    · rw [setIntegral_norm_sq_congr (hv₁ s hs)]
      exact setIntegral_ball_norm_sq_le (h₁.memLp s hs) hM (h₁.bound s hs) hR
    · rw [setIntegral_norm_sq_congr (hv₂ s hs)]
      exact setIntegral_ball_norm_sq_le (h₂.memLp s hs) hM (h₂.bound s hs) hR
  have hpair : ∀ s ∈ Set.Icc r S, ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ∫ y : Space3, inner ℝ (w s y) (η y) =
        (∫ y : Space3, inner ℝ (z₁ s y) (η y)) - ∫ y : Space3, inner ℝ (z₂ s y) (η y) := by
    intro s hs η hη
    have hη2 : MemLp η 2 (volume : Measure Space3) := hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2
    rw [← integral_sub (integrable_inner_memLp (h₁.memLp s hs) hη2) (integrable_inner_memLp (h₂.memLp s hs) hη2)]
    refine integral_congr_ae ?_
    filter_upwards [hv₁ s hs, hv₂ s hs] with y a1 a2
    rw [hw]
    simp only [a1, a2, inner_sub_left]
  have hrmem : r ∈ Set.Icc r S := Set.left_mem_Icc.2 hrS.le
  obtain ⟨wH, gradW, hwc, -, hwe, -, -, hen⟩ := forced_heat_recovery (z_init := 0) hr.le hrS (d := 1 / 2) (by norm_num)
    (by norm_num) (by positivity : (0 : ℝ) ≤ 2 * (M + M)) hflux hwE hgrow (fun η hη => by
      refine ⟨((h₁.cont η hη).sub (h₂.cont η hη)).congr fun s hs => hpair s hs η hη, ?_⟩
      have h0 : ∫ y : Space3, inner ℝ (((0 : EnergySpace).1 : Space3 → Space3) y) (η y) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with y hy
        change inner ℝ ((0 : L2Field) y) (η y) = 0
        rw [hy, Pi.zero_apply, inner_zero_left]
      rw [hpair r hrmem η hη, h0, sub_eq_zero]
      refine integral_congr_ae ?_
      filter_upwards [hin] with y hy
      rw [hy])
  -- the energy inequality closes by Gronwall
  set K : ℝ := 4 * ((Real.sqrt r)⁻¹ * B) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hφc : ContinuousOn (fun s => ‖wH s‖ ^ 2) (Set.Icc r S) := hwc.norm.pow 2
  have hslice : ∀ q ∈ Set.Icc r S, ∫ y : Space3, tensorNormSq (simFlux U w q y) ≤ K * ‖wH q‖ ^ 2 := by
    intro q hq
    rw [norm_sq_eq_integral, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) ((integrable_norm_sq (wH q)).const_mul K) ?_
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    · filter_upwards [hwe q hq] with y hy
      rw [hy]
      refine (tensorNormSq_sym_le (simField U q y) (w q y)).trans ?_
      have hb := pow_le_pow_left₀ (norm_nonneg _) (simField_bound hU hr hq.1 y) 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _)
  have hzero := eq_zero_of_le_integral hK0 hφc (fun s _ => sq_nonneg _) (fun s hs => by
    have h1 := hen s hs
    have h2 : 0 ≤ ∫ q in Set.Ioo r s, ∫ y : Space3, gradNormSq gradW q y :=
      integral_nonneg fun q => integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
    have h3 : ∫ q in Set.Ioo r s, ∫ y : Space3, tensorNormSq (simFlux U w q y) ≤
        ∫ q in Set.Ioo r s, K * ‖wH q‖ ^ 2 := by
      have hsub : Set.Ioo r s ⊆ Set.Icc r S := fun q hq => ⟨hq.1.le, hq.2.le.trans hs.2⟩
      refine integral_mono_of_nonneg (Eventually.of_forall fun q => ?_) ?_ ?_
      · exact integral_nonneg fun y => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
      · exact ((hφc.const_mul K).integrableOn_Icc).mono_set hsub
      · exact ae_restrict_of_forall_mem measurableSet_Ioo fun q hq => hslice q (hsub hq)
    rw [integral_const_mul] at h3
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
    linarith)
  intro s hs
  have hw0 : wH s = 0 := by simpa using hzero s hs
  have hw1 := hwe s hs
  rw [hw0] at hw1
  filter_upwards [hv₁ s hs, hv₂ s hs, hw1, Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with y a1 a2 a3 a4
  have a5 : w s y = 0 := by rw [← a3]; exact a4
  rw [← a1, ← a2]
  exact sub_eq_zero.1 a5

end NavierStokesPrevalence.Recovery
