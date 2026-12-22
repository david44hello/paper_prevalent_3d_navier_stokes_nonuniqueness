-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Interpolation
public import NavierStokesPrevalence.Analysis.LerayHopf.Strip
public import NavierStokesPrevalence.Analysis.LerayHopf.Limits
public import NavierStokesPrevalence.Analysis.LerayHopf.Velocity
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Space-time bounds of a curve in `H` from its slices -/

lemma lintegral_sq_eq (v : L2Field) : ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖v‖ ^ 2) := by
  have h := Lp.memLp v
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) h.aestronglyMeasurable, ENNReal.toReal_ofNat,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  · norm_num
  · have h2 := h.eLpNorm_ne_top
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) h.aestronglyMeasurable, ENNReal.toReal_ofNat] at h2

/-- The square integral over a strip. -/
lemma lintegral_strip_sq {a b M : ℝ} {u : ℝ → EnergySpace} {V : ℝ → Space3 → Space3}
    (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (strip a b))
    (hVe : ∀ t ∈ Set.Icc a b, V t =ᵐ[volume] ((u t).1 : Space3 → Space3)) (hM : ∀ t ∈ Set.Ioo a b, ‖u t‖ ≤ M) :
    ∫⁻ tx, ‖V tx.1 tx.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip a b) ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (b - a) := by
  have h1 : AEMeasurable (fun tx : ℝ × Space3 => ‖V tx.1 tx.2‖ₑ ^ (2 : ℝ≥0∞).toReal) (strip a b) := hVm.enorm.pow_const _
  unfold strip at h1 ⊢
  rw [lintegral_prod _ h1]
  calc ∫⁻ t in Set.Ioo a b, ∫⁻ x, ‖V t x‖ₑ ^ (2 : ℝ≥0∞).toReal ≤ ∫⁻ _t in Set.Ioo a b, ENNReal.ofReal (M ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have e : ∫⁻ x, ‖V t x‖ₑ ^ (2 : ℝ≥0∞).toReal = ∫⁻ x, ‖(u t).1 x‖ₑ ^ (2 : ℝ≥0∞).toReal := by
          refine lintegral_congr_ae ?_
          filter_upwards [hVe t (Set.Ioo_subset_Icc_self ht)] with x hx
          rw [hx]
        rw [e, lintegral_sq_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hM t ht
        have h0 : 0 ≤ ‖(u t).1‖ := norm_nonneg _
        have h2 : ‖(u t).1‖ ≤ M := this
        gcongr
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]

lemma memLp_of_lintegral {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : α → E} {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ⊤) (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ ≠ ⊤) : MemLp f q μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq hf]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h

lemma ofReal_integral_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : α → E} {r : ℝ} (hr : 0 ≤ r)
    (hi : Integrable (fun x => ‖f x‖ ^ r) μ) : ENNReal.ofReal (∫ x, ‖f x‖ ^ r ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr, ofReal_norm_eq_enorm]

/-- The space-time bound in `L^{10/3}`. -/
theorem exists_strip_ten_thirds : ∃ CG : ℝ, 0 < CG ∧ ∀ (a b M : ℝ) (u : ℝ → EnergySpace) (g : ℝ → Space3 → Fin 3 → Space3)
    (V : ℝ → Space3 → Space3) (C : Fin 3 → ℝ≥0∞),
    AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (strip a b) →
    (∀ t ∈ Set.Icc a b, V t =ᵐ[volume] ((u t).1 : Space3 → Space3)) → (∀ t ∈ Set.Ioo a b, ‖u t‖ ≤ M) →
    (∀ i, MemLp (fun tx : ℝ × Space3 => g tx.1 tx.2 i) 2 (strip a b) ∧
      ∫⁻ tx, ‖g tx.1 tx.2 i‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip a b) ≤ C i) →
    (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (g t x i) (η x) = -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))) →
    ∫⁻ tx, ‖V tx.1 tx.2‖ₑ ^ ((10 : ℝ≥0∞) / 3).toReal ∂(strip a b) ≤ ENNReal.ofReal (CG * (M ^ 2) ^ ((2 : ℝ) / 3)) * ∑ i, C i := by
  obtain ⟨CG, hCG, hI⟩ := exists_interpolation_slice
  refine ⟨CG, hCG, fun a b M u g V C hVm hVe hM hg hw => ?_⟩
  have h1 : AEMeasurable (fun tx : ℝ × Space3 => ‖V tx.1 tx.2‖ₑ ^ ((10 : ℝ≥0∞) / 3).toReal) (strip a b) := hVm.enorm.pow_const _
  have hgm : ∀ i, AEMeasurable (fun tx : ℝ × Space3 => ‖g tx.1 tx.2 i‖ₑ ^ (2 : ℝ≥0∞).toReal) (strip a b) := fun i =>
    (hg i).1.aestronglyMeasurable.enorm.pow_const _
  have hgi : ∀ i, Integrable (fun tx : ℝ × Space3 => ‖g tx.1 tx.2 i‖ ^ 2) (strip a b) := fun i => integrable_sq (hg i).1
  have hsl : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i, MemLp (fun x => g t x i) 2 (volume : Measure Space3) := by
    rw [ae_all_iff]
    intro i
    have k1 := (hg i).1.aestronglyMeasurable
    have k2 := hgi i
    unfold strip at k1 k2
    filter_upwards [k1.prodMk_left, k2.prod_right_ae] with t ht ht'
    exact (memLp_two_iff_integrable_sq_norm ht).2 ht'
  unfold strip at h1 ⊢
  rw [lintegral_prod _ h1]
  have key : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∫⁻ x, ‖V t x‖ₑ ^ ((10 : ℝ≥0∞) / 3).toReal
      ≤ ENNReal.ofReal (CG * (M ^ 2) ^ ((2 : ℝ) / 3)) * ∑ i, ∫⁻ x, ‖g t x i‖ₑ ^ (2 : ℝ≥0∞).toReal := by
    filter_upwards [hsl, hw, ae_restrict_mem measurableSet_Ioo] with t h2 h3 ht
    obtain ⟨m1, m2⟩ := hI ((u t).1 : Space3 → Space3) (g t) (Lp.memLp _) h2 h3
    have e : ∫⁻ x, ‖V t x‖ₑ ^ ((10 : ℝ≥0∞) / 3).toReal = ENNReal.ofReal (∫ x, ‖(u t).1 x‖ ^ ((10 : ℝ) / 3)) := by
      rw [ofReal_integral_rpow (by norm_num) (integrable_ten_thirds m1), toReal_ten_thirds]
      refine lintegral_congr_ae ?_
      filter_upwards [hVe t (Set.Ioo_subset_Icc_self ht)] with x hx
      rw [hx]
    have i2 : ∀ i, Integrable (fun x => ‖g t x i‖ ^ 2) (volume : Measure Space3) := fun i => integrable_sq (h2 i)
    have e2 : ∑ i, ∫⁻ x, ‖g t x i‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (∫ x, ∑ i, ‖g t x i‖ ^ 2) := by
      rw [integral_finsetSum _ fun i _ => i2 i, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x => by positivity]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_ofNat]
      have i3 : Integrable (fun x => ‖g t x i‖ ^ (2 : ℝ)) (volume : Measure Space3) := by simpa only [Real.rpow_two] using i2 i
      rw [← ofReal_integral_rpow (by norm_num) i3]
      simp only [Real.rpow_two]
    have e3 : ∫ x, ‖(u t).1 x‖ ^ 2 ≤ M ^ 2 := by
      have h4 : ENNReal.ofReal (∫ x, ‖(u t).1 x‖ ^ 2) = ENNReal.ofReal (‖(u t).1‖ ^ 2) := by
        have i3 : Integrable (fun x => ‖(u t).1 x‖ ^ (2 : ℝ)) (volume : Measure Space3) := by
          simpa only [Real.rpow_two] using integrable_sq (Lp.memLp (u t).1)
        rw [← lintegral_sq_eq, ENNReal.toReal_ofNat, ← ofReal_integral_rpow (by norm_num) i3]
        simp only [Real.rpow_two]
      rw [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => by positivity) (by positivity)] at h4
      rw [h4]
      have h5 : ‖(u t).1‖ ≤ M := hM t ht
      gcongr
    rw [e, e2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (m2.trans ?_)
    have h6 : 0 ≤ ∫ x, ∑ i, ‖g t x i‖ ^ 2 := integral_nonneg fun x => by positivity
    have h7 : 0 ≤ ∫ x, ‖(u t).1 x‖ ^ 2 := integral_nonneg fun x => by positivity
    have h8 := Real.rpow_le_rpow h7 e3 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    gcongr
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i _ => ?_]
  · gcongr with i
    have := (hg i).2
    unfold strip at this
    rwa [lintegral_prod _ (hgm i)] at this
  · exact (hgm i).lintegral_prod_right'

end NavierStokesPrevalence.LerayHopf
