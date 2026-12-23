-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import NavierStokesPrevalence.Analysis.Interpolation.Sobolev
import NavierStokesPrevalence.Analysis.Interpolation.JointVersion
import NavierStokesPrevalence.Analysis.Interpolation.Powers
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Sobolev's inequality and interpolation in three dimensions -/

/-- `g` is the weak gradient of `u` on `ℝ³`. -/
def IsWeakGradAt (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3) : Prop :=
  ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
    ∫ x : Space3, inner ℝ (g x i) (η x) = -(∫ x : Space3, inner ℝ (u x) (partialDerivVec i η x))

/-- Sobolev's inequality `‖u‖₆ ≤ C ‖∇u‖₂` for square-integrable fields with a square-integrable weak gradient. -/
theorem exists_sobolev_six : ∃ C : ℝ, 0 < C ∧ ∀ (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3),
    MemLp u 2 (volume : Measure Space3) → (∀ i, MemLp (fun x => g x i) 2 (volume : Measure Space3)) → IsWeakGradAt u g →
    MemLp u 6 (volume : Measure Space3) ∧
      eLpNorm u 6 volume ≤ ENNReal.ofReal (C * Real.sqrt (∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2)) := by
  obtain ⟨S, hS⟩ := Interp.exists_sobolev_sum
  refine ⟨3 * (S : ℝ) + 1, by positivity, fun u g hu hg hug => ?_⟩
  have hle : eLpNorm u 6 volume ≤ ENNReal.ofReal ((3 * (S : ℝ) + 1) * Real.sqrt (∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2)) := by
    refine (hS u g hu hg hug).trans ?_
    calc (S : ℝ≥0∞) * ∑ i : Fin 3, eLpNorm (fun x => g x i) 2 volume
        ≤ (S : ℝ≥0∞) * ∑ _i : Fin 3, ENNReal.ofReal (Real.sqrt (∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2)) :=
          mul_le_mul_right (Finset.sum_le_sum fun i _ => Interp.eLpNorm_partial_le hg i) _
      _ = ENNReal.ofReal (3 * (S : ℝ) * Real.sqrt (∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
          push_cast
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩

/-- Interpolation on one time slice, for the lower Lebesgue integral. -/
lemma exists_lintegral_slice : ∃ C : ℝ, 0 < C ∧ ∀ (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3),
    MemLp u 2 (volume : Measure Space3) → (∀ i, MemLp (fun x => g x i) 2 (volume : Measure Space3)) → IsWeakGradAt u g →
    ∫⁻ x : Space3, ‖u x‖ₑ ^ ((10 : ℝ) / 3) ≤
      ENNReal.ofReal (C * (∫ x : Space3, ‖u x‖ ^ 2) ^ ((2 : ℝ) / 3) * ∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_sobolev_six
  refine ⟨C ^ 2, by positivity, fun u g hu hg hug => ?_⟩
  have h6 := (h u g hu hg hug).2
  have hD : 0 ≤ ∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2 := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hU : 0 ≤ ∫ x : Space3, ‖u x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h3 : (∫⁻ x, ‖u x‖ₑ ^ (6 : ℝ)) ^ ((1 : ℝ) / 3) ≤ ENNReal.ofReal (C ^ 2 * ∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2) := by
    have he : (∫⁻ x, ‖u x‖ₑ ^ (6 : ℝ)) ^ ((1 : ℝ) / 3) = eLpNorm u 6 volume ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hu.aestronglyMeasurable,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
      norm_num
    rw [he]
    refine (ENNReal.rpow_le_rpow h6 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow, Real.sq_sqrt hD]
  refine (Interp.lintegral_tenThirds_le hu.aestronglyMeasurable).trans ?_
  rw [Interp.lintegral_enorm_sq hu, ENNReal.ofReal_rpow_of_nonneg hU (by norm_num)]
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Interpolation on one time slice: `∫ |u|^{10/3} ≤ C (∫ |u|²)^{2/3} ∫ |∇u|²`. -/
theorem exists_interpolation_slice : ∃ C : ℝ, 0 < C ∧ ∀ (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3),
    MemLp u 2 (volume : Measure Space3) → (∀ i, MemLp (fun x => g x i) 2 (volume : Measure Space3)) → IsWeakGradAt u g →
    MemLp u ((10 : ℝ≥0∞) / 3) (volume : Measure Space3) ∧
      ∫ x : Space3, ‖u x‖ ^ ((10 : ℝ) / 3) ≤
        C * (∫ x : Space3, ‖u x‖ ^ 2) ^ ((2 : ℝ) / 3) * ∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_slice
  refine ⟨C, hC, fun u g hu hg hug => ?_⟩
  have hle := h u g hu hg hug
  have hD : 0 ≤ ∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2 := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hU : 0 ≤ ∫ x : Space3, ‖u x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  exact ⟨Interp.memLp_tenThirds hu.aestronglyMeasurable (hle.trans_lt ENNReal.ofReal_lt_top),
    Interp.integral_tenThirds_le hu.aestronglyMeasurable (by positivity) hle⟩

/-- The global space-time interpolation inequality, with its constant. -/
theorem exists_gagliardo_nirenberg_3d_global : ∃ C_GN : ℝ, 0 < C_GN ∧
    ∀ (a b E0 G0 : ℝ) (u : ℝ → EnergySpace) (u_rep : ℝ → Space3 → Space3) (gradU : ℝ → Space3 → Fin 3 → Space3),
      a < b → 0 ≤ E0 → 0 ≤ G0 → ContinuousOn u (Set.Icc a b) → AEStronglyMeasurable (fun tx : ℝ × Space3 => u_rep tx.1 tx.2)
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      (∀ t ∈ Set.Icc a b, u_rep t =ᵐ[volume] (u t).1) → (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
            -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x))) →
      (∀ t ∈ Set.Ioo a b, ‖u t‖ ^ 2 ≤ E0) → (∫ t in Set.Ioo a b, ∫ x : Space3, gradNormSq gradU t x ≤ G0) →
      MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3) ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
      ∫ t in Set.Ioo a b, ∫ x : Space3, ‖u_rep t x‖ ^ ((10 : ℝ) / 3) ≤ C_GN * E0 ^ ((2 : ℝ) / 3) * G0 := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_slice
  refine ⟨C, hC, fun a b E0 G0 u u_rep gradU _ hE0 hG0 _ hmeas hrep hgrad hweak hE hG => ?_⟩
  have hsq := Interp.integrable_sum_sq hgrad
  have hGint : Integrable (fun t => ∫ x : Space3, gradNormSq gradU t x) (volume.restrict (Set.Ioo a b)) :=
    hsq.integral_prod_left
  have hGnn : ∀ t, 0 ≤ ∫ x : Space3, gradNormSq gradU t x := fun t =>
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∫⁻ x : Space3, ‖u_rep t x‖ₑ ^ ((10 : ℝ) / 3) ≤
      ENNReal.ofReal (C * E0 ^ ((2 : ℝ) / 3) * ∫ x : Space3, gradNormSq gradU t x) := by
    filter_upwards [hweak, Interp.ae_slice_memLp hgrad, ae_restrict_mem measurableSet_Ioo] with t hw hg ht
    have hr := hrep t (Set.Ioo_subset_Icc_self ht)
    have hu2 : MemLp (u_rep t) 2 (volume : Measure Space3) := (memLp_congr_ae hr).mpr (Lp.memLp (u t).1)
    have hwg : IsWeakGradAt (u_rep t) (gradU t) := by
      intro i η hη
      rw [hw i η hη]
      refine congrArg Neg.neg (integral_congr_ae ?_)
      filter_upwards [hr] with x hx
      rw [hx]
    have hn : ∫ x : Space3, ‖u_rep t x‖ ^ 2 ≤ E0 := by
      refine le_of_eq_of_le ?_ (hE t ht)
      rw [Interp.energy_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hr] with x hx
      rw [hx]
    refine (h (u_rep t) (gradU t) hu2 hg hwg).trans (ENNReal.ofReal_le_ofReal ?_)
    have hU : 0 ≤ ∫ x : Space3, ‖u_rep t x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ (hGnn t)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU hn (by norm_num)) hC.le
  have hc : 0 ≤ C * E0 ^ ((2 : ℝ) / 3) := by positivity
  have hle : ∫⁻ tx : ℝ × Space3, ‖u_rep tx.1 tx.2‖ₑ ^ ((10 : ℝ) / 3) ∂((volume.restrict (Set.Ioo a b)).prod volume) ≤
      ENNReal.ofReal (C * E0 ^ ((2 : ℝ) / 3) * G0) := by
    rw [lintegral_prod _ (hmeas.enorm.pow_const _)]
    refine (lintegral_mono_ae hslice).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hGint.const_mul _) (Eventually.of_forall fun t => mul_nonneg hc (hGnn t)),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG hc)
  have hfin := hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨Interp.memLp_tenThirds hmeas hfin, ?_⟩
  have hprod := integral_prod _ (Interp.integrable_tenThirds hmeas hfin)
  exact hprod.symm.trans_le (Interp.integral_tenThirds_le hmeas (mul_nonneg hc hG0) hle)

/-- Weakly continuous curves in `H` have a jointly measurable version. -/
theorem exists_joint_version (a b : ℝ) (u : ℝ → EnergySpace)
    (hu : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Icc a b)) :
    ∃ u_rep : ℝ → Space3 → Space3, AEStronglyMeasurable (fun tx : ℝ × Space3 => u_rep tx.1 tx.2)
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
      ∀ t ∈ Set.Icc a b, u_rep t =ᵐ[volume] ((u t).1 : Space3 → Space3) := by
  rcases le_or_gt a b with hab | hab
  · have hu' : ∀ φ : EnergySpace, Continuous fun t : ℝ => inner ℝ (u (Set.projIcc a b hab t)) φ := fun φ =>
      (hu φ).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (Set.projIcc a b hab t).2
    obtain ⟨v, hv, hvu⟩ := Interp.exists_joint_version_of_continuous (u := fun t => u (Set.projIcc a b hab t)) hu'
    refine ⟨v, hv.aestronglyMeasurable, fun t ht => ?_⟩
    have h := hvu t
    rwa [Set.projIcc_of_mem hab ht] at h
  · refine ⟨fun _ _ => 0, aestronglyMeasurable_const, fun t ht => ?_⟩
    rw [Set.Icc_eq_empty (not_le.mpr hab)] at ht
    exact ht.elim

end NavierStokesPrevalence
