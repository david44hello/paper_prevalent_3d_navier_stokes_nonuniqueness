-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Interp

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! # Integrals of powers of the norm -/

lemma enorm_rpow_eq (v : Space3) {q : ℝ} (hq : 0 ≤ q) : ‖v‖ₑ ^ q = ENNReal.ofReal (‖v‖ ^ q) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq]

lemma integrable_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Space3} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

lemma lintegral_enorm_sq {f : Space3 → Space3} (hf : MemLp f 2 (volume : Measure Space3)) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq hf) (Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [enorm_rpow_eq _ (by norm_num), Real.rpow_two]

lemma integrable_sum_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → Fin 3 → Space3}
    (hg : ∀ i, MemLp (fun x => g x i) 2 μ) : Integrable (fun x => ∑ i : Fin 3, ‖g x i‖ ^ 2) μ :=
  integrable_finsetSum _ fun i _ => integrable_norm_sq (hg i)

lemma eLpNorm_partial_le {g : Space3 → Fin 3 → Space3} (hg : ∀ i, MemLp (fun x => g x i) 2 (volume : Measure Space3))
    (i : Fin 3) : eLpNorm (fun x => g x i) 2 volume ≤ ENNReal.ofReal (Real.sqrt (∫ x : Space3, ∑ i : Fin 3, ‖g x i‖ ^ 2)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hg i).aestronglyMeasurable,
    ENNReal.toReal_ofNat, lintegral_enorm_sq (hg i), ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => sq_nonneg _)
      (by norm_num), ← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  exact integral_mono (integrable_norm_sq (hg i)) (integrable_sum_sq hg) fun x =>
    Finset.single_le_sum (f := fun j => ‖g x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

section TenThirds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Space3}

lemma memLp_tenThirds (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ ((10 : ℝ) / 3) ∂μ < ⊤) :
    MemLp f ((10 : ℝ≥0∞) / 3) μ := by
  have h0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by simp
  have ht : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hr : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by simp
  change eLpNorm f ((10 : ℝ≥0∞) / 3) μ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht hf, hr]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne

lemma lintegral_enorm_norm_rpow : ∫⁻ x, ‖‖f x‖ ^ ((10 : ℝ) / 3)‖ₑ ∂μ = ∫⁻ x, ‖f x‖ₑ ^ ((10 : ℝ) / 3) ∂μ := by
  refine lintegral_congr fun x => ?_
  rw [enorm_rpow_eq _ (by norm_num), Real.enorm_of_nonneg (by positivity)]

lemma integrable_tenThirds (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ ((10 : ℝ) / 3) ∂μ < ⊤) :
    Integrable (fun x => ‖f x‖ ^ ((10 : ℝ) / 3)) μ :=
  ⟨(hf.norm.aemeasurable.pow_const _).aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_enorm_norm_rpow]
    exact h⟩

lemma integral_tenThirds_le (hf : AEStronglyMeasurable f μ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ‖f x‖ₑ ^ ((10 : ℝ) / 3) ∂μ ≤ ENNReal.ofReal c) : ∫ x, ‖f x‖ ^ ((10 : ℝ) / 3) ∂μ ≤ c := by
  have hint := integrable_tenThirds hf (h.trans_lt ENNReal.ofReal_lt_top)
  rw [← ENNReal.ofReal_le_ofReal_iff hc,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
  refine le_of_eq_of_le (lintegral_congr fun x => ?_) h
  exact (enorm_rpow_eq _ (by norm_num)).symm

/-- Hölder's inequality `∫ |f|^{10/3} ≤ (∫ |f|²)^{2/3} (∫ |f|⁶)^{1/3}`. -/
lemma lintegral_tenThirds_le (hf : AEStronglyMeasurable f μ) : ∫⁻ x, ‖f x‖ₑ ^ ((10 : ℝ) / 3) ∂μ ≤
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ) / 3) * (∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂μ) ^ ((1 : ℝ) / 3) := by
  have hpq : ((3 : ℝ) / 2).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hf.enorm.pow_const ((4 : ℝ) / 3)) (hf.enorm.pow_const (2 : ℝ))
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at h
  have hs : ∀ x, ‖f x‖ₑ ^ ((4 : ℝ) / 3) * ‖f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ ((10 : ℝ) / 3) := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [hs] at h
  norm_num at h ⊢
  exact h

end TenThirds

lemma energy_norm_sq (u : EnergySpace) : ‖u‖ ^ 2 = ∫ x : Space3, ‖(u.1 : Space3 → Space3) x‖ ^ 2 := by
  have h : ‖u‖ ^ 2 = inner ℝ u.1 u.1 := (real_inner_self_eq_norm_sq u.1).symm
  rw [h, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

lemma ae_slice_memLp {μ : Measure ℝ} [SFinite μ] {g : ℝ → Space3 → Fin 3 → Space3}
    (hg : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g tx.1 tx.2 i) 2 (μ.prod (volume : Measure Space3))) :
    ∀ᵐ t ∂μ, ∀ i, MemLp (fun x => g t x i) 2 (volume : Measure Space3) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(hg i).aestronglyMeasurable.prodMk_left, (integrable_norm_sq (hg i)).prod_right_ae] with t h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1).mpr h2

end NavierStokesPrevalence.Interp
