-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ProfileAux

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Radial weights and power bounds on `ℝ³` -/

lemma finrank_space3 : Module.finrank ℝ Space3 = 3 := by simp

lemma integrableOn_inv_norm_sq (R : ℝ) : IntegrableOn (fun x : Space3 => (‖x‖ ^ 2)⁻¹) (Metric.ball 0 R) := by
  refine (integrableOn_fun_norm_addHaar (volume : Measure Space3) (f := fun s : ℝ => (s ^ 2)⁻¹) (r := R)).2 ?_
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 R) := integrableOn_const (by simp)
  refine hone.congr_fun (fun s hs => ?_) measurableSet_Ioo
  have hs0 : s ≠ 0 := hs.1.ne'
  simp only [finrank_space3, smul_eq_mul]
  field_simp

lemma integrable_inv_one_add_norm_pow {p : ℕ} (hp : 3 < p) : Integrable (fun x : Space3 => ((1 + ‖x‖) ^ p)⁻¹) := by
  have hbase : Integrable (fun x : Space3 => (1 + ‖x‖) ^ (-(p : ℝ))) :=
    integrable_one_add_norm (by rw [finrank_space3]; exact_mod_cast hp)
  refine hbase.congr (Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(p : ℝ)) = ((1 + ‖x‖) ^ p)⁻¹
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma ae_ne_zero_space3 : ∀ᵐ x : Space3, x ≠ 0 := by
  have hnull : (volume : Measure Space3) {(0 : Space3)} = 0 := measure_singleton 0
  exact compl_mem_ae_iff.2 hnull

/-- A continuous function with a power bound away from the unit ball has the bound with `1 + |y|` everywhere. -/
lemma global_power_bound {F : Type*} [NormedAddCommGroup F] {f : Space3 → F} (hf : Continuous f) (p : ℕ) {CC : ℝ}
    (hCC : 0 ≤ CC) (hfar : ∀ y : Space3, 1 ≤ ‖y‖ → ‖f y‖ ≤ CC / ‖y‖ ^ p) :
    ∃ KK : ℝ, 0 < KK ∧ ∀ y : Space3, ‖f y‖ ≤ KK / (1 + ‖y‖) ^ p := by
  obtain ⟨MM, hMM⟩ := (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn hf.continuousOn
  have hMM0 : 0 ≤ MM := (norm_nonneg _).trans (hMM 0 (by simp))
  refine ⟨(MM + CC + 1) * 2 ^ p, by positivity, fun y => ?_⟩
  have hden : 0 < (1 + ‖y‖) ^ p := by positivity
  rw [le_div_iff₀ hden]
  rcases le_total ‖y‖ 1 with hy | hy
  · have h1 : ‖f y‖ ≤ MM + CC + 1 := (hMM y (by simpa using hy)).trans (by linarith)
    have h2 : (1 + ‖y‖) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
    exact mul_le_mul h1 h2 hden.le (by positivity)
  · have hy0 : 0 < ‖y‖ := by linarith
    have h1 : ‖f y‖ * ‖y‖ ^ p ≤ CC := (le_div_iff₀ (by positivity)).1 (hfar y hy)
    have h2 : (1 + ‖y‖) ^ p ≤ 2 ^ p * ‖y‖ ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) p
    calc ‖f y‖ * (1 + ‖y‖) ^ p ≤ ‖f y‖ * (2 ^ p * ‖y‖ ^ p) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = (‖f y‖ * ‖y‖ ^ p) * 2 ^ p := by ring
      _ ≤ (MM + CC + 1) * 2 ^ p := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma integrable_norm_pow_of_bound {F : Type*} [NormedAddCommGroup F] {f : Space3 → F}
    (hf : AEStronglyMeasurable f (volume : Measure Space3)) {p q : ℕ} (hpq : 3 < p * q) {KK : ℝ}
    (hbd : ∀ y : Space3, ‖f y‖ ≤ KK / (1 + ‖y‖) ^ p) : Integrable (fun y : Space3 => ‖f y‖ ^ q) := by
  refine ((integrable_inv_one_add_norm_pow hpq).const_mul (KK ^ q)).mono' (hf.norm.pow q) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖f y‖ ^ q ≤ (KK / (1 + ‖y‖) ^ p) ^ q := pow_le_pow_left₀ (norm_nonneg _) (hbd y) q
    _ = KK ^ q * ((1 + ‖y‖) ^ (p * q))⁻¹ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

lemma memLp_of_bound {F : Type*} [NormedAddCommGroup F] {f : Space3 → F}
    (hf : AEStronglyMeasurable f (volume : Measure Space3)) {p q : ℕ} (hq : q ≠ 0) (hpq : 3 < p * q) {KK : ℝ}
    (hbd : ∀ y : Space3, ‖f y‖ ≤ KK / (1 + ‖y‖) ^ p) : MemLp f (q : ℝ≥0∞) (volume : Measure Space3) := by
  refine (integrable_norm_rpow_iff hf (by exact_mod_cast hq) (ENNReal.natCast_ne_top q)).1 ?_
  simpa using integrable_norm_pow_of_bound hf hpq hbd

lemma integrable_gradSq_of_bound {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) {p : ℕ} (hp : 2 ≤ p) {KK : ℝ}
    (hbd : ∀ y : Space3, ‖fderiv ℝ v y‖ ≤ KK / (1 + ‖y‖) ^ p) :
    Integrable (fun y : Space3 => ∑ i : Fin 3, ‖partialDerivVec i v y‖ ^ 2) := by
  have hcont : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  refine integrable_finsetSum _ fun i _ => ?_
  have hpart : Continuous (partialDerivVec i v) := hcont.clm_apply continuous_const
  refine integrable_norm_pow_of_bound (p := p) (q := 2) hpart.aestronglyMeasurable (by omega) (KK := KK) fun y => ?_
  have hnorm : ‖basis3 i‖ = 1 := by simp [basis3]
  calc ‖partialDerivVec i v y‖ ≤ ‖fderiv ℝ v y‖ * ‖basis3 i‖ := (fderiv ℝ v y).le_opNorm _
    _ = ‖fderiv ℝ v y‖ := by rw [hnorm, mul_one]
    _ ≤ _ := hbd y

end NavierStokesPrevalence.ProfileAux
