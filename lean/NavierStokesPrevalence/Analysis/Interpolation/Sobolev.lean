-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Interpolation.Averages
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Interp

open scoped BigOperators ContDiff ENNReal NNReal Convolution
open MeasureTheory Filter Topology

/-! # Sobolev's inequality for weakly differentiable fields

The averages of `u`, cut off at radius `n`, are smooth with compact support. The classical inequality bounds their `L⁶`
norms, and Fatou's lemma passes to the limit. -/

/-! ## Cutoff functions -/

/-- A smooth cutoff function: `1` on the unit ball, `0` outside the ball of radius `2`. -/
noncomputable def cutOne : ContDiffBump (0 : Space3) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

/-- The cutoff function at radius `n + 1`. -/
noncomputable def cut (n : ℕ) (x : Space3) : ℝ := cutOne (((n : ℝ) + 1)⁻¹ • x)

lemma cut_nonneg (n : ℕ) (x : Space3) : 0 ≤ cut n x := cutOne.nonneg

lemma cut_le_one (n : ℕ) (x : Space3) : cut n x ≤ 1 := cutOne.le_one

lemma cut_contDiff (n : ℕ) : ContDiff ℝ ∞ (cut n) := cutOne.contDiff.comp (contDiff_const_smul _)

lemma cut_hasCompactSupport (n : ℕ) : HasCompactSupport (cut n) :=
  cutOne.hasCompactSupport.comp_smul (inv_ne_zero (by positivity : ((n : ℝ) + 1) ≠ 0))

lemma cut_tendsto (x : Space3) : Tendsto (fun n : ℕ => cut n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  symm
  refine cutOne.one_of_mem_closedBall ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ‖x‖ ≤ (n : ℝ) + 1 := ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)).trans (by linarith)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
  change ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hpos]
  linarith

lemma exists_fderiv_cut_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (x : Space3), ‖fderiv ℝ (cut n) x‖ ≤ K * ((n : ℝ) + 1)⁻¹ := by
  have hcd : ContDiff ℝ ∞ (cutOne : Space3 → ℝ) := cutOne.contDiff
  obtain ⟨K, hK⟩ := (hcd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (cutOne.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun n x => ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h0 : HasFDerivAt (fun y : Space3 => ((n : ℝ) + 1)⁻¹ • y) (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
    (hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹
  have h1 : HasFDerivAt (cut n)
      ((fderiv ℝ (cutOne : Space3 → ℝ) (((n : ℝ) + 1)⁻¹ • x)).comp (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Space3)) x :=
    HasFDerivAt.comp x (hcd.differentiable (by simp) _).hasFDerivAt h0
  rw [h1.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, norm_inv,
    Real.norm_of_nonneg hpos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK _) (by positivity)

/-! ## Operator norms and partial derivatives -/

lemma eq_sum_basis3 (v : Space3) : v = ∑ i : Fin 3, v i • basis3 i := by
  ext j
  simp [basis3, Finset.sum_apply, Pi.single_apply]

lemma opNorm_le_sum_basis3 (A : Space3 →L[ℝ] Space3) : ‖A‖ ≤ ∑ i : Fin 3, ‖A (basis3 i)‖ := by
  refine A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  calc ‖A v‖ = ‖∑ i : Fin 3, v i • A (basis3 i)‖ := by
        conv_lhs => rw [eq_sum_basis3 v, map_sum]
        simp_rw [map_smul]
    _ ≤ ∑ i : Fin 3, ‖v i • A (basis3 i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ‖A (basis3 i)‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : Fin 3, ‖A (basis3 i)‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm

/-! ## The inequality for the regularized fields -/

/-- The classical inequality for smooth fields with compact support. -/
lemma exists_sobolev_smooth : ∃ S : ℝ≥0, ∀ w : Space3 → Space3, ContDiff ℝ 1 w → HasCompactSupport w →
    eLpNorm w 6 volume ≤ S * eLpNorm (fderiv ℝ w) 2 volume := by
  refine ⟨eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space3) ((2 : ℝ≥0) : ℝ), fun w hw hc => ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Space3) hw hc (p := 2) (p' := 6) (by norm_num)
    (by simp) (by rw [finrank_euclideanSpace_fin]; norm_num)
  exact_mod_cast h

lemma fderiv_cut_smul (n : ℕ) {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) (x : Space3) :
    fderiv ℝ (fun y => cut n y • v y) x = cut n x • fderiv ℝ v x + (fderiv ℝ (cut n) x).smulRight (v x) :=
  fderiv_fun_smul ((cut_contDiff n).differentiable (by simp) x) (hv.differentiable (by simp) x)

lemma eLpNorm_fderiv_cut_smul_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (n : ℕ) (x : Space3), ‖fderiv ℝ (cut n) x‖ ≤ K * ((n : ℝ) + 1)⁻¹) (n : ℕ) {v : Space3 → Space3}
    (hv : ContDiff ℝ ∞ v) :
    eLpNorm (fderiv ℝ fun y => cut n y • v y) 2 volume ≤
      ∑ i : Fin 3, eLpNorm (fun x => fderiv ℝ v x (basis3 i)) 2 volume +
        ENNReal.ofReal (K * ((n : ℝ) + 1)⁻¹) * eLpNorm v 2 volume := by
  have hKn : 0 ≤ K * ((n : ℝ) + 1)⁻¹ := by positivity
  have hcd : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  have hcw : Continuous (fderiv ℝ fun y => cut n y • v y) := ((cut_contDiff n).smul hv).continuous_fderiv (by simp)
  have h1 : ∀ x, ‖fderiv ℝ (fun y => cut n y • v y) x‖ ≤
      ‖(∑ i : Fin 3, fun x => ‖fderiv ℝ v x (basis3 i)‖) x + ((K * ((n : ℝ) + 1)⁻¹) • fun x => ‖v x‖) x‖ := by
    intro x
    have hsum : 0 ≤ ∑ i : Fin 3, ‖fderiv ℝ v x (basis3 i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (add_nonneg hsum (mul_nonneg hKn (norm_nonneg _))), fderiv_cut_smul n hv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (cut_nonneg n x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le_one n x)).trans (opNorm_le_sum_basis3 _)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hK n x) (norm_nonneg _)
  refine (eLpNorm_mono hcw.aestronglyMeasurable h1).trans ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_))
  · refine (eLpNorm_sum_le (by norm_num)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hcd.clm_apply continuous_const).aestronglyMeasurable
  · rw [eLpNorm_const_smul, eLpNorm_norm _ hv.continuous.aestronglyMeasurable, Real.enorm_of_nonneg hKn]

/-- One step of the approximation. -/
lemma eLpNorm_cut_avg_le {S : ℝ≥0} (hS : ∀ w : Space3 → Space3, ContDiff ℝ 1 w → HasCompactSupport w →
      eLpNorm w 6 volume ≤ S * eLpNorm (fderiv ℝ w) 2 volume) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (n : ℕ) (x : Space3), ‖fderiv ℝ (cut n) x‖ ≤ K * ((n : ℝ) + 1)⁻¹)
    {u : Space3 → Space3} {g : Space3 → Fin 3 → Space3}
    (hu : MemLp u 2 (volume : Measure Space3)) (hg : ∀ i, MemLp (fun x => g x i) 2 (volume : Measure Space3))
    (hug : ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (g x i) (η x) = -(∫ x : Space3, inner ℝ (u x) (partialDerivVec i η x))) (n : ℕ) :
    eLpNorm (fun x => cut n x • avg n u x) 6 volume ≤
      S * (∑ i : Fin 3, eLpNorm (fun x => g x i) 2 volume + ENNReal.ofReal (K * ((n : ℝ) + 1)⁻¹) * eLpNorm u 2 volume) := by
  have hav := avg_contDiff n hu
  refine (hS _ (((cut_contDiff n).smul hav).of_le (by simp)) (cut_hasCompactSupport n).smul_right).trans ?_
  refine mul_le_mul_right ((eLpNorm_fderiv_cut_smul_le hK0 hK n hav).trans (add_le_add ?_ ?_)) _
  · refine Finset.sum_le_sum fun i _ => ?_
    have h : (fun x => fderiv ℝ (avg n u) x (basis3 i)) = avg n fun x => g x i :=
      funext fun x => fderiv_avg_eq n hu (hg i) (hug i) x
    rw [h]
    exact eLpNorm_avg_le n (hg i)
  · exact mul_le_mul_right (eLpNorm_avg_le n hu) _

/-- Sobolev's inequality with the sum of the norms of the partial derivatives on the right. -/
theorem exists_sobolev_sum : ∃ S : ℝ≥0, ∀ (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3),
    MemLp u 2 (volume : Measure Space3) → (∀ i, MemLp (fun x => g x i) 2 (volume : Measure Space3)) →
    (∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (g x i) (η x) = -(∫ x : Space3, inner ℝ (u x) (partialDerivVec i η x))) →
    eLpNorm u 6 volume ≤ S * ∑ i : Fin 3, eLpNorm (fun x => g x i) 2 volume := by
  obtain ⟨S, hS⟩ := exists_sobolev_smooth
  obtain ⟨K, hK0, hK⟩ := exists_fderiv_cut_bound
  refine ⟨S, fun u g hu hg hug => ?_⟩
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun x => cut n x • avg n u x) (volume : Measure Space3) := fun n =>
    ((cut_contDiff n).continuous.smul (avg_contDiff n hu).continuous).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂(volume : Measure Space3), Tendsto (fun n : ℕ => cut n x • avg n u x) atTop (𝓝 (u x)) := by
    filter_upwards [avg_tendsto_ae hu] with x hx
    have h := (cut_tendsto x).smul hx
    rwa [one_smul] at h
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas u hu.aestronglyMeasurable hlim).trans ?_
  have hz : Tendsto (fun n : ℕ => K * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
    simpa [one_div] using h
  have hz2 : Tendsto (fun n : ℕ => ENNReal.ofReal (K * ((n : ℝ) + 1)⁻¹) * eLpNorm u 2 volume) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (b := eLpNorm u 2 volume) (ENNReal.tendsto_ofReal hz) (Or.inr hu.ne)
    simpa using h
  have hz3 : Tendsto (fun n : ℕ => (S : ℝ≥0∞) * (∑ i : Fin 3, eLpNorm (fun x => g x i) 2 volume +
      ENNReal.ofReal (K * ((n : ℝ) + 1)⁻¹) * eLpNorm u 2 volume)) atTop
      (𝓝 (S * ∑ i : Fin 3, eLpNorm (fun x => g x i) 2 volume)) := by
    have h := ENNReal.Tendsto.const_mul (a := (S : ℝ≥0∞)) (hz2.const_add (∑ i : Fin 3, eLpNorm (fun x => g x i) 2 volume))
      (Or.inr ENNReal.coe_ne_top)
    simpa using h
  rw [← hz3.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => eLpNorm_cut_avg_le hS hK0 hK hu hg hug n)

end NavierStokesPrevalence.Interp
