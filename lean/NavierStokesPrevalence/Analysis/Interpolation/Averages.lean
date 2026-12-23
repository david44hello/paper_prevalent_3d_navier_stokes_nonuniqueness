-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Interp

open scoped BigOperators ContDiff ENNReal Convolution
open MeasureTheory Filter Topology

/-! # Averages of square-integrable vector fields over small balls

`avg n f` is the convolution of `f` with a smooth nonnegative kernel of integral one supported in the ball of radius
`2 / (n + 1)`. The averages are smooth, converge to `f` almost everywhere, do not increase the `L²` norm, and the partial
derivatives of `avg n u` are the averages of the weak partial derivatives of `u`. -/

/-- The bump functions behind the averaging kernels. -/
noncomputable def bump (n : ℕ) : ContDiffBump (0 : Space3) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_right one_lt_two (by positivity)

/-- The averaging kernels. -/
noncomputable def ker (n : ℕ) : Space3 → ℝ := (bump n).normed volume

/-- The average of `f` with respect to the `n`-th kernel. -/
noncomputable def avg (n : ℕ) (f : Space3 → Space3) : Space3 → Space3 :=
  ker n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma ker_nonneg (n : ℕ) (x : Space3) : 0 ≤ ker n x := (bump n).nonneg_normed x

lemma ker_contDiff (n : ℕ) : ContDiff ℝ ∞ (ker n) := (bump n).contDiff_normed

lemma ker_continuous (n : ℕ) : Continuous (ker n) := (ker_contDiff n).continuous

lemma ker_hasCompactSupport (n : ℕ) : HasCompactSupport (ker n) := (bump n).hasCompactSupport_normed

lemma ker_integral (n : ℕ) : ∫ x, ker n x = 1 := (bump n).integral_normed

lemma ker_integrable (n : ℕ) : Integrable (ker n) := (bump n).integrable_normed

lemma ker_lintegral (n : ℕ) : ∫⁻ x, ENNReal.ofReal (ker n x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (ker_integrable n) (Eventually.of_forall (ker_nonneg n)), ker_integral,
    ENNReal.ofReal_one]

lemma avg_apply (n : ℕ) (f : Space3 → Space3) (x : Space3) : avg n f x = ∫ t, ker n t • f (x - t) := rfl

lemma avg_eq_swap (n : ℕ) (f : Space3 → Space3) (x : Space3) : avg n f x = ∫ y, ker n (x - y) • f y := by
  unfold avg
  rw [convolution_eq_swap]
  rfl

lemma avg_congr {f g : Space3 → Space3} (n : ℕ) (h : f =ᵐ[volume] g) : avg n f = avg n g :=
  convolution_congr _ Filter.EventuallyEq.rfl h

lemma locallyIntegrable_of_memLp_two {f : Space3 → Space3} (hf : MemLp f 2 (volume : Measure Space3)) :
    LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)

lemma avg_contDiff (n : ℕ) {f : Space3 → Space3} (hf : MemLp f 2 (volume : Measure Space3)) : ContDiff ℝ ∞ (avg n f) :=
  (ker_hasCompactSupport n).contDiff_convolution_left _ (ker_contDiff n) (locallyIntegrable_of_memLp_two hf)

lemma avg_tendsto_ae {f : Space3 → Space3} (hf : MemLp f 2 (volume : Measure Space3)) :
    ∀ᵐ x ∂(volume : Measure Space3), Tendsto (fun n : ℕ => avg n f x) atTop (𝓝 (f x)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := bump) (K := 2) ?_ ?_
    (locallyIntegrable_of_memLp_two hf)
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    change 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1)
    ring
  · refine Eventually.of_forall fun n => ?_
    change 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1))
    exact le_of_eq (by ring)

/-! ## The `L²` bound -/

lemma enorm_avg_sq_le (n : ℕ) {f : Space3 → Space3} (hf : AEStronglyMeasurable f (volume : Measure Space3)) (x : Space3) :
    ‖avg n f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ t, ENNReal.ofReal (ker n t) * ‖f (x - t)‖ₑ ^ (2 : ℝ) := by
  have hker : Measurable fun t => ENNReal.ofReal (ker n t) := (ker_continuous n).measurable.ennreal_ofReal
  have hfx : AEMeasurable (fun t => ‖f (x - t)‖ₑ) (volume : Measure Space3) :=
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).enorm
  have hsplit : ∀ t, ENNReal.ofReal (ker n t) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (ker n t) ^ (1 / 2 : ℝ) * ‖f (x - t)‖ₑ) =
      ENNReal.ofReal (ker n t) * ‖f (x - t)‖ₑ := by
    intro t
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have h1 : ‖avg n f x‖ₑ ≤ ∫⁻ t, ENNReal.ofReal (ker n t) * ‖f (x - t)‖ₑ := by
    rw [avg_apply]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
    rw [enorm_smul, Real.enorm_of_nonneg (ker_nonneg n t)]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Space3) Real.HolderConjugate.two_two
    (hker.pow_const (1 / 2 : ℝ)).aemeasurable ((hker.pow_const (1 / 2 : ℝ)).aemeasurable.mul hfx)
  simp only [Pi.mul_apply, hsplit] at h2
  have h3 : ∫⁻ t, (ENNReal.ofReal (ker n t) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = 1 := by
    rw [← ker_lintegral n]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  have h4 : ∫⁻ t, (ENNReal.ofReal (ker n t) ^ (1 / 2 : ℝ) * ‖f (x - t)‖ₑ) ^ (2 : ℝ) =
      ∫⁻ t, ENNReal.ofReal (ker n t) * ‖f (x - t)‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun t => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  rw [h3, h4, ENNReal.one_rpow, one_mul] at h2
  calc ‖avg n f x‖ₑ ^ (2 : ℝ) ≤ ((∫⁻ t, ENNReal.ofReal (ker n t) * ‖f (x - t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num)
    _ = _ := by rw [← ENNReal.rpow_mul]; norm_num

lemma lintegral_avg_sq_le (n : ℕ) {f : Space3 → Space3} (hf : AEStronglyMeasurable f (volume : Measure Space3)) :
    ∫⁻ x, ‖avg n f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
  have hmeas : AEMeasurable (Function.uncurry fun x t : Space3 => ENNReal.ofReal (ker n t) * ‖f (x - t)‖ₑ ^ (2 : ℝ))
      ((volume : Measure Space3).prod volume) := by
    have h1 : Measurable fun p : Space3 × Space3 => ENNReal.ofReal (ker n p.2) :=
      ((ker_continuous n).measurable.comp measurable_snd).ennreal_ofReal
    have h2 : AEStronglyMeasurable (fun p : Space3 × Space3 => f (p.1 - p.2)) ((volume : Measure Space3).prod volume) :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.aemeasurable.mul (h2.enorm.pow_const _)
  calc ∫⁻ x, ‖avg n f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (ker n t) * ‖f (x - t)‖ₑ ^ (2 : ℝ) := lintegral_mono fun x => enorm_avg_sq_le n hf x
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (ker n t) * ‖f (x - t)‖ₑ ^ (2 : ℝ) := lintegral_lintegral_swap hmeas
    _ = ∫⁻ t, ENNReal.ofReal (ker n t) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ (2 : ℝ)) t]
    _ = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_mul_const _ (ker_continuous n).measurable.ennreal_ofReal, ker_lintegral, one_mul]

lemma eLpNorm_avg_le (n : ℕ) {f : Space3 → Space3} (hf : MemLp f 2 (volume : Measure Space3)) :
    eLpNorm (avg n f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (avg_contDiff n hf).continuous.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (by simpa using lintegral_avg_sq_le n hf.aestronglyMeasurable) (by positivity)

lemma avg_memLp (n : ℕ) {f : Space3 → Space3} (hf : MemLp f 2 (volume : Measure Space3)) : MemLp (avg n f) 2 volume :=
  (eLpNorm_avg_le n hf).trans_lt hf

/-! ## Derivatives of the averages -/

/-- The test field `y ↦ j(x - y) v`. -/
lemma isSmoothCompactVec_ker_smul (n : ℕ) (x v : Space3) : IsSmoothCompactVec fun y => ker n (x - y) • v := by
  refine ⟨((ker_contDiff n).comp (contDiff_const.sub contDiff_id)).smul contDiff_const, ?_⟩
  exact ((ker_hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x)).smul_right

lemma partialDerivVec_ker_smul (n : ℕ) (x v y : Space3) (i : Fin 3) :
    partialDerivVec i (fun y => ker n (x - y) • v) y = -(fderiv ℝ (ker n) (x - y) (basis3 i) • v) := by
  have h1 : HasFDerivAt (ker n) (fderiv ℝ (ker n) (x - y)) (x - y) :=
    ((ker_contDiff n).differentiable (by simp) (x - y)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Space3 => x - y) (-ContinuousLinearMap.id ℝ Space3) y :=
    (hasFDerivAt_id y).const_sub x
  have h3 := (h1.comp y h2).smul_const v
  unfold partialDerivVec
  rw [show (fun y => ker n (x - y) • v) = fun y => (ker n ∘ fun y => x - y) y • v from rfl, h3.fderiv]
  simp

lemma fderiv_avg_apply (n : ℕ) {f : Space3 → Space3} (hf : MemLp f 2 (volume : Measure Space3)) (x v : Space3) :
    fderiv ℝ (avg n f) x v = ∫ y, fderiv ℝ (ker n) (x - y) v • f y := by
  have hloc := locallyIntegrable_of_memLp_two hf
  have h1 := (ker_hasCompactSupport n).hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ((ker_contDiff n).of_le (by simp)) hloc x
  have h2 : ConvolutionExists (fderiv ℝ (ker n)) f
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space3 →L[ℝ] Space3).precompL Space3) volume :=
    ((ker_hasCompactSupport n).fderiv (𝕜 := ℝ)).convolutionExists_left _ ((ker_contDiff n).continuous_fderiv (by simp)) hloc
  unfold avg
  rw [h1.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply ?_]
  · rfl
  · exact (h2 x).integrable_swap

lemma inner_fderiv_avg (n : ℕ) {u : Space3 → Space3} {g : Space3 → Space3} {i : Fin 3}
    (hu : MemLp u 2 (volume : Measure Space3)) (hg : MemLp g 2 (volume : Measure Space3))
    (hug : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (g x) (η x) = -(∫ x : Space3, inner ℝ (u x) (partialDerivVec i η x)))
    (x v : Space3) : inner ℝ (fderiv ℝ (avg n u) x (basis3 i)) v = inner ℝ (avg n g x) v := by
  have hc1 : Continuous fun y => fderiv ℝ (ker n) (x - y) (basis3 i) :=
    (((ker_contDiff n).continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hs1 : HasCompactSupport fun y => fderiv ℝ (ker n) (x - y) (basis3 i) :=
    (((ker_hasCompactSupport n).fderiv_apply (𝕜 := ℝ) (basis3 i))).comp_homeomorph (Homeomorph.subLeft x)
  have hc2 : Continuous fun y => ker n (x - y) := (ker_continuous n).comp (continuous_const.sub continuous_id)
  have hs2 : HasCompactSupport fun y => ker n (x - y) := (ker_hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x)
  have hi1 : Integrable fun y => fderiv ℝ (ker n) (x - y) (basis3 i) • u y :=
    (locallyIntegrable_of_memLp_two hu).integrable_smul_left_of_hasCompactSupport hc1 hs1
  have hi2 : Integrable fun y => ker n (x - y) • g y :=
    (locallyIntegrable_of_memLp_two hg).integrable_smul_left_of_hasCompactSupport hc2 hs2
  rw [fderiv_avg_apply n hu, avg_eq_swap, real_inner_comm, real_inner_comm v, ← integral_inner hi1, ← integral_inner hi2]
  have h := hug _ (isSmoothCompactVec_ker_smul n x v)
  simp_rw [partialDerivVec_ker_smul, inner_neg_right, integral_neg, neg_neg, real_inner_smul_right] at h
  simp_rw [real_inner_smul_right, real_inner_comm _ v]
  exact h.symm

/-- The partial derivatives of the averages are the averages of the weak partial derivatives. -/
lemma fderiv_avg_eq (n : ℕ) {u : Space3 → Space3} {g : Space3 → Space3} {i : Fin 3}
    (hu : MemLp u 2 (volume : Measure Space3)) (hg : MemLp g 2 (volume : Measure Space3))
    (hug : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (g x) (η x) = -(∫ x : Space3, inner ℝ (u x) (partialDerivVec i η x)))
    (x : Space3) : fderiv ℝ (avg n u) x (basis3 i) = avg n g x :=
  ext_inner_right ℝ fun v => inner_fderiv_avg n hu hg hug x v

end NavierStokesPrevalence.Interp
