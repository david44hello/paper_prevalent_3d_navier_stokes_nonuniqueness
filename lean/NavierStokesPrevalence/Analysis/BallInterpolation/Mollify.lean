-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.BallInterpolation

open scoped BigOperators ContDiff ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Mollification of a field with a weak gradient in a ball -/

/-- The mollification of `f` by the normalized bump function `φ`. -/
noncomputable def mollif (φ : ContDiffBump (0 : Space3)) (f : Space3 → Space3) : Space3 → Space3 :=
  convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma mollif_apply (φ : ContDiffBump (0 : Space3)) (f : Space3 → Space3) (x : Space3) :
    mollif φ f x = ∫ y : Space3, φ.normed volume (x - y) • f y := by
  rw [mollif, convolution_eq_swap]; rfl

lemma mollif_apply' (φ : ContDiffBump (0 : Space3)) (f : Space3 → Space3) (x : Space3) :
    mollif φ f x = ∫ y : Space3, φ.normed volume y • f (x - y) := rfl

lemma contDiff_mollif (φ : ContDiffBump (0 : Space3)) {f : Space3 → Space3} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollif φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf

lemma hasCompactSupport_mollif (φ : ContDiffBump (0 : Space3)) {f : Space3 → Space3} (hf : HasCompactSupport f) :
    HasCompactSupport (mollif φ f) :=
  HasCompactSupport.convolution _ φ.hasCompactSupport_normed hf

lemma lintegral_ofReal_normed (φ : ContDiffBump (0 : Space3)) :
    ∫⁻ y : Space3, ENNReal.ofReal (φ.normed volume y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (Eventually.of_forall φ.nonneg_normed),
    φ.integral_normed, ENNReal.ofReal_one]

/-- Pointwise Jensen inequality for a mollification. -/
lemma enorm_mollif_sq_le (φ : ContDiffBump (0 : Space3)) {f : Space3 → Space3} (hf : AEStronglyMeasurable f volume)
    (x : Space3) : ‖mollif φ f x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y : Space3, ENNReal.ofReal (φ.normed volume y) * ‖f (x - y)‖ₑ ^ (2 : ℝ) := by
  set ν : Measure Space3 := volume.withDensity fun y => ENNReal.ofReal (φ.normed volume y) with hν
  have hφm : Measurable fun y => ENNReal.ofReal (φ.normed volume y) := φ.continuous_normed.measurable.ennreal_ofReal
  have hfm : AEMeasurable (fun y => ‖f (x - y)‖ₑ) volume :=
    (hf.comp_measurePreserving (volume.measurePreserving_sub_left x)).enorm
  have hac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hfν : AEMeasurable (fun y => ‖f (x - y)‖ₑ) ν := hfm.mono_ac hac
  have hν1 : ν Set.univ = 1 := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_ofReal_normed]
  have h1 : ‖mollif φ f x‖ₑ ≤ ∫⁻ y, ‖f (x - y)‖ₑ ∂ν := by
    rw [mollif_apply', hν, lintegral_withDensity_eq_lintegral_mul₀ hφm.aemeasurable hfm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_smul, Real.enorm_of_nonneg (φ.nonneg_normed y)]
    exact le_rfl
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (p := 2) (q := 2) (by constructor <;> norm_num) hfν
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hν1] at h2
  calc ‖mollif φ f x‖ₑ ^ (2 : ℝ) ≤ ((∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
        gcongr; exact h1.trans h2
    _ = ∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ) ∂ν := by rw [← ENNReal.rpow_mul]; norm_num
    _ = _ := by
        rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hφm.aemeasurable (hfm.pow_const _)]
        rfl

/-- Mollification does not increase the `L²` norm. -/
lemma lintegral_mollif_sq_le (φ : ContDiffBump (0 : Space3)) {f : Space3 → Space3}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x : Space3, ‖mollif φ f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ x : Space3, ‖f x‖ₑ ^ (2 : ℝ) := by
  have hφm : Measurable fun y => ENNReal.ofReal (φ.normed volume y) := φ.continuous_normed.measurable.ennreal_ofReal
  have hsub : AEStronglyMeasurable (fun q : Space3 × Space3 => f (q.1 - q.2)) (volume.prod volume) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
  have hm : AEMeasurable (Function.uncurry fun x y : Space3 =>
      ENNReal.ofReal (φ.normed volume y) * ‖f (x - y)‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
    ((hφm.comp measurable_snd).aemeasurable).mul (hsub.enorm.pow_const _)
  calc ∫⁻ x : Space3, ‖mollif φ f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x : Space3, ∫⁻ y : Space3, ENNReal.ofReal (φ.normed volume y) * ‖f (x - y)‖ₑ ^ (2 : ℝ) :=
        lintegral_mono fun x => enorm_mollif_sq_le φ hf x
    _ = ∫⁻ y : Space3, ∫⁻ x : Space3, ENNReal.ofReal (φ.normed volume y) * ‖f (x - y)‖ₑ ^ (2 : ℝ) :=
        lintegral_lintegral_swap hm
    _ = ∫⁻ y : Space3, ENNReal.ofReal (φ.normed volume y) * ∫⁻ x : Space3, ‖f x‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun z : Space3 => ‖f z‖ₑ ^ (2 : ℝ)) y]
    _ = ∫⁻ x : Space3, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_mul_const _ hφm, lintegral_ofReal_normed, one_mul]

/-! ## The gradient of a mollification -/

lemma fderiv_mollif (φ : ContDiffBump (0 : Space3)) {f : Space3 → Space3} (hf : LocallyIntegrable f volume)
    (x e : Space3) : fderiv ℝ (mollif φ f) x e = ∫ y : Space3, (fderiv ℝ (φ.normed volume) (x - y) e) • f y := by
  have hc1 : ContDiff ℝ 1 (φ.normed (volume : Measure Space3)) := φ.contDiff_normed
  have h1 := φ.hasCompactSupport_normed.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hc1 hf x
  have hex := (φ.hasCompactSupport_normed.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space3 →L[ℝ] Space3).precompL Space3)
    (hc1.continuous_fderiv one_ne_zero) hf x
  have h2 : fderiv ℝ (mollif φ f) x = _ := h1.fderiv
  rw [h2, convolution_eq_swap, ContinuousLinearMap.integral_apply hex.integrable_swap]
  rfl

/-- The test field used to compute the gradient of a mollification. -/
lemma isSmoothCompactVec_bump (φ : ContDiffBump (0 : Space3)) (x c : Space3) :
    IsSmoothCompactVec (fun y => φ.normed volume (x - y) • c) := by
  have h1 : ContDiff ℝ ∞ (fun y : Space3 => φ.normed (volume : Measure Space3) (x - y)) :=
    φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have h2 : HasCompactSupport (fun y : Space3 => φ.normed (volume : Measure Space3) (x - y)) :=
    φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  exact ⟨h1.smul contDiff_const, h2.smul_right⟩

lemma tsupport_bump_subset (φ : ContDiffBump (0 : Space3)) {R : ℝ} {x : Space3} (hx : ‖x‖ + φ.rOut < R) (c : Space3) :
    tsupport (fun y => φ.normed volume (x - y) • c) ⊆ Metric.ball (0 : Space3) R := by
  have h1 : tsupport (fun y => φ.normed volume (x - y) • c) ⊆ Metric.closedBall x φ.rOut := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    by_contra hn
    refine hy ?_
    have h2 : x - y ∉ Function.support (φ.normed (volume : Measure Space3)) := by
      rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right, not_lt, ← dist_eq_norm, dist_comm]
      rw [Metric.mem_closedBall, not_le] at hn
      exact hn.le
    simp [Function.notMem_support.1 h2]
  refine h1.trans fun y hy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
    _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
    _ < R := by linarith

lemma partialDerivVec_bump (φ : ContDiffBump (0 : Space3)) (x c : Space3) (i : Fin 3) (y : Space3) :
    partialDerivVec i (fun y => φ.normed volume (x - y) • c) y =
      -(fderiv ℝ (φ.normed (volume : Measure Space3)) (x - y) (basis3 i)) • c := by
  have hd : DifferentiableAt ℝ (φ.normed (volume : Measure Space3)) (x - y) :=
    ((φ.contDiff_normed (n := 1)).differentiable one_ne_zero).differentiableAt
  have h1 : HasFDerivAt (fun y : Space3 => x - y) (-ContinuousLinearMap.id ℝ Space3) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 := (hd.hasFDerivAt.comp y h1).smul_const c
  change fderiv ℝ (fun y => φ.normed volume (x - y) • c) y (basis3 i) = _
  rw [show fderiv ℝ (fun y => φ.normed volume (x - y) • c) y = _ from h2.fderiv]
  simp

/-- `g` is the weak gradient of `u` in the ball of radius `R`. -/
def IsWeakGradOnBall (R : ℝ) (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3) : Prop :=
  ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → tsupport η ⊆ Metric.ball (0 : Space3) R →
    ∫ x : Space3, inner ℝ (g x i) (η x) = -(∫ x : Space3, inner ℝ (u x) (partialDerivVec i η x))

lemma fderiv_mollif_eq {R : ℝ} {u : Space3 → Space3} {g : Space3 → Fin 3 → Space3} (hw : IsWeakGradOnBall R u g)
    (hu : LocallyIntegrable ((Metric.ball (0 : Space3) R).indicator u) volume)
    (hg : ∀ i, LocallyIntegrable ((Metric.ball (0 : Space3) R).indicator fun y => g y i) volume)
    (φ : ContDiffBump (0 : Space3)) {x : Space3} (hx : ‖x‖ + φ.rOut < R) (i : Fin 3) :
    fderiv ℝ (mollif φ ((Metric.ball (0 : Space3) R).indicator u)) x (basis3 i) =
      mollif φ ((Metric.ball (0 : Space3) R).indicator fun y => g y i) x := by
  set B := Metric.ball (0 : Space3) R with hB
  have hc1 : ContDiff ℝ 1 (φ.normed (volume : Measure Space3)) := φ.contDiff_normed
  rw [fderiv_mollif φ hu, mollif_apply]
  refine ext_inner_right ℝ fun c => ?_
  have hsup := tsupport_bump_subset φ hx c
  have hi1 : Integrable (fun y => (fderiv ℝ (φ.normed volume) (x - y) (basis3 i)) • B.indicator u y) := by
    refine hu.integrable_smul_left_of_hasCompactSupport ?_ ?_
    · have h2 : Continuous (fderiv ℝ (φ.normed (volume : Measure Space3))) := hc1.continuous_fderiv one_ne_zero
      fun_prop
    · exact ((φ.hasCompactSupport_normed.fderiv ℝ).comp_left (g := fun L : Space3 →L[ℝ] ℝ => L (basis3 i))
        rfl).comp_homeomorph (Homeomorph.subLeft x)
  have hi2 : Integrable (fun y => φ.normed volume (x - y) • B.indicator (fun y => g y i) y) := by
    refine (hg i).integrable_smul_left_of_hasCompactSupport ?_ ?_
    · exact φ.continuous_normed.comp (continuous_const.sub continuous_id)
    · exact φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  rw [real_inner_comm, ← integral_inner hi1, real_inner_comm, ← integral_inner hi2]
  have h1 := hw i _ (isSmoothCompactVec_bump φ x c) hsup
  have hzero : ∀ y ∉ B, φ.normed (volume : Measure Space3) (x - y) • c = 0 ∧
      partialDerivVec i (fun y => φ.normed volume (x - y) • c) y = 0 := by
    intro y hy
    have hy' : y ∉ tsupport (fun y => φ.normed volume (x - y) • c) := fun h => hy (hsup h)
    refine ⟨image_eq_zero_of_notMem_tsupport (f := fun y => φ.normed volume (x - y) • c) hy', ?_⟩
    rw [partialDerivVec, fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := fun y => φ.normed volume (x - y) • c) hy']; rfl
  have h2 : ∫ y : Space3, inner ℝ c (φ.normed volume (x - y) • B.indicator (fun y => g y i) y) =
      ∫ y : Space3, inner ℝ (g y i) (φ.normed volume (x - y) • c) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, inner_smul_right, inner_smul_right, real_inner_comm]
    · rw [Set.indicator_of_notMem hy, (hzero y hy).1]; simp
  have h3 : ∫ y : Space3, inner ℝ c ((fderiv ℝ (φ.normed volume) (x - y) (basis3 i)) • B.indicator u y) =
      -∫ y : Space3, inner ℝ (u y) (partialDerivVec i (fun y => φ.normed volume (x - y) • c) y) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, partialDerivVec_bump, inner_smul_right, inner_smul_right, real_inner_comm]
      ring
    · rw [Set.indicator_of_notMem hy, (hzero y hy).2]; simp
  rw [h2, h3, h1]

end NavierStokesPrevalence.BallInterpolation
