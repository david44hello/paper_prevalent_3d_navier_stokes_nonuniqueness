-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Interpolation
public import NavierStokesPrevalence.Analysis.BallInterpolation.Reflection
public import NavierStokesPrevalence.Analysis.BallInterpolation.Mollify
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.BallInterpolation

open scoped BigOperators ContDiff ENNReal NNReal
open MeasureTheory Filter Topology

/-! # The interpolation inequality on a ball at a fixed time -/

lemma ofReal_integral_norm_rpow {μ : Measure Space3} {f : Space3 → Space3} {p : ℝ} (hp : 0 ≤ p)
    (hf : Integrable (fun x => ‖f x‖ ^ p) μ) : ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]

lemma enorm_rpow_two (z : Space3) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]

lemma ofReal_integral_norm_sq {μ : Measure Space3} {f : Space3 → Space3} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (Eventually.of_forall fun x => sq_nonneg _)]
  exact lintegral_congr fun x => (enorm_rpow_two _).symm

lemma memLp_two_fderiv_of_lipschitz {w : Space3 → Space3} {K : ℝ≥0} (hw : LipschitzWith K w)
    (hc : HasCompactSupport w) (e : Space3) : MemLp (fun x => fderiv ℝ w x e) 2 (volume : Measure Space3) := by
  have h1 : MemLp (fun x => fderiv ℝ w x e) ∞ (volume : Measure Space3) := by
    refine memLp_top_of_bound (measurable_fderiv_apply_const ℝ w e).aestronglyMeasurable (K * ‖e‖)
      (Eventually.of_forall fun x => ?_)
    exact ((fderiv ℝ w x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hw) (norm_nonneg _))
  refine h1.mono_exponent_of_measure_support_ne_top (s := tsupport w) (fun x hx => ?_)
    hc.isCompact.measure_lt_top.ne le_top
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := w) hx]; rfl

/-- The interpolation inequality for smooth fields, on every ball with a constant that does not depend on the radius. -/
theorem exists_ball_ineq_smooth : ∃ K : ℝ≥0, ∀ (r : ℝ) (v : Space3 → Space3), 0 < r → ContDiff ℝ 1 v →
    HasCompactSupport v → ∫⁻ x in Metric.ball (0 : Space3) r, ‖v x‖ₑ ^ ((10 : ℝ) / 3) ≤
      K * (∫⁻ x in Metric.ball (0 : Space3) r, ‖v x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) *
        ∫⁻ x in Metric.ball (0 : Space3) r, ENNReal.ofReal (gradSq v x + r⁻¹ ^ 2 * ‖v x‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_interpolation_slice
  have hKfin : ENNReal.ofReal C * (65 : ℝ≥0∞) ^ ((2 : ℝ) / 3) * (65 * ENNReal.ofReal 6) ≠ (⊤ : ℝ≥0∞) := by finiteness
  refine ⟨(ENNReal.ofReal C * (65 : ℝ≥0∞) ^ ((2 : ℝ) / 3) * (65 * ENNReal.ofReal 6)).toNNReal,
    fun r v hr hv hc => ?_⟩
  rw [ENNReal.coe_toNNReal hKfin]
  obtain ⟨L, hL⟩ := exists_lipschitzWith_foldExt hr hv hc
  have hwc : HasCompactSupport (foldExt r v) := hasCompactSupport_foldExt hr v
  have hw2 : MemLp (foldExt r v) 2 (volume : Measure Space3) := hL.continuous.memLp_of_hasCompactSupport hwc
  have hg : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ (foldExt r v) x (basis3 i)) 2 (volume : Measure Space3) :=
    fun i => memLp_two_fderiv_of_lipschitz hL hwc _
  have hmain := (hC (foldExt r v) (fun x i => fderiv ℝ (foldExt r v) x (basis3 i)) hw2 hg
    (isWeakGradAt_of_lipschitz hL)).2
  change _ ≤ _ * ∫ x : Space3, gradSq (foldExt r v) x at hmain
  have hi1 : Integrable (fun x => ‖foldExt r v x‖ ^ ((10 : ℝ) / 3)) (volume : Measure Space3) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hL.continuous.norm.rpow_const fun x => Or.inr (by norm_num)
    · exact hwc.comp_left (g := fun z : Space3 => ‖z‖ ^ ((10 : ℝ) / 3)) (by
        rw [norm_zero, Real.zero_rpow (by norm_num)])
  have hi3 : Integrable (gradSq (foldExt r v)) (volume : Measure Space3) :=
    integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq_norm (hg i).aestronglyMeasurable).1 (hg i)
  have hA : ∫⁻ x : Space3, ‖foldExt r v x‖ₑ ^ (2 : ℝ) ≤
      65 * ∫⁻ x in Metric.ball (0 : Space3) r, ‖v x‖ₑ ^ (2 : ℝ) := by
    refine lintegral_fold_le hr (hv.continuous.measurable.enorm.pow_const _) ?_ ?_ ?_
    · exact Eventually.of_forall fun x hx => by rw [foldExt_of_le hr v (le_of_lt hx)]
    · refine Eventually.of_forall fun x _ => ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_foldExt_le r v x)
    · intro x hx
      rw [foldExt_of_ge hr v (le_of_lt hx), enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  have hgc : Continuous fun x => gradSq v x + r⁻¹ ^ 2 * ‖v x‖ ^ 2 := by
    have h1 : Continuous (fderiv ℝ v) := hv.continuous_fderiv one_ne_zero
    have h2 := hv.continuous
    unfold gradSq
    fun_prop
  have hq0 : ∀ x, 0 ≤ gradSq v x + r⁻¹ ^ 2 * ‖v x‖ ^ 2 := fun x => add_nonneg (gradSq_nonneg v x) (by positivity)
  have hB : ∫⁻ x : Space3, ENNReal.ofReal (gradSq (foldExt r v) x) ≤ 65 * (ENNReal.ofReal 6 *
      ∫⁻ x in Metric.ball (0 : Space3) r, ENNReal.ofReal (gradSq v x + r⁻¹ ^ 2 * ‖v x‖ ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_fold_le hr (hgc.measurable.ennreal_ofReal.const_mul _) ?_ ?_ ?_
    · refine Eventually.of_forall fun x hx => ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : gradSq (foldExt r v) x = gradSq v x := by
        unfold gradSq; rw [fderiv_foldExt_of_lt hr v hx]
      have h2 : 0 ≤ r⁻¹ ^ 2 * ‖v x‖ ^ 2 := by positivity
      have h3 := gradSq_nonneg v x
      rw [h1]; linarith
    · filter_upwards [(lipschitzWith_foldCut hr).ae_differentiableAt] with x hx hlt
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (gradSq_foldExt_le hr (hv.differentiable one_ne_zero) hlt hx)
    · intro x hx
      unfold gradSq
      rw [fderiv_foldExt_of_gt hr v hx]
      simp
  calc ∫⁻ x in Metric.ball (0 : Space3) r, ‖v x‖ₑ ^ ((10 : ℝ) / 3)
      = ∫⁻ x in Metric.ball (0 : Space3) r, ‖foldExt r v x‖ₑ ^ ((10 : ℝ) / 3) := by
        refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
        rw [Metric.mem_ball, dist_zero_right] at hx
        rw [foldExt_of_le hr v hx.le]
    _ ≤ ∫⁻ x : Space3, ‖foldExt r v x‖ₑ ^ ((10 : ℝ) / 3) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x : Space3, ‖foldExt r v x‖ ^ ((10 : ℝ) / 3)) :=
        (ofReal_integral_norm_rpow (by norm_num) hi1).symm
    _ ≤ ENNReal.ofReal (C * (∫ x : Space3, ‖foldExt r v x‖ ^ 2) ^ ((2 : ℝ) / 3) *
          ∫ x : Space3, gradSq (foldExt r v) x) := ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal C * (∫⁻ x : Space3, ‖foldExt r v x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) *
          ∫⁻ x : Space3, ENNReal.ofReal (gradSq (foldExt r v) x) := by
        have h0 : 0 ≤ ∫ x : Space3, ‖foldExt r v x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC0.le,
          ← ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num), ofReal_integral_norm_sq hw2,
          ofReal_integral_eq_lintegral_ofReal hi3 (Eventually.of_forall fun x => gradSq_nonneg _ x)]
    _ ≤ ENNReal.ofReal C * (65 * ∫⁻ x in Metric.ball (0 : Space3) r, ‖v x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) *
          (65 * (ENNReal.ofReal 6 *
            ∫⁻ x in Metric.ball (0 : Space3) r, ENNReal.ofReal (gradSq v x + r⁻¹ ^ 2 * ‖v x‖ ^ 2))) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring

/-! ## Passage to weakly differentiable fields -/

lemma lintegral_indicator_enorm (R : ℝ) (f : Space3 → Space3) :
    ∫⁻ x : Space3, ‖(Metric.ball (0 : Space3) R).indicator f x‖ₑ ^ (2 : ℝ) =
      ∫⁻ x in Metric.ball (0 : Space3) R, ‖f x‖ₑ ^ (2 : ℝ) := by
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Metric.ball (0 : Space3) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]

lemma locallyIntegrable_indicator {R : ℝ} {f : Space3 → Space3}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : Space3) R))) :
    LocallyIntegrable ((Metric.ball (0 : Space3) R).indicator f) (volume : Measure Space3) :=
  ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hf).locallyIntegrable (by norm_num)

lemma lintegral_mollif_indicator_le (R r : ℝ) {f : Space3 → Space3} (φ : ContDiffBump (0 : Space3))
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : Space3) R))) :
    ∫⁻ x in Metric.ball (0 : Space3) r, ‖mollif φ ((Metric.ball (0 : Space3) R).indicator f) x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ x in Metric.ball (0 : Space3) R, ‖f x‖ₑ ^ (2 : ℝ) := by
  rw [← lintegral_indicator_enorm R f]
  exact (setLIntegral_le_lintegral _ _).trans
    (lintegral_mollif_sq_le φ ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hf).aestronglyMeasurable)

/-- The inequality for the mollified field on a smaller ball. -/
lemma ball_ineq_mollif {K : ℝ≥0} (hK : ∀ (r : ℝ) (v : Space3 → Space3), 0 < r → ContDiff ℝ 1 v →
    HasCompactSupport v → ∫⁻ x in Metric.ball (0 : Space3) r, ‖v x‖ₑ ^ ((10 : ℝ) / 3) ≤
      K * (∫⁻ x in Metric.ball (0 : Space3) r, ‖v x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) *
        ∫⁻ x in Metric.ball (0 : Space3) r, ENNReal.ofReal (gradSq v x + r⁻¹ ^ 2 * ‖v x‖ ^ 2))
    {R r : ℝ} (hR : 0 < R) (hrR : R / 2 ≤ r) {u : Space3 → Space3} {g : Space3 → Fin 3 → Space3}
    (hu : MemLp u 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hw : IsWeakGradOnBall R u g) (φ : ContDiffBump (0 : Space3)) (hφ : r + φ.rOut ≤ R) :
    ∫⁻ x in Metric.ball (0 : Space3) r, ‖mollif φ ((Metric.ball (0 : Space3) R).indicator u) x‖ₑ ^ ((10 : ℝ) / 3) ≤
      K * (∫⁻ x in Metric.ball (0 : Space3) R, ‖u x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) *
        ((∑ i : Fin 3, ∫⁻ x in Metric.ball (0 : Space3) R, ‖g x i‖ₑ ^ (2 : ℝ)) +
          ENNReal.ofReal (4 * R⁻¹ ^ 2) * ∫⁻ x in Metric.ball (0 : Space3) R, ‖u x‖ₑ ^ (2 : ℝ)) := by
  have hr : 0 < r := (half_pos hR).trans_le hrR
  set v := mollif φ ((Metric.ball (0 : Space3) R).indicator u) with hv
  have hvs : ContDiff ℝ ∞ v := contDiff_mollif φ (locallyIntegrable_indicator hu)
  have hUc : HasCompactSupport ((Metric.ball (0 : Space3) R).indicator u) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) R) fun x hx => ?_
    exact Set.indicator_of_notMem (fun h => hx (Metric.ball_subset_closedBall h)) _
  have hvc : HasCompactSupport v := hasCompactSupport_mollif φ hUc
  have hr2 : r⁻¹ ^ 2 ≤ 4 * R⁻¹ ^ 2 := by
    have h1 : r⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (half_pos hR) hrR
    calc r⁻¹ ^ 2 ≤ (R / 2)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hr.le) h1 2
      _ = 4 * R⁻¹ ^ 2 := by rw [inv_div]; field_simp; norm_num
  have hpt : ∀ x ∈ Metric.ball (0 : Space3) r, ENNReal.ofReal (gradSq v x + r⁻¹ ^ 2 * ‖v x‖ ^ 2) ≤
      ∑ i : Fin 3, ‖mollif φ ((Metric.ball (0 : Space3) R).indicator fun y => g y i) x‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal (4 * R⁻¹ ^ 2) * ‖v x‖ₑ ^ (2 : ℝ) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [ENNReal.ofReal_add (gradSq_nonneg v x) (by positivity)]
    refine add_le_add (le_of_eq ?_) ?_
    · unfold gradSq
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [enorm_rpow_two, hv, fderiv_mollif_eq hw (locallyIntegrable_indicator hu)
        (fun i => locallyIntegrable_indicator (hg i)) φ (by linarith) i]
    · rw [enorm_rpow_two, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hr2 (sq_nonneg _))
  have hmg : ∀ i : Fin 3, Measurable fun x =>
      ‖mollif φ ((Metric.ball (0 : Space3) R).indicator fun y => g y i) x‖ₑ ^ (2 : ℝ) := fun i =>
    (contDiff_mollif φ (locallyIntegrable_indicator (hg i))).continuous.measurable.enorm.pow_const _
  have hq : ∫⁻ x in Metric.ball (0 : Space3) r, ENNReal.ofReal (gradSq v x + r⁻¹ ^ 2 * ‖v x‖ ^ 2) ≤
      (∑ i : Fin 3, ∫⁻ x in Metric.ball (0 : Space3) R, ‖g x i‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal (4 * R⁻¹ ^ 2) * ∫⁻ x in Metric.ball (0 : Space3) R, ‖u x‖ₑ ^ (2 : ℝ) := by
    refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
    rw [lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => hmg i), lintegral_finsetSum _ fun i _ => hmg i,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (Finset.sum_le_sum fun i _ => lintegral_mollif_indicator_le R r φ (hg i)) ?_
    exact mul_le_mul' le_rfl (lintegral_mollif_indicator_le R r φ hu)
  refine (hK r v hr (hvs.of_le (by simp)) hvc).trans (mul_le_mul' (mul_le_mul' le_rfl ?_) hq)
  exact ENNReal.rpow_le_rpow (lintegral_mollif_indicator_le R r φ hu) (by norm_num)

/-- Radii of the mollifiers used to approximate a field on the ball of radius `R`. -/
noncomputable def ballRadius (R : ℝ) (n : ℕ) : ℝ := R / 4 * (1 / ((n : ℝ) + 1))

lemma ballRadius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < ballRadius R n := by unfold ballRadius; positivity

lemma ballRadius_le {R : ℝ} (hR : 0 < R) (n : ℕ) : ballRadius R n ≤ R / 4 := by
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma tendsto_ballRadius (R : ℝ) : Tendsto (ballRadius R) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R / 4)
  rwa [mul_zero] at h

/-- The mollifiers used to approximate a field on the ball of radius `R`. -/
noncomputable def ballBump {R : ℝ} (hR : 0 < R) (n : ℕ) : ContDiffBump (0 : Space3) :=
  ⟨ballRadius R n / 2, ballRadius R n, half_pos (ballRadius_pos hR n), half_lt_self (ballRadius_pos hR n)⟩

/-- The interpolation inequality on a ball for square-integrable fields with a square-integrable weak gradient. -/
theorem exists_ball_ineq : ∃ K : ℝ≥0, ∀ (R : ℝ) (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3), 0 < R →
    MemLp u 2 (volume.restrict (Metric.ball (0 : Space3) R)) →
    (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (Metric.ball (0 : Space3) R))) → IsWeakGradOnBall R u g →
    ∫⁻ x in Metric.ball (0 : Space3) R, ‖u x‖ₑ ^ ((10 : ℝ) / 3) ≤
      K * (∫⁻ x in Metric.ball (0 : Space3) R, ‖u x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) *
        ((∑ i : Fin 3, ∫⁻ x in Metric.ball (0 : Space3) R, ‖g x i‖ₑ ^ (2 : ℝ)) +
          ENNReal.ofReal (4 * R⁻¹ ^ 2) * ∫⁻ x in Metric.ball (0 : Space3) R, ‖u x‖ₑ ^ (2 : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_ball_ineq_smooth
  refine ⟨K, fun R u g hR hu hg hw => ?_⟩
  set B := Metric.ball (0 : Space3) R with hB
  set rad : ℕ → ℝ := fun n => R - 2 * ballRadius R n with hrad
  set F : ℕ → Space3 → ℝ≥0∞ := fun n =>
    (Metric.ball (0 : Space3) (rad n)).indicator fun x => ‖mollif (ballBump hR n) (B.indicator u) x‖ₑ ^ ((10 : ℝ) / 3)
    with hF
  have hUl := locallyIntegrable_indicator hu
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((contDiff_mollif (ballBump hR n) hUl).continuous.measurable.enorm.pow_const _).indicator measurableSet_ball
  have hconv : ∀ᵐ x : Space3, Tendsto (fun n => mollif (ballBump hR n) (B.indicator u) x) atTop (𝓝 (B.indicator u x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) (tendsto_ballRadius R)
      (Eventually.of_forall fun n => ?_) hUl
    change ballRadius R n ≤ 2 * (ballRadius R n / 2)
    linarith
  have hlim : ∀ᵐ x ∂(volume.restrict B), ‖u x‖ₑ ^ ((10 : ℝ) / 3) ≤ liminf (fun n => F n x) atTop := by
    filter_upwards [ae_restrict_of_ae hconv, ae_restrict_mem measurableSet_ball] with x hx hxB
    rw [Set.indicator_of_mem hxB] at hx
    have h1 : Tendsto (fun n => ‖mollif (ballBump hR n) (B.indicator u) x‖ₑ ^ ((10 : ℝ) / 3)) atTop
        (𝓝 (‖u x‖ₑ ^ ((10 : ℝ) / 3))) :=
      ((ENNReal.continuous_rpow_const (y := (10 : ℝ) / 3)).tendsto ‖u x‖ₑ).comp hx.enorm
    have h2 : ∀ᶠ n in atTop, x ∈ Metric.ball (0 : Space3) (rad n) := by
      have h3 : Tendsto rad atTop (𝓝 (R - 2 * 0)) := tendsto_const_nhds.sub ((tendsto_ballRadius R).const_mul 2)
      rw [mul_zero, sub_zero] at h3
      exact (h3.eventually_const_lt (Metric.mem_ball.1 hxB)).mono fun n hn => Metric.mem_ball.2 hn
    refine le_of_eq (Tendsto.liminf_eq (h1.congr' ?_)).symm
    filter_upwards [h2] with n hn
    simp only [hF, Set.indicator_of_mem hn]
  refine (lintegral_mono_ae hlim).trans ((lintegral_liminf_le hFm).trans ?_)
  refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans (liminf_const _).le
  have hδ := ballRadius_pos hR n
  have hδ' := ballRadius_le hR n
  refine le_trans ?_ (ball_ineq_mollif hK hR (r := rad n) (by rw [hrad]; dsimp only; linarith) hu hg hw
    (ballBump hR n) (by change R - 2 * ballRadius R n + ballRadius R n ≤ R; linarith))
  exact (setLIntegral_le_lintegral B (F n)).trans (lintegral_indicator measurableSet_ball _).le

end NavierStokesPrevalence.BallInterpolation
