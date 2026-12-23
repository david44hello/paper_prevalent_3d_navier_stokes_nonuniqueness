-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszBound

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! # The conjugate function on the line in `L^{5/3}`

The bound follows from an elementary inequality between `|Im z|^p`, `(Re z)^p` and `Re z^p` for `p = 5/3`, and from
Cauchy's theorem for the `p`-th power of the Cauchy transform of a nonnegative function. -/

theorem norm_rpow_le_of_arg_large (r θ : ℝ) (hr : 0 ≤ r) (h1 : 2 * Real.pi / 5 ≤ |θ|) (h2 : |θ| ≤ Real.pi / 2) :
    r ≤ - 2 * (r * Real.cos (θ * (5 / 3))) := by
  have h3 : Real.cos (θ * (5 / 3)) ≤ - (1 / 2) := by
    have h4 : Real.cos (θ * (5 / 3)) = Real.cos (|θ| * (5 / 3)) := by
      rw [← Real.cos_abs, abs_mul]; norm_num
    have h5 : Real.cos (2 * Real.pi / 3) = - (1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [h4, ← h5]
    apply Real.cos_le_cos_of_nonneg_of_le_pi <;> nlinarith [Real.pi_pos]
  nlinarith

/-- The pointwise inequality behind the conjugate function theorem for `p = 5/3`. -/
theorem abs_im_rpow_le (z : ℂ) (hz : 0 ≤ z.re) :
    |z.im| ^ (5 / 3 : ℝ) ≤ 75 * z.re ^ (5 / 3 : ℝ) - 2 * (z ^ ((5 / 3 : ℝ) : ℂ)).re := by
  rw [Complex.cpow_ofReal_re]
  have hP : |z.im| ^ (5 / 3 : ℝ) ≤ ‖z‖ ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm z) (by norm_num)
  have hP0 : 0 ≤ ‖z‖ ^ (5 / 3 : ℝ) := by positivity
  have hre : 0 ≤ z.re ^ (5 / 3 : ℝ) := by positivity
  have harg : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hz
  rcases le_or_gt (2 * Real.pi / 5) |z.arg| with h | h
  · have := norm_rpow_le_of_arg_large _ _ hP0 h harg
    linarith
  · have hc : 1 / 5 ≤ Real.cos z.arg := by
      rw [← Real.cos_abs]
      refine le_trans ?_ (Real.one_sub_mul_le_cos (abs_nonneg _) harg)
      have : 2 / Real.pi * |z.arg| ≤ 2 / Real.pi * (2 * Real.pi / 5) := by gcongr
      have h2 : 2 / Real.pi * (2 * Real.pi / 5) = 4 / 5 := by field_simp; norm_num
      linarith
    have h1 : ‖z‖ * (1 / 5) ≤ z.re := by
      rw [← Complex.norm_mul_cos_arg z]; gcongr
    have h2 : ‖z‖ ^ (5 / 3 : ℝ) * (1 / 25) ≤ z.re ^ (5 / 3 : ℝ) := by
      calc ‖z‖ ^ (5 / 3 : ℝ) * (1 / 25) ≤ ‖z‖ ^ (5 / 3 : ℝ) * (1 / 5) ^ (5 / 3 : ℝ) := by
            gcongr
            calc (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ (2 : ℝ) := by norm_num
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = (‖z‖ * (1 / 5)) ^ (5 / 3 : ℝ) := by rw [Real.mul_rpow (norm_nonneg _) (by norm_num)]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 := Real.cos_le_one (z.arg * (5 / 3))
    nlinarith

/-- Bounded measurable nonnegative functions of bounded support on the line. -/
structure IsBump (h : ℝ → ℝ) (M R : ℝ) : Prop where
  meas : Measurable h
  nonneg : ∀ s, 0 ≤ h s
  le : ∀ s, h s ≤ M
  supp : ∀ s, R < |s| → h s = 0
  posR : 0 < R

theorem IsBump.integrable {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) : Integrable h := by
  have h1 : IntegrableOn h (Set.Icc (-R) R) := by
    refine Measure.integrableOn_of_bounded (M := M) (by simp) hh.meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (hh.nonneg s)]; exact hh.le s
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro s hs
  by_contra hns
  refine hs (hh.supp s ?_)
  by_contra hle
  exact hns (abs_le.1 (not_lt.1 hle))

/-- The kernel of the Cauchy transform. -/
noncomputable def cker (z : ℂ) (s : ℝ) : ℂ := Complex.I / (Real.pi * (z - s))

/-- The Cauchy transform. -/
noncomputable def cauchyT (h : ℝ → ℝ) (z : ℂ) : ℂ := ∫ s : ℝ, (h s : ℂ) * cker z s

theorem sub_ofReal_ne_zero {z : ℂ} (hz : 0 < z.im) (s : ℝ) : z - s ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp at this
  exact hz.ne' this

theorem im_le_norm_sub {z : ℂ} (s : ℝ) : z.im ≤ ‖z - s‖ := by
  have := Complex.abs_im_le_norm (z - s)
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  exact (le_abs_self _).trans this

theorem norm_cker (z : ℂ) (s : ℝ) : ‖cker z s‖ = 1 / (Real.pi * ‖z - s‖) := by
  simp [cker, abs_of_pos Real.pi_pos]

theorem norm_cker_le_im {z : ℂ} (hz : 0 < z.im) (s : ℝ) : ‖cker z s‖ ≤ 1 / z.im := by
  rw [norm_cker]
  apply one_div_le_one_div_of_le hz
  have h1 := im_le_norm_sub (z := z) s
  nlinarith [Real.pi_gt_three]

theorem norm_cker_le {z : ℂ} {y R s : ℝ} (hy : 0 < y) (hz : y ≤ z.im) (hR : 0 < R) (hs : |s| ≤ R) :
    ‖cker z s‖ ≤ (1 + 2 * R / y) / ‖z‖ := by
  have hzi : 0 < z.im := hy.trans_le hz
  have hz0 : 0 < ‖z‖ := hzi.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  rcases le_or_gt (2 * R) ‖z‖ with h | h
  · rw [norm_cker]
    have h1 : ‖z‖ / 2 ≤ ‖z - s‖ := by
      have := norm_sub_norm_le z (s : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    calc 1 / (Real.pi * ‖z - s‖) ≤ 1 / ‖z‖ := by
          apply one_div_le_one_div_of_le hz0
          nlinarith [Real.pi_gt_three, norm_nonneg (z - s)]
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 2 * R / y := by positivity
          linarith
  · refine (norm_cker_le_im hzi s).trans ?_
    calc 1 / z.im ≤ 1 / y := one_div_le_one_div_of_le hy hz
      _ = (‖z‖ / y) / ‖z‖ := by field_simp
      _ ≤ (1 + 2 * R / y) / ‖z‖ := by
          gcongr
          have : ‖z‖ / y ≤ 2 * R / y := by gcongr
          linarith

theorem measurable_cker (z : ℂ) : Measurable (cker z) := by
  unfold cker; fun_prop

theorem integrable_mul_cker {h : ℝ → ℝ} (hh : Integrable h) {z : ℂ} (hz : 0 < z.im) :
    Integrable fun s : ℝ => (h s : ℂ) * cker z s :=
  hh.ofReal.mul_bdd (c := 1 / z.im) (measurable_cker z).aestronglyMeasurable
    (Eventually.of_forall fun s => norm_cker_le_im hz s)

theorem norm_cauchyT_le {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : y ≤ z.im) :
    ‖cauchyT h z‖ ≤ ((∫ s, h s) * (1 + 2 * R / y)) / ‖z‖ := by
  have hzi : 0 < z.im := hy.trans_le hz
  calc ‖cauchyT h z‖ ≤ ∫ s, h s * ((1 + 2 * R / y) / ‖z‖) := by
        apply norm_integral_le_of_norm_le (hh.integrable.mul_const _)
        refine Eventually.of_forall fun s => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hh.nonneg s)]
        rcases le_or_gt |s| R with hs | hs
        · exact mul_le_mul_of_nonneg_left (norm_cker_le hy hz hh.posR hs) (hh.nonneg s)
        · simp [hh.supp s hs]
    _ = _ := by rw [integral_mul_const]; ring

theorem hasDerivAt_cker {z : ℂ} (hz : 0 < z.im) (s : ℝ) :
    HasDerivAt (fun w => cker w s) (-(Complex.I / Real.pi) / (z - s) ^ 2) z := by
  have h1 := sub_ofReal_ne_zero hz s
  have h2 : HasDerivAt (fun w : ℂ => (w - s)⁻¹) (-1 / (z - s) ^ 2) z :=
    ((hasDerivAt_id z).sub_const (s : ℂ)).inv h1
  have h3 := h2.const_mul (Complex.I / Real.pi)
  refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [cker]
  rw [div_mul_eq_div_div, div_eq_mul_inv (Complex.I / Real.pi)]

theorem differentiableAt_cauchyT {h : ℝ → ℝ} (hh : Integrable h) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (cauchyT h) z := by
  have hball : ∀ w ∈ Metric.ball z (z.im / 2), z.im / 2 < w.im := by
    intro w hw
    have h1 := (Complex.abs_im_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [Complex.sub_im] at h1
    linarith [(abs_lt.1 h1).1]
  have hz2 : 0 < z.im / 2 := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (F := fun w s => (h s : ℂ) * cker w s)
    (F' := fun w s => (h s : ℂ) * (-(Complex.I / Real.pi) / (w - s) ^ 2)) (x₀ := z)
    (bound := fun s => ‖h s‖ * (1 / (z.im / 2) ^ 2)) (Metric.ball_mem_nhds z hz2) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · exact Eventually.of_forall fun w =>
      hh.ofReal.aestronglyMeasurable.mul (measurable_cker w).aestronglyMeasurable
  · exact integrable_mul_cker hh hz
  · refine hh.ofReal.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
    fun_prop
  · refine Eventually.of_forall fun s w hw => ?_
    have h1 := hball w hw
    have h2 := im_le_norm_sub (z := w) s
    rw [norm_mul, Complex.norm_real]
    gcongr
    rw [norm_div, norm_neg, norm_pow, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    gcongr
    · rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    · linarith
  · exact hh.norm.mul_const _
  · refine Eventually.of_forall fun s w hw => ?_
    exact (hasDerivAt_cker (hz2.trans (hball w hw)) s).const_mul _

theorem cker_re (x y s : ℝ) : (cker (x + y * Complex.I) s).re = y / (Real.pi * ((x - s) ^ 2 + y ^ 2)) := by
  have : (Real.pi : ℂ) * ((x + y * Complex.I) - s) = ((Real.pi * (x - s) : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [cker, this, Complex.div_re, Complex.normSq_add_mul_I]
  simp only [Complex.I_re, Complex.I_im, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  have hp := Real.pi_pos.ne'
  rw [show (Real.pi * (x - s)) ^ 2 + (Real.pi * y) ^ 2 = Real.pi * (Real.pi * ((x - s) ^ 2 + y ^ 2)) by ring]
  rw [show (0 : ℝ) * (Real.pi * (x - s) + (Real.pi * y * 0 - 0 * 1)) = 0 by ring, zero_div, zero_add]
  rw [show (1 : ℝ) * (0 + (Real.pi * y * 1 + 0 * 0)) = Real.pi * y by ring, mul_div_mul_left _ _ hp]

theorem cker_im (x y s : ℝ) : (cker (x + y * Complex.I) s).im = (x - s) / (Real.pi * ((x - s) ^ 2 + y ^ 2)) := by
  have : (Real.pi : ℂ) * ((x + y * Complex.I) - s) = ((Real.pi * (x - s) : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [cker, this, Complex.div_im, Complex.normSq_add_mul_I]
  simp only [Complex.I_re, Complex.I_im, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  have hp := Real.pi_pos.ne'
  rw [show (Real.pi * (x - s)) ^ 2 + (Real.pi * y) ^ 2 = Real.pi * (Real.pi * ((x - s) ^ 2 + y ^ 2)) by ring]
  rw [show (0 : ℝ) * (0 + (Real.pi * y * 1 + 0 * 0)) = 0 by ring, zero_div, sub_zero]
  rw [show (1 : ℝ) * (Real.pi * (x - s) + (Real.pi * y * 0 - 0 * 1)) = Real.pi * (x - s) by ring, mul_div_mul_left _ _ hp]

theorem im_add_mul_I (x y : ℝ) : ((x : ℂ) + y * Complex.I).im = y := by simp

theorem cauchyT_re {h : ℝ → ℝ} (hh : Integrable h) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (cauchyT h (x + y * Complex.I)).re = ∫ s, h s * (y / (Real.pi * ((x - s) ^ 2 + y ^ 2))) := by
  have hi := integrable_mul_cker hh (z := x + y * Complex.I) (by rwa [im_add_mul_I])
  have h1 := Complex.reCLM.integral_comp_comm hi
  simp only [Complex.reCLM_apply] at h1
  rw [cauchyT, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [Complex.re_ofReal_mul, cker_re]

theorem cauchyT_im {h : ℝ → ℝ} (hh : Integrable h) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (cauchyT h (x + y * Complex.I)).im = ∫ s, h s * ((x - s) / (Real.pi * ((x - s) ^ 2 + y ^ 2))) := by
  have hi := integrable_mul_cker hh (z := x + y * Complex.I) (by rwa [im_add_mul_I])
  have h1 := Complex.imCLM.integral_comp_comm hi
  simp only [Complex.imCLM_apply] at h1
  rw [cauchyT, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [Complex.im_ofReal_mul, cker_im]

theorem integrable_poisson {h : ℝ → ℝ} (hh : Integrable h) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable fun s => h s * (y / (Real.pi * ((x - s) ^ 2 + y ^ 2))) := by
  have hi := integrable_mul_cker hh (z := x + y * Complex.I) (by rwa [im_add_mul_I])
  refine hi.re.congr (Eventually.of_forall fun s => ?_)
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, cker_re]

theorem integrable_conj {h : ℝ → ℝ} (hh : Integrable h) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable fun s => h s * ((x - s) / (Real.pi * ((x - s) ^ 2 + y ^ 2))) := by
  have hi := integrable_mul_cker hh (z := x + y * Complex.I) (by rwa [im_add_mul_I])
  refine hi.im.congr (Eventually.of_forall fun s => ?_)
  simp only [RCLike.im_to_complex, Complex.im_ofReal_mul, cker_im]

theorem cauchyT_re_pos {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) (hpos : 0 < ∫ s, h s) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < (cauchyT h (x + y * Complex.I)).re := by
  rw [cauchyT_re hh.integrable x hy]
  have hk : ∀ s, 0 < y / (Real.pi * ((x - s) ^ 2 + y ^ 2)) := fun s => by positivity
  rw [integral_pos_iff_support_of_nonneg (fun s => mul_nonneg (hh.nonneg s) (hk s).le)
    (integrable_poisson hh.integrable x hy)]
  rw [integral_pos_iff_support_of_nonneg hh.nonneg hh.integrable] at hpos
  refine hpos.trans_le (measure_mono fun s hs => ?_)
  exact mul_ne_zero hs (hk s).ne'

/-! ## Cauchy's theorem for the power -/

/-- The power `5/3` of the Cauchy transform. -/
noncomputable def cauchyP (h : ℝ → ℝ) (z : ℂ) : ℂ := cauchyT h z ^ ((5 / 3 : ℝ) : ℂ)

theorem norm_cauchyP_le {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : y ≤ z.im) :
    ‖cauchyP h z‖ ≤ (((∫ s, h s) * (1 + 2 * R / y)) / ‖z‖) ^ (5 / 3 : ℝ) := by
  rw [cauchyP, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_cauchyT_le hh hy hz) (by norm_num)

theorem differentiableAt_cauchyP {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) (hpos : 0 < ∫ s, h s) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (cauchyP h) z := by
  refine (differentiableAt_cauchyT hh.integrable hz).cpow_const (Or.inl ?_)
  have := cauchyT_re_pos hh hpos z.re hz
  rwa [Complex.re_add_im] at this

theorem continuous_cauchyP_line {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) (hpos : 0 < ∫ s, h s) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ => cauchyP h (x + y * Complex.I) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 := (differentiableAt_cauchyP hh hpos (z := x + y * Complex.I) (by rwa [im_add_mul_I])).continuousAt
  exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + y * Complex.I) (g := cauchyP h) h1 (by fun_prop)

theorem norm_line_ge {x y : ℝ} (hy : 0 < y) : min 1 y * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ ‖(x : ℂ) + y * Complex.I‖ := by
  rw [Complex.norm_add_mul_I, Real.sqrt_eq_rpow]
  have hm : 0 < min 1 y := lt_min one_pos hy
  have h1 : min 1 y = ((min 1 y) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hm.le]
  rw [h1, ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have h2 : (min 1 y) ^ 2 ≤ 1 := by
    have := min_le_left 1 y; nlinarith
  have h3 : (min 1 y) ^ 2 ≤ y ^ 2 := by
    have := min_le_right 1 y; nlinarith
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg x]

theorem integrable_cauchyP_line {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) (hpos : 0 < ∫ s, h s) {y : ℝ} (hy : 0 < y) :
    Integrable fun x : ℝ => cauchyP h (x + y * Complex.I) := by
  set K : ℝ := (∫ s, h s) * (1 + 2 * R / y) with hK
  have hR := hh.posR
  have hK0 : 0 ≤ K := by positivity
  have hm : 0 < min 1 y := lt_min one_pos hy
  have hJ : Integrable fun x : ℝ => (K / min 1 y) ^ (5 / 3 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(5 / 3 : ℝ) / 2) :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 5 / 3) (by norm_num)).const_mul _
  refine hJ.mono' (continuous_cauchyP_line hh hpos hy).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  refine (norm_cauchyP_le hh hy (z := x + y * Complex.I) (by rw [im_add_mul_I])).trans ?_
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h2 := norm_line_ge (x := x) hy
  calc (K / ‖(x : ℂ) + y * Complex.I‖) ^ (5 / 3 : ℝ) ≤ (K / (min 1 y * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ))) ^ (5 / 3 : ℝ) := by
        gcongr
    _ = ((K / min 1 y) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)) ^ (5 / 3 : ℝ) := by
        rw [Real.rpow_neg h1.le, div_mul_eq_div_div, div_eq_mul_inv (K / min 1 y)]
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1.le]
        norm_num

theorem rect_bound {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) (hpos : 0 < ∫ s, h s) {y T : ℝ} (hy : 0 < y) (hT : 0 < T) :
    ‖∫ x in (-T)..T, cauchyP h (x + y * Complex.I)‖ ≤ 4 * T * (((∫ s, h s) * (1 + 2 * R / y)) / T) ^ (5 / 3 : ℝ) := by
  set K : ℝ := (∫ s, h s) * (1 + 2 * R / y) with hK
  have hR := hh.posR
  have hK0 : 0 ≤ K := by positivity
  set B : ℝ := (K / T) ^ (5 / 3 : ℝ) with hB
  have hbd : ∀ z : ℂ, y ≤ z.im → T ≤ ‖z‖ → ‖cauchyP h z‖ ≤ B := by
    intro z hz hzT
    refine (norm_cauchyP_le hh hy hz).trans ?_
    rw [← hK, hB]
    gcongr
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (cauchyP h)
    ((-T : ℝ) + y * Complex.I) ((T : ℝ) + (y + T : ℝ) * Complex.I) (by
      intro z hz
      have hz2 : z.im ∈ Set.uIcc y (y + T) := by simpa using hz.2
      rw [Set.uIcc_of_le (by linarith)] at hz2
      exact (differentiableAt_cauchyP hh hpos (hy.trans_le hz2.1)).differentiableWithinAt)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at hrect
  have htop : ‖∫ x in (-T)..T, cauchyP h (x + (y + T : ℝ) * Complex.I)‖ ≤ B * |T - (-T)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => hbd _ (by rw [im_add_mul_I]; linarith) ?_
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [im_add_mul_I, abs_of_pos (by linarith)]; linarith
  have hside : ∀ a : ℝ, |a| = T → ‖∫ t in y..(y + T), cauchyP h (a + t * Complex.I)‖ ≤ B * |y + T - y| := by
    intro a ha
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hbd _ ?_ ?_
    · rw [Set.uIoc_of_le (by linarith)] at ht
      rw [im_add_mul_I]; exact ht.1.le
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp [ha]
  have h1 := hside T (abs_of_pos hT)
  have h2 := hside (-T) (by rw [abs_neg, abs_of_pos hT])
  rw [show T - -T = 2 * T by ring, abs_of_pos (by linarith)] at htop
  rw [show y + T - y = T by ring, abs_of_pos hT] at h1 h2
  have heq : ∫ x in (-T)..T, cauchyP h (x + y * Complex.I) = (∫ x in (-T)..T, cauchyP h (x + (y + T : ℝ) * Complex.I))
      - Complex.I • (∫ t in y..(y + T), cauchyP h (T + t * Complex.I))
      + Complex.I • (∫ t in y..(y + T), cauchyP h ((-T : ℝ) + t * Complex.I)) := by
    linear_combination hrect
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
  linarith

/-- The integral of the power of the Cauchy transform over a horizontal line vanishes. -/
theorem integral_cauchyP_line {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) (hpos : 0 < ∫ s, h s) {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, cauchyP h (x + y * Complex.I) = 0 := by
  have h1 := intervalIntegral_tendsto_integral (integrable_cauchyP_line hh hpos hy) tendsto_neg_atTop_atBot tendsto_id
  refine tendsto_nhds_unique h1 ?_
  set K : ℝ := (∫ s, h s) * (1 + 2 * R / y) with hK
  have hR := hh.posR
  have hK0 : 0 ≤ K := by positivity
  have h2 : Tendsto (fun T : ℝ => 4 * K ^ (5 / 3 : ℝ) * T ^ (-(2 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (y := 2 / 3) (by norm_num)).const_mul (4 * K ^ (5 / 3 : ℝ))
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_gt_atTop 0] with T hT
  refine (rect_bound hh hpos hy hT).trans (le_of_eq ?_)
  rw [← hK, Real.div_rpow hK0 hT.le]
  have h3 : T ^ (5 / 3 : ℝ) = T * T ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_one_add' hT.le (by norm_num)]; norm_num
  rw [h3, Real.rpow_neg hT.le]
  field_simp

end NavierStokesPrevalence.RieszBound
