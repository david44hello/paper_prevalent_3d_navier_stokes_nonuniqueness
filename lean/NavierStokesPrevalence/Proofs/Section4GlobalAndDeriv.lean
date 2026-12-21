-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.TextbookInputs
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4: Weak-Derivative FTC on `[a, b]` and Exact `P Y(t)` Time Derivative Formula -/

/-- If `f` is continuous on `[a, b]` (`a < b`), `g` is continuous on `[a, b]`, and
`∫_a^b (-f(t) χ'(t) - g(t) χ(t)) dt = 0` for all `χ ∈ C_c^∞(a, b)`, then
`HasDerivWithinAt f (g t) (Set.Icc a b) t` for EVERY `t ∈ [a, b]` (including both endpoints!). -/
theorem hasDerivWithinAt_of_weak_deriv_continuous
    {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b))
    (hweak : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo a b →
      ∫ t in Set.Ioo a b, (-f t * deriv χ t - g t * χ t) = 0) :
    ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (g t) (Set.Icc a b) t := by
  -- Extend `g` continuously to all of `ℝ` by clamping to `[a, b]`, so `G t = ∫_a^t g_ext` has `HasDerivAt` everywhere!
  let clamp : ℝ → ℝ := fun r => max a (min b r)
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Set.Icc a b := fun r =>
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ r ∈ Set.Icc a b, clamp r = r := fun r hr => by
    dsimp [clamp]; rw [min_eq_right hr.2, max_eq_right hr.1]
  let g_ext : ℝ → ℝ := fun r => g (clamp r)
  have hg_ext_cont : Continuous g_ext :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  let G : ℝ → ℝ := fun t => ∫ r in a..t, g_ext r
  have hG_deriv_all : ∀ t : ℝ, HasDerivAt G (g_ext t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable a t)
      (hg_ext_cont.stronglyMeasurableAtFilter _ _) hg_ext_cont.continuousAt
  have hG_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt G (g t) (Set.Icc a b) t := fun t ht => by
    have h1 := (hG_deriv_all t).hasDerivWithinAt (s := Set.Icc a b)
    simpa [g_ext, hclamp_eq t ht] using h1
  have hG_cont : ContinuousOn G (Set.Icc a b) := fun t ht => (hG_deriv t ht).continuousWithinAt
  let H : ℝ → ℝ := fun t => f t - G t
  have hH_cont : ContinuousOn H (Set.Icc a b) := hf.sub hG_cont
  have hH_weak : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo a b →
      ∫ t in Set.Ioo a b, H t * deriv χ t = 0 := by
    intro χ hχ1 hχ2 hχ3
    have hprod_deriv : ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun q => G q * χ q) (g t * χ t + G t * deriv χ t) t := fun t ht => by
      have hdG : HasDerivAt G (g t) t := by simpa [g_ext, hclamp_eq t ht] using hG_deriv_all t
      exact hdG.mul ((hχ1.differentiable (by simp) t).hasDerivAt)
    have hχa : χ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => by have := hχ3 h; linarith [this.1])
    have hχb : χ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => by have := hχ3 h; linarith [this.2])
    have hint1 : IntegrableOn (fun t => g t * χ t) (Set.Ioo a b) :=
      (hg.mul hχ1.continuous.continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun t => G t * deriv χ t) (Set.Ioo a b) :=
      (hG_cont.mul (hχ1.continuous_deriv (by simp)).continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_f : IntegrableOn (fun t => f t * deriv χ t) (Set.Ioo a b) :=
      (hf.mul (hχ1.continuous_deriv (by simp)).continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hprod_deriv t (by rwa [Set.uIcc_of_le hab.le] at ht))
      (((hg.mul hχ1.continuous.continuousOn).add
        (hG_cont.mul (hχ1.continuous_deriv (by simp)).continuousOn)).intervalIntegrable_of_Icc hab.le)
    rw [hχa, hχb, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_add hint1 hint2] at hftc
    have hw := hweak χ hχ1 hχ2 hχ3
    have hrew : (fun t => -f t * deriv χ t - g t * χ t) = fun t => -(f t * deriv χ t) - g t * χ t := by
      ext t; ring
    have hint_fn : IntegrableOn (fun t => -(f t * deriv χ t)) (Set.Ioo a b) := hint_f.neg
    rw [hrew, integral_sub hint_fn hint1, integral_neg] at hw
    have hH_rew : (fun t => H t * deriv χ t) = fun t => f t * deriv χ t - G t * deriv χ t := by
      ext t; dsimp [H]; ring
    rw [hH_rew, integral_sub hint_f hint2]
    linarith
  have hH_const_open : ∀ t1 ∈ Set.Ioo a b, ∀ t2 ∈ Set.Ioo a b, H t1 = H t2 := by
    intro t1 ht1 t2 ht2
    by_contra hne
    let ε0 : ℝ := |H t1 - H t2| / 4
    have hε0 : 0 < ε0 := by positivity [abs_pos.mpr (sub_ne_zero.mpr hne)]
    have hc1 := hH_cont.continuousAt (Icc_mem_nhds ht1.1 ht1.2)
    have hc2 := hH_cont.continuousAt (Icc_mem_nhds ht2.1 ht2.2)
    rcases Metric.eventually_nhds_iff.mp (hc1.eventually (Metric.ball_mem_nhds (H t1) hε0)) with ⟨δ1, hδ1, hb1⟩
    rcases Metric.eventually_nhds_iff.mp (hc2.eventually (Metric.ball_mem_nhds (H t2) hε0)) with ⟨δ2, hδ2, hb2⟩
    let r1 : ℝ := min (δ1 / 2) (min ((t1 - a) / 2) ((b - t1) / 2))
    let r2 : ℝ := min (δ2 / 2) (min ((t2 - a) / 2) ((b - t2) / 2))
    have hr1 : 0 < r1 := lt_min (by positivity) (lt_min (by linarith [ht1.1]) (by linarith [ht1.2]))
    have hr2 : 0 < r2 := lt_min (by positivity) (lt_min (by linarith [ht2.1]) (by linarith [ht2.2]))
    have hr1_l : r1 ≤ (t1 - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr1_u : r1 ≤ (b - t1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hr2_l : r2 ≤ (t2 - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr2_u : r2 ≤ (b - t2) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    let bump1 : ContDiffBump t1 := ⟨r1 / 2, r1, by positivity, by linarith⟩
    let bump2 : ContDiffBump t2 := ⟨r2 / 2, r2, by positivity, by linarith⟩
    have hI1_pos : 0 < ∫ t : ℝ, bump1 t := by
      have hint : Integrable (bump1 : ℝ → ℝ) volume := bump1.continuous.integrable_of_hasCompactSupport bump1.hasCompactSupport
      have hge := setIntegral_le_integral hint (Filter.Eventually.of_forall bump1.nonneg') (s := Metric.ball t1 (r1 / 2))
      have hlow : ∫ t in Metric.ball t1 (r1 / 2), (1 : ℝ) ≤ ∫ t in Metric.ball t1 (r1 / 2), bump1 t :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne)) hint.integrableOn measurableSet_ball
          (fun t ht => by rw [bump1.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)])
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one, Real.volume_ball] at hlow
      have hvol : 0 < (ENNReal.ofReal (2 * (r1 / 2))).toReal := by rw [ENNReal.toReal_ofReal (by positivity)]; positivity
      linarith
    have hI2_pos : 0 < ∫ t : ℝ, bump2 t := by
      have hint : Integrable (bump2 : ℝ → ℝ) volume := bump2.continuous.integrable_of_hasCompactSupport bump2.hasCompactSupport
      have hge := setIntegral_le_integral hint (Filter.Eventually.of_forall bump2.nonneg') (s := Metric.ball t2 (r2 / 2))
      have hlow : ∫ t in Metric.ball t2 (r2 / 2), (1 : ℝ) ≤ ∫ t in Metric.ball t2 (r2 / 2), bump2 t :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne)) hint.integrableOn measurableSet_ball
          (fun t ht => by rw [bump2.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)])
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one, Real.volume_ball] at hlow
      have hvol : 0 < (ENNReal.ofReal (2 * (r2 / 2))).toReal := by rw [ENNReal.toReal_ofReal (by positivity)]; positivity
      linarith
    let ρ1 : ℝ → ℝ := fun t => (∫ q : ℝ, bump1 q)⁻¹ * bump1 t
    let ρ2 : ℝ → ℝ := fun t => (∫ q : ℝ, bump2 q)⁻¹ * bump2 t
    let χ : ℝ → ℝ := fun t => ∫ q in a..t, (ρ1 q - ρ2 q)
    have hsub1 : tsupport bump1 ⊆ Set.Ioo a b := by
      rw [bump1.tsupport_eq]; intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      exact ⟨by linarith, by linarith⟩
    have hsub2 : tsupport bump2 ⊆ Set.Ioo a b := by
      rw [bump2.tsupport_eq]; intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      exact ⟨by linarith, by linarith⟩
    have hρ_smooth : ContDiff ℝ ∞ (fun q => ρ1 q - ρ2 q) :=
      (contDiff_const.mul bump1.contDiff).sub (contDiff_const.mul bump2.contDiff)
    have hχ_deriv : ∀ t : ℝ, HasDerivAt χ (ρ1 t - ρ2 t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hρ_smooth.continuous.intervalIntegrable _ _)
        (hρ_smooth.continuous.stronglyMeasurableAtFilter _ _) hρ_smooth.continuous.continuousAt
    have hχ_smooth : ContDiff ℝ ∞ χ := by
      have h1 : ContDiff ℝ ∞ (deriv χ) := by
        have heq : deriv χ = fun q => ρ1 q - ρ2 q := funext fun q => (hχ_deriv q).deriv
        rw [heq]; exact hρ_smooth
      exact contDiff_infty_iff_deriv.mpr ⟨fun q => (hχ_deriv q).differentiableAt, h1⟩
    let c1 : ℝ := min (t1 - r1) (t2 - r2)
    let c2 : ℝ := max (t1 + r1) (t2 + r2)
    have hc1_gt : a < c1 := lt_min (by linarith) (by linarith)
    have hc2_lt : c2 < b := max_lt (by linarith) (by linarith)
    have hρ_zero_out : ∀ q : ℝ, q ∉ Set.Icc c1 c2 → ρ1 q - ρ2 q = 0 := by
      intro q hq
      have h1 : bump1 q = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [bump1.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le]
        intro ⟨hl, hu⟩; apply hq
        exact ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
      have h2 : bump2 q = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [bump2.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le]
        intro ⟨hl, hu⟩; apply hq
        exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
      simp [ρ1, ρ2, h1, h2]
    have hχ_zero_out : ∀ t : ℝ, t ∉ Set.Icc c1 c2 → χ t = 0 := by
      intro t ht
      have hcases : t < c1 ∨ c2 < t := by
        by_contra hall; push Not at hall; exact ht ⟨hall.1, hall.2⟩
      rcases hcases with hlt | hgt
      · dsimp [χ]
        have hzero : ∀ q ∈ Set.uIcc a t, ρ1 q - ρ2 q = 0 := fun q hq =>
          hρ_zero_out q fun hmem => by
            have h1 : q ≤ max a t := (Set.mem_uIcc.mp hq).elim (fun h => le_trans h.2 (le_max_right _ _))
              (fun h => le_trans h.2 (le_max_left _ _))
            have h2 : max a t < c1 := max_lt hc1_gt hlt
            linarith [hmem.1]
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
      · have hint1 : Integrable ρ1 volume := (bump1.continuous.integrable_of_hasCompactSupport bump1.hasCompactSupport).const_mul _
        have hint2 : Integrable ρ2 volume := (bump2.continuous.integrable_of_hasCompactSupport bump2.hasCompactSupport).const_mul _
        have htot : ∫ q : ℝ, (ρ1 q - ρ2 q) = 0 := by
          rw [integral_sub hint1 hint2]
          dsimp [ρ1, ρ2]
          rw [integral_const_mul, integral_const_mul, inv_mul_cancel₀ hI1_pos.ne', inv_mul_cancel₀ hI2_pos.ne', sub_self]
        have hc1_le_c2 : c1 ≤ c2 := le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_left _ _))
        have hle : a ≤ t := by linarith
        dsimp [χ]
        rw [intervalIntegral.integral_of_le hle, ← htot]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => hρ_zero_out q fun hmem =>
          hq ⟨lt_of_lt_of_le hc1_gt hmem.1, le_trans hmem.2 hgt.le⟩
    have hχ_supp : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
        by_contra hnot; exact ht (hχ_zero_out t hnot)
    have hχ_sub : tsupport χ ⊆ Set.Ioo a b :=
      Set.Subset.trans (closure_minimal (fun t ht => by by_contra hnot; exact ht (hχ_zero_out t hnot)) isClosed_Icc)
        (fun t ht => ⟨lt_of_lt_of_le hc1_gt ht.1, lt_of_le_of_lt ht.2 hc2_lt⟩)
    have hw0 := hH_weak χ hχ_smooth hχ_supp hχ_sub
    have hderiv_eq : ∀ t : ℝ, deriv χ t = ρ1 t - ρ2 t := fun t => (hχ_deriv t).deriv
    simp_rw [hderiv_eq] at hw0
    have hint_ρ1 : IntegrableOn ρ1 (Set.Ioo a b) :=
      (continuous_const.mul bump1.continuous).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_ρ2 : IntegrableOn ρ2 (Set.Ioo a b) :=
      (continuous_const.mul bump2.continuous).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_H1 : IntegrableOn (fun t => H t * ρ1 t) (Set.Ioo a b) :=
      (hH_cont.mul (continuous_const.mul bump1.continuous).continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_H2 : IntegrableOn (fun t => H t * ρ2 t) (Set.Ioo a b) :=
      (hH_cont.mul (continuous_const.mul bump2.continuous).continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hsplit_eq : (fun t => H t * (ρ1 t - ρ2 t)) = fun t => H t * ρ1 t - H t * ρ2 t := by ext t; ring
    rw [hsplit_eq, integral_sub hint_H1 hint_H2] at hw0
    have hIρ1 : ∫ t in Set.Ioo a b, ρ1 t = 1 := by
      have heq : ∫ t in Set.Ioo a b, ρ1 t = ∫ t : ℝ, ρ1 t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          have hb0 : bump1 t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hsub1 h))
          simp [ρ1, hb0]
      rw [heq]; dsimp [ρ1]; rw [integral_const_mul, inv_mul_cancel₀ hI1_pos.ne']
    have hIρ2 : ∫ t in Set.Ioo a b, ρ2 t = 1 := by
      have heq : ∫ t in Set.Ioo a b, ρ2 t = ∫ t : ℝ, ρ2 t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          have hb0 : bump2 t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hsub2 h))
          simp [ρ2, hb0]
      rw [heq]; dsimp [ρ2]; rw [integral_const_mul, inv_mul_cancel₀ hI2_pos.ne']
    have hclose1 : |(∫ t in Set.Ioo a b, H t * ρ1 t) - H t1| ≤ ε0 := by
      have h1 : (∫ t in Set.Ioo a b, H t * ρ1 t) - H t1 = ∫ t in Set.Ioo a b, (H t - H t1) * ρ1 t := by
        have hrew : (fun t => (H t - H t1) * ρ1 t) = fun t => H t * ρ1 t - H t1 * ρ1 t := by ext t; ring
        rw [hrew, integral_sub hint_H1 (hint_ρ1.const_mul _), integral_const_mul, hIρ1, mul_one]
      rw [h1]
      have hint_sub : IntegrableOn (fun t => (H t - H t1) * ρ1 t) (Set.Ioo a b) := by
        have hrew : (fun t => (H t - H t1) * ρ1 t) = fun t => H t * ρ1 t - H t1 * ρ1 t := by ext t; ring
        rw [hrew]; exact hint_H1.sub (hint_ρ1.const_mul _)
      calc |∫ t in Set.Ioo a b, (H t - H t1) * ρ1 t|
          ≤ ∫ t in Set.Ioo a b, |(H t - H t1) * ρ1 t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioo a b, ε0 * ρ1 t := by
            refine setIntegral_mono_on hint_sub.abs (hint_ρ1.const_mul _) measurableSet_Ioo fun t _ => ?_
            have hρnn : 0 ≤ ρ1 t := mul_nonneg (inv_nonneg.mpr hI1_pos.le) (bump1.nonneg' t)
            rw [abs_mul, abs_of_nonneg hρnn]
            by_cases hmem : t ∈ tsupport bump1
            · have hdist : dist t t1 < δ1 := by
                rw [bump1.tsupport_eq, Metric.mem_closedBall] at hmem
                have : r1 ≤ δ1 / 2 := min_le_left _ _
                linarith
              have hlt : |H t - H t1| < ε0 := by simpa [Metric.mem_ball, Real.dist_eq] using hb1 hdist
              exact mul_le_mul_of_nonneg_right hlt.le hρnn
            · simp [ρ1, image_eq_zero_of_notMem_tsupport hmem]
        _ = ε0 := by rw [integral_const_mul, hIρ1, mul_one]
    have hclose2 : |(∫ t in Set.Ioo a b, H t * ρ2 t) - H t2| ≤ ε0 := by
      have h1 : (∫ t in Set.Ioo a b, H t * ρ2 t) - H t2 = ∫ t in Set.Ioo a b, (H t - H t2) * ρ2 t := by
        have hrew : (fun t => (H t - H t2) * ρ2 t) = fun t => H t * ρ2 t - H t2 * ρ2 t := by ext t; ring
        rw [hrew, integral_sub hint_H2 (hint_ρ2.const_mul _), integral_const_mul, hIρ2, mul_one]
      rw [h1]
      have hint_sub : IntegrableOn (fun t => (H t - H t2) * ρ2 t) (Set.Ioo a b) := by
        have hrew : (fun t => (H t - H t2) * ρ2 t) = fun t => H t * ρ2 t - H t2 * ρ2 t := by ext t; ring
        rw [hrew]; exact hint_H2.sub (hint_ρ2.const_mul _)
      calc |∫ t in Set.Ioo a b, (H t - H t2) * ρ2 t|
          ≤ ∫ t in Set.Ioo a b, |(H t - H t2) * ρ2 t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioo a b, ε0 * ρ2 t := by
            refine setIntegral_mono_on hint_sub.abs (hint_ρ2.const_mul _) measurableSet_Ioo fun t _ => ?_
            have hρnn : 0 ≤ ρ2 t := mul_nonneg (inv_nonneg.mpr hI2_pos.le) (bump2.nonneg' t)
            rw [abs_mul, abs_of_nonneg hρnn]
            by_cases hmem : t ∈ tsupport bump2
            · have hdist : dist t t2 < δ2 := by
                rw [bump2.tsupport_eq, Metric.mem_closedBall] at hmem
                have : r2 ≤ δ2 / 2 := min_le_left _ _
                linarith
              have hlt : |H t - H t2| < ε0 := by simpa [Metric.mem_ball, Real.dist_eq] using hb2 hdist
              exact mul_le_mul_of_nonneg_right hlt.le hρnn
            · simp [ρ2, image_eq_zero_of_notMem_tsupport hmem]
        _ = ε0 := by rw [integral_const_mul, hIρ2, mul_one]
    have hdiff_le : |H t1 - H t2| ≤ 2 * ε0 := by
      have heq : ∫ t in Set.Ioo a b, H t * ρ1 t = ∫ t in Set.Ioo a b, H t * ρ2 t := sub_eq_zero.mp hw0
      have h1 := abs_le.mp hclose1
      have h2 := abs_le.mp hclose2
      rw [abs_le]; constructor <;> linarith
    dsimp [ε0] at hdiff_le
    linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
  let m0 : ℝ := (a + b) / 2
  have hm0 : m0 ∈ Set.Ioo a b := ⟨by dsimp [m0]; linarith, by dsimp [m0]; linarith⟩
  have hH_const : ∀ t ∈ Set.Icc a b, H t = H m0 := by
    intro t ht
    have htend : Filter.Tendsto H (nhdsWithin t (Set.Ioo a b)) (nhds (H t)) :=
      (hH_cont t ht).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
    have htendc : Filter.Tendsto H (nhdsWithin t (Set.Ioo a b)) (nhds (H m0)) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hH_const_open s hs m0 hm0).symm)
    have hne : (nhdsWithin t (Set.Ioo a b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
    exact tendsto_nhds_unique htend htendc
  intro t ht
  have hd : HasDerivWithinAt (fun q => H m0 + G q) (g t) (Set.Icc a b) t :=
    (hG_deriv t ht).const_add (H m0)
  refine hd.congr (fun q hq => ?_) ?_
  · have := hH_const q hq; dsimp [H] at this; linarith
  · have := hH_const t ht; dsimp [H] at this; linarith

end NavierStokesPrevalence
