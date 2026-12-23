-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.RieszBound.Line
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszBound

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! # Averages in `L^{5/3}` and the conjugate Poisson kernels -/

/-- Jensen's inequality for a finite measure. -/
theorem lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {g : Ω → ℝ≥0∞} (hg : AEMeasurable g ν) :
    (∫⁻ ω, g ω ∂ν) ^ (5 / 3 : ℝ) ≤ ν Set.univ ^ (2 / 3 : ℝ) * ∫⁻ ω, g ω ^ (5 / 3 : ℝ) ∂ν := by
  have hpq : (5 / 3 : ℝ).HolderConjugate (5 / 2) := by
    rw [Real.holderConjugate_iff]; norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hg (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h1
  calc (∫⁻ ω, g ω ∂ν) ^ (5 / 3 : ℝ)
      ≤ ((∫⁻ ω, g ω ^ (5 / 3 : ℝ) ∂ν) ^ (1 / (5 / 3) : ℝ) * ν Set.univ ^ (1 / (5 / 2) : ℝ)) ^ (5 / 3 : ℝ) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
        norm_num

/-- Averages of functions with a common bound in `L^{5/3}`. -/
theorem lintegral_average_rpow_le {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X) (ν : Measure Ω)
    [SFinite μ] [SFinite ν] {G : X → Ω → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) {D : ℝ≥0∞}
    (hD : ∀ᵐ ω ∂ν, ∫⁻ x, G x ω ^ (5 / 3 : ℝ) ∂μ ≤ D) :
    ∫⁻ x, (∫⁻ ω, G x ω ∂ν) ^ (5 / 3 : ℝ) ∂μ ≤ ν Set.univ ^ (5 / 3 : ℝ) * D := by
  have hGp : Measurable (Function.uncurry fun x ω => G x ω ^ (5 / 3 : ℝ)) := hG.pow_const _
  calc ∫⁻ x, (∫⁻ ω, G x ω ∂ν) ^ (5 / 3 : ℝ) ∂μ
      ≤ ∫⁻ x, ν Set.univ ^ (2 / 3 : ℝ) * ∫⁻ ω, G x ω ^ (5 / 3 : ℝ) ∂ν ∂μ :=
        lintegral_mono fun x => lintegral_rpow_le ν (hG.of_uncurry_left).aemeasurable
    _ = ν Set.univ ^ (2 / 3 : ℝ) * ∫⁻ x, ∫⁻ ω, G x ω ^ (5 / 3 : ℝ) ∂ν ∂μ :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' hGp)
    _ = ν Set.univ ^ (2 / 3 : ℝ) * ∫⁻ ω, ∫⁻ x, G x ω ^ (5 / 3 : ℝ) ∂μ ∂ν := by
        rw [lintegral_lintegral_swap hGp.aemeasurable]
    _ ≤ ν Set.univ ^ (2 / 3 : ℝ) * ∫⁻ _, D ∂ν := by
        exact mul_le_mul_right (lintegral_mono_ae hD) _
    _ = _ := by
        rw [lintegral_const, mul_comm D, ← mul_assoc]
        congr 1
        rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ENNReal.rpow_one]

/-- The Poisson kernel. -/
noncomputable def pker (y s : ℝ) : ℝ := y / (Real.pi * (s ^ 2 + y ^ 2))
/-- The conjugate Poisson kernel. -/
noncomputable def qker (y s : ℝ) : ℝ := s / (Real.pi * (s ^ 2 + y ^ 2))

theorem measurable_pker (y : ℝ) : Measurable (pker y) := by unfold pker; fun_prop
theorem measurable_qker (y : ℝ) : Measurable (qker y) := by unfold qker; fun_prop
theorem pker_nonneg {y : ℝ} (hy : 0 < y) (s : ℝ) : 0 ≤ pker y s := by unfold pker; positivity

theorem pker_eq {y : ℝ} (hy : 0 < y) (s : ℝ) : pker y s = (Real.pi * y)⁻¹ * (1 + (s / y) ^ 2)⁻¹ := by
  unfold pker
  field_simp
  ring

theorem integrable_pker {y : ℝ} (hy : 0 < y) : Integrable (pker y) := by
  have h1 := (integrable_inv_one_add_sq.comp_div hy.ne').const_mul (Real.pi * y)⁻¹
  exact h1.congr (Eventually.of_forall fun s => (pker_eq hy s).symm)

theorem integral_pker {y : ℝ} (hy : 0 < y) : ∫ s, pker y s = 1 := by
  simp_rw [pker_eq hy]
  rw [integral_const_mul, Measure.integral_comp_div (fun s : ℝ => (1 + s ^ 2)⁻¹) y, integral_univ_inv_one_add_sq,
    abs_of_pos hy, smul_eq_mul]
  field_simp

/-- The Poisson average is a contraction in `L^{5/3}`. -/
theorem lintegral_poisson_le {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x : ℝ, ENNReal.ofReal (cauchyT h (x + y * Complex.I)).re ^ (5 / 3 : ℝ) ≤ ∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ) := by
  set ν : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (pker y s) with hν
  have hνu : ν Set.univ = 1 := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_pker hy) (Eventually.of_forall (pker_nonneg hy)), integral_pker hy,
      ENNReal.ofReal_one]
  have hfin : IsFiniteMeasure ν := ⟨by rw [hνu]; exact ENNReal.one_lt_top⟩
  have hG : Measurable (Function.uncurry fun (x s : ℝ) => ‖h (x - s)‖ₑ) :=
    (hh.meas.comp (measurable_fst.sub measurable_snd)).enorm
  have hstep := lintegral_average_rpow_le (volume : Measure ℝ) ν hG (D := ∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ))
    (Eventually.of_forall fun s => (lintegral_sub_right_eq_self (fun x : ℝ => ‖h x‖ₑ ^ (5 / 3 : ℝ)) s).le)
  rw [hνu, ENNReal.one_rpow, one_mul] at hstep
  refine le_trans (le_of_eq ?_) hstep
  refine lintegral_congr fun x => ?_
  congr 1
  have h1 : (cauchyT h (x + y * Complex.I)).re = ∫ s, h (x - s) * pker y s := by
    rw [cauchyT_re hh.integrable x hy, ← integral_sub_left_eq_self _ volume x]
    simp only [pker, sub_sub_cancel]
  have h2 : Integrable fun s => h (x - s) * pker y s := by
    have := (integrable_poisson hh.integrable x hy).comp_sub_left x
    simpa only [pker, sub_sub_cancel] using this
  rw [h1, ofReal_integral_eq_lintegral_ofReal h2
    (Eventually.of_forall fun s => mul_nonneg (hh.nonneg _) (pker_nonneg hy s)), hν,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pker y).ennreal_ofReal (hG.of_uncurry_left (x := x))]
  refine lintegral_congr fun s => ?_
  rw [Pi.mul_apply, mul_comm (h (x - s)), ENNReal.ofReal_mul (pker_nonneg hy s), Real.enorm_of_nonneg (hh.nonneg _)]

/-- The conjugate function of a nonnegative bump is bounded in `L^{5/3}`. -/
theorem lintegral_cauchyT_im_le {h : ℝ → ℝ} {M R : ℝ} (hh : IsBump h M R) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x : ℝ, ‖(cauchyT h (x + y * Complex.I)).im‖ₑ ^ (5 / 3 : ℝ) ≤ 75 * ∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ) := by
  have h0 : 0 ≤ ∫ s, h s := integral_nonneg hh.nonneg
  rcases h0.eq_or_lt with h0 | hpos
  · have h1 : h =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hh.nonneg hh.integrable).1 h0.symm
    have h2 : ∀ z, cauchyT h z = 0 := by
      intro z
      rw [cauchyT, ← integral_zero ℝ ℂ]
      refine integral_congr_ae ?_
      filter_upwards [h1] with s hs
      simp [hs]
    simp [h2]
  · set F : ℝ → ℂ := fun x => cauchyT h (x + y * Complex.I) with hF
    set G : ℝ → ℂ := fun x => cauchyP h (x + y * Complex.I) with hG
    have hGi : Integrable G := integrable_cauchyP_line hh hpos hy
    have hG0 : ∫ x, G x = 0 := integral_cauchyP_line hh hpos hy
    have hre : ∀ x, 0 ≤ (F x).re := fun x => (cauchyT_re_pos hh hpos x hy).le
    have hFc : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro x
      have h1 := (differentiableAt_cauchyT hh.integrable (z := x + y * Complex.I) (by rwa [im_add_mul_I])).continuousAt
      exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + y * Complex.I) (g := cauchyT h) h1 (by fun_prop)
    have hFp : Integrable fun x => ‖F x‖ ^ (5 / 3 : ℝ) := by
      refine hGi.norm.congr (Eventually.of_forall fun x => ?_)
      simp only [hG, hF, cauchyP, Complex.norm_cpow_real]
    have hrei : Integrable fun x => (F x).re ^ (5 / 3 : ℝ) := by
      refine hFp.mono' ((Complex.continuous_re.comp hFc).measurable.pow_const _).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have := hre x
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow this ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (by norm_num)
    have himi : Integrable fun x => |(F x).im| ^ (5 / 3 : ℝ) := by
      refine hFp.mono' ((Complex.continuous_im.comp hFc).abs.measurable.pow_const _).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by norm_num)
    have hGre : ∫ x, (G x).re = 0 := by
      have h1 := Complex.reCLM.integral_comp_comm hGi
      simp only [Complex.reCLM_apply] at h1
      rw [h1, hG0, Complex.zero_re]
    have hGrei : Integrable fun x => (G x).re := hGi.re
    have hmain : ∫ x, |(F x).im| ^ (5 / 3 : ℝ) ≤ 75 * ∫ x, (F x).re ^ (5 / 3 : ℝ) := by
      calc ∫ x, |(F x).im| ^ (5 / 3 : ℝ) ≤ ∫ x, (75 * (F x).re ^ (5 / 3 : ℝ) - 2 * (G x).re) :=
            integral_mono himi ((hrei.const_mul 75).sub (hGrei.const_mul 2)) fun x => abs_im_rpow_le _ (hre x)
        _ = _ := by
            rw [integral_sub (hrei.const_mul 75) (hGrei.const_mul 2), integral_const_mul, integral_const_mul, hGre, mul_zero,
              sub_zero]
    calc ∫⁻ x, ‖(F x).im‖ₑ ^ (5 / 3 : ℝ) = ENNReal.ofReal (∫ x, |(F x).im| ^ (5 / 3 : ℝ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal himi (Eventually.of_forall fun x => by positivity)]
          refine lintegral_congr fun x => ?_
          rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      _ ≤ ENNReal.ofReal (75 * ∫ x, (F x).re ^ (5 / 3 : ℝ)) := ENNReal.ofReal_le_ofReal hmain
      _ = 75 * ∫⁻ x, ENNReal.ofReal (F x).re ^ (5 / 3 : ℝ) := by
          rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hrei
            (Eventually.of_forall fun x => by have := hre x; positivity)]
          congr 1
          · norm_num
          · exact lintegral_congr fun x => (ENNReal.ofReal_rpow_of_nonneg (hre x) (by norm_num)).symm
      _ ≤ _ := mul_le_mul_right (lintegral_poisson_le hh hy) _

theorem enorm_sub_rpow_le (a b : ℝ) :
    ‖a - b‖ₑ ^ (5 / 3 : ℝ) ≤ 4 * (‖a‖ₑ ^ (5 / 3 : ℝ) + ‖b‖ₑ ^ (5 / 3 : ℝ)) := by
  calc ‖a - b‖ₑ ^ (5 / 3 : ℝ) ≤ (‖a‖ₑ + ‖b‖ₑ) ^ (5 / 3 : ℝ) := by gcongr; exact enorm_sub_le
    _ ≤ 2 ^ (5 / 3 - 1 : ℝ) * (‖a‖ₑ ^ (5 / 3 : ℝ) + ‖b‖ₑ ^ (5 / 3 : ℝ)) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
    _ ≤ _ := by
        gcongr
        calc (2 : ℝ≥0∞) ^ (5 / 3 - 1 : ℝ) ≤ 2 ^ (2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num

/-- Bounded measurable functions of bounded support on the line. -/
structure IsBdd (h : ℝ → ℝ) (M R : ℝ) : Prop where
  meas : Measurable h
  le : ∀ s, |h s| ≤ M
  supp : ∀ s, R < |s| → h s = 0
  posR : 0 < R

theorem IsBdd.pos {h : ℝ → ℝ} {M R : ℝ} (hh : IsBdd h M R) : IsBump (fun s => max (h s) 0) M R where
  meas := hh.meas.max measurable_const
  nonneg _ := le_max_right _ _
  le s := max_le ((le_abs_self _).trans (hh.le s)) ((abs_nonneg _).trans (hh.le s))
  supp s hs := by simp [hh.supp s hs]
  posR := hh.posR

theorem IsBdd.neg {h : ℝ → ℝ} {M R : ℝ} (hh : IsBdd h M R) : IsBdd (fun s => - h s) M R where
  meas := hh.meas.neg
  le s := by rw [abs_neg]; exact hh.le s
  supp s hs := by simp [hh.supp s hs]
  posR := hh.posR

theorem conv_qker_eq {h : ℝ → ℝ} (hh : Integrable h) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ∫ s, h (x - s) * qker y s = (cauchyT h (x + y * Complex.I)).im := by
  rw [cauchyT_im hh x hy, ← integral_sub_left_eq_self _ volume x]
  simp only [qker, sub_sub_cancel]

theorem integrable_conv_qker {h : ℝ → ℝ} (hh : Integrable h) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Integrable fun s => h (x - s) * qker y s := by
  have := (integrable_conj hh x hy).comp_sub_left x
  simpa only [qker, sub_sub_cancel] using this

theorem lintegral_conv_qker_le {h : ℝ → ℝ} {M R : ℝ} (hh : IsBdd h M R) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x : ℝ, ‖∫ s, h (x - s) * qker y s‖ₑ ^ (5 / 3 : ℝ) ≤ 600 * ∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ) := by
  set hp : ℝ → ℝ := fun s => max (h s) 0 with hhp
  set hn : ℝ → ℝ := fun s => max (- h s) 0 with hhn
  have bp : IsBump hp M R := hh.pos
  have bn : IsBump hn M R := hh.neg.pos
  have hdec : ∀ s, h s = hp s - hn s := by
    intro s
    simp only [hhp, hhn]
    rcases le_total 0 (h s) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have hple : ∀ s, ‖hp s‖ₑ ≤ ‖h s‖ₑ := by
    intro s
    rw [enorm_le_iff_norm_le, Real.norm_of_nonneg (bp.nonneg s), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hnle : ∀ s, ‖hn s‖ₑ ≤ ‖h s‖ₑ := by
    intro s
    rw [enorm_le_iff_norm_le, Real.norm_of_nonneg (bn.nonneg s), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hsplit : ∀ x, ∫ s, h (x - s) * qker y s
      = (cauchyT hp (x + y * Complex.I)).im - (cauchyT hn (x + y * Complex.I)).im := by
    intro x
    rw [← conv_qker_eq bp.integrable hy, ← conv_qker_eq bn.integrable hy,
      ← integral_sub (integrable_conv_qker bp.integrable hy x) (integrable_conv_qker bn.integrable hy x)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only []
    rw [hdec (x - s)]; ring
  have hcm : ∀ {k : ℝ → ℝ}, Integrable k → Measurable fun x : ℝ => ‖(cauchyT k (x + y * Complex.I)).im‖ₑ ^ (5 / 3 : ℝ) := by
    intro k hk
    have hc : Continuous fun x : ℝ => cauchyT k (x + y * Complex.I) := by
      rw [continuous_iff_continuousAt]
      intro x
      have h1 := (differentiableAt_cauchyT hk (z := x + y * Complex.I) (by rwa [im_add_mul_I])).continuousAt
      exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + y * Complex.I) (g := cauchyT k) h1 (by fun_prop)
    exact (Complex.continuous_im.comp hc).measurable.enorm.pow_const _
  calc ∫⁻ x : ℝ, ‖∫ s, h (x - s) * qker y s‖ₑ ^ (5 / 3 : ℝ)
      ≤ ∫⁻ x : ℝ, 4 * (‖(cauchyT hp (x + y * Complex.I)).im‖ₑ ^ (5 / 3 : ℝ)
          + ‖(cauchyT hn (x + y * Complex.I)).im‖ₑ ^ (5 / 3 : ℝ)) :=
        lintegral_mono fun x => by rw [hsplit x]; exact enorm_sub_rpow_le _ _
    _ = 4 * ((∫⁻ x : ℝ, ‖(cauchyT hp (x + y * Complex.I)).im‖ₑ ^ (5 / 3 : ℝ))
          + ∫⁻ x : ℝ, ‖(cauchyT hn (x + y * Complex.I)).im‖ₑ ^ (5 / 3 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hcm bp.integrable)]
    _ ≤ 4 * (75 * (∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ)) + 75 * ∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ)) := by
        gcongr 4 * (?_ + ?_)
        · refine (lintegral_cauchyT_im_le bp hy).trans ?_
          gcongr with x; exact hple x
        · refine (lintegral_cauchyT_im_le bn hy).trans ?_
          gcongr with x; exact hnle x
    _ = _ := by ring

theorem IsBdd.integrable {h : ℝ → ℝ} {M R : ℝ} (hh : IsBdd h M R) : Integrable h := by
  refine (hh.pos.integrable.sub hh.neg.pos.integrable).congr (Eventually.of_forall fun s => ?_)
  simp only [Pi.sub_apply]
  rcases le_total 0 (h s) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h0, max_eq_left (by linarith)]; ring

/-- The difference of two conjugate Poisson kernels. -/
noncomputable def dker (a b s : ℝ) : ℝ := qker a s - qker b s

theorem measurable_dker (a b : ℝ) : Measurable (dker a b) := (measurable_qker a).sub (measurable_qker b)

/-- The uniform bound on the line. -/
theorem lintegral_conv_dker_le {h : ℝ → ℝ} {M R : ℝ} (hh : IsBdd h M R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x : ℝ, ‖∫ s, h (x - s) * dker a b s‖ₑ ^ (5 / 3 : ℝ) ≤ 4800 * ∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ) := by
  have hsplit : ∀ x, ∫ s, h (x - s) * dker a b s = (∫ s, h (x - s) * qker a s) - ∫ s, h (x - s) * qker b s := by
    intro x
    rw [← integral_sub (integrable_conv_qker hh.integrable ha x) (integrable_conv_qker hh.integrable hb x)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [dker]; ring
  have hm : ∀ y, Measurable fun x : ℝ => ‖∫ s, h (x - s) * qker y s‖ₑ ^ (5 / 3 : ℝ) := by
    intro y
    have h1 : StronglyMeasurable (Function.uncurry fun (x s : ℝ) => h (x - s) * qker y s) :=
      ((hh.meas.comp (measurable_fst.sub measurable_snd)).mul ((measurable_qker y).comp measurable_snd)).stronglyMeasurable
    exact h1.integral_prod_right.measurable.enorm.pow_const _
  calc ∫⁻ x : ℝ, ‖∫ s, h (x - s) * dker a b s‖ₑ ^ (5 / 3 : ℝ)
      ≤ ∫⁻ x : ℝ, 4 * (‖∫ s, h (x - s) * qker a s‖ₑ ^ (5 / 3 : ℝ) + ‖∫ s, h (x - s) * qker b s‖ₑ ^ (5 / 3 : ℝ)) :=
        lintegral_mono fun x => by rw [hsplit x]; exact enorm_sub_rpow_le _ _
    _ = 4 * ((∫⁻ x : ℝ, ‖∫ s, h (x - s) * qker a s‖ₑ ^ (5 / 3 : ℝ)) + ∫⁻ x : ℝ, ‖∫ s, h (x - s) * qker b s‖ₑ ^ (5 / 3 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hm a)]
    _ ≤ 4 * (600 * (∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ)) + 600 * ∫⁻ x : ℝ, ‖h x‖ₑ ^ (5 / 3 : ℝ)) := by
        gcongr 4 * (?_ + ?_)
        · exact lintegral_conv_qker_le hh ha
        · exact lintegral_conv_qker_le hh hb
    _ = _ := by ring

end NavierStokesPrevalence.RieszBound
