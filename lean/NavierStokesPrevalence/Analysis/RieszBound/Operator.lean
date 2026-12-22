-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.RieszPressure
public import NavierStokesPrevalence.Analysis.RieszBound.Kernel
public import NavierStokesPrevalence.Analysis.RieszBound.Hat
public import NavierStokesPrevalence.Analysis.RieszBound.Transfer
public import NavierStokesPrevalence.Analysis.RieszBound.Limit
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszBound

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory Filter Topology

/-! # The Riesz transform as an average of directional Hilbert transforms -/

/-- The weight `c⁻¹ θ_j k(s)` on directions and displacements. -/
noncomputable def wt (j : Fin 3) (a b : ℝ) (o : Space3 × ℝ) : ℝ := signConst⁻¹ * (o.1 j * dker a b o.2)
/-- The displacement `s θ`. -/
noncomputable def shift (o : Space3 × ℝ) : Space3 := o.2 • o.1
/-- The product of the direction measure and Lebesgue measure on the line. -/
noncomputable def oMeas : Measure (Space3 × ℝ) := dirMeas.prod volume

instance : SFinite oMeas := by unfold oMeas; infer_instance

theorem measurable_wt (j : Fin 3) (a b : ℝ) : Measurable (wt j a b) := by
  have h1 : Measurable fun o : Space3 × ℝ => o.1 j := by fun_prop
  exact (h1.mul ((measurable_dker a b).comp measurable_snd)).const_mul _

theorem measurable_shift : Measurable shift := by unfold shift; fun_prop

theorem abs_coord_le (θ : Space3) (j : Fin 3) : |θ j| ≤ ‖θ‖ := by
  simpa using PiLp.norm_apply_le θ j

theorem integrable_coord (j : Fin 3) : Integrable (fun θ : Space3 => θ j) dirMeas := by
  refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  exact ae_norm_le_one.mono fun θ hθ => (abs_coord_le θ j).trans hθ

theorem integrable_wt (j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Integrable (wt j a b) oMeas :=
  ((integrable_coord j).mul_prod (integrable_dker ha hb)).const_mul _

/-! ## The symbol -/

theorem symAvg_wt (j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ξ : Space3) :
    symAvg oMeas (wt j a b) shift ξ
      = ∫ θ, ((signConst⁻¹ * (θ j * dsym a b (inner ℝ θ ξ)) : ℝ) : ℂ) * (-Complex.I) ∂dirMeas := by
  have hint : Integrable (fun o : Space3 × ℝ => (wt j a b o : ℂ) *
      Complex.exp (((-2 * Real.pi * inner ℝ (shift o) ξ : ℝ) : ℂ) * Complex.I)) (dirMeas.prod volume) := by
    refine (integrable_wt j ha hb).ofReal.mul_bdd (c := 1) (Measurable.aestronglyMeasurable ?_)
      (Eventually.of_forall fun o => (Complex.norm_exp_ofReal_mul_I _).le)
    have h1 : Measurable fun o : Space3 × ℝ => inner ℝ (shift o) ξ := measurable_shift.inner_const
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (h1.const_mul _)).mul_const _)
  unfold symAvg oMeas
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only []
  have h2 := transform_dker ha hb (inner ℝ θ ξ)
  calc ∫ s : ℝ, (wt j a b (θ, s) : ℂ) * Complex.exp (((-2 * Real.pi * inner ℝ (shift (θ, s)) ξ : ℝ) : ℂ) * Complex.I)
      = ∫ s : ℝ, ((signConst⁻¹ * θ j : ℝ) : ℂ) *
          ((dker a b s : ℂ) * Complex.exp (((-2 * Real.pi * (s * inner ℝ θ ξ) : ℝ) : ℂ) * Complex.I)) := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [wt, shift, real_inner_smul_left]
        push_cast; ring
    _ = _ := by
        rw [integral_const_mul, h2]
        push_cast; ring

theorem norm_symbol_term_le (j : Fin 3) {θ : Space3} (hθ : ‖θ‖ ≤ 1) {r : ℝ} (hr : |r| ≤ 1) :
    ‖((signConst⁻¹ * (θ j * r) : ℝ) : ℂ) * (-Complex.I)‖ ≤ signConst⁻¹ := by
  have hc := inv_pos.2 signConst_pos
  rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc]
  have h1 := (abs_coord_le θ j).trans hθ
  have h2 : |θ j| * |r| ≤ 1 := by nlinarith [abs_nonneg (θ j), abs_nonneg r]
  nlinarith

/-- The common bound of the symbols. -/
noncomputable def symBound : ℝ := max 1 (signConst⁻¹ * dirMeas.real Set.univ)

theorem norm_symAvg_wt_le (j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ξ : Space3) :
    ‖symAvg oMeas (wt j a b) shift ξ‖ ≤ symBound := by
  rw [symAvg_wt j ha hb]
  refine (norm_integral_le_of_norm_le_const ?_).trans (le_max_right _ _)
  exact ae_norm_le_one.mono fun θ hθ => norm_symbol_term_le j hθ (abs_dsym_le ha hb _)

theorem isSymbol_rieszOneSym (j : Fin 3) : IsSymbol (rieszOneSym j) symBound where
  measurable := by unfold rieszOneSym; fun_prop
  bound ξ := by
    refine le_trans ?_ (le_max_left _ _)
    rw [rieszOneSym, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
    exact div_le_one_of_le₀ (abs_coord_le ξ j) (norm_nonneg _)
  herm ξ := by
    simp only [rieszOneSym, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, norm_neg, PiLp.neg_apply]
    push_cast; ring

theorem tendsto_symAvg_wt (j : Fin 3) {ξ : Space3} (hξ : ξ ≠ 0) :
    Tendsto (fun n : ℕ => symAvg oMeas (wt j (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) shift ξ) atTop (𝓝 (rieszOneSym j ξ)) := by
  have hlim : ∫ θ, ((signConst⁻¹ * (θ j * Real.sign (inner ℝ θ ξ)) : ℝ) : ℂ) * (-Complex.I) ∂dirMeas = rieszOneSym j ξ := by
    have h1 : ∫ θ : Space3, signConst⁻¹ * (θ j * Real.sign (inner ℝ θ ξ)) ∂dirMeas = ξ j / ‖ξ‖ := by
      have h2 := signAvg_basis j hξ
      simp only [signAvg, inner_basis3] at h2
      rw [integral_const_mul, h2, inv_mul_cancel_left₀ signConst_pos.ne']
    rw [integral_mul_const, integral_complex_ofReal, h1, rieszOneSym, mul_comm]
  rw [← hlim]
  have hfun : (fun n : ℕ => symAvg oMeas (wt j (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) shift ξ) = fun n : ℕ =>
      ∫ θ, ((signConst⁻¹ * (θ j * dsym (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (inner ℝ θ ξ)) : ℝ) : ℂ) * (-Complex.I) ∂dirMeas :=
    funext fun n => symAvg_wt j (by positivity) (by positivity) ξ
  rw [hfun]
  refine tendsto_integral_of_dominated_convergence (fun _ => signConst⁻¹) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · have h1 : Measurable fun θ : Space3 => θ j := by fun_prop
    have h2 : Measurable fun θ : Space3 => dsym (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (inner ℝ θ ξ) :=
      (continuous_dsym _ _).measurable.comp (by fun_prop)
    exact ((Complex.measurable_ofReal.comp ((h1.mul h2).const_mul _)).mul_const _).aestronglyMeasurable
  · exact ae_norm_le_one.mono fun θ hθ => norm_symbol_term_le j hθ (abs_dsym_le (by positivity) (by positivity) _)
  · refine Eventually.of_forall fun θ => ?_
    have h1 := ((tendsto_dsym (inner ℝ θ ξ)).const_mul (θ j)).const_mul signConst⁻¹
    exact ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const _

/-! ## The bound in `L^{5/3}` -/

theorem enorm_transAvg_le {f : Space3 → ℝ} {M R : ℝ} (hf : IsBdd3 f M R) (j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : Space3) :
    ‖transAvg oMeas (wt j a b) shift f x‖ₑ ≤ ∫⁻ θ, ‖signConst⁻¹‖ₑ * ‖dirH a b f θ x‖ₑ ∂dirMeas := by
  have hint : Integrable (fun o : Space3 × ℝ => wt j a b o * f (x - shift o)) (dirMeas.prod volume) :=
    (integrable_wt j ha hb).mul_bdd (c := M)
      (hf.meas.comp (measurable_const.sub measurable_shift)).aestronglyMeasurable (Eventually.of_forall fun o => hf.le _)
  have h1 : transAvg oMeas (wt j a b) shift f x = ∫ θ, signConst⁻¹ * (θ j * dirH a b f θ x) ∂dirMeas := by
    unfold transAvg oMeas
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [wt, shift, dirH]
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only []
    ring
  rw [h1]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  refine ae_norm_le_one.mono fun θ hθ => ?_
  rw [enorm_mul, enorm_mul]
  have h2 : ‖θ j‖ₑ ≤ 1 := by
    rw [← enorm_one (G := ℝ), enorm_le_iff_norm_le, norm_one]
    exact (abs_coord_le θ j).trans hθ
  calc ‖signConst⁻¹‖ₑ * (‖θ j‖ₑ * ‖dirH a b f θ x‖ₑ) ≤ ‖signConst⁻¹‖ₑ * (1 * ‖dirH a b f θ x‖ₑ) := by gcongr
    _ = _ := by rw [one_mul]

/-- The constant in the integral bound. -/
noncomputable def opConst : ℝ≥0∞ := dirMeas Set.univ ^ (5 / 3 : ℝ) * (‖signConst⁻¹‖ₑ ^ (5 / 3 : ℝ) * 4800)

theorem opConst_ne_top : opConst ≠ ⊤ := by
  unfold opConst
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)) ?_
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top) (by norm_num)

theorem lintegral_transAvg_le {f : Space3 → ℝ} {M R : ℝ} (hf : IsBdd3 f M R) (j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x, ‖transAvg oMeas (wt j a b) shift f x‖ₑ ^ (5 / 3 : ℝ) ≤ opConst * ∫⁻ x, ‖f x‖ₑ ^ (5 / 3 : ℝ) := by
  have hG : Measurable (Function.uncurry fun (x θ : Space3) => ‖signConst⁻¹‖ₑ * ‖dirH a b f θ x‖ₑ) :=
    (measurable_dirH a b hf.meas).enorm.const_mul _
  calc ∫⁻ x, ‖transAvg oMeas (wt j a b) shift f x‖ₑ ^ (5 / 3 : ℝ)
      ≤ ∫⁻ x, (∫⁻ θ, ‖signConst⁻¹‖ₑ * ‖dirH a b f θ x‖ₑ ∂dirMeas) ^ (5 / 3 : ℝ) := by
        refine lintegral_mono fun x => ?_
        exact ENNReal.rpow_le_rpow (enorm_transAvg_le hf j ha hb x) (by norm_num)
    _ ≤ dirMeas Set.univ ^ (5 / 3 : ℝ) * (‖signConst⁻¹‖ₑ ^ (5 / 3 : ℝ) * (4800 * ∫⁻ x, ‖f x‖ₑ ^ (5 / 3 : ℝ))) := by
        refine lintegral_average_rpow_le volume dirMeas hG (ae_ne_zero.mono fun θ hθ => ?_)
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 5 / 3 by norm_num)]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)]
        exact mul_le_mul_right (lintegral_dirH_le hf ha hb hθ) _
    _ = _ := by unfold opConst; ring

theorem toReal_exponent : ((5 : ℝ≥0∞) / 3).toReal = 5 / 3 := by
  rw [ENNReal.toReal_div]; norm_num

theorem eLpNorm_exponent {g : Space3 → ℝ} (hg : AEStronglyMeasurable g (volume : Measure Space3)) :
    eLpNorm g ((5 : ℝ≥0∞) / 3) volume = (∫⁻ x, ‖g x‖ₑ ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) := by
  have h0 : (5 : ℝ≥0∞) / 3 ≠ 0 := by simp
  have ht : (5 : ℝ≥0∞) / 3 ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht hg, toReal_exponent]
  norm_num

/-- The bound for bounded functions of bounded support. -/
theorem eLpNorm_mult_riesz_le {f : Space3 → ℝ} {M R : ℝ} (hf : IsBdd3 f M R) (j : Fin 3) (fl : L2Scalar)
    (hfl : fl =ᵐ[volume] f) : eLpNorm (mult (rieszOneSym j) fl) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)
      ≤ opConst ^ (3 / 5 : ℝ) * eLpNorm f ((5 : ℝ≥0∞) / 3) volume := by
  have hsym : ∀ n : ℕ, IsSymbol (symAvg oMeas (wt j (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) shift) symBound := fun n =>
    isSymbol_symAvg (measurable_wt j _ _) measurable_shift (norm_symAvg_wt_le j (by positivity) (by positivity))
  have hlim : Tendsto (fun n : ℕ => mult (symAvg oMeas (wt j (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) shift) fl) atTop
      (𝓝 (mult (rieszOneSym j) fl)) := by
    refine tendsto_mult (Eventually.of_forall hsym) (isSymbol_rieszOneSym j) ?_ fl
    exact (Measure.ae_ne volume (0 : Space3)).mono fun ξ hξ => tendsto_symAvg_wt j hξ
  refine eLpNorm_le_of_tendsto hlim fun n => ?_
  have ha : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hb : 0 < (n : ℝ) + 1 := by positivity
  have hw := integrable_wt j ha hb
  have hae := mult_ae_eq_transAvg hw (measurable_wt j _ _) measurable_shift hf.integrable hf.meas hf.le
    (norm_symAvg_wt_le j ha hb) fl hfl
  rw [eLpNorm_congr_ae hae, eLpNorm_exponent
    (integrable_transAvg hw (measurable_wt j _ _) measurable_shift hf.integrable hf.meas).aestronglyMeasurable,
    eLpNorm_exponent hf.meas.aestronglyMeasurable, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (lintegral_transAvg_le hf j ha hb) (by norm_num)

end NavierStokesPrevalence.RieszBound
