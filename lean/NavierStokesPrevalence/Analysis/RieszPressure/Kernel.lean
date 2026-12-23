-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszPressure

open scoped BigOperators ContDiff ENNReal FourierTransform ComplexConjugate RealInnerProductSpace
open MeasureTheory Filter Topology

/-! # The off-diagonal bound for homogeneous multipliers -/

/-! ## The transform on `L¹ ∩ L²` and the pairing of a multiplier with an integrable symbol -/

theorem continuous_fourier_of_integrable {F : Space3 → ℂ} (hF : Integrable F) : Continuous (𝓕 F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hF

theorem norm_fourier_le_integral (F : Space3 → ℂ) (ξ : Space3) : ‖𝓕 F ξ‖ ≤ ∫ x, ‖F x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ Space3) F ξ

theorem integral_fourier_mul_flip {F G : Space3 → ℂ} (hF : Integrable F) (hG : Integrable G) :
    ∫ ξ, 𝓕 F ξ * G ξ = ∫ x, F x * 𝓕 G x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Space3) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner hF hG
  rw [flip_innerₗ] at h
  exact h

theorem integral_fourierInv_mul_flip {F G : Space3 → ℂ} (hF : Integrable F) (hG : Integrable G) :
    ∫ ξ, 𝓕⁻ F ξ * G ξ = ∫ x, F x * 𝓕⁻ G x := by
  have h := integral_fourier_mul_flip hF hG.comp_neg
  rw [Real.fourierInv_eq_fourier_comp_neg G]
  rw [← h, ← integral_neg_eq_self]
  simp only [Real.fourierInv_eq_fourier_neg, neg_neg]

/-- On `L¹ ∩ L²` the transform is given by the integral. -/
theorem hatL2_ae_fourier (f : L2Scalar) (hf : Integrable f (volume : Measure Space3)) :
    hatL2 f =ᵐ[volume] 𝓕 (fun x => (f x : ℂ)) := by
  have hfC : (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3)) =ᵐ[volume] fun x => (f x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp f
  have hint : Integrable (fun x => (f x : ℂ)) (volume : Measure Space3) := hf.ofReal
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (continuous_fourier_of_integrable hint).locallyIntegrable fun g hg hgc => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set G : SchwartzMap Space3 ℂ := hg₁.toSchwartzMap hg₂ with hG
  have hGx : ∀ x, G x = (g x : ℂ) := fun x => rfl
  have h1 := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3)))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
  calc ∫ x, g x • hatL2 f x = ∫ x, G x • hatL2 f x := by simp only [hGx, Complex.real_smul, smul_eq_mul]
    _ = ∫ x, (𝓕 G : SchwartzMap Space3 ℂ) x • (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3)) x := h1.symm
    _ = ∫ x, (f x : ℂ) * 𝓕 (G : Space3 → ℂ) x := by
        refine integral_congr_ae ?_
        filter_upwards [hfC] with x hx
        rw [hx, smul_eq_mul, mul_comm, SchwartzMap.fourier_coe]
    _ = ∫ x, 𝓕 (fun x => (f x : ℂ)) x * G x := (integral_fourier_mul_flip hint G.integrable).symm
    _ = _ := by simp only [hGx, Complex.real_smul, mul_comm]

theorem conj_fourier_ofReal (g : Space3 → ℝ) (ξ : Space3) :
    conj (𝓕 (fun x => (g x : ℂ)) ξ) = 𝓕⁻ (fun x => (g x : ℂ)) ξ := by
  rw [Real.fourier_eq, Real.fourierInv_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal]
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]

theorem fourierInv_translate (G : Space3 → ℂ) (y ξ : Space3) :
    𝓕⁻ (fun x => G (x + y)) ξ = (Real.fourierChar (-⟪ξ, y⟫) : ℂ) * 𝓕⁻ G ξ := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul,
    ← integral_sub_right_eq_self (fun x => Real.fourierChar ⟪x, ξ⟫ • G (x + y)) y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, sub_add_cancel, inner_sub_left]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul, real_inner_comm y ξ]
  ring

/-- The pairing of `mult σ f` with `g` in terms of the kernel `𝓕⁻ σ`. -/
theorem inner_mult_eq {σ : Space3 → ℂ} {B : ℝ} (hσ : IsSymbol σ B) (hint : Integrable σ (volume : Measure Space3))
    (f g : L2Scalar) (hf : Integrable f (volume : Measure Space3)) (hg : Integrable g (volume : Measure Space3)) :
    ((inner ℝ g (mult σ f) : ℝ) : ℂ) = ∫ y : Space3, (f y : ℂ) * ∫ x : Space3, 𝓕⁻ σ x * (g (x + y) : ℂ) := by
  have hfC : Integrable (fun x => (f x : ℂ)) (volume : Measure Space3) := hf.ofReal
  have hgC : Integrable (fun x => (g x : ℂ)) (volume : Measure Space3) := hg.ofReal
  have hprod : Integrable (fun ξ => σ ξ * 𝓕⁻ (fun x => (g x : ℂ)) ξ) (volume : Measure Space3) := by
    refine hint.mul_bdd (c := ∫ x, ‖(g x : ℂ)‖) ?_ (Eventually.of_forall fun ξ => ?_)
    · have : 𝓕⁻ (fun x => (g x : ℂ)) = fun ξ => 𝓕 (fun x => (g x : ℂ)) (-ξ) := by
        ext ξ; exact Real.fourierInv_eq_fourier_neg _ _
      rw [this]
      exact ((continuous_fourier_of_integrable hgC).comp continuous_neg).aestronglyMeasurable
    · rw [Real.fourierInv_eq_fourier_neg]
      exact norm_fourier_le_integral _ _
  rw [← inner_hatL2, L2.inner_def]
  calc ∫ ξ, inner ℂ (hatL2 g ξ) (hatL2 (mult σ f) ξ)
      = ∫ ξ, 𝓕 (fun x => (f x : ℂ)) ξ * (σ ξ * 𝓕⁻ (fun x => (g x : ℂ)) ξ) := by
        refine integral_congr_ae ?_
        filter_upwards [hatL2_ae_fourier f hf, hatL2_ae_fourier g hg, hatL2_mult hσ f] with ξ h1 h2 h3
        rw [h3, h1, h2, RCLike.inner_apply, conj_fourier_ofReal]
        ring
    _ = ∫ y, (f y : ℂ) * 𝓕 (fun ξ => σ ξ * 𝓕⁻ (fun x => (g x : ℂ)) ξ) y := integral_fourier_mul_flip hfC hprod
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        congr 1
        rw [integral_fourierInv_mul_flip hint (hgC.comp_add_right y), Real.fourier_eq]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only [Circle.smul_def, smul_eq_mul]
        rw [fourierInv_translate (fun x => (g x : ℂ)) y ξ]
        ring

/-- The off-diagonal estimate for an integrable symbol whose kernel is bounded by `D / |z|³`. -/
theorem abs_inner_mult_le {σ : Space3 → ℂ} {B D R : ℝ} (hσ : IsSymbol σ B) (hint : Integrable σ (volume : Measure Space3))
    (hD : ∀ z : Space3, ‖z‖ ^ 3 * ‖𝓕⁻ σ z‖ ≤ D) (hR : 0 < R) (f g : L2Scalar)
    (hf : Integrable f (volume : Measure Space3)) (hg : Integrable g (volume : Measure Space3))
    (hf0 : ∀ᵐ y : Space3, y ∈ Metric.ball (0 : Space3) (2 * R) → f y = 0)
    (hg0 : ∀ᵐ x : Space3, x ∉ Metric.ball (0 : Space3) R → g x = 0)
    (hfint : Integrable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |f y|)) :
    |inner ℝ g (mult σ f)| ≤ 8 * D * (∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f y|) * ∫ x : Space3, |g x| := by
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  have h0 : |inner ℝ g (mult σ f)| = ‖((inner ℝ g (mult σ f) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hbound : ∀ᵐ y : Space3, ‖(f y : ℂ) * ∫ x : Space3, 𝓕⁻ σ x * (g (x + y) : ℂ)‖ ≤
      (8 * D * ∫ x : Space3, |g x|) * (‖y‖ ^ (-(3 : ℝ)) * |f y|) := by
    filter_upwards [hf0] with y hy
    by_cases hyR : y ∈ Metric.ball (0 : Space3) (2 * R)
    · rw [hy hyR]; simp
    have hy2 : 2 * R ≤ ‖y‖ := by simpa using hyR
    have hypos : 0 < ‖y‖ := by linarith
    have hg1 : Integrable (fun x : Space3 => (8 * D * ‖y‖ ^ (-(3 : ℝ))) * |g (x + y)|) := (hg.abs.comp_add_right y).const_mul _
    have hg0' : ∀ᵐ x : Space3, x + y ∉ Metric.ball (0 : Space3) R → g (x + y) = 0 :=
      (measurePreserving_add_right volume y).quasiMeasurePreserving.ae hg0
    have hin : ‖∫ x : Space3, 𝓕⁻ σ x * (g (x + y) : ℂ)‖ ≤ 8 * D * ‖y‖ ^ (-(3 : ℝ)) * ∫ x : Space3, |g x| := by
      have h2 : ∫ x : Space3, (8 * D * ‖y‖ ^ (-(3 : ℝ))) * |g (x + y)| = 8 * D * ‖y‖ ^ (-(3 : ℝ)) * ∫ x : Space3, |g x| := by
        rw [integral_const_mul, integral_add_right_eq_self (fun x => |g x|) y]
      rw [← h2]
      refine norm_integral_le_of_norm_le hg1 ?_
      filter_upwards [hg0'] with x hx
      by_cases hxR : x + y ∈ Metric.ball (0 : Space3) R
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h3 : ‖x + y‖ < R := by simpa using hxR
        have h4 : ‖y‖ ≤ 2 * ‖x‖ := by
          have : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by
            calc ‖y‖ = ‖(x + y) - x‖ := by congr 1; abel
              _ ≤ _ := norm_sub_le _ _
          linarith
        have h5 : ‖y‖ ^ (-(3 : ℝ)) = (‖y‖ ^ 3)⁻¹ := by
          rw [Real.rpow_neg hypos.le]; norm_cast
        rw [h5, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc ‖𝓕⁻ σ x‖ * ‖y‖ ^ 3 ≤ ‖𝓕⁻ σ x‖ * (2 * ‖x‖) ^ 3 := by gcongr
          _ = 8 * (‖x‖ ^ 3 * ‖𝓕⁻ σ x‖) := by ring
          _ ≤ 8 * D := by linarith [hD x]
      · rw [hx hxR]; simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |f y| * ‖∫ x : Space3, 𝓕⁻ σ x * (g (x + y) : ℂ)‖ ≤ |f y| * (8 * D * ‖y‖ ^ (-(3 : ℝ)) * ∫ x : Space3, |g x|) := by gcongr
      _ = _ := by ring
  rw [h0, inner_mult_eq hσ hint f g hf hg]
  refine (norm_integral_le_of_norm_le (hfint.const_mul _) hbound).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

end NavierStokesPrevalence.RieszPressure
