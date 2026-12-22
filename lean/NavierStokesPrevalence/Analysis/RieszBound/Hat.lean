-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszBound

open scoped BigOperators ENNReal FourierTransform SchwartzMap ContDiff ComplexConjugate
open MeasureTheory Filter Topology

/-! # Averages of translations and their symbols -/

/-- On `L¹ ∩ L²` the transform is given by the integral. -/
theorem hatL2_ae_eq_fourier (f : L2Scalar) (hf : Integrable f (volume : Measure Space3)) :
    hatL2 f =ᵐ[volume] 𝓕 (fun x : Space3 => ((f x : ℝ) : ℂ)) := by
  set fc : Lp ℂ 2 (volume : Measure Space3) := Complex.ofRealCLM.compLp f with hfc
  have hfc_ae : fc =ᵐ[volume] fun x : Space3 => ((f x : ℝ) : ℂ) := by
    have := Complex.ofRealCLM.coeFn_compLp f
    filter_upwards [this] with x hx
    rw [hfc, hx]; rfl
  have hfi : Integrable (fun x : Space3 => ((f x : ℝ) : ℂ)) := hf.ofReal
  have hcont : Continuous (𝓕 (fun x : Space3 => ((f x : ℝ) : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hfi
  have hloc : LocallyIntegrable (hatL2 f) (volume : Measure Space3) :=
    (Lp.memLp (hatL2 f)).locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq hloc hcont.locallyIntegrable fun g hg hgs => ?_
  have hgc : ContDiff ℝ ∞ fun x : Space3 => ((g x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have hgcs : HasCompactSupport fun x : Space3 => ((g x : ℝ) : ℂ) := hgs.comp_left Complex.ofReal_zero
  set φ : 𝓢(Space3, ℂ) := hgcs.toSchwartzMap hgc with hφ
  have hφa : ∀ x, φ x = ((g x : ℝ) : ℂ) := fun x => rfl
  have h1 := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq fc)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
  have h2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Space3) (μ := (volume : Measure Space3))
    (ν := (volume : Measure Space3)) (f := fun x : Space3 => ((g x : ℝ) : ℂ)) (g := fun x : Space3 => ((f x : ℝ) : ℂ))
    Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hfi
  have hflip : (innerₗ Space3).flip = innerₗ Space3 := by ext x y; simp
  rw [hflip] at h2
  have e1 : ∫ x : Space3, g x • hatL2 f x = ∫ x : Space3, φ x • (𝓕 fc : Lp ℂ 2 (volume : Measure Space3)) x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [hφa, Complex.real_smul, smul_eq_mul]; rfl)
  have e2 : ∫ x : Space3, (𝓕 φ) x • fc x
      = ∫ ξ : Space3, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Space3)
          (fun x : Space3 => ((g x : ℝ) : ℂ)) ξ • ((f ξ : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hfc_ae] with x hx
    rw [hx, SchwartzMap.fourier_coe]
    rfl
  rw [e1, ← h1, e2, h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.real_smul, smul_eq_mul]
  rfl

/-- The average of the translates `f(· - φ τ)` with the weight `w`. -/
noncomputable def transAvg {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (w : Ω → ℝ) (φ : Ω → Space3) (f : Space3 → ℝ)
    (x : Space3) : ℝ := ∫ τ, w τ * f (x - φ τ) ∂ν

/-- The symbol of an average of translations. -/
noncomputable def symAvg {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (w : Ω → ℝ) (φ : Ω → Space3) (ξ : Space3) : ℂ :=
  ∫ τ, (w τ : ℂ) * Complex.exp (((-2 * Real.pi * inner ℝ (φ τ) ξ : ℝ) : ℂ) * Complex.I) ∂ν

section Avg

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] {w : Ω → ℝ} {φ : Ω → Space3} {f : Space3 → ℝ}

theorem integrable_joint (hw : Integrable w ν) (hwm : Measurable w) (hφ : Measurable φ) (hf : Integrable f) (hfm : Measurable f) :
    Integrable (Function.uncurry fun (x : Space3) (τ : Ω) => w τ * f (x - φ τ)) ((volume : Measure Space3).prod ν) := by
  have hm : Measurable (Function.uncurry fun (x : Space3) (τ : Ω) => w τ * f (x - φ τ)) :=
    (hwm.comp measurable_snd).mul (hfm.comp (measurable_fst.sub (hφ.comp measurable_snd)))
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun τ => (hf.comp_sub_right (φ τ)).const_mul (w τ), ?_⟩
  refine (hw.norm.mul_const (∫ x, ‖f x‖)).congr (Eventually.of_forall fun τ => ?_)
  simp only [Function.uncurry_apply_pair, norm_mul]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖) (φ τ)]

theorem integrable_transAvg (hw : Integrable w ν) (hwm : Measurable w) (hφ : Measurable φ) (hf : Integrable f)
    (hfm : Measurable f) : Integrable (transAvg ν w φ f) :=
  (integrable_joint hw hwm hφ hf hfm).integral_prod_left

omit [SFinite ν] in
theorem abs_transAvg_le (hw : Integrable w ν) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : Space3) :
    |transAvg ν w φ f x| ≤ (∫ τ, |w τ| ∂ν) * M := by
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  unfold transAvg
  refine norm_integral_le_of_norm_le (hw.abs.mul_const M) (Eventually.of_forall fun τ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem memLp_transAvg (hw : Integrable w ν) (hwm : Measurable w) (hφ : Measurable φ) (hf : Integrable f)
    (hfm : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : MemLp (transAvg ν w φ f) 2 (volume : Measure Space3) := by
  have hi := integrable_transAvg hw hwm hφ hf hfm
  rw [memLp_two_iff_integrable_sq hi.aestronglyMeasurable]
  refine (hi.abs.const_mul ((∫ τ, |w τ| ∂ν) * M)).mono' (hi.aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (abs_transAvg_le hw hM x) (abs_nonneg _)

theorem fourier_transAvg (hw : Integrable w ν) (hwm : Measurable w) (hφ : Measurable φ) (hf : Integrable f)
    (hfm : Measurable f) (ξ : Space3) :
    𝓕 (fun x => ((transAvg ν w φ f x : ℝ) : ℂ)) ξ = symAvg ν w φ ξ * 𝓕 (fun x => ((f x : ℝ) : ℂ)) ξ := by
  set e : Space3 → ℂ := fun x => Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) with he
  have hem : Measurable e := by simp only [he]; fun_prop
  have hen : ∀ x, ‖e x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have headd : ∀ x y, e (x + y) = e x * e y := by
    intro x y
    simp only [he]
    rw [← Complex.exp_add, inner_add_left]
    congr 1; push_cast; ring
  rw [Real.fourier_eq', Real.fourier_eq']
  simp only [smul_eq_mul]
  have hj : Integrable (Function.uncurry fun (x : Space3) (τ : Ω) => e x * ((w τ * f (x - φ τ) : ℝ) : ℂ))
      ((volume : Measure Space3).prod ν) := by
    refine (integrable_joint hw hwm hφ hf hfm).ofReal.bdd_mul (c := 1) (f := fun p : Space3 × Ω => e p.1)
      (hem.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun p => (hen p.1).le)
  calc ∫ x, e x * ((transAvg ν w φ f x : ℝ) : ℂ) = ∫ x, ∫ τ, e x * ((w τ * f (x - φ τ) : ℝ) : ℂ) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [transAvg]
        rw [integral_const_mul, integral_complex_ofReal]
    _ = ∫ τ, (∫ x, e x * ((w τ * f (x - φ τ) : ℝ) : ℂ)) ∂ν := integral_integral_swap hj
    _ = ∫ τ, ((w τ : ℂ) * e (φ τ)) * (∫ x, e x * ((f x : ℝ) : ℂ)) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        simp only []
        rw [← integral_const_mul,
          ← integral_sub_right_eq_self (fun x => (w τ : ℂ) * e (φ τ) * (e x * ((f x : ℝ) : ℂ))) (φ τ)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only []
        have h1 := headd (φ τ) (x - φ τ)
        rw [add_sub_cancel] at h1
        rw [h1]; push_cast; ring
    _ = _ := by rw [integral_mul_const]; rfl

theorem norm_exp_term (c : ℝ) (t : ℝ) : ‖(c : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = |c| := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem isSymbol_symAvg (hwm : Measurable w) (hφ : Measurable φ) {B : ℝ} (hB : ∀ ξ, ‖symAvg ν w φ ξ‖ ≤ B) :
    IsSymbol (symAvg ν w φ) B where
  measurable := by
    have h1 : StronglyMeasurable (Function.uncurry fun (ξ : Space3) (τ : Ω) =>
        (w τ : ℂ) * Complex.exp (((-2 * Real.pi * inner ℝ (φ τ) ξ : ℝ) : ℂ) * Complex.I)) := by
      refine Measurable.stronglyMeasurable ?_
      refine (Complex.measurable_ofReal.comp (hwm.comp measurable_snd)).mul (Complex.measurable_exp.comp ?_)
      refine (Complex.measurable_ofReal.comp (Measurable.const_mul ?_ _)).mul_const _
      exact (hφ.comp measurable_snd).inner measurable_fst
    exact h1.integral_prod_right.measurable
  bound := hB
  herm ξ := by
    unfold symAvg
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, inner_neg_right]
    congr 2; push_cast; ring

/-- An average of translations is the multiplier with its symbol. -/
theorem mult_ae_eq_transAvg (hw : Integrable w ν) (hwm : Measurable w) (hφ : Measurable φ) (hf : Integrable f)
    (hfm : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {B : ℝ} (hB : ∀ ξ, ‖symAvg ν w φ ξ‖ ≤ B)
    (fl : L2Scalar) (hfl : fl =ᵐ[volume] f) : mult (symAvg ν w φ) fl =ᵐ[volume] transAvg ν w φ f := by
  have hT := memLp_transAvg hw hwm hφ hf hfm hM
  set g : L2Scalar := hT.toLp _ with hg
  have hgae : g =ᵐ[volume] transAvg ν w φ f := hT.coeFn_toLp
  have hcongr : ∀ {p q : Space3 → ℝ}, p =ᵐ[volume] q →
      𝓕 (fun x => ((p x : ℝ) : ℂ)) = 𝓕 (fun x => ((q x : ℝ) : ℂ)) := by
    intro p q hpq
    funext ξ
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hpq] with x hx
    rw [hx]
  have h1 := hatL2_ae_eq_fourier g ((integrable_transAvg hw hwm hφ hf hfm).congr hgae.symm)
  have h2 := hatL2_ae_eq_fourier fl (hf.congr hfl.symm)
  have h3 := hatL2_mult (isSymbol_symAvg (ν := ν) hwm hφ hB) fl
  rw [hcongr hgae] at h1
  rw [hcongr hfl] at h2
  have h4 : hatL2 (mult (symAvg ν w φ) fl) = hatL2 g := by
    apply Lp.ext
    filter_upwards [h1, h2, h3] with ξ e1 e2 e3
    rw [e3, e1, e2, fourier_transAvg hw hwm hφ hf hfm ξ]
  rw [hatL2_injective h4]
  exact hgae

end Avg

end NavierStokesPrevalence.RieszBound
