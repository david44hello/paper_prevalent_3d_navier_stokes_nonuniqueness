-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal FourierTransform ComplexConjugate
open MeasureTheory Filter Topology SchwartzMap

/-! # Real Fourier multipliers on `L²(ℝ³)`

Auxiliary facts are in the namespace `NavierStokesPrevalence.FourierTools`. -/

namespace FourierTools
end FourierTools
open FourierTools

/-- Real scalar square-integrable functions on `ℝ³`. -/
abbrev L2Scalar : Type := Lp ℝ 2 (volume : Measure Space3)

/-- The Fourier transform of a real function in `L²(ℝ³)`. -/
noncomputable def hatL2 (f : L2Scalar) : Lp ℂ 2 (volume : Measure Space3) :=
  𝓕 (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3))

/-- Bounded measurable symbols that preserve real functions. -/
structure IsSymbol (m : Space3 → ℂ) (B : ℝ) : Prop where
  measurable : Measurable m
  bound : ∀ ξ : Space3, ‖m ξ‖ ≤ B
  herm : ∀ ξ : Space3, m (-ξ) = conj (m ξ)

/-- The complexification of a real square-integrable function takes the expected values. -/
theorem FourierTools.ofReal_compLp_ae (f : L2Scalar) :
    (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3)) =ᵐ[volume] fun x => (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

theorem hatL2_add (f g : L2Scalar) : hatL2 (f + g) = hatL2 f + hatL2 g := by
  have h : (Complex.ofRealCLM.compLp (f + g) : Lp ℂ 2 (volume : Measure Space3)) =
      Complex.ofRealCLM.compLp f + Complex.ofRealCLM.compLp g := by
    apply Lp.ext
    filter_upwards [ofReal_compLp_ae (f + g), ofReal_compLp_ae f, ofReal_compLp_ae g, Lp.coeFn_add f g,
      Lp.coeFn_add (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3)) (Complex.ofRealCLM.compLp g)]
      with x h1 h2 h3 h4 h5
    rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, Complex.ofReal_add]
  unfold hatL2
  rw [h, FourierTransform.fourier_add]

theorem hatL2_smul (c : ℝ) (f : L2Scalar) : hatL2 (c • f) = (c : ℂ) • hatL2 f := by
  have h : (Complex.ofRealCLM.compLp (c • f) : Lp ℂ 2 (volume : Measure Space3)) =
      (c : ℂ) • Complex.ofRealCLM.compLp f := by
    apply Lp.ext
    filter_upwards [ofReal_compLp_ae (c • f), ofReal_compLp_ae f, Lp.coeFn_smul c f,
      Lp.coeFn_smul (c : ℂ) (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3))]
      with x h1 h2 h3 h4
    rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
  unfold hatL2
  rw [h, FourierTransform.fourier_smul]

theorem inner_hatL2 (f g : L2Scalar) : inner ℂ (hatL2 f) (hatL2 g) = ((inner ℝ f g : ℝ) : ℂ) := by
  unfold hatL2
  rw [Lp.inner_fourier_eq, L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ofReal_compLp_ae f, ofReal_compLp_ae g] with x h1 h2
  rw [h1, h2]
  simp

theorem norm_hatL2 (f : L2Scalar) : ‖hatL2 f‖ = ‖f‖ := by
  have h := inner_hatL2 f f
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
  have h2 : ‖hatL2 f‖ ^ 2 = ‖f‖ ^ 2 := Complex.ofReal_injective (by simpa using h)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem FourierTools.hatL2_neg_eq (f : L2Scalar) : hatL2 (-f) = -hatL2 f := by
  have h := hatL2_smul (-1) f
  simpa using h

theorem FourierTools.hatL2_sub (f g : L2Scalar) : hatL2 (f - g) = hatL2 f - hatL2 g := by
  rw [sub_eq_add_neg, hatL2_add, hatL2_neg_eq, ← sub_eq_add_neg]

theorem hatL2_injective : Function.Injective hatL2 := by
  intro f g h
  have h1 : ‖f - g‖ = 0 := by rw [← norm_hatL2, hatL2_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h1)

theorem FourierTools.hatL2_zero : hatL2 0 = 0 := by
  have h := norm_hatL2 0
  rw [norm_zero] at h
  exact norm_eq_zero.mp h

/-! ### Duality with Schwartz functions -/

/-- The transform is symmetric for the bilinear pairing with Schwartz functions. -/
theorem FourierTools.integral_mul_fourier (G : Lp ℂ 2 (volume : Measure Space3)) (ψ : 𝓢(Space3, ℂ)) :
    ∫ ξ : Space3, ψ ξ * (𝓕 G : Lp ℂ 2 (volume : Measure Space3)) ξ = ∫ x : Space3, 𝓕 ψ x * G x := by
  have h := congrArg (fun T : TemperedDistribution Space3 ℂ => T ψ) (Lp.fourier_toTemperedDistribution_eq G)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  exact h.symm

theorem FourierTools.integral_mul_hatL2 (f : L2Scalar) (ψ : 𝓢(Space3, ℂ)) :
    ∫ ξ : Space3, ψ ξ * hatL2 f ξ = ∫ x : Space3, 𝓕 ψ x * (f x : ℂ) := by
  unfold hatL2
  rw [integral_mul_fourier]
  apply integral_congr_ae
  filter_upwards [ofReal_compLp_ae f] with x hx
  rw [hx]

/-- A Schwartz function times a square-integrable function is integrable. -/
theorem FourierTools.integrable_schwartz_mul {F : Space3 → ℂ} (hF : MemLp F 2 (volume : Measure Space3)) (ψ : 𝓢(Space3, ℂ)) :
    Integrable (fun ξ : Space3 => ψ ξ * F ξ) :=
  (ψ.memLp 2 volume).integrable_mul hF

/-- A locally integrable function is determined by its pairings with real tests. -/
theorem FourierTools.ae_eq_of_forall_schwartz {F G : Space3 → ℂ} (hF : LocallyIntegrable F (volume : Measure Space3))
    (hG : LocallyIntegrable G (volume : Measure Space3))
    (h : ∀ ψ : 𝓢(Space3, ℂ), (∀ x, conj (ψ x) = ψ x) → HasCompactSupport ψ →
      ∫ ξ : Space3, ψ ξ * F ξ = ∫ ξ : Space3, ψ ξ * G ξ) : F =ᵐ[volume] G := by
  apply ae_eq_of_integral_contDiff_smul_eq hF hG
  intro φ hφ hsupp
  have h1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hsupp.comp_left rfl
  have h2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  have h3 := h (h1.toSchwartzMap h2) (fun x => by simp) h1
  simpa using h3

theorem FourierTools.locallyIntegrable_hatL2 (f : L2Scalar) : LocallyIntegrable (hatL2 f) (volume : Measure Space3) :=
  (Lp.memLp (hatL2 f)).locallyIntegrable one_le_two

/-- The transform of `f` is found by testing. -/
theorem FourierTools.hatL2_ae_eq_of_forall (f : L2Scalar) {F : Space3 → ℂ}
    (hF : LocallyIntegrable F (volume : Measure Space3))
    (h : ∀ ψ : 𝓢(Space3, ℂ), (∀ x, conj (ψ x) = ψ x) → HasCompactSupport ψ →
      ∫ x : Space3, 𝓕 ψ x * (f x : ℂ) = ∫ ξ : Space3, ψ ξ * F ξ) : hatL2 f =ᵐ[volume] F :=
  ae_eq_of_forall_schwartz (locallyIntegrable_hatL2 f) hF fun ψ h1 h2 => by
    rw [integral_mul_hatL2, h ψ h1 h2]

/-- Dilate of a Schwartz function. -/
noncomputable def FourierTools.dilateS (c : ℝ) (hc : c ≠ 0) (ψ : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)) ψ

theorem FourierTools.dilateS_apply (c : ℝ) (hc : c ≠ 0) (ψ : 𝓢(Space3, ℂ)) (x : Space3) : dilateS c hc ψ x = ψ (c • x) := rfl

theorem FourierTools.finrank_space3 : Module.finrank ℝ Space3 = 3 := by simp

/-- Transform of a dilate of a Schwartz function. -/
theorem FourierTools.fourier_dilateS (c : ℝ) (hc : c ≠ 0) (ψ : 𝓢(Space3, ℂ)) (x : Space3) :
    𝓕 (dilateS c hc ψ) x = (|(c ^ 3)⁻¹| : ℝ) * 𝓕 ψ (c⁻¹ • x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have h := Measure.integral_comp_smul (volume : Measure Space3)
    (fun v : Space3 => Complex.exp (((-2 * Real.pi * inner ℝ v (c⁻¹ • x) : ℝ) : ℂ) * Complex.I) • ψ v) c
  rw [finrank_space3, Complex.real_smul] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with v
  rw [dilateS_apply, real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hc]

/-- The transform of a real Schwartz function is Hermitian. -/
theorem FourierTools.fourier_conj_of_real (ψ : 𝓢(Space3, ℂ)) (hψ : ∀ x, conj (ψ x) = ψ x) (x : Space3) :
    conj (𝓕 ψ x) = 𝓕 ψ (-x) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul, smul_eq_mul, map_mul, hψ, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    inner_neg_right]
  congr 2
  push_cast
  ring

theorem FourierTools.memLp_comp_neg {F : Space3 → ℂ} (hF : MemLp F 2 (volume : Measure Space3)) :
    MemLp (fun ξ : Space3 => F (-ξ)) 2 (volume : Measure Space3) :=
  hF.comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem FourierTools.ae_neg {p : Space3 → Prop} (h : ∀ᵐ ξ : Space3, p ξ) : ∀ᵐ ξ : Space3, p (-ξ) :=
  (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae h

theorem FourierTools.memLp_conj {F : Space3 → ℂ} (hF : MemLp F 2 (volume : Measure Space3)) :
    MemLp (fun ξ : Space3 => conj (F ξ)) 2 (volume : Measure Space3) := hF.star

/-- The transform of a real function is Hermitian. -/
theorem hatL2_neg (f : L2Scalar) : ∀ᵐ ξ : Space3, hatL2 f (-ξ) = conj (hatL2 f ξ) := by
  have hmem : MemLp (fun ξ : Space3 => conj (hatL2 f (-ξ))) 2 (volume : Measure Space3) :=
    memLp_conj (memLp_comp_neg (Lp.memLp (hatL2 f)))
  have h : hatL2 f =ᵐ[volume] fun ξ : Space3 => conj (hatL2 f (-ξ)) := by
    refine hatL2_ae_eq_of_forall f (hmem.locallyIntegrable one_le_two) fun ψ hψ _ => ?_
    have hc : (-1 : ℝ) ≠ 0 := by norm_num
    have h1 : ∫ ξ : Space3, ψ ξ * conj (hatL2 f (-ξ)) = conj (∫ ξ : Space3, ψ ξ * hatL2 f (-ξ)) := by
      rw [← integral_conj]
      simp only [map_mul, hψ]
    have h2 : ∫ ξ : Space3, ψ ξ * hatL2 f (-ξ) = ∫ ξ : Space3, dilateS (-1) hc ψ ξ * hatL2 f ξ := by
      rw [← integral_neg_eq_self]
      simp [dilateS_apply]
    rw [h1, h2, integral_mul_hatL2, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_mul, Complex.conj_ofReal, fourier_dilateS, map_mul, Complex.conj_ofReal, fourier_conj_of_real ψ hψ]
    norm_num
  filter_upwards [h] with ξ hξ
  rw [hξ, Complex.conj_conj]
/-- Every Hermitian square-integrable function is the transform of a real function. -/
theorem exists_hatL2_eq (F : Space3 → ℂ) (hF : MemLp F 2 (volume : Measure Space3))
    (hherm : ∀ᵐ ξ : Space3, F (-ξ) = conj (F ξ)) : ∃ f : L2Scalar, hatL2 f =ᵐ[volume] F := by
  let G : Lp ℂ 2 (volume : Measure Space3) := 𝓕⁻ (hF.toLp F)
  have hG : 𝓕 G = hF.toLp F := FourierTransform.fourier_fourierInv_eq _
  have hFG : (𝓕 G : Lp ℂ 2 (volume : Measure Space3)) =ᵐ[volume] F := by rw [hG]; exact hF.coeFn_toLp
  let f : L2Scalar := Complex.reCLM.compLp G
  have hf : f =ᵐ[volume] fun x => (G x).re := Complex.reCLM.coeFn_compLp G
  refine ⟨f, hatL2_ae_eq_of_forall f (hF.locallyIntegrable one_le_two) fun ψ hψ _ => ?_⟩
  have h1 : ∫ x : Space3, 𝓕 ψ x * G x = ∫ ξ : Space3, ψ ξ * F ξ := by
    rw [← integral_mul_fourier]
    apply integral_congr_ae
    filter_upwards [hFG] with ξ hξ
    rw [hξ]
  have h2 : ∫ x : Space3, 𝓕 ψ x * conj (G x) = ∫ ξ : Space3, ψ ξ * F ξ := by
    have hc : (-1 : ℝ) ≠ 0 := by norm_num
    have h3 : ∫ x : Space3, 𝓕 ψ x * conj (G x) = conj (∫ x : Space3, 𝓕 (dilateS (-1) hc ψ) x * G x) := by
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards with x
      rw [map_mul, fourier_dilateS, map_mul, Complex.conj_ofReal, fourier_conj_of_real ψ hψ]
      norm_num
    rw [h3, ← integral_mul_fourier, ← integral_conj, ← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards [ae_neg hFG, hherm] with ξ h4 h5
    rw [map_mul, h4, h5, Complex.conj_conj, dilateS_apply, hψ]
    simp
  have hi1 : Integrable (fun x : Space3 => 𝓕 ψ x * G x) := integrable_schwartz_mul (Lp.memLp G) (𝓕 ψ)
  have hi2 : Integrable (fun x : Space3 => 𝓕 ψ x * conj (G x)) :=
    integrable_schwartz_mul (memLp_conj (Lp.memLp G)) (𝓕 ψ)
  have h6 : ∫ x : Space3, 𝓕 ψ x * (f x : ℂ) =
      ∫ x : Space3, (1 / 2 : ℂ) * (𝓕 ψ x * G x + 𝓕 ψ x * conj (G x)) := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx, Complex.re_eq_add_conj]
    ring
  rw [h6, integral_const_mul, integral_add hi1 hi2, h1, h2]
  ring

theorem FourierTools.symbol_nonneg {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) : 0 ≤ B :=
  (norm_nonneg _).trans (hm.bound 0)

theorem FourierTools.symbol_conj {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) : IsSymbol (fun ξ => conj (m ξ)) B where
  measurable := Complex.continuous_conj.measurable.comp hm.measurable
  bound ξ := by rw [RCLike.norm_conj]; exact hm.bound ξ
  herm ξ := by rw [hm.herm]

theorem FourierTools.symbol_mul {m n : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hn : IsSymbol n B') :
    IsSymbol (fun ξ => m ξ * n ξ) (B * B') where
  measurable := hm.measurable.mul hn.measurable
  bound ξ := by
    rw [norm_mul]
    exact mul_le_mul (hm.bound ξ) (hn.bound ξ) (norm_nonneg _) (symbol_nonneg hm)
  herm ξ := by rw [hm.herm, hn.herm, map_mul]

theorem FourierTools.symbol_add {m n : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hn : IsSymbol n B') :
    IsSymbol (fun ξ => m ξ + n ξ) (B + B') where
  measurable := hm.measurable.add hn.measurable
  bound ξ := (norm_add_le _ _).trans (add_le_add (hm.bound ξ) (hn.bound ξ))
  herm ξ := by rw [hm.herm, hn.herm, map_add]

theorem FourierTools.isSymbol_one : IsSymbol (fun _ => 1) 1 where
  measurable := measurable_const
  bound _ := by simp
  herm _ := by simp

/-- Multiplication by a symbol keeps square integrability. -/
theorem FourierTools.symbol_memLp_mul {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) {F : Space3 → ℂ}
    (hF : MemLp F 2 (volume : Measure Space3)) : MemLp (fun ξ => m ξ * F ξ) 2 (volume : Measure Space3) :=
  hF.of_le_mul (hm.measurable.aestronglyMeasurable.mul hF.aestronglyMeasurable) (c := B) (ae_of_all _ fun ξ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm.bound ξ) (norm_nonneg _))

/-- Two real functions with the same transform almost everywhere are equal. -/
theorem FourierTools.eq_of_hatL2_ae {f g : L2Scalar} (h : hatL2 f =ᵐ[volume] hatL2 g) : f = g :=
  hatL2_injective (Lp.ext h)

theorem FourierTools.hatL2_add_ae (f g : L2Scalar) : hatL2 (f + g) =ᵐ[volume] fun ξ => hatL2 f ξ + hatL2 g ξ := by
  rw [hatL2_add]
  exact Lp.coeFn_add _ _

theorem FourierTools.hatL2_sub_ae (f g : L2Scalar) : hatL2 (f - g) =ᵐ[volume] fun ξ => hatL2 f ξ - hatL2 g ξ := by
  rw [hatL2_sub]
  exact Lp.coeFn_sub _ _

theorem FourierTools.hatL2_smul_ae (c : ℝ) (f : L2Scalar) : hatL2 (c • f) =ᵐ[volume] fun ξ => (c : ℂ) * hatL2 f ξ := by
  rw [hatL2_smul]
  exact Lp.coeFn_smul _ _

theorem FourierTools.hatL2_zero_ae : hatL2 0 =ᵐ[volume] fun _ => 0 := by
  rw [hatL2_zero]
  exact Lp.coeFn_zero _ _ _

theorem FourierTools.hatL2_sum_ae {ι : Type*} (s : Finset ι) (f : ι → L2Scalar) :
    hatL2 (∑ i ∈ s, f i) =ᵐ[volume] fun ξ => ∑ i ∈ s, hatL2 (f i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hatL2_zero_ae
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [hatL2_add_ae (f a) (∑ i ∈ s, f i), ih] with ξ h1 h2
    rw [h1, h2, Finset.sum_insert ha]

/-- A pointwise bound of transforms gives a bound of the norms. -/
theorem FourierTools.norm_le_of_hatL2_ae {f g : L2Scalar} {B : ℝ}
    (h : ∀ᵐ ξ : Space3, ‖hatL2 g ξ‖ ≤ B * ‖hatL2 f ξ‖) : ‖g‖ ≤ B * ‖f‖ := by
  rw [← norm_hatL2 f, ← norm_hatL2 g]
  exact Lp.norm_le_mul_norm_of_ae_le_mul h

theorem FourierTools.exists_mult_apply {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) (f : L2Scalar) :
    ∃ g : L2Scalar, hatL2 g =ᵐ[volume] fun ξ => m ξ * hatL2 f ξ := by
  apply exists_hatL2_eq _ (symbol_memLp_mul hm (Lp.memLp (hatL2 f)))
  filter_upwards [hatL2_neg f] with ξ hξ
  rw [hm.herm, hξ, map_mul]

/-- The bounded real operator with symbol `m`. -/
theorem exists_multiplier {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) :
    ∃ A : L2Scalar →L[ℝ] L2Scalar, ‖A‖ ≤ B ∧ ∀ f : L2Scalar, hatL2 (A f) =ᵐ[volume] fun ξ => m ξ * hatL2 f ξ := by
  choose T hT using exists_mult_apply hm
  let L : L2Scalar →ₗ[ℝ] L2Scalar :=
    { toFun := T
      map_add' := fun f g => eq_of_hatL2_ae (by
        filter_upwards [hT (f + g), hT f, hT g, hatL2_add_ae f g, hatL2_add_ae (T f) (T g)] with ξ h1 h2 h3 h4 h5
        rw [h1, h5, h2, h3, h4, mul_add])
      map_smul' := fun c f => eq_of_hatL2_ae (by
        filter_upwards [hT (c • f), hT f, hatL2_smul_ae c f, hatL2_smul_ae c (T f)] with ξ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, h2, h3, mul_left_comm]) }
  have hL : ∀ f, ‖L f‖ ≤ B * ‖f‖ := fun f => norm_le_of_hatL2_ae (by
    filter_upwards [hT f] with ξ hξ
    change ‖hatL2 (T f) ξ‖ ≤ _
    rw [hξ, norm_mul]
    exact mul_le_mul_of_nonneg_right (hm.bound ξ) (norm_nonneg _))
  exact ⟨L.mkContinuous B hL, L.mkContinuous_norm_le (symbol_nonneg hm) hL, hT⟩

open Classical in
/-- The Fourier multiplier with symbol `m`, and zero if `m` is not a symbol. -/
noncomputable def mult (m : Space3 → ℂ) : L2Scalar →L[ℝ] L2Scalar :=
  if h : ∃ B : ℝ, IsSymbol m B then (exists_multiplier h.choose_spec).choose else 0

theorem hatL2_mult {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) (f : L2Scalar) :
    hatL2 (mult m f) =ᵐ[volume] fun ξ => m ξ * hatL2 f ξ := by
  have h : ∃ B : ℝ, IsSymbol m B := ⟨B, hm⟩
  have h1 : mult m = (exists_multiplier h.choose_spec).choose := dite_eq_left h
  rw [h1]
  exact (exists_multiplier h.choose_spec).choose_spec.2 f

/-- `mult m f` is the only function whose transform is `m` times that of `f`. -/
theorem FourierTools.mult_eq_of_ae {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) {f g : L2Scalar}
    (h : hatL2 g =ᵐ[volume] fun ξ => m ξ * hatL2 f ξ) : mult m f = g :=
  eq_of_hatL2_ae ((hatL2_mult hm f).trans h.symm)

theorem FourierTools.norm_mult_apply_le {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) (f : L2Scalar) :
    ‖mult m f‖ ≤ B * ‖f‖ :=
  norm_le_of_hatL2_ae (by
    filter_upwards [hatL2_mult hm f] with ξ hξ
    rw [hξ, norm_mul]
    exact mul_le_mul_of_nonneg_right (hm.bound ξ) (norm_nonneg _))

theorem norm_mult_le {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) : ‖mult m‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ (symbol_nonneg hm) (norm_mult_apply_le hm)

theorem mult_mul {m n : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hn : IsSymbol n B') :
    mult (fun ξ => m ξ * n ξ) = (mult m).comp (mult n) := by
  apply ContinuousLinearMap.ext
  intro f
  apply mult_eq_of_ae (symbol_mul hm hn)
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [hatL2_mult hm (mult n f), hatL2_mult hn f] with ξ h1 h2
  rw [h1, h2, mul_assoc]

theorem mult_add {m n : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hn : IsSymbol n B') :
    mult (fun ξ => m ξ + n ξ) = mult m + mult n := by
  apply ContinuousLinearMap.ext
  intro f
  apply mult_eq_of_ae (symbol_add hm hn)
  rw [_root_.add_apply]
  filter_upwards [hatL2_mult hm f, hatL2_mult hn f, hatL2_add_ae (mult m f) (mult n f)] with ξ h1 h2 h3
  rw [h3, h1, h2, add_mul]

theorem mult_one : mult (fun _ => 1) = ContinuousLinearMap.id ℝ L2Scalar := by
  apply ContinuousLinearMap.ext
  intro f
  apply mult_eq_of_ae isSymbol_one
  filter_upwards with ξ
  rw [ContinuousLinearMap.id_apply, one_mul]

theorem inner_mult {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) (f g : L2Scalar) :
    inner ℝ (mult m f) g = inner ℝ f (mult (fun ξ => conj (m ξ)) g) := by
  apply Complex.ofReal_injective
  rw [← inner_hatL2, ← inner_hatL2, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hatL2_mult hm f, hatL2_mult (symbol_conj hm) g] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  ring

/-- The square of the norm as an integral of the transform. -/
theorem FourierTools.norm_sq_eq_integral_hatL2 (f : L2Scalar) : ‖f‖ ^ 2 = ∫ ξ : Space3, ‖hatL2 f ξ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← real_inner_self_eq_norm_sq, ← inner_hatL2, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [inner_self_eq_norm_sq_to_K]
  simp

theorem FourierTools.integrable_norm_sq_hatL2 (f : L2Scalar) : Integrable (fun ξ : Space3 => ‖hatL2 f ξ‖ ^ 2) :=
  (Lp.memLp (hatL2 f)).integrable_norm_pow two_ne_zero

/-- Bounded pointwise convergence of symbols gives strong convergence of the operators. -/
theorem tendsto_mult {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {m : ι → Space3 → ℂ} {m₀ : Space3 → ℂ} {B : ℝ}
    (hm : ∀ᶠ j in l, IsSymbol (m j) B) (hm₀ : IsSymbol m₀ B)
    (hlim : ∀ᵐ ξ : Space3, Tendsto (fun j => m j ξ) l (𝓝 (m₀ ξ))) (f : L2Scalar) :
    Tendsto (fun j => mult (m j) f) l (𝓝 (mult m₀ f)) := by
  have hF : Tendsto (fun j => ∫ ξ : Space3, ‖(m j ξ - m₀ ξ) * hatL2 f ξ‖ ^ 2) l (𝓝 (∫ _ξ : Space3, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => (B + B) ^ 2 * ‖hatL2 f ξ‖ ^ 2) ?_ ?_
      ((integrable_norm_sq_hatL2 f).const_mul _) ?_
    · filter_upwards [hm] with j hj
      exact (((hj.measurable.sub hm₀.measurable).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (hatL2 f))).norm.pow 2)
    · filter_upwards [hm] with j hj
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
      have h1 : ‖m j ξ - m₀ ξ‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hj.bound ξ) (hm₀.bound ξ))
      gcongr
    · filter_upwards [hlim] with ξ hξ
      have h1 : Tendsto (fun j => ‖(m j ξ - m₀ ξ) * hatL2 f ξ‖ ^ 2) l (𝓝 (‖(m₀ ξ - m₀ ξ) * hatL2 f ξ‖ ^ 2)) :=
        (((hξ.sub_const _).mul_const _).norm).pow 2
      simpa using h1
  rw [integral_zero] at hF
  have h2 : Tendsto (fun j => ‖mult (m j) f - mult m₀ f‖ ^ 2) l (𝓝 0) := by
    refine hF.congr' ?_
    filter_upwards [hm] with j hj
    rw [norm_sq_eq_integral_hatL2]
    apply integral_congr_ae
    filter_upwards [hatL2_sub_ae (mult (m j) f) (mult m₀ f), hatL2_mult hj f, hatL2_mult hm₀ f] with ξ h1 h3 h4
    rw [h1, h3, h4, sub_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := h2.sqrt
  simpa using h3

/-! ## Components of a vector field -/
/-- The `i`-th component of a square-integrable vector field. -/
noncomputable def compL2 (i : Fin 3) : L2Field →L[ℝ] L2Scalar :=
  (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).compLpL 2 volume
theorem compL2_ae (i : Fin 3) (u : L2Field) : compL2 i u =ᵐ[volume] fun x => u x i :=
  (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).coeFn_compLpL u
/-- A vector field is determined by its components. -/
theorem FourierTools.ext_compL2 {u v : L2Field} (h : ∀ i, compL2 i u = compL2 i v) : u = v := by
  apply Lp.ext
  have h1 : ∀ᵐ x : Space3, ∀ i, u x i = v x i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [compL2_ae i u, compL2_ae i v] with x h2 h3
    rw [← h2, ← h3, h i]
  filter_upwards [h1] with x hx
  exact PiLp.ext hx
/-- The vector field with given components. -/
theorem exists_ofComp (f : Fin 3 → L2Scalar) : ∃ u : L2Field, ∀ i, compL2 i u = f i := by
  have hmem : MemLp (fun x : Space3 => (WithLp.toLp 2 fun i => f i x : Space3)) 2 (volume : Measure Space3) :=
    MemLp.of_eval_piLp fun i => Lp.memLp (f i)
  refine ⟨hmem.toLp _, fun i => Lp.ext ?_⟩
  filter_upwards [compL2_ae i (hmem.toLp _), hmem.coeFn_toLp] with x h1 h2
  rw [h1, h2]
noncomputable def ofComp (f : Fin 3 → L2Scalar) : L2Field := (exists_ofComp f).choose
theorem compL2_ofComp (f : Fin 3 → L2Scalar) (i : Fin 3) : compL2 i (ofComp f) = f i :=
  (exists_ofComp f).choose_spec i
theorem ofComp_compL2 (u : L2Field) : ofComp (fun i => compL2 i u) = u :=
  ext_compL2 fun i => compL2_ofComp _ i
theorem inner_eq_sum_compL2 (u v : L2Field) : inner ℝ u v = ∑ i, inner ℝ (compL2 i u) (compL2 i v) := by
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ fun i _ => L2.integrable_inner (compL2 i u) (compL2 i v)]
  apply integral_congr_ae
  have h1 : ∀ᵐ x : Space3, ∀ i, compL2 i u x = u x i := ae_all_iff.mpr fun i => compL2_ae i u
  have h2 : ∀ᵐ x : Space3, ∀ i, compL2 i v x = v x i := ae_all_iff.mpr fun i => compL2_ae i v
  filter_upwards [h1, h2] with x h3 h4
  simp only [PiLp.inner_apply, h3, h4]
theorem norm_sq_eq_sum_compL2 (u : L2Field) : ‖u‖ ^ 2 = ∑ i, ‖compL2 i u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_eq_sum_compL2 u u

/-! ## Derivatives, divergence and dilations -/
/-- The symbol `2 π i ξ_k` of `∂_k`. -/
noncomputable def derivSym (k : Fin 3) (ξ : Space3) : ℂ := 2 * Real.pi * Complex.I * (ξ k : ℂ)
theorem FourierTools.measurable_coord (i : Fin 3) : Measurable fun ξ : Space3 => ξ i :=
  (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).continuous.measurable

theorem FourierTools.measurable_derivSym (k : Fin 3) : Measurable (derivSym k) := by
  unfold derivSym
  exact (Complex.measurable_ofReal.comp (measurable_coord k)).const_mul _

theorem FourierTools.derivSym_neg (k : Fin 3) (ξ : Space3) : derivSym k (-ξ) = conj (derivSym k ξ) := by
  unfold derivSym
  rw [PiLp.neg_apply, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofNat]
  push_cast
  ring

theorem FourierTools.norm_derivSym (k : Fin 3) (ξ : Space3) : ‖derivSym k ξ‖ = 2 * Real.pi * |ξ k| := by
  unfold derivSym
  simp [abs_of_pos Real.pi_pos]

theorem FourierTools.continuous_derivSym (k : Fin 3) : Continuous (derivSym k) := by
  unfold derivSym
  exact continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj k : Space3 →L[ℝ] ℝ).continuous)

theorem FourierTools.inner_basis3 (k : Fin 3) (ξ : Space3) : inner ℝ ξ (basis3 k) = ξ k := by
  unfold basis3
  rw [EuclideanSpace.inner_single_right]
  simp

/-- The symbol of `∂_k` times a Schwartz function. -/
noncomputable def FourierTools.derivSymS (k : Fin 3) (θ : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (basis3 k)) θ

theorem FourierTools.derivSymS_apply (k : Fin 3) (θ : 𝓢(Space3, ℂ)) (ξ : Space3) :
    derivSymS k θ ξ = derivSym k ξ * θ ξ := by
  have h : (inner ℝ · (basis3 k) : Space3 → ℝ).HasTemperateGrowth := by fun_prop
  unfold derivSymS derivSym
  rw [_root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply h, inner_basis3, Complex.real_smul, smul_eq_mul]
  ring

/-! ### Pairing with derivatives of Schwartz functions -/

open scoped LineDeriv in
theorem FourierTools.fderiv_fourier_apply (θ : 𝓢(Space3, ℂ)) (k : Fin 3) (x : Space3) :
    fderiv ℝ (𝓕 θ : 𝓢(Space3, ℂ)) x (basis3 k) = -(𝓕 (derivSymS k θ) : 𝓢(Space3, ℂ)) x := by
  have h := congrArg (fun F : 𝓢(Space3, ℂ) => F x) (SchwartzMap.lineDerivOp_fourier_eq θ (basis3 k))
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h
  rw [h, neg_smul, FourierTransform.fourier_neg]
  rfl

/-- The transform turns `-∂_k` on Schwartz functions into the symbol of `∂_k`. -/
theorem FourierTools.integral_fderiv_fourier_mul (f : L2Scalar) (θ : 𝓢(Space3, ℂ)) (k : Fin 3) :
    ∫ x : Space3, fderiv ℝ (𝓕 θ : 𝓢(Space3, ℂ)) x (basis3 k) * (f x : ℂ) =
      -∫ ξ : Space3, θ ξ * (derivSym k ξ * hatL2 f ξ) := by
  simp only [fderiv_fourier_apply, neg_mul]
  rw [integral_neg, ← integral_mul_hatL2]
  congr 2
  funext ξ
  rw [derivSymS_apply]
  ring

theorem FourierTools.integrable_mul_ofReal {ψ : Space3 → ℂ} (hψ : MemLp ψ 2 (volume : Measure Space3)) (f : L2Scalar) :
    Integrable (fun x : Space3 => ψ x * (f x : ℂ)) :=
  hψ.integrable_mul (Lp.memLp f).ofReal

theorem FourierTools.memLp_fderiv_of_compact {ψ : Space3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (i : Fin 3) :
    MemLp (fun x : Space3 => fderiv ℝ ψ x (basis3 i)) 2 (volume : Measure Space3) :=
  ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hs.fderiv_apply ℝ (basis3 i))

theorem FourierTools.memLp_fderiv_schwartz (ψ : 𝓢(Space3, ℂ)) (i : Fin 3) :
    MemLp (fun x : Space3 => fderiv ℝ ψ x (basis3 i)) 2 (volume : Measure Space3) :=
  (SchwartzMap.evalCLM ℝ Space3 ℂ (basis3 i) (SchwartzMap.fderivCLM ℝ Space3 ℂ ψ)).memLp 2 volume

/-- `h` is the weak divergence of `f`, tested with real tests. -/
def FourierTools.IsWeakDivergence (h : L2Scalar) (f : Fin 3 → L2Scalar) : Prop :=
  ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
    ∫ x : Space3, h x * φ x = -∑ i, ∫ x : Space3, f i x * partialDerivScalar i φ x

theorem FourierTools.clm_mul_ofReal (L : ℂ →L[ℝ] ℝ) (z : ℂ) (r : ℝ) : L (z * r) = r * L z := by
  rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul]

theorem FourierTools.IsWeakDivergence.clm_compact {h : L2Scalar} {f : Fin 3 → L2Scalar} (H : IsWeakDivergence h f)
    (L : ℂ →L[ℝ] ℝ) {ψ : Space3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    L (∫ x : Space3, ψ x * (h x : ℂ)) = L (-∑ i, ∫ x : Space3, fderiv ℝ ψ x (basis3 i) * (f i x : ℂ)) := by
  have h1 : IsSmoothCompactScalar fun x => L (ψ x) := ⟨L.contDiff.comp hψ, hs.comp_left (map_zero L)⟩
  have h2 : ∀ i x, partialDerivScalar i (fun x => L (ψ x)) x = L (fderiv ℝ ψ x (basis3 i)) := fun i x => by
    have h3 := (L.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg (fun T : Space3 →L[ℝ] ℝ => T (basis3 i)) h3
  have h4 := H _ h1
  simp only [h2, ← clm_mul_ofReal] at h4
  rw [L.integral_comp_comm (integrable_mul_ofReal (hψ.continuous.memLp_of_hasCompactSupport hs) h)] at h4
  rw [h4, map_neg, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    L.integral_comp_comm (integrable_mul_ofReal (memLp_fderiv_of_compact hψ hs i) (f i))

theorem FourierTools.IsWeakDivergence.compact {h : L2Scalar} {f : Fin 3 → L2Scalar} (H : IsWeakDivergence h f)
    {ψ : Space3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∫ x : Space3, ψ x * (h x : ℂ) = -∑ i, ∫ x : Space3, fderiv ℝ ψ x (basis3 i) * (f i x : ℂ) :=
  Complex.ext (H.clm_compact Complex.reCLM hψ hs) (H.clm_compact Complex.imCLM hψ hs)

/-- Dominated convergence for pairings with a square-integrable function. -/
theorem FourierTools.tendsto_integral_mul_ofReal {α : ℕ → Space3 → ℂ} {α₀ : Space3 → ℂ} {β : Space3 → ℝ} (f : L2Scalar)
    (hα : ∀ n, Continuous (α n)) (hβ : MemLp β 2 (volume : Measure Space3)) (hb : ∀ n x, ‖α n x‖ ≤ β x)
    (hlim : ∀ x, Tendsto (fun n => α n x) atTop (𝓝 (α₀ x))) :
    Tendsto (fun n => ∫ x : Space3, α n x * (f x : ℂ)) atTop (𝓝 (∫ x : Space3, α₀ x * (f x : ℂ))) := by
  refine tendsto_integral_of_dominated_convergence (fun x => β x * ‖f x‖) (fun n => ?_)
    (hβ.integrable_mul (Lp.memLp f).norm) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (hα n).aestronglyMeasurable.mul (Lp.memLp f).ofReal.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
  · exact (hlim x).mul_const _

/-- A smooth cutoff that is one near the origin. -/
theorem FourierTools.exists_cutoff :
    ∃ χ : Space3 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, |χ x| ≤ 1) ∧ χ 0 = 1 := by
  let b : ContDiffBump (0 : Space3) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun x => abs_le.mpr ⟨by linarith [b.nonneg (x := x)], b.le_one⟩,
    b.one_of_mem_closedBall (by simp [b])⟩

theorem FourierTools.fderiv_cutoff_mul {χ : Space3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (ψ : 𝓢(Space3, ℂ)) (c : ℝ) (x v : Space3) :
    fderiv ℝ (fun y : Space3 => (χ (c • y) : ℂ) * ψ y) x v =
      (χ (c • x) : ℂ) * fderiv ℝ ψ x v + ((c * fderiv ℝ χ (c • x) v : ℝ) : ℂ) * ψ x := by
  have h1 : HasFDerivAt (fun y : Space3 => c • y) (c • ContinuousLinearMap.id ℝ Space3) x :=
    (hasFDerivAt_id x).const_smul c
  have h2 : HasFDerivAt χ (fderiv ℝ χ (c • x)) (c • x) := (hχ.differentiable (by simp) _).hasFDerivAt
  have h3 := (Complex.ofRealCLM.hasFDerivAt.comp x (h2.comp x h1)).mul (ψ.differentiableAt (x := x)).hasFDerivAt
  have h4 := congrArg (fun T : Space3 →L[ℝ] ℂ => T v) h3.fderiv
  refine h4.trans ?_
  simp [mul_comm]

/-- The weak identity extends from tests to Schwartz functions. -/
theorem FourierTools.IsWeakDivergence.schwartz {h : L2Scalar} {f : Fin 3 → L2Scalar} (H : IsWeakDivergence h f)
    (ψ : 𝓢(Space3, ℂ)) :
    ∫ x : Space3, ψ x * (h x : ℂ) = -∑ i, ∫ x : Space3, fderiv ℝ ψ x (basis3 i) * (f i x : ℂ) := by
  obtain ⟨χ, hχ, hχs, hχb, hχ0⟩ := exists_cutoff
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcx : ∀ x : Space3, Tendsto (fun n => c n • x) atTop (𝓝 0) := fun x => by
    simpa using hc.smul_const x
  have hχx : ∀ x : Space3, Tendsto (fun n => (χ (c n • x) : ℂ)) atTop (𝓝 1) := fun x => by
    have h1 := (hχ.continuous.tendsto 0).comp (hcx x)
    rw [hχ0] at h1
    have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
    rw [Complex.ofReal_one] at h2
    exact h2
  have hψc : ∀ i, Continuous fun x : Space3 => fderiv ℝ ψ x (basis3 i) := fun i =>
    (ψ.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχc : ∀ i, Continuous fun x : Space3 => fderiv ℝ χ x (basis3 i) := fun i =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  let Ψ : ℕ → Space3 → ℂ := fun n x => (χ (c n • x) : ℂ) * ψ x
  have hΨ : ∀ n, ContDiff ℝ ∞ (Ψ n) := fun n =>
    (Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_const_smul (c n)))).mul ψ.smooth'
  have hΨs : ∀ n, HasCompactSupport (Ψ n) := fun n => by
    have h1 : HasCompactSupport fun x : Space3 => χ (c n • x) := hχs.comp_smul (hc0 n).ne'
    exact (h1.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
  have hleft : Tendsto (fun n => ∫ x : Space3, Ψ n x * (h x : ℂ)) atTop (𝓝 (∫ x : Space3, ψ x * (h x : ℂ))) := by
    refine tendsto_integral_mul_ofReal h (fun n => (hΨ n).continuous) (ψ.memLp 2 volume).norm (fun n x => ?_)
      fun x => ?_
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb _)
    · simpa using (hχx x).mul_const (ψ x)
  have hright : ∀ i, Tendsto (fun n => ∫ x : Space3, fderiv ℝ (Ψ n) x (basis3 i) * (f i x : ℂ)) atTop
      (𝓝 (∫ x : Space3, fderiv ℝ ψ x (basis3 i) * (f i x : ℂ))) := by
    intro i
    obtain ⟨C, hC⟩ := (hχs.fderiv_apply ℝ (basis3 i)).exists_bound_of_continuous (hχc i)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hform : ∀ n x, fderiv ℝ (Ψ n) x (basis3 i) = (χ (c n • x) : ℂ) * fderiv ℝ ψ x (basis3 i) +
        ((c n * fderiv ℝ χ (c n • x) (basis3 i) : ℝ) : ℂ) * ψ x := fun n x => fderiv_cutoff_mul hχ ψ (c n) x _
    have hsmall : ∀ n x, ‖((c n * fderiv ℝ χ (c n • x) (basis3 i) : ℝ) : ℂ)‖ ≤ c n * C := fun n x => by
      rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (hc0 n).le]
      exact mul_le_mul_of_nonneg_left (hC _) (hc0 n).le
    refine tendsto_integral_mul_ofReal (f i)
      (β := fun x => ‖fderiv ℝ ψ x (basis3 i)‖ + C * ‖ψ x‖)
      (fun n => ((hΨ n).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((memLp_fderiv_schwartz ψ i).norm.add ((ψ.memLp 2 volume).norm.const_mul C)) (fun n x => ?_) fun x => ?_
    · rw [hform]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχb _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hsmall n x).trans (mul_le_of_le_one_left hC0 (hc1 n))) (norm_nonneg _)
    · simp only [hform]
      have h1 : Tendsto (fun n => ((c n * fderiv ℝ χ (c n • x) (basis3 i) : ℝ) : ℂ)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hsmall n x) (by simpa using hc.mul_const C)
      simpa using ((hχx x).mul_const (fderiv ℝ ψ x (basis3 i))).add (h1.mul_const (ψ x))
  have h5 : Tendsto (fun n => ∫ x : Space3, Ψ n x * (h x : ℂ)) atTop
      (𝓝 (-∑ i, ∫ x : Space3, fderiv ℝ ψ x (basis3 i) * (f i x : ℂ))) := by
    simp only [fun n => H.compact (hΨ n) (hΨs n)]
    exact (tendsto_finsetSum _ fun i _ => hright i).neg
  exact tendsto_nhds_unique hleft h5

theorem FourierTools.integrable_schwartz_mul_derivSym (f : L2Scalar) (θ : 𝓢(Space3, ℂ)) (k : Fin 3) :
    Integrable (fun ξ : Space3 => θ ξ * (derivSym k ξ * hatL2 f ξ)) := by
  refine (integrable_schwartz_mul (Lp.memLp (hatL2 f)) (derivSymS k θ)).congr (ae_of_all _ fun ξ => ?_)
  change derivSymS k θ ξ * hatL2 f ξ = _
  rw [derivSymS_apply]
  ring

theorem FourierTools.locallyIntegrable_derivSym_mul (f : L2Scalar) (k : Fin 3) :
    LocallyIntegrable (fun ξ : Space3 => derivSym k ξ * hatL2 f ξ) (volume : Measure Space3) :=
  (locallyIntegrable_hatL2 f).continuous_mul (continuous_derivSym k)

/-- The weak divergence on the side of the transform. -/
theorem FourierTools.isWeakDivergence_iff (h : L2Scalar) (f : Fin 3 → L2Scalar) :
    IsWeakDivergence h f ↔ hatL2 h =ᵐ[volume] fun ξ => ∑ i, derivSym i ξ * hatL2 (f i) ξ := by
  have key : ∀ θ : 𝓢(Space3, ℂ), -∑ i, ∫ x : Space3, fderiv ℝ (𝓕 θ : 𝓢(Space3, ℂ)) x (basis3 i) * (f i x : ℂ) =
      ∫ ξ : Space3, θ ξ * ∑ i, derivSym i ξ * hatL2 (f i) ξ := fun θ => by
    simp only [integral_fderiv_fourier_mul, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_schwartz_mul_derivSym (f i) θ i]
  constructor
  · intro H
    have hloc : LocallyIntegrable (fun ξ : Space3 => ∑ i, derivSym i ξ * hatL2 (f i) ξ) (volume : Measure Space3) :=
      locallyIntegrable_finsetSum _ fun i _ => locallyIntegrable_derivSym_mul (f i) i
    exact hatL2_ae_eq_of_forall h hloc fun θ _ _ => by rw [H.schwartz (𝓕 θ), key]
  · intro H φ hφ
    have h1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ.2.comp_left rfl
    have h2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ.1
    let Φ : 𝓢(Space3, ℂ) := h1.toSchwartzMap h2
    have h3 : 𝓕 (𝓕⁻ Φ) = Φ := FourierTransform.fourier_fourierInv_eq Φ
    have h4 := key (𝓕⁻ Φ)
    have h5 := integral_mul_hatL2 h (𝓕⁻ Φ)
    rw [h3] at h4 h5
    have h6 : ∫ ξ : Space3, 𝓕⁻ Φ ξ * hatL2 h ξ = ∫ ξ : Space3, 𝓕⁻ Φ ξ * ∑ i, derivSym i ξ * hatL2 (f i) ξ := by
      apply integral_congr_ae
      filter_upwards [H] with ξ hξ
      rw [hξ]
    have h7 : ∀ i x, fderiv ℝ Φ x (basis3 i) = (partialDerivScalar i φ x : ℂ) := fun i x => by
      have h8 := (Complex.ofRealCLM.hasFDerivAt.comp x (hφ.1.differentiable (by simp) x).hasFDerivAt).fderiv
      exact congrArg (fun T : Space3 →L[ℝ] ℂ => T (basis3 i)) h8
    rw [← h6, h5] at h4
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, Complex.ofReal_sum, ← integral_complex_ofReal]
    simp only [← integral_complex_ofReal, Complex.ofReal_mul]
    simp only [h7] at h4
    have h9 : ∀ x, Φ x = (φ x : ℂ) := fun x => rfl
    simp only [h9] at h4
    simp only [mul_comm (Complex.ofReal (h _)), mul_comm (Complex.ofReal (f _ _))]
    exact h4.symm

/-- `g` is the weak derivative `∂_k f` exactly if its transform is `2 π i ξ_k` times that of `f`. -/
theorem weakDeriv_iff (f g : L2Scalar) (k : Fin 3) :
    (∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ x : Space3, g x * φ x = -∫ x : Space3, f x * partialDerivScalar k φ x) ↔
      hatL2 g =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 f ξ := by
  have h0 : ∀ i, i ≠ k → (Pi.single k f : Fin 3 → L2Scalar) i = 0 := fun i hi => Pi.single_eq_of_ne hi _
  have h1 : (fun ξ => ∑ i, derivSym i ξ * hatL2 ((Pi.single k f : Fin 3 → L2Scalar) i) ξ) =ᵐ[volume]
      fun ξ => derivSym k ξ * hatL2 f ξ := by
    filter_upwards [hatL2_zero_ae] with ξ hξ
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [h0 i hi, hξ, mul_zero]) (by simp), Pi.single_eq_same]
  have h2 : ∀ φ : Space3 → ℝ, ∑ i, ∫ x : Space3, (Pi.single k f : Fin 3 → L2Scalar) i x * partialDerivScalar i φ x =
      ∫ x : Space3, f x * partialDerivScalar k φ x := fun φ => by
    rw [Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), Pi.single_eq_same]
    rw [h0 i hi]
    simp
  have h3 := isWeakDivergence_iff g (Pi.single k f)
  unfold IsWeakDivergence at h3
  simp only [h2] at h3
  exact h3.trans ⟨fun h => h.trans h1, fun h => h.trans h1.symm⟩
theorem exists_weakDeriv (f : L2Scalar) (k : Fin 3)
    (h : MemLp (fun ξ : Space3 => derivSym k ξ * hatL2 f ξ) 2 (volume : Measure Space3)) :
    ∃ g : L2Scalar, hatL2 g =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 f ξ := by
  apply exists_hatL2_eq _ h
  filter_upwards [hatL2_neg f] with ξ hξ
  rw [derivSym_neg, hξ, map_mul]

theorem FourierTools.partialDerivVec_apply {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η) (i j : Fin 3) (x : Space3) :
    partialDerivVec i η x j = partialDerivScalar i (fun y => η y j) x := by
  have h := ((EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x
    (hη.differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun T : Space3 →L[ℝ] ℝ => T (basis3 i)) h).symm

theorem FourierTools.test_coord {η : Space3 → Space3} (hη : IsSmoothCompactVec η) (j : Fin 3) :
    IsSmoothCompactScalar fun x => η x j :=
  ⟨(EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff.comp hη.1,
    hη.2.comp_left (g := fun v : Space3 => v j) rfl⟩

theorem FourierTools.test_smul_basis {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) (j : Fin 3) :
    IsSmoothCompactVec fun x => φ x • basis3 j :=
  ⟨hφ.1.smul contDiff_const, hφ.2.smul_right⟩

theorem FourierTools.test_memLp {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    MemLp φ 2 (volume : Measure Space3) := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

theorem FourierTools.test_memLp_partial {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) (i : Fin 3) :
    MemLp (partialDerivScalar i φ) 2 (volume : Measure Space3) :=
  ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hφ.2.fderiv_apply ℝ (basis3 i))

/-- The pairing of vector fields, component by component. -/
theorem FourierTools.integral_inner_eq_sum (v : L2Field) {η : Space3 → Space3}
    (hη : ∀ j, MemLp (fun x => η x j) 2 (volume : Measure Space3)) :
    ∫ x : Space3, inner ℝ (v x) (η x) = ∑ j, ∫ x : Space3, compL2 j v x * η x j := by
  have h0 : ∀ j ∈ Finset.univ, Integrable fun x : Space3 => compL2 j v x * η x j := fun j _ =>
    (Lp.memLp (compL2 j v)).integrable_mul (hη j)
  rw [← integral_finsetSum _ h0]
  apply integral_congr_ae
  have h1 : ∀ᵐ x : Space3, ∀ j, compL2 j v x = v x j := ae_all_iff.mpr fun j => compL2_ae j v
  filter_upwards [h1] with x hx
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hx]
  simp [mul_comm]

theorem FourierTools.integral_inner_smul_basis (v : L2Field) (φ : Space3 → ℝ) (j : Fin 3) :
    ∫ x : Space3, inner ℝ (v x) (φ x • basis3 j) = ∫ x : Space3, compL2 j v x * φ x := by
  apply integral_congr_ae
  filter_upwards [compL2_ae j v] with x hx
  rw [hx, real_inner_smul_right, inner_basis3, mul_comm]

theorem FourierTools.partialDerivVec_smul_basis {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) (x : Space3) :
    partialDerivVec i (fun y => φ y • basis3 j) x = partialDerivScalar i φ x • basis3 j := by
  have h := ((hφ.differentiable (by simp) x).hasFDerivAt.smul_const (basis3 j)).fderiv
  exact congrArg (fun T : Space3 →L[ℝ] Space3 => T (basis3 i)) h
/-- Weak derivatives of a square-integrable vector field, in the form used in `Defs/Unified.lean`. -/
theorem weakGrad_iff (u : L2Field) (g : Fin 3 → L2Field) :
    (∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (g i x) (η x) = -∫ x : Space3, inner ℝ (u x) (partialDerivVec i η x)) ↔
      ∀ i j : Fin 3, hatL2 (compL2 j (g i)) =ᵐ[volume] fun ξ => derivSym i ξ * hatL2 (compL2 j u) ξ := by
  simp only [← weakDeriv_iff]
  constructor
  · intro h i j φ hφ
    have h1 := h i _ (test_smul_basis hφ j)
    simpa only [partialDerivVec_smul_basis hφ.1, integral_inner_smul_basis] using h1
  · intro h i η hη
    have h1 : ∀ j, MemLp (fun x => partialDerivVec i η x j) 2 (volume : Measure Space3) := fun j => by
      simp only [partialDerivVec_apply hη.1]
      exact test_memLp_partial (test_coord hη j) i
    rw [integral_inner_eq_sum (g i) fun j => test_memLp (test_coord hη j), integral_inner_eq_sum u h1,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [partialDerivVec_apply hη.1]
    exact h i j _ (test_coord hη j)
theorem isWeaklyDivFree_iff (u : L2Field) :
    IsWeaklyDivFree u ↔ ∀ᵐ ξ : Space3, ∑ i : Fin 3, (ξ i : ℂ) * hatL2 (compL2 i u) ξ = 0 := by
  have h1 : IsWeaklyDivFree u ↔ IsWeakDivergence 0 fun i => compL2 i u := by
    unfold IsWeaklyDivFree IsWeakDivergence
    refine forall₂_congr fun φ hφ => ?_
    have h2 : ∫ x : Space3, (0 : L2Scalar) x * φ x = 0 := by simp
    have h3 := integral_inner_eq_sum u (η := gradScalar φ) fun j => test_memLp_partial hφ j
    rw [h2, h3, zero_eq_neg]
    rfl
  rw [h1, isWeakDivergence_iff]
  have h4 : ∀ ξ : Space3, ∑ i, derivSym i ξ * hatL2 (compL2 i u) ξ =
      (2 * Real.pi * Complex.I) * ∑ i : Fin 3, (ξ i : ℂ) * hatL2 (compL2 i u) ξ := fun ξ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold derivSym
    ring
  have h5 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  constructor
  · intro h
    filter_upwards [h, hatL2_zero_ae] with ξ h6 h7
    rw [h7, h4] at h6
    exact (mul_eq_zero.mp h6.symm).resolve_left h5
  · intro h
    filter_upwards [h, hatL2_zero_ae] with ξ h6 h7
    rw [h7, h4, h6, mul_zero]

/-- Square integrability is kept under dilations. -/
theorem FourierTools.memLp_comp_smul {F : Space3 → ℂ} (hF : MemLp F 2 (volume : Measure Space3)) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun ξ : Space3 => F (c • ξ)) 2 (volume : Measure Space3) := by
  have h1 : MemLp F 2 (Measure.map (fun ξ : Space3 => c • ξ) volume) := by
    rw [Measure.map_addHaar_smul volume hc]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff h1.aestronglyMeasurable (measurable_const_smul c).aemeasurable).mp h1

theorem FourierTools.integral_comp_smul_mul (c : ℝ) (hc : 0 < c) (F G : Space3 → ℂ) :
    ∫ x : Space3, F x * G (c • x) = ((c ^ 3)⁻¹ : ℝ) * ∫ x : Space3, F (c⁻¹ • x) * G x := by
  have h := Measure.integral_comp_smul (volume : Measure Space3) (fun y : Space3 => F (c⁻¹ • y) * G y) c
  rw [finrank_space3, abs_of_pos (by positivity), Complex.real_smul] at h
  rw [← h]
  simp only [inv_smul_smul₀ hc.ne']
/-- Transform of a dilate: `f(c x)` has the transform `c⁻³ f̂(ξ / c)`. -/
theorem hatL2_dilate (c : ℝ) (hc : 0 < c) (f g : L2Scalar) (hg : g =ᵐ[volume] fun x => f (c • x)) :
    hatL2 g =ᵐ[volume] fun ξ => ((c ^ 3)⁻¹ : ℝ) * hatL2 f (c⁻¹ • ξ) := by
  have hmem : MemLp (fun ξ : Space3 => (((c ^ 3)⁻¹ : ℝ) : ℂ) * hatL2 f (c⁻¹ • ξ)) 2 (volume : Measure Space3) :=
    (memLp_comp_smul (Lp.memLp (hatL2 f)) (inv_ne_zero hc.ne')).const_mul _
  refine hatL2_ae_eq_of_forall g (hmem.locallyIntegrable one_le_two) fun ψ _ _ => ?_
  have h1 : ∫ x : Space3, 𝓕 ψ x * (g x : ℂ) = ∫ x : Space3, 𝓕 ψ x * (f (c • x) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  have h2 : ∫ x : Space3, 𝓕 ψ x * (f (c • x) : ℂ) = ∫ x : Space3, 𝓕 (dilateS c hc.ne' ψ) x * (f x : ℂ) := by
    rw [integral_comp_smul_mul c hc (𝓕 ψ : 𝓢(Space3, ℂ)) fun x => (f x : ℂ), ← integral_const_mul]
    simp only [fourier_dilateS, abs_of_pos (inv_pos.mpr (pow_pos hc 3)), mul_assoc]
  have h3 := integral_comp_smul_mul c⁻¹ (inv_pos.mpr hc) ψ (hatL2 f)
  rw [h1, h2, ← integral_mul_hatL2]
  simp only [mul_left_comm _ (((c ^ 3)⁻¹ : ℝ) : ℂ)]
  rw [integral_const_mul, h3, inv_inv, ← mul_assoc, ← Complex.ofReal_mul]
  have h4 : (c ^ 3)⁻¹ * ((c⁻¹) ^ 3)⁻¹ = 1 := by field_simp
  rw [h4, Complex.ofReal_one, one_mul]
  rfl

/-! ## The symbols of the heat flow, the Leray projection and the pressure -/
/-- The symbol `exp (-4 π² t |ξ|²)` of `e^{tΔ}`. -/
noncomputable def heatSym (t : ℝ) (ξ : Space3) : ℂ := (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ)
/-- The symbol `δ_{ij} - ξ_i ξ_j / |ξ|²` of the Leray projection. -/
noncomputable def leraySym (i j : Fin 3) (ξ : Space3) : ℂ := ((if i = j then 1 else 0) - ξ i * ξ j / ‖ξ‖ ^ 2 : ℝ)
/-- The symbol `-ξ_i ξ_k / |ξ|²` of the double Riesz transform `R_i R_k`. -/
noncomputable def rieszSym (i k : Fin 3) (ξ : Space3) : ℂ := (-(ξ i * ξ k / ‖ξ‖ ^ 2) : ℝ)
theorem isSymbol_heatSym {t : ℝ} (ht : 0 ≤ t) : IsSymbol (heatSym t) 1 where
  measurable := by unfold heatSym; fun_prop
  bound ξ := by
    unfold heatSym
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  herm ξ := by
    unfold heatSym
    rw [Complex.conj_ofReal, norm_neg]

theorem FourierTools.abs_coord_mul_div_le (i k : Fin 3) (ξ : Space3) : |ξ i * ξ k / ‖ξ‖ ^ 2| ≤ 1 := by
  have h1 : |ξ i| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ i
  have h2 : |ξ k| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ k
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  apply div_le_one_of_le₀ _ (sq_nonneg _)
  rw [sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

theorem isSymbol_leraySym (i j : Fin 3) : IsSymbol (leraySym i j) 2 where
  measurable := by
    unfold leraySym
    exact Complex.measurable_ofReal.comp (measurable_const.sub
      (((measurable_coord i).mul (measurable_coord j)).div (measurable_norm.pow_const 2)))
  bound ξ := by
    unfold leraySym
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have h2 := abs_coord_mul_div_le i j ξ
    exact (abs_sub _ _).trans (by linarith)
  herm ξ := by
    unfold leraySym
    rw [Complex.conj_ofReal, norm_neg, PiLp.neg_apply, PiLp.neg_apply, neg_mul_neg]

theorem isSymbol_rieszSym (i k : Fin 3) : IsSymbol (rieszSym i k) 1 where
  measurable := by
    unfold rieszSym
    exact Complex.measurable_ofReal.comp
      (((measurable_coord i).mul (measurable_coord k)).div (measurable_norm.pow_const 2)).neg
  bound ξ := by
    unfold rieszSym
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact abs_coord_mul_div_le i k ξ
  herm ξ := by
    unfold rieszSym
    rw [Complex.conj_ofReal, norm_neg, PiLp.neg_apply, PiLp.neg_apply, neg_mul_neg]

/-- The elementary bound behind the smoothing estimate. -/
theorem FourierTools.mul_exp_neg_sq_le_one (s : ℝ) : s * Real.exp (-s ^ 2) ≤ 1 := by
  have h1 : s ≤ Real.exp (s ^ 2) := by nlinarith [Real.add_one_le_exp (s ^ 2), sq_nonneg (s - 1)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ h1 (Real.exp_nonneg _)
/-- `e^{tΔ} ∂_k` is bounded with norm at most `t^{-1/2}`. -/
theorem isSymbol_heat_deriv {t : ℝ} (ht : 0 < t) (k : Fin 3) :
    IsSymbol (fun ξ => heatSym t ξ * derivSym k ξ) (t ^ (-(1 / 2) : ℝ)) where
  measurable := (isSymbol_heatSym ht.le).measurable.mul (measurable_derivSym k)
  bound ξ := by
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h0 : t ^ (-(1 / 2) : ℝ) = (Real.sqrt t)⁻¹ := by rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
    have h1 : |ξ k| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ k
    have h2 := mul_exp_neg_sq_le_one (2 * Real.pi * Real.sqrt t * ‖ξ‖)
    have h3 : -(2 * Real.pi * Real.sqrt t * ‖ξ‖) ^ 2 = -(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.le]
      ring
    rw [h3] at h2
    rw [h0, norm_mul, norm_derivSym, heatSym, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      ← one_div, le_div_iff₀ hs]
    calc Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) * (2 * Real.pi * |ξ k|) * Real.sqrt t
        ≤ Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) * (2 * Real.pi * ‖ξ‖) * Real.sqrt t := by gcongr
      _ = 2 * Real.pi * Real.sqrt t * ‖ξ‖ * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by ring
      _ ≤ 1 := h2
  herm ξ := by rw [(isSymbol_heatSym ht.le).herm, derivSym_neg, map_mul]
/-- The double Riesz transform `∑ R_i R_k g_{ik}` on `L²`. -/
noncomputable def doubleRiesz (g : Fin 3 → Fin 3 → L2Scalar) : L2Scalar := ∑ i, ∑ k, mult (rieszSym i k) (g i k)

end NavierStokesPrevalence
