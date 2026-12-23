-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Brouwer's no-retraction theorem

The proof works directly in a finite-dimensional real normed space `E`, for an arbitrary norm.

1. For every compactly supported `C¹` map `F : E → E` and every ball `B` that contains its support,
   `∫_B det (1 + DF) = vol B`. For `t F` with `t` small this is the change of variables formula for the
   bijection `x ↦ x + t F x` of `B`. Both sides are polynomials in `t`, so Lagrange interpolation at small
   nodes gives the case `t = 1`.
2. Apply this to `F` and to `(id + k e) ∘ (id + F) - id`, for a scalar function `k` and a vector `e`. The
   result is `∫_B ∂ₑk (x + F x) det (1 + DF x) dx = 0`.
3. If `x + F x` avoids a neighbourhood of `0`, choose `k` with `∂ₑk` supported near `0`, where it is not
   seen, and far away, where `x + F x = x`. There `∂ₑk` has a sign. This is a contradiction. Hence
   `x ↦ x + F x` comes arbitrarily close to `0`.
4. A retraction `r` of the closed ball to the sphere, extended by the identity, has the form `x + F x`
   with `F` continuous and compactly supported, and it has norm at least `1` everywhere. A `C¹`
   approximation of `F` contradicts step 3.
-/

namespace Brouwer

/-! ## Determinants -/

section Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `t ↦ det (1 + t A)` is the evaluation of a polynomial of degree at most `dim E`. -/
lemma exists_polynomial_det (A : E →L[ℝ] E) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ Module.finrank ℝ E ∧ ∀ t : ℝ, (1 + t • A).det = p.eval t := by
  classical
  let b := Module.finBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C +
    (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ).map Polynomial.C), ?_, ?_⟩
  · simpa using Polynomial.natDegree_det_X_add_C_le M 1
  · intro t
    have h1 : LinearMap.toMatrix b b ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • M := by
      have : ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id + t • (A : E →ₗ[ℝ] E) := rfl
      rw [this, map_add, map_smul, LinearMap.toMatrix_id]
    change LinearMap.det ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
    rw [← LinearMap.det_toMatrix b, h1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    ring

/-- `det (1 + A)` is a fixed linear combination of the numbers `det (1 + τᵢ A)` with small `τᵢ`. -/
lemma exists_det_interpolation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c τ : Fin n → ℝ), (∀ i, |τ i| < ε) ∧
      ∀ A : E →L[ℝ] E, (1 + A).det = ∑ i, c i * (1 + τ i • A).det := by
  classical
  set n : ℕ := Module.finrank ℝ E + 1 with hn
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  let τ : Fin n → ℝ := fun i => ε * ((i : ℕ) / n)
  have hτinj : Set.InjOn τ ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro i _ j _ hij
    have h1 : ((i : ℕ) : ℝ) / n = ((j : ℕ) : ℝ) / n := mul_left_cancel₀ hε.ne' hij
    have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := (div_left_inj' hn0.ne').1 h1
    exact Fin.ext (by exact_mod_cast h2)
  refine ⟨n, fun i => (Lagrange.basis Finset.univ τ i).eval 1, τ, ?_, ?_⟩
  · intro i
    have hi : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.2
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / n := by positivity
    have h1 : ((i : ℕ) : ℝ) / n < 1 := (div_lt_one hn0).2 hi
    rw [abs_of_nonneg (mul_nonneg hε.le h0)]
    nlinarith
  · intro A
    obtain ⟨p, hp, hpA⟩ := exists_polynomial_det A
    have hdeg : p.degree < ((Finset.univ : Finset (Fin n)).card : ℕ) := by
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hp
    have h1 : (1 + A).det = p.eval 1 := by rw [← hpA 1, one_smul]
    rw [h1, Lagrange.eq_interpolate hτinj hdeg, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hpA, mul_comm]

/-- The determinant of a rank one perturbation of the identity, composed with a linear map. -/
lemma det_one_add_smulRight_mul (f : E →L[ℝ] ℝ) (v : E) (A : E →L[ℝ] E) :
    ((1 + f.smulRight v) * A).det = (1 + f v) * A.det := by
  have h1 : (((1 + f.smulRight v) * A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (LinearMap.transvection (f : E →ₗ[ℝ] ℝ) v) ∘ₗ (A : E →ₗ[ℝ] E) := by
    ext x
    simp [LinearMap.transvection.apply]
  change LinearMap.det (((1 + f.smulRight v) * A : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
  rw [h1, LinearMap.det_comp, LinearMap.transvection.det]
  rfl

/-- `det (1 + A)` is positive for small `A`. -/
lemma exists_det_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : E →L[ℝ] E, ‖A‖ < δ → 0 < (1 + A).det := by
  have hcont : Continuous fun A : E →L[ℝ] E => (1 + A).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add continuous_id)
  have h0 : (0 : ℝ) < (1 + (0 : E →L[ℝ] E)).det := by
    rw [add_zero]
    change (0 : ℝ) < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    rw [LinearMap.det_id]
    exact one_pos
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually (lt_mem_nhds h0))
  exact ⟨δ, hδ, fun A hA => h (by simpa [dist_eq_norm] using hA)⟩

end Det

/-! ## The integral of the Jacobian determinant -/

/-- A bijection that is the identity outside `s` maps `s` onto `s`. -/
lemma image_eq_of_eq_id_outside {α : Type*} {g : α → α} (hg : Function.Bijective g) {s : Set α}
    (h : ∀ x ∉ s, g x = x) : g '' s = s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hy
    have h1 : g x = x := hg.1 (h _ hy)
    rw [h1] at hy
    exact hy hx
  · intro hy
    obtain ⟨x, rfl⟩ := hg.2 y
    by_cases hx : x ∈ s
    · exact ⟨x, hx, rfl⟩
    · rw [h x hx] at hy
      exact absurd hy hx

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma hasCompactSupport_of_closedBall {V : Type*} [Zero V] {F : E → V} {R : ℝ}
    (hR : ∀ x ∉ Metric.closedBall (0 : E) R, F x = 0) : HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) ?_
  intro x hx
  by_contra h
  exact hx (hR x h)

/-- A small Lipschitz perturbation of the identity is a bijection. -/
lemma bijective_add_of_lipschitz [Nontrivial E] {f : E → E} {c : NNReal} (hf : LipschitzWith c f)
    (hc : c < 1) : Function.Bijective fun x => x + f x := by
  have happ : ApproximatesLinearOn (fun x => x + f x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) Set.univ c := by
    intro x _ y _
    have h1 : x + f x - (y + f y) - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) =
        f x - f y := by
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq]
      abel
    rw [h1]
    exact hf.norm_sub_le x y
  have hN : Subsingleton E ∨
      c < ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊ = 1 := by
      ext
      simp
    rw [h1, inv_one]
    exact hc
  exact ⟨Set.injOn_univ.1 (happ.injOn hN), happ.surjective hN⟩

omit [FiniteDimensional ℝ E] in
lemma continuous_det_one_add_smul {F : E → E} (hF : ContDiff ℝ 1 F) (t : ℝ) :
    Continuous fun x => (1 + t • fderiv ℝ F x).det :=
  ContinuousLinearMap.continuous_det.comp
    (continuous_const.add ((hF.continuous_fderiv one_ne_zero).const_smul t))

omit [FiniteDimensional ℝ E] in
lemma continuous_det_one_add {F : E → E} (hF : ContDiff ℝ 1 F) :
    Continuous fun x => (1 + fderiv ℝ F x).det :=
  ContinuousLinearMap.continuous_det.comp (continuous_const.add (hF.continuous_fderiv one_ne_zero))

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma integrableOn_closedBall {f : E → ℝ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (Metric.closedBall (0 : E) R) μ :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)

/-- For small `t`, the integral of `det (1 + t DF)` over a ball that contains the support is the volume. -/
lemma setIntegral_det_small [Nontrivial E] {F : E → E} (hF : ContDiff ℝ 1 F) {R : ℝ}
    (hR : ∀ x ∉ Metric.closedBall (0 : E) R, F x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∫ x in Metric.closedBall (0 : E) R, (1 + t • fderiv ℝ F x).det ∂μ = μ.real (Metric.closedBall 0 R) := by
  obtain ⟨K, hK⟩ := hF.lipschitzWith_of_hasCompactSupport (hasCompactSupport_of_closedBall hR) one_ne_zero
  obtain ⟨δ, hδ, hdet⟩ := exists_det_pos E
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  refine ⟨min δ 1 / (K + 1), by positivity, fun t ht => ?_⟩
  have ht1 : |t| * (K + 1) < min δ 1 := (lt_div_iff₀ hK1).1 ht
  have ht2 : |t| * K ≤ |t| * (K + 1) := by gcongr; linarith
  have htδ : |t| * K < δ := (ht2.trans_lt ht1).trans_le (min_le_left _ _)
  have ht1' : |t| * K < 1 := (ht2.trans_lt ht1).trans_le (min_le_right _ _)
  have hlip : LipschitzWith (‖t‖₊ * K) fun x => t • F x := (lipschitzWith_smul t).comp hK
  have hbij : Function.Bijective fun x => x + t • F x := by
    refine bijective_add_of_lipschitz hlip ?_
    rw [← NNReal.coe_lt_coe]
    simpa using ht1'
  have himage : (fun x => x + t • F x) '' Metric.closedBall (0 : E) R = Metric.closedBall 0 R := by
    refine image_eq_of_eq_id_outside hbij fun x hx => ?_
    simp [hR x hx]
  have hderiv : ∀ x ∈ Metric.closedBall (0 : E) R,
      HasFDerivWithinAt (fun x => x + t • F x) (1 + t • fderiv ℝ F x) (Metric.closedBall 0 R) x := by
    intro x _
    have h1 : HasFDerivAt F (fderiv ℝ F x) x := (hF.differentiable one_ne_zero x).hasFDerivAt
    exact ((hasFDerivAt_id x).add (h1.const_smul t)).hasFDerivWithinAt
  have hpos : ∀ x, |(1 + t • fderiv ℝ F x).det| = (1 + t • fderiv ℝ F x).det := by
    intro x
    refine abs_of_pos (hdet _ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hK) (abs_nonneg t)).trans_lt htδ
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_closedBall hderiv
    hbij.1.injOn (fun _ => (1 : ℝ))
  rw [himage] at hcov
  simp only [hpos, smul_eq_mul, mul_one, integral_const, measureReal_restrict_apply_univ] at hcov
  exact hcov.symm

/-- The integral of `det (1 + DF)` over a ball that contains the support of `F` is the volume. -/
lemma setIntegral_det_one_add [Nontrivial E] {F : E → E} (hF : ContDiff ℝ 1 F) {R : ℝ}
    (hR : ∀ x ∉ Metric.closedBall (0 : E) R, F x = 0) :
    ∫ x in Metric.closedBall (0 : E) R, (1 + fderiv ℝ F x).det ∂μ = μ.real (Metric.closedBall 0 R) := by
  obtain ⟨ε, hε, hsmall⟩ := setIntegral_det_small μ hF hR
  obtain ⟨n, c, τ, hτ, hc⟩ := exists_det_interpolation E hε
  have hsum : ∑ i, c i = 1 := by
    have h1 := hc 0
    have h2 : (1 : E →L[ℝ] E).det = 1 := LinearMap.det_id
    simp only [smul_zero, add_zero, h2, mul_one] at h1
    exact h1.symm
  have hfun : (fun x => (1 + fderiv ℝ F x).det) =
      fun x => ∑ i, c i * (1 + τ i • fderiv ℝ F x).det := funext fun x => hc _
  rw [hfun, integral_finsetSum _ fun i _ =>
    (integrableOn_closedBall μ (continuous_det_one_add_smul hF (τ i)) R).const_mul (c i)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => by rw [hsmall (τ i) (hτ i)], ← Finset.sum_mul, hsum, one_mul]

/-- The weighted integral of a directional derivative along `x ↦ x + F x` vanishes. -/
lemma setIntegral_directional [Nontrivial E] {F : E → E} (hF : ContDiff ℝ 1 F) {k : E → ℝ}
    (hk : ContDiff ℝ 1 k) (e : E) {R : ℝ} (hR : ∀ x ∉ Metric.closedBall (0 : E) R, F x = 0)
    (hkR : ∀ x ∉ Metric.closedBall (0 : E) R, k x = 0) :
    ∫ x in Metric.closedBall (0 : E) R, fderiv ℝ k (x + F x) e * (1 + fderiv ℝ F x).det ∂μ = 0 := by
  have hG : ContDiff ℝ 1 fun x => x + F x := contDiff_id.add hF
  have hF' : ContDiff ℝ 1 fun x => F x + k (x + F x) • e :=
    hF.add ((hk.comp hG).smul contDiff_const)
  have hR' : ∀ x ∉ Metric.closedBall (0 : E) R, F x + k (x + F x) • e = 0 := by
    intro x hx
    rw [hR x hx, add_zero, hkR x hx, zero_smul, add_zero]
  have hderiv : ∀ x, fderiv ℝ (fun x => F x + k (x + F x) • e) x =
      fderiv ℝ F x + ((fderiv ℝ k (x + F x)).comp (1 + fderiv ℝ F x)).smulRight e := by
    intro x
    have h1 : HasFDerivAt F (fderiv ℝ F x) x := (hF.differentiable one_ne_zero x).hasFDerivAt
    have h2 : HasFDerivAt (fun x => x + F x) (1 + fderiv ℝ F x) x := (hasFDerivAt_id x).add h1
    have h3 : HasFDerivAt k (fderiv ℝ k (x + F x)) (x + F x) :=
      (hk.differentiable one_ne_zero _).hasFDerivAt
    have h4 : HasFDerivAt (fun x => k (x + F x)) ((fderiv ℝ k (x + F x)).comp (1 + fderiv ℝ F x)) x :=
      HasFDerivAt.comp x h3 h2
    exact (h1.add (h4.smul_const e)).fderiv
  have hdet : ∀ x, (1 + fderiv ℝ (fun x => F x + k (x + F x) • e) x).det =
      (1 + fderiv ℝ F x).det + fderiv ℝ k (x + F x) e * (1 + fderiv ℝ F x).det := by
    intro x
    have h1 : 1 + fderiv ℝ (fun x => F x + k (x + F x) • e) x =
        (1 + (fderiv ℝ k (x + F x)).smulRight e) * (1 + fderiv ℝ F x) := by
      rw [hderiv x]
      ext y
      simp [add_assoc]
    rw [h1, det_one_add_smulRight_mul]
    ring
  have hcont : Continuous fun x => fderiv ℝ k (x + F x) e * (1 + fderiv ℝ F x).det :=
    (((hk.continuous_fderiv one_ne_zero).comp hG.continuous).clm_apply continuous_const).mul
      (continuous_det_one_add hF)
  have h1 := setIntegral_det_one_add μ hF' hR'
  simp_rw [hdet] at h1
  rw [integral_add (integrableOn_closedBall μ (continuous_det_one_add hF) R)
    (integrableOn_closedBall μ hcont R), setIntegral_det_one_add μ hF hR] at h1
  linarith

end Integral

/-! ## The one-dimensional profile -/

lemma deriv_smoothTransition_nonneg (u : ℝ) : 0 ≤ deriv Real.smoothTransition u :=
  Real.smoothTransition.monotone.deriv_nonneg

lemma differentiable_smoothTransition : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero

lemma continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

/-- The derivative of the transition function is supported in `[0, 1]`. -/
lemma mem_Icc_of_deriv_smoothTransition_ne_zero {u : ℝ} (hu : deriv Real.smoothTransition u ≠ 0) :
    0 ≤ u ∧ u ≤ 1 := by
  by_contra hcon
  apply hu
  rw [not_and_or, not_le, not_le] at hcon
  rcases hcon with h | h
  · have h1 : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    rw [h1.deriv_eq, deriv_const]
  · have h1 : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
    rw [h1.deriv_eq, deriv_const]

lemma exists_deriv_smoothTransition_ne_zero : ∃ u : ℝ, deriv Real.smoothTransition u ≠ 0 := by
  by_contra! h
  have h1 := is_const_of_deriv_eq_zero differentiable_smoothTransition h 0 1
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h1
  exact zero_ne_one h1

/-- The profile `a`: it rises from `0` to `1` on `[0, 1/4]` and falls back to `0` on `[L, L + 1]`. -/
noncomputable def profile (L u : ℝ) : ℝ := Real.smoothTransition (4 * u) - Real.smoothTransition (u - L)

lemma contDiff_profile (L : ℝ) : ContDiff ℝ 1 (profile L) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma hasDerivAt_profile (L u : ℝ) :
    HasDerivAt (profile L) (4 * deriv Real.smoothTransition (4 * u) - deriv Real.smoothTransition (u - L)) u := by
  have h1 : HasDerivAt (fun v : ℝ => 4 * v) 4 u := by simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  have h2 : HasDerivAt (fun v : ℝ => v - L) 1 u := (hasDerivAt_id u).sub_const L
  have h3 := (differentiable_smoothTransition (4 * u)).hasDerivAt.comp u h1
  have h4 := (differentiable_smoothTransition (u - L)).hasDerivAt.comp u h2
  have h5 := h3.sub h4
  rw [mul_one, mul_comm] at h5
  exact h5

lemma mem_Icc_of_profile_ne_zero {L u : ℝ} (hL : 0 ≤ L) (hu : profile L u ≠ 0) : 0 ≤ u ∧ u ≤ L + 1 := by
  by_contra hcon
  apply hu
  rw [not_and_or, not_le, not_le] at hcon
  unfold profile
  rcases hcon with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-! ## The tube function -/

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth bump function supported in the ball of radius `1/4`. -/
noncomputable def tubeBump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ContDiffBump (0 : E) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma norm_lt_of_tubeBump_ne_zero {y : E} (hy : tubeBump E y ≠ 0) : ‖y‖ < 1 / 4 := by
  by_contra h
  refine hy ((tubeBump E).zero_of_le_dist ?_)
  rw [dist_zero_right]
  exact not_lt.1 h

/-- The function `k`, supported in a tube around the segment from `0` to `L e`. -/
noncomputable def tube (ℓ : E →L[ℝ] ℝ) (e : E) (L : ℝ) (x : E) : ℝ :=
  profile L (ℓ x) * tubeBump E (x - ℓ x • e)

/-- The far part of `-∂ₑk`. -/
noncomputable def farPart (ℓ : E →L[ℝ] ℝ) (e : E) (L : ℝ) (x : E) : ℝ :=
  deriv Real.smoothTransition (ℓ x - L) * tubeBump E (x - ℓ x • e)

lemma contDiff_tube (ℓ : E →L[ℝ] ℝ) (e : E) (L : ℝ) : ContDiff ℝ 1 (tube ℓ e L) :=
  ((contDiff_profile L).comp ℓ.contDiff).mul
    ((tubeBump E).contDiff.comp (contDiff_id.sub (ℓ.contDiff.smul contDiff_const)))

lemma continuous_farPart (ℓ : E →L[ℝ] ℝ) (e : E) (L : ℝ) : Continuous (farPart ℓ e L) :=
  (continuous_deriv_smoothTransition.comp (ℓ.continuous.sub continuous_const)).mul
    ((tubeBump E).continuous.comp (continuous_id.sub (ℓ.continuous.smul continuous_const)))

lemma farPart_nonneg (ℓ : E →L[ℝ] ℝ) (e : E) (L : ℝ) (x : E) : 0 ≤ farPart ℓ e L x :=
  mul_nonneg (deriv_smoothTransition_nonneg _) (tubeBump E).nonneg

/-- The directional derivative of the tube function. -/
lemma fderiv_tube {ℓ : E →L[ℝ] ℝ} {e : E} (hℓ : ℓ e = 1) (L : ℝ) (y : E) :
    fderiv ℝ (tube ℓ e L) y e =
      4 * deriv Real.smoothTransition (4 * ℓ y) * tubeBump E (y - ℓ y • e) - farPart ℓ e L y := by
  rw [← ((contDiff_tube ℓ e L).differentiable one_ne_zero y).lineDeriv_eq_fderiv, lineDeriv]
  have h1 : (fun t : ℝ => tube ℓ e L (y + t • e)) =
      fun t : ℝ => profile L (ℓ y + t) * tubeBump E (y - ℓ y • e) := by
    funext t
    have h2 : ℓ (y + t • e) = ℓ y + t := by rw [map_add, map_smul, hℓ, smul_eq_mul, mul_one]
    have h3 : y + t • e - (ℓ y + t) • e = y - ℓ y • e := by rw [add_smul]; abel
    rw [tube, h2, h3]
  have h4 : HasDerivAt (fun t : ℝ => profile L (ℓ y + t))
      (4 * deriv Real.smoothTransition (4 * ℓ y) - deriv Real.smoothTransition (ℓ y - L)) 0 := by
    have h5 := hasDerivAt_profile L (ℓ y + 0)
    have h6 := h5.comp_const_add (ℓ y) 0
    simpa using h6
  rw [h1, (h4.mul_const _).deriv, farPart]
  ring

lemma norm_le_of_tubeBump_ne_zero {ℓ : E →L[ℝ] ℝ} {e : E} (he : ‖e‖ = 1) {y : E}
    (hy : tubeBump E (y - ℓ y • e) ≠ 0) : ‖y‖ < 1 / 4 + |ℓ y| ∧ |ℓ y| < 1 / 4 + ‖y‖ := by
  have h1 := norm_lt_of_tubeBump_ne_zero hy
  have h2 : ‖ℓ y • e‖ = |ℓ y| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have h3 : ‖y‖ ≤ ‖y - ℓ y • e‖ + ‖ℓ y • e‖ := norm_le_norm_sub_add _ _
  have h4 : ‖ℓ y • e‖ ≤ ‖y - ℓ y • e‖ + ‖y‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  constructor <;> linarith

/-- Away from the ball of radius `1/2`, only the far part of the derivative remains. -/
lemma fderiv_tube_of_le {ℓ : E →L[ℝ] ℝ} {e : E} (hℓ : ℓ e = 1) (he : ‖e‖ = 1) (L : ℝ) {y : E}
    (hy : 1 / 2 ≤ ‖y‖) : fderiv ℝ (tube ℓ e L) y e = -farPart ℓ e L y := by
  rw [fderiv_tube hℓ]
  suffices h : deriv Real.smoothTransition (4 * ℓ y) * tubeBump E (y - ℓ y • e) = 0 by
    rw [mul_assoc, h, mul_zero, zero_sub]
  by_contra hne
  have h1 := mem_Icc_of_deriv_smoothTransition_ne_zero (left_ne_zero_of_mul hne)
  have h2 := (norm_le_of_tubeBump_ne_zero he (right_ne_zero_of_mul hne)).1
  rw [abs_of_nonneg (by linarith [h1.1])] at h2
  linarith [h1.2]

lemma norm_bounds_of_farPart_ne_zero {ℓ : E →L[ℝ] ℝ} {e : E} (he : ‖e‖ = 1) {L : ℝ} (hL : 0 ≤ L) {y : E}
    (hy : farPart ℓ e L y ≠ 0) : L - 1 / 4 < ‖y‖ ∧ ‖y‖ < L + 2 := by
  have h1 := mem_Icc_of_deriv_smoothTransition_ne_zero (left_ne_zero_of_mul hy)
  have h2 := norm_le_of_tubeBump_ne_zero he (right_ne_zero_of_mul hy)
  rw [abs_of_nonneg (by linarith [h1.1])] at h2
  constructor
  · linarith [h2.2, h1.1]
  · linarith [h2.1, h1.2]

lemma norm_lt_of_tube_ne_zero {ℓ : E →L[ℝ] ℝ} {e : E} (he : ‖e‖ = 1) {L : ℝ} (hL : 0 ≤ L) {y : E}
    (hy : tube ℓ e L y ≠ 0) : ‖y‖ < L + 2 := by
  have h1 := mem_Icc_of_profile_ne_zero hL (left_ne_zero_of_mul hy)
  have h2 := (norm_le_of_tubeBump_ne_zero he (right_ne_zero_of_mul hy)).1
  rw [abs_of_nonneg h1.1] at h2
  linarith [h1.2]

lemma exists_farPart_ne_zero {ℓ : E →L[ℝ] ℝ} {e : E} (hℓ : ℓ e = 1) (L : ℝ) : ∃ x, farPart ℓ e L x ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_deriv_smoothTransition_ne_zero
  refine ⟨(u + L) • e, ?_⟩
  have h1 : ℓ ((u + L) • e) = u + L := by rw [map_smul, hℓ, smul_eq_mul, mul_one]
  rw [farPart, h1, sub_self, add_sub_cancel_right]
  refine mul_ne_zero hu (ne_of_gt ((tubeBump E).pos_of_mem_ball ?_))
  exact Metric.mem_ball_self (tubeBump E).rOut_pos

end Tube

/-! ## Almost surjectivity and the no-retraction theorem -/

section Final

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A compactly supported `C¹` perturbation of the identity takes a value in the ball of radius `1/2`. -/
lemma exists_norm_add_lt {F : E → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∃ x, ‖x + F x‖ < 1 / 2 := by
  by_contra! hbig
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨ℓ, -, hℓ'⟩ := exists_dual_vector ℝ e (by rw [he]; exact one_ne_zero)
  have hℓ : ℓ e = 1 := by rw [hℓ', he]; simp
  obtain ⟨A, hA⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hF.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set L : ℝ := max A 0 + M + 1 with hLdef
  have hA0 : 0 ≤ max A 0 := le_max_right _ _
  have hAA : A ≤ max A 0 := le_max_left _ _
  have hL : 0 ≤ L := by linarith
  have hFR : ∀ x ∉ Metric.closedBall (0 : E) (L + 2), F x = 0 := by
    intro x hx
    by_contra hne
    apply hx
    rw [mem_closedBall_zero_iff]
    have := hA x (subset_tsupport F hne)
    linarith
  have hkR : ∀ x ∉ Metric.closedBall (0 : E) (L + 2), tube ℓ e L x = 0 := by
    intro x hx
    by_contra hne
    apply hx
    rw [mem_closedBall_zero_iff]
    exact (norm_lt_of_tube_ne_zero he hL hne).le
  have hqR : ∀ x ∉ Metric.closedBall (0 : E) (L + 2), farPart ℓ e L x = 0 := by
    intro x hx
    by_contra hne
    apply hx
    rw [mem_closedBall_zero_iff]
    exact (norm_bounds_of_farPart_ne_zero he hL hne).2.le
  have hsmall : ∀ y : E, ‖y‖ ≤ max A 0 + M → farPart ℓ e L y = 0 := by
    intro y hy
    by_contra hne
    have := (norm_bounds_of_farPart_ne_zero he hL hne).1
    linarith
  have hpoint : ∀ x, fderiv ℝ (tube ℓ e L) (x + F x) e * (1 + fderiv ℝ F x).det = -farPart ℓ e L x := by
    intro x
    rw [fderiv_tube_of_le hℓ he L (hbig x)]
    by_cases hx : x ∈ tsupport F
    · have h1 : ‖x‖ ≤ max A 0 := (hA x hx).trans hAA
      have h2 : ‖x + F x‖ ≤ max A 0 + M := (norm_add_le _ _).trans (add_le_add h1 (hM x))
      rw [hsmall _ h2, hsmall x (by linarith), neg_zero, zero_mul]
    · have h1 : (1 : E →L[ℝ] E).det = 1 := LinearMap.det_id
      rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, add_zero, add_zero, h1, mul_one]
  have hzero := setIntegral_directional μ hF (contDiff_tube ℓ e L) e hFR hkR
  simp_rw [hpoint] at hzero
  rw [integral_neg, neg_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero hqR] at hzero
  obtain ⟨x₀, hx₀⟩ := exists_farPart_ne_zero (E := E) hℓ L
  have hpos : 0 < ∫ x, farPart ℓ e L x ∂μ :=
    (continuous_farPart ℓ e L).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hasCompactSupport_of_closedBall hqR) (farPart_nonneg ℓ e L) hx₀
  exact hpos.ne' hzero

/-- There is no continuous retraction of the closed unit ball to the unit sphere. -/
theorem no_retraction {r : E → E} (hr : ContinuousOn r (Metric.closedBall (0 : E) 1))
    (hnorm : ∀ x ∈ Metric.closedBall (0 : E) 1, ‖r x‖ = 1)
    (hid : ∀ x ∈ Metric.sphere (0 : E) 1, r x = x) : False := by
  classical
  let G : E → E := (Metric.closedBall (0 : E) 1).piecewise r id
  have hGin : ∀ x ∈ Metric.closedBall (0 : E) 1, G x = r x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hGout : ∀ x ∉ Metric.closedBall (0 : E) 1, G x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hGcont : Continuous G := by
    refine continuous_piecewise ?_ ?_ continuousOn_id
    · intro x hx
      rw [frontier_closedBall (0 : E) one_ne_zero] at hx
      exact hid x hx
    · rwa [Metric.isClosed_closedBall.closure_eq]
  have hGnorm : ∀ x, 1 ≤ ‖G x‖ := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : E) 1
    · rw [hGin x hx, hnorm x hx]
    · rw [hGout x hx]
      rw [mem_closedBall_zero_iff, not_le] at hx
      exact hx.le
  obtain ⟨F, hF, hFG, hsupp⟩ := (hGcont.sub continuous_id).exists_contDiff_approx 1
    (ε := fun _ => 1 / 2) continuous_const fun _ => one_half_pos
  have hFc : HasCompactSupport F := by
    refine hasCompactSupport_of_closedBall (R := 1) fun x hx => ?_
    by_contra hne
    refine hsupp hne ?_
    change G x - x = 0
    rw [hGout x hx, sub_self]
  obtain ⟨x, hx⟩ := exists_norm_add_lt hF hFc
  have h1 : ‖F x - (G x - x)‖ < 1 / 2 := by
    have := hFG x
    rwa [dist_eq_norm] at this
  have h2 : G x = (x + F x) - (F x - (G x - x)) := by abel
  have h3 : ‖G x‖ < 1 := by
    rw [h2]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith
  exact absurd (hGnorm x) (not_le.2 h3)

end Final

end Brouwer

theorem brouwerNoRetraction_proved : BrouwerNoRetraction := by
  intro E _ _ _ _ r hr hnorm hid
  exact Brouwer.no_retraction hr hnorm hid

end NavierStokesPrevalence
