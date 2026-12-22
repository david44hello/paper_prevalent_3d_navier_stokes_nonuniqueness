-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.HeatTests.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatTests

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # A smooth potential equal to `1/|x|` outside a ball, and its Laplacian

`pot ε x₀` is smooth and equals `1/|x - x₀|` for `|x - x₀| ≥ ε`. So the difference of two such potentials has compact
support, and `ker ε x₀ = Δ (pot ε x₀)` is a smooth kernel supported in the ball of radius `ε`. -/

/-- A smooth function on `ℝ` equal to `1/√s` for `s ≥ 1`. -/
noncomputable def prof (s : ℝ) : ℝ :=
  (√(Real.smoothTransition s * s + (1 - Real.smoothTransition s)))⁻¹

lemma prof_arg_pos (s : ℝ) : 0 < Real.smoothTransition s * s + (1 - Real.smoothTransition s) := by
  rcases le_or_gt s 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]; norm_num
  · have h0 := Real.smoothTransition.nonneg s
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one s) with h2 | h2
    · rw [h2]; linarith
    · have := mul_nonneg h0 h.le
      linarith

lemma contDiff_prof : ContDiff ℝ ∞ prof := by
  have hθ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition s * s + (1 - Real.smoothTransition s)) :=
    (hθ.mul contDiff_id).add (contDiff_const.sub hθ)
  exact (h.sqrt fun s => (prof_arg_pos s).ne').inv fun s => (Real.sqrt_pos.2 (prof_arg_pos s)).ne'

lemma prof_eq {s : ℝ} (hs : 1 ≤ s) : prof s = (√s)⁻¹ := by
  simp [prof, Real.smoothTransition.one_of_one_le hs]

lemma contDiff_deriv_of {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.1 hf).2

lemma hasDerivAt_deriv_of {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) : HasDerivAt f (deriv f s) s :=
  (differentiable_of_smooth hf s).hasDerivAt

lemma hasDerivAt_inv_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => (√t)⁻¹) (-(1 / 2) * (√s)⁻¹ ^ 3) s := by
  have h0 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  convert (Real.hasDerivAt_sqrt hs.ne').inv h0 using 1
  field_simp

lemma deriv_prof {s : ℝ} (hs : 1 < s) : deriv prof s = -(1 / 2) * (√s)⁻¹ ^ 3 := by
  have h : prof =ᶠ[𝓝 s] fun t => (√t)⁻¹ := by
    filter_upwards [lt_mem_nhds hs] with t ht using prof_eq ht.le
  rw [h.deriv_eq]
  exact (hasDerivAt_inv_sqrt (by linarith)).deriv

lemma deriv_deriv_prof {s : ℝ} (hs : 1 < s) : deriv (deriv prof) s = 3 / 4 * (√s)⁻¹ ^ 5 := by
  have h : deriv prof =ᶠ[𝓝 s] fun t => -(1 / 2) * (√t)⁻¹ ^ 3 := by
    filter_upwards [lt_mem_nhds hs] with t ht using deriv_prof ht
  rw [h.deriv_eq, (((hasDerivAt_inv_sqrt (by linarith)).fun_pow 3).const_mul (-(1 / 2))).deriv]
  push_cast
  ring

/-- The radial profile of the kernel. -/
noncomputable def kern (s : ℝ) : ℝ := 4 * s * deriv (deriv prof) s + 6 * deriv prof s

lemma continuous_kern : Continuous kern := by
  have h1 := (contDiff_deriv_of contDiff_prof).continuous
  have h2 := (contDiff_deriv_of (contDiff_deriv_of contDiff_prof)).continuous
  unfold kern
  fun_prop

lemma kern_eq_zero {s : ℝ} (hs : 1 < s) : kern s = 0 := by
  have h0 : 0 < √s := Real.sqrt_pos.2 (by linarith)
  have h1 : √s ^ 2 = s := Real.sq_sqrt (by linarith)
  rw [kern, deriv_prof hs, deriv_deriv_prof hs]
  nth_rewrite 1 [← h1]
  field_simp
  ring

lemma exists_kern_bound : ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, 0 ≤ s → |kern s| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn continuous_kern.continuousOn
  refine ⟨max M 1, by positivity, fun s hs => ?_⟩
  rcases le_or_gt s 1 with h | h
  · exact (hM s ⟨hs, h⟩).trans (le_max_left _ _)
  · rw [kern_eq_zero h, abs_zero]
    positivity

lemma pd_radial {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (x₀ x : Space3) (i : Fin 3) :
    partialDerivScalar i (fun y => G (‖y - x₀‖ ^ 2)) x = 2 * (x i - x₀ i) * deriv G (‖x - x₀‖ ^ 2) := by
  have h1 : HasFDerivAt (fun y : Space3 => ‖y - x₀‖ ^ 2)
      (2 • (innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ Space3)) x :=
    ((hasFDerivAt_id x).sub_const x₀).norm_sq
  have h2 := (hasDerivAt_deriv_of hG (‖x - x₀‖ ^ 2)).comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (fun y => G (‖y - x₀‖ ^ 2)) x = _ := h2.fderiv
  rw [partialDerivScalar, h3]
  simp [basis3, EuclideanSpace.inner_single_right]
  ring

lemma pd_mul {f g : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space3) :
    partialDerivScalar i (fun y => f y * g y) x =
      f x * partialDerivScalar i g x + g x * partialDerivScalar i f x := by
  unfold partialDerivScalar
  rw [fderiv_fun_mul (differentiable_of_smooth hf x) (differentiable_of_smooth hg x)]
  simp

lemma pd_affine (c d : ℝ) (i : Fin 3) (x : Space3) :
    partialDerivScalar i (fun y : Space3 => c * (y i - d)) x = c := by
  have h1 : HasFDerivAt (fun y : Space3 => y i) (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt
  rw [partialDerivScalar, ((h1.sub_const d).const_mul c).fderiv]
  simp [basis3]

lemma contDiff_radial {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (x₀ : Space3) :
    ContDiff ℝ ∞ (fun y : Space3 => G (‖y - x₀‖ ^ 2)) :=
  hG.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)

lemma laplacian_radial {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (x₀ x : Space3) :
    laplacianScalar (fun y => G (‖y - x₀‖ ^ 2)) x =
      4 * ‖x - x₀‖ ^ 2 * deriv (deriv G) (‖x - x₀‖ ^ 2) + 6 * deriv G (‖x - x₀‖ ^ 2) := by
  have hG' := contDiff_deriv_of hG
  have h1 : ∀ i : Fin 3, partialDerivScalar i (partialDerivScalar i (fun y => G (‖y - x₀‖ ^ 2))) x =
      4 * (x i - x₀ i) ^ 2 * deriv (deriv G) (‖x - x₀‖ ^ 2) + 2 * deriv G (‖x - x₀‖ ^ 2) := by
    intro i
    have h2 : partialDerivScalar i (fun y => G (‖y - x₀‖ ^ 2)) =
        fun y => (2 * (y i - x₀ i)) * deriv G (‖y - x₀‖ ^ 2) := funext fun y => pd_radial hG x₀ y i
    have h3 : ContDiff ℝ ∞ (fun y : Space3 => 2 * (y i - x₀ i)) :=
      contDiff_const.mul ((contDiff_coord contDiff_id i).sub contDiff_const)
    rw [h2, pd_mul h3 (contDiff_radial hG' x₀), pd_radial hG', pd_affine]
    ring
  have h4 : ‖x - x₀‖ ^ 2 = ∑ i : Fin 3, (x i - x₀ i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [laplacianScalar_eq, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← h4]
  simp
  ring

/-- The potential: smooth, equal to `1/|x - x₀|` for `|x - x₀| ≥ ε`. -/
noncomputable def pot (ε : ℝ) (x₀ x : Space3) : ℝ := ε⁻¹ * prof (ε⁻¹ ^ 2 * ‖x - x₀‖ ^ 2)

/-- The kernel `Δ (pot ε x₀)`. -/
noncomputable def ker (ε : ℝ) (x₀ x : Space3) : ℝ := ε⁻¹ ^ 3 * kern (ε⁻¹ ^ 2 * ‖x - x₀‖ ^ 2)

lemma contDiff_pot_profile (c : ℝ) : ContDiff ℝ ∞ (fun s : ℝ => c * prof (c ^ 2 * s)) :=
  contDiff_const.mul (contDiff_prof.comp (contDiff_const.mul contDiff_id))

lemma contDiff_pot (ε : ℝ) (x₀ : Space3) : ContDiff ℝ ∞ (pot ε x₀) :=
  contDiff_radial (contDiff_pot_profile ε⁻¹) x₀

lemma deriv_scaled {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a c : ℝ) :
    deriv (fun s : ℝ => a * f (c * s)) = fun s => (a * c) * deriv f (c * s) := by
  funext s
  have h1 : HasDerivAt (fun s : ℝ => c * s) c s := by simpa using (hasDerivAt_id s).const_mul c
  have h2 := ((hasDerivAt_deriv_of hf (c * s)).comp s h1).const_mul a
  rw [show (fun s : ℝ => a * f (c * s)) = fun s => a * (f ∘ fun s => c * s) s from rfl, h2.deriv]
  ring

lemma laplacian_pot (ε : ℝ) (x₀ x : Space3) : laplacianScalar (pot ε x₀) x = ker ε x₀ x := by
  have h := laplacian_radial (contDiff_pot_profile ε⁻¹) x₀ x
  rw [deriv_scaled contDiff_prof, deriv_scaled (contDiff_deriv_of contDiff_prof)] at h
  refine h.trans ?_
  unfold ker kern
  ring

lemma pot_eq {ε : ℝ} (hε : 0 < ε) {x₀ x : Space3} (hx : ε ≤ ‖x - x₀‖) : pot ε x₀ x = ‖x - x₀‖⁻¹ := by
  have h1 : 1 ≤ ε⁻¹ * ‖x - x₀‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hε]
    linarith
  have h2 : ε⁻¹ ^ 2 * ‖x - x₀‖ ^ 2 = (ε⁻¹ * ‖x - x₀‖) ^ 2 := by ring
  rw [pot, h2, prof_eq (one_le_pow₀ h1), Real.sqrt_sq (by linarith), mul_inv, inv_inv, ← mul_assoc,
    inv_mul_cancel₀ hε.ne', one_mul]

/-- The difference of two potentials is a test function. -/
lemma pot_sub_test {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (x₀ : Space3) :
    IsSmoothCompactScalar (fun y => pot ε x₀ y - pot R x₀ y) := by
  refine ⟨(contDiff_pot ε x₀).sub (contDiff_pot R x₀),
    HasCompactSupport.intro (isCompact_closedBall x₀ (max ε R)) fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  rw [pot_eq hε ((le_max_left _ _).trans hx.le), pot_eq hR ((le_max_right _ _).trans hx.le), sub_self]

lemma continuous_ker (ε : ℝ) (x₀ : Space3) : Continuous (ker ε x₀) := by
  have := continuous_kern
  unfold ker
  fun_prop

lemma ker_eq_zero {ε : ℝ} (hε : 0 < ε) {x₀ x : Space3} (hx : x ∉ Metric.closedBall x₀ ε) : ker ε x₀ x = 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  have h1 : 1 < ε⁻¹ * ‖x - x₀‖ := by
    rw [inv_mul_eq_div, lt_div_iff₀ hε]
    linarith
  rw [ker, kern_eq_zero, mul_zero]
  calc (1 : ℝ) < (ε⁻¹ * ‖x - x₀‖) ^ 2 := one_lt_pow₀ h1 (by norm_num)
    _ = _ := by ring

lemma ker_bound {M : ℝ} (hM : ∀ s : ℝ, 0 ≤ s → |kern s| ≤ M) {ε : ℝ} (hε : 0 < ε) (x₀ x : Space3) :
    |ker ε x₀ x| ≤ ε⁻¹ ^ 3 * M := by
  rw [ker, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hM _ (by positivity)) (by positivity)

/-- The mass of the kernel. -/
noncomputable def kerMass : ℝ := ∫ x : Space3, kern (‖x‖ ^ 2)

lemma integral_ker {ε : ℝ} (hε : 0 < ε) (x₀ : Space3) : ∫ x : Space3, ker ε x₀ x = kerMass := by
  have h1 : ∫ x : Space3, ker ε x₀ x = ∫ x : Space3, ε⁻¹ ^ 3 * kern (‖ε⁻¹ • x‖ ^ 2) := by
    rw [← integral_sub_right_eq_self (fun x : Space3 => ε⁻¹ ^ 3 * kern (‖ε⁻¹ • x‖ ^ 2)) x₀]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ker, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h1, integral_const_mul,
    Measure.integral_comp_smul volume (fun x : Space3 => kern (‖x‖ ^ 2)) ε⁻¹, kerMass]
  have h2 : Module.finrank ℝ Space3 = 3 := by simp
  have h3 : 0 < ε⁻¹ ^ 3 := by positivity
  rw [h2, abs_of_pos (inv_pos.2 h3), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h3.ne', one_mul]

lemma integral_radial_kern : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * kern (y ^ 2) = -1 := by
  have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * kern (y ^ 2) = ∫ y in Set.Ioc (0 : ℝ) 2, y ^ 2 * kern (y ^ 2) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 2 ⊆ Set.Ioi 0) ?_
    rintro y ⟨hy, hy2⟩
    have h3 : 2 < y := by
      by_contra h
      exact hy2 ⟨hy, not_lt.1 h⟩
    rw [kern_eq_zero (by nlinarith), mul_zero]
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun y : ℝ => 2 * y ^ 3 * deriv prof (y ^ 2))
      (y ^ 2 * kern (y ^ 2)) y := by
    intro y _
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have h3 : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (2 * (3 * y ^ 2)) y := by
      simpa using (hasDerivAt_pow 3 y).const_mul 2
    have h4 := h3.mul ((hasDerivAt_deriv_of (contDiff_deriv_of contDiff_prof) (y ^ 2)).comp y h2)
    refine h4.congr_deriv ?_
    simp only [Function.comp, kern]
    ring
  have hc : Continuous fun y : ℝ => y ^ 2 * kern (y ^ 2) := by
    have := continuous_kern
    fun_prop
  rw [h1, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    deriv_prof (show (1 : ℝ) < 2 ^ 2 by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num

lemma kerMass_ne_zero : kerMass ≠ 0 := by
  have h := integral_fun_norm_addHaar (volume : Measure Space3) (fun r : ℝ => kern (r ^ 2))
  have h2 : Module.finrank ℝ Space3 = 3 := by simp
  have h3 : (volume : Measure Space3).real (Metric.ball 0 1) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne).ne'
  simp only [h2, smul_eq_mul, Nat.add_one_sub_one] at h
  rw [integral_radial_kern] at h
  rw [kerMass, h]
  simpa using h3

end NavierStokesPrevalence.HeatTests
