-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions.Plancherel
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal FourierTransform
open MeasureTheory Filter Topology

/-! # Oscillating test functions and weak gradients -/

/-- `g` is the weak gradient of `u`. -/
def WeakGrad (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3) : Prop :=
  ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
    ∫ y : Space3, inner ℝ (g y i) (η y) = -(∫ y : Space3, inner ℝ (u y) (partialDerivVec i η y))

/-! ## Scalar tests -/

theorem isSmoothCompactVec_smul {θ : Space3 → ℝ} (h1 : ContDiff ℝ ∞ θ) (h2 : HasCompactSupport θ) (k : Fin 3) :
    IsSmoothCompactVec (fun x => θ x • basis3 k) :=
  ⟨h1.smul contDiff_const, h2.smul_right⟩

theorem inner_smul_basis3 (v : Space3) (c : ℝ) (k : Fin 3) : (inner ℝ v (c • basis3 k) : ℝ) = v k * c := by
  rw [inner_smul_right, basis3, EuclideanSpace.inner_single_right]
  simp [mul_comm]

theorem partialDerivVec_smul_basis3 {θ : Space3 → ℝ} (h : Differentiable ℝ θ) (i k : Fin 3) (x : Space3) :
    partialDerivVec i (fun y => θ y • basis3 k) x = partialDerivScalar i θ x • basis3 k := by
  unfold partialDerivVec partialDerivScalar
  rw [fderiv_smul_const (h x)]
  rfl

/-- A field in `L²` of a ball times a bounded function supported in the ball. -/
theorem memLp_mul_cut {B : Set Space3} (hB : MeasurableSet B) {w : Space3 → ℝ}
    (hw : MemLp w 2 (volume.restrict B)) {Θ : Space3 → ℂ} (hΘ : Continuous Θ) {M : ℝ} (hM : ∀ x, ‖Θ x‖ ≤ M)
    (h0 : ∀ x, x ∉ B → Θ x = 0) : MemLp (fun x => ((w x : ℝ) : ℂ) * Θ x) 2 (volume : Measure Space3) := by
  have e : (fun x => ((w x : ℝ) : ℂ) * Θ x) = B.indicator (fun x => ((w x : ℝ) : ℂ) * Θ x) := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, h0 x hx]
  rw [e, memLp_indicator_iff_restrict hB.nullMeasurableSet]
  have hw' : MemLp (fun x => ((w x : ℝ) : ℂ)) 2 (volume.restrict B) := hw.ofReal
  refine MemLp.of_le_mul (c := M) hw' (hw'.aestronglyMeasurable.mul hΘ.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

theorem integrable_mul_cut {B : Set Space3} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) {w : Space3 → ℝ}
    (hw : MemLp w 2 (volume.restrict B)) {Θ : Space3 → ℂ} (hΘ : Continuous Θ) {M : ℝ} (hM : ∀ x, ‖Θ x‖ ≤ M)
    (h0 : ∀ x, x ∉ B → Θ x = 0) : Integrable (fun x => ((w x : ℝ) : ℂ) * Θ x) (volume : Measure Space3) := by
  have e : (fun x => ((w x : ℝ) : ℂ) * Θ x) = B.indicator (fun x => ((w x : ℝ) : ℂ) * Θ x) := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, h0 x hx]
  rw [e, integrable_indicator_iff hB]
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using lt_top_iff_ne_top.2 hBf⟩
  exact ((memLp_mul_cut hB hw hΘ hM h0).restrict B).integrable one_le_two

theorem comp_memLp {μ : Measure Space3} {u : Space3 → Space3} (hu : MemLp u 2 μ) (k : Fin 3) :
    MemLp (fun x => u x k) 2 μ :=
  hu.of_le ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun x => PiLp.norm_apply_le (u x) k)

/-- The weak gradient tested with a complex function, in one component. -/
theorem WeakGrad.complex {u : Space3 → Space3} {g : Space3 → Fin 3 → Space3} (hw : WeakGrad u g)
    {B : Set Space3} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤)
    (hu : MemLp u 2 (volume.restrict B)) (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict B))
    {Θ : Space3 → ℂ} (h1 : ContDiff ℝ ∞ Θ) (h2 : HasCompactSupport Θ) (h3 : tsupport Θ ⊆ B) (i k : Fin 3) :
    ∫ x, ((g x i k : ℝ) : ℂ) * Θ x = -∫ x, ((u x k : ℝ) : ℂ) * fderiv ℝ Θ x (basis3 i) := by
  have hd : Differentiable ℝ Θ := h1.differentiable (by simp)
  have hD : Continuous fun x => fderiv ℝ Θ x (basis3 i) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : HasCompactSupport fun x => fderiv ℝ Θ x (basis3 i) := h2.fderiv_apply ℝ (basis3 i)
  obtain ⟨M1, hM1⟩ := h2.exists_bound_of_continuous h1.continuous
  obtain ⟨M2, hM2⟩ := hDc.exists_bound_of_continuous hD
  have hz1 : ∀ x, x ∉ B → Θ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (h3 h)
  have hz2 : ∀ x, x ∉ B → fderiv ℝ Θ x (basis3 i) = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (h3 h)]
    rfl
  have I1 := integrable_mul_cut hB hBf (comp_memLp (hg i) k) h1.continuous hM1 hz1
  have I2 := integrable_mul_cut hB hBf (comp_memLp hu k) hD hM2 hz2
  have part : ∀ P : ℂ →L[ℝ] ℝ, (∀ (r : ℝ) (z : ℂ), P ((r : ℂ) * z) = r * P z) →
      P (∫ x, ((g x i k : ℝ) : ℂ) * Θ x) = -P (∫ x, ((u x k : ℝ) : ℂ) * fderiv ℝ Θ x (basis3 i)) := by
    intro P hP
    rw [← P.integral_comp_comm I1, ← P.integral_comp_comm I2]
    have hθ1 : ContDiff ℝ ∞ fun x => P (Θ x) := P.contDiff.comp h1
    have hθ2 : HasCompactSupport fun x => P (Θ x) := h2.comp_left (map_zero P)
    have h := hw i _ (isSmoothCompactVec_smul hθ1 hθ2 k)
    have hdd : ∀ x, partialDerivScalar i (fun x => P (Θ x)) x = P (fderiv ℝ Θ x (basis3 i)) := by
      intro x
      have := (P.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
      unfold partialDerivScalar
      exact congrArg (fun T : Space3 →L[ℝ] ℝ => T (basis3 i)) this
    simp only [partialDerivVec_smul_basis3 (hθ1.differentiable (by simp)), inner_smul_basis3, hdd] at h
    simp only [hP]
    exact h
  apply Complex.ext
  · simpa using part Complex.reCLM (by simp)
  · simpa using part Complex.imCLM (by simp)

/-! ## The exponential test functions -/

/-- The linear phase `x ↦ -2πi⟨x, ξ⟩`. -/
noncomputable def phase (ξ : Space3) : Space3 →L[ℝ] ℂ :=
  ((-2 * Real.pi) • innerSL ℝ ξ).smulRight Complex.I

theorem phase_apply (ξ x : Space3) : phase ξ x = ((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I := by
  simp [phase, real_inner_comm]

theorem phase_basis3 (ξ : Space3) (i : Fin 3) :
    phase ξ (basis3 i) = -(2 * Real.pi * Complex.I * (ξ i : ℂ)) := by
  rw [phase_apply, basis3, EuclideanSpace.inner_single_left]
  push_cast
  simp
  ring

theorem norm_exp_phase (ξ x : Space3) : ‖Complex.exp (phase ξ x)‖ = 1 := by
  rw [phase_apply, Complex.norm_exp_ofReal_mul_I]

theorem fourier_eq_phase (f : Space3 → ℂ) (ξ : Space3) :
    𝓕 f ξ = ∫ x, Complex.exp (phase ξ x) * f x := by
  rw [Real.fourier_eq']
  simp only [phase_apply, smul_eq_mul]

/-- The oscillating cutoff. -/
noncomputable def osc (χ : Space3 → ℝ) (ξ x : Space3) : ℂ := (χ x : ℂ) * Complex.exp (phase ξ x)

theorem contDiff_osc {χ : Space3 → ℝ} (h : ContDiff ℝ ∞ χ) (ξ : Space3) : ContDiff ℝ ∞ (osc χ ξ) :=
  (Complex.ofRealCLM.contDiff.comp h).mul (phase ξ).contDiff.cexp

theorem hasCompactSupport_osc {χ : Space3 → ℝ} (h : HasCompactSupport χ) (ξ : Space3) :
    HasCompactSupport (osc χ ξ) :=
  HasCompactSupport.mul_right (h.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp))

theorem tsupport_osc_subset (χ : Space3 → ℝ) (ξ : Space3) : tsupport (osc χ ξ) ⊆ tsupport χ := by
  refine closure_mono fun x hx => ?_
  intro h0
  exact hx (by simp [osc, h0])

theorem fderiv_osc {χ : Space3 → ℝ} (h : ContDiff ℝ ∞ χ) (ξ x : Space3) (i : Fin 3) :
    fderiv ℝ (osc χ ξ) x (basis3 i) =
      ((partialDerivScalar i χ x : ℝ) : ℂ) * Complex.exp (phase ξ x)
        - 2 * Real.pi * Complex.I * (ξ i : ℂ) * osc χ ξ x := by
  have hχ : HasFDerivAt (fun y => (χ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt
  have he : HasFDerivAt (fun y => Complex.exp (phase ξ y)) (Complex.exp (phase ξ x) • phase ξ) x :=
    (phase ξ).hasFDerivAt.cexp
  have hm := (hχ.mul he).fderiv
  have : fderiv ℝ (osc χ ξ) x = _ := hm
  rw [this]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, phase_basis3, osc, partialDerivScalar]
  ring

end NavierStokesPrevalence.AubinLions
