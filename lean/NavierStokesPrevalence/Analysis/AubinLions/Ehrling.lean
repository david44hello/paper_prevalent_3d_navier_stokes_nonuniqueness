-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions.Tests
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal FourierTransform
open MeasureTheory Filter Topology

/-! # A local compactness inequality

For every `ε > 0` the local `L²` norm of a field is at most `ε` times its local `H¹` norm plus finitely many
pairings with fixed smooth compactly supported tests. -/

/-! ## Low and high frequencies -/

theorem norm_exp_phase_sub_le (ξ ξ' x : Space3) :
    ‖Complex.exp (phase ξ x) - Complex.exp (phase ξ' x)‖ ≤ 2 * Real.pi * ‖x‖ * ‖ξ - ξ'‖ := by
  have e : Complex.exp (phase ξ x) - Complex.exp (phase ξ' x) =
      Complex.exp (phase ξ' x) * (Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ x (ξ - ξ') : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    rw [phase_apply, phase_apply, inner_sub_right]
    push_cast
    ring
  rw [e, norm_mul, norm_exp_phase, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_two, abs_of_pos Real.pi_pos, mul_assoc,
    mul_assoc, mul_assoc]
  gcongr
  exact norm_inner_le_norm _ _

/-- The transform of a function supported in a ball is Lipschitz. -/
theorem norm_fourier_sub_le {f : Space3 → ℂ} (h1 : Integrable f) {ρ : ℝ} (h0 : ∀ x, ρ < ‖x‖ → f x = 0)
    (ξ ξ' : Space3) : ‖𝓕 f ξ - 𝓕 f ξ'‖ ≤ 2 * Real.pi * ρ * ‖ξ - ξ'‖ * ∫ x, ‖f x‖ := by
  have hi : ∀ ζ, Integrable fun x => Complex.exp (phase ζ x) * f x := by
    intro ζ
    refine h1.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun x => (norm_exp_phase ζ x).le)
  rw [fourier_eq_phase, fourier_eq_phase, ← integral_sub (hi ξ) (hi ξ'), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h1.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [← sub_mul, norm_mul]
  by_cases hx : ρ < ‖x‖
  · simp [h0 x hx]
  · refine mul_le_mul_of_nonneg_right ((norm_exp_phase_sub_le ξ ξ' x).trans ?_) (norm_nonneg _)
    have := not_lt.1 hx
    have hpi := Real.pi_pos
    gcongr

theorem sq_integral_norm_le {μ : Measure Space3} [IsFiniteMeasure μ] {f : Space3 → ℂ} (h : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have i1 : Integrable (fun x => ‖f x‖) μ := (h.integrable one_le_two).norm
  have i2 : Integrable (fun x => ‖f x‖ ^ 2) μ := h.norm.integrable_sq
  set m := ∫ x, ‖f x‖ ∂μ with hm
  set V := μ.real Set.univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  rcases hV0.eq_or_lt with h0 | hpos
  · have hμ : μ = 0 := by
      have : μ.real Set.univ = 0 := h0.symm
      rwa [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at this
    have : m = 0 := by rw [hm, hμ, integral_zero_measure]
    rw [this, ← h0]
    simp
  · have key : 0 ≤ ∫ x, (V * ‖f x‖ - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∫ x, (V * ‖f x‖ - m) ^ 2 ∂μ = V ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) - 2 * V * m * m + V * m ^ 2 := by
      have : (fun x => (V * ‖f x‖ - m) ^ 2) = fun x => (V ^ 2 * ‖f x‖ ^ 2 - 2 * V * m * ‖f x‖) + m ^ 2 := by
        ext x; ring
      have j1 : Integrable (fun x => V ^ 2 * ‖f x‖ ^ 2) μ := i2.const_mul _
      have j2 : Integrable (fun x => 2 * V * m * ‖f x‖) μ := i1.const_mul _
      have j3 : Integrable (fun x => V ^ 2 * ‖f x‖ ^ 2 - 2 * V * m * ‖f x‖) μ := j1.sub j2
      rw [this, integral_add j3 (integrable_const _), integral_sub j1 j2, integral_const_mul, integral_const_mul,
        integral_const, smul_eq_mul]
    rw [e] at key
    have : 0 ≤ V * (V * (∫ x, ‖f x‖ ^ 2 ∂μ) - m ^ 2) := by linarith
    have := nonneg_of_mul_nonneg_right this hpos
    linarith

theorem sq_integral_norm_le_ball {f : Space3 → ℂ} (h2 : MemLp f 2 (volume : Measure Space3))
    {ρ : ℝ} (h0 : ∀ x, ρ < ‖x‖ → f x = 0) :
    (∫ x, ‖f x‖) ^ 2 ≤ volume.real (Metric.closedBall (0 : Space3) ρ) * ∫ x, ‖f x‖ ^ 2 := by
  have hz : ∀ x, x ∉ Metric.closedBall (0 : Space3) ρ → f x = 0 := fun x hx => h0 x (by simpa using hx)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space3) ρ)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall (0 : Space3) ρ).measure_lt_top⟩
  have h := sq_integral_norm_le (h2.restrict (Metric.closedBall (0 : Space3) ρ))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]] at h
  simpa [measureReal_restrict_apply_univ] using h

/-- Low frequencies are controlled by finitely many values of the transform, high ones by the derivatives. -/
theorem freq_split {f : Space3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 (volume : Measure Space3))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h0 : ∀ x, ρ < ‖x‖ → f x = 0) {h : Fin 3 → Space3 → ℂ}
    (hh1 : ∀ i, Integrable (h i)) (hh2 : ∀ i, MemLp (h i) 2 (volume : Measure Space3))
    (hhat : ∀ i ξ, 𝓕 (h i) ξ = 2 * Real.pi * Complex.I * (ξ i : ℂ) * 𝓕 f ξ)
    {K : ℝ} (hK : 0 < K) {δ : ℝ} {F : Finset Space3}
    (hF : Metric.closedBall (0 : Space3) K ⊆ ⋃ ζ ∈ F, Metric.ball ζ δ) :
    ∫ x, ‖f x‖ ^ 2 ≤ volume.real (Metric.closedBall (0 : Space3) K) *
        (2 * ∑ ζ ∈ F, ‖𝓕 f ζ‖ ^ 2 +
          2 * (2 * Real.pi * ρ * δ) ^ 2 * (volume.real (Metric.closedBall (0 : Space3) ρ) * ∫ x, ‖f x‖ ^ 2)) +
      (K ^ 2)⁻¹ * ∑ i, ∫ x, ‖h i x‖ ^ 2 := by
  set D : ℝ := 2 * ∑ ζ ∈ F, ‖𝓕 f ζ‖ ^ 2 +
    2 * (2 * Real.pi * ρ * δ) ^ 2 * (volume.real (Metric.closedBall (0 : Space3) ρ) * ∫ x, ‖f x‖ ^ 2) with hD
  have hD0 : 0 ≤ D := by
    have : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    positivity
  have hpt : ∀ ξ, ‖𝓕 f ξ‖ ^ 2 ≤ (Metric.closedBall (0 : Space3) K).indicator (fun _ => D) ξ +
      (K ^ 2)⁻¹ * ∑ i, ‖𝓕 (h i) ξ‖ ^ 2 := by
    intro ξ
    by_cases hξ : ξ ∈ Metric.closedBall (0 : Space3) K
    · rw [Set.indicator_of_mem hξ]
      obtain ⟨ζ, hζF, hζ⟩ := Set.mem_iUnion₂.1 (hF hξ)
      have hd : ‖ξ - ζ‖ ≤ δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hζ
        exact hζ.le
      have a1 := norm_fourier_sub_le h1 h0 ξ ζ
      have hI0 : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun x => norm_nonneg _
      have hpi := Real.pi_pos
      have a2 : ‖𝓕 f ξ - 𝓕 f ζ‖ ≤ 2 * Real.pi * ρ * δ * ∫ x, ‖f x‖ := by
        refine a1.trans ?_
        gcongr
      have a3 : ‖𝓕 f ξ - 𝓕 f ζ‖ ^ 2 ≤ (2 * Real.pi * ρ * δ) ^ 2 *
          (volume.real (Metric.closedBall (0 : Space3) ρ) * ∫ x, ‖f x‖ ^ 2) := by
        calc ‖𝓕 f ξ - 𝓕 f ζ‖ ^ 2 ≤ (2 * Real.pi * ρ * δ * ∫ x, ‖f x‖) ^ 2 := by gcongr
          _ = (2 * Real.pi * ρ * δ) ^ 2 * (∫ x, ‖f x‖) ^ 2 := by ring
          _ ≤ _ := by gcongr; exact sq_integral_norm_le_ball h2 h0
      have a4 : ‖𝓕 f ζ‖ ^ 2 ≤ ∑ ζ ∈ F, ‖𝓕 f ζ‖ ^ 2 :=
        Finset.single_le_sum (f := fun ζ => ‖𝓕 f ζ‖ ^ 2) (fun _ _ => sq_nonneg _) hζF
      have a5 : ‖𝓕 f ξ‖ ≤ ‖𝓕 f ζ‖ + ‖𝓕 f ξ - 𝓕 f ζ‖ := by
        have := norm_add_le (𝓕 f ζ) (𝓕 f ξ - 𝓕 f ζ)
        rwa [add_sub_cancel] at this
      have a6 : ‖𝓕 f ξ‖ ^ 2 ≤ 2 * ‖𝓕 f ζ‖ ^ 2 + 2 * ‖𝓕 f ξ - 𝓕 f ζ‖ ^ 2 := by
        have : ‖𝓕 f ξ‖ ^ 2 ≤ (‖𝓕 f ζ‖ + ‖𝓕 f ξ - 𝓕 f ζ‖) ^ 2 := by gcongr
        nlinarith [sq_nonneg (‖𝓕 f ζ‖ - ‖𝓕 f ξ - 𝓕 f ζ‖)]
      have a7 : 0 ≤ (K ^ 2)⁻¹ * ∑ i, ‖𝓕 (h i) ξ‖ ^ 2 := by positivity
      rw [hD]
      linarith
    · rw [Set.indicator_of_notMem hξ, zero_add]
      have hξ' : K < ‖ξ‖ := by simpa using hξ
      have e : ∑ i, ‖𝓕 (h i) ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
        have : ∀ i, ‖𝓕 (h i) ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖𝓕 f ξ‖ ^ 2 * ‖ξ i‖ ^ 2 := by
          intro i
          rw [hhat]
          simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, mul_one, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos]
          ring
        simp only [this]
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq ξ]
        ring
      rw [e, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have hp : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
      have h3 : K ^ 2 ≤ ‖ξ‖ ^ 2 := by gcongr
      calc ‖𝓕 f ξ‖ ^ 2 * K ^ 2 ≤ ‖𝓕 f ξ‖ ^ 2 * ‖ξ‖ ^ 2 := by gcongr
        _ = 1 * ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
  have ii : ∀ i, Integrable fun ξ => ‖𝓕 (h i) ξ‖ ^ 2 := fun i => (memLp_fourier (hh1 i) (hh2 i)).norm.integrable_sq
  have hfin : volume (Metric.closedBall (0 : Space3) K) ≠ ⊤ :=
    (isCompact_closedBall (0 : Space3) K).measure_lt_top.ne
  have i1 : Integrable ((Metric.closedBall (0 : Space3) K).indicator fun _ => D) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hfin)
  have i2 : Integrable fun ξ => (K ^ 2)⁻¹ * ∑ i, ‖𝓕 (h i) ξ‖ ^ 2 :=
    (integrable_finsetSum _ fun i _ => ii i).const_mul _
  rw [← integral_norm_sq_fourier h1 h2]
  calc ∫ ξ, ‖𝓕 f ξ‖ ^ 2 ≤ ∫ ξ, ((Metric.closedBall (0 : Space3) K).indicator (fun _ => D) ξ +
        (K ^ 2)⁻¹ * ∑ i, ‖𝓕 (h i) ξ‖ ^ 2) :=
        integral_mono ((memLp_fourier h1 h2).norm.integrable_sq) (i1.add i2) hpt
    _ = _ := by
        rw [integral_add i1 i2, integral_indicator measurableSet_closedBall, setIntegral_const, integral_const_mul,
          integral_finsetSum _ fun i _ => ii i, smul_eq_mul]
        congr 2
        exact Finset.sum_congr rfl fun i _ => integral_norm_sq_fourier (hh1 i) (hh2 i)

end NavierStokesPrevalence.AubinLions
