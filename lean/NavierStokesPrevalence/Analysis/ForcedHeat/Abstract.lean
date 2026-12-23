-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ForcedHeat

open scoped Topology ENNReal
open MeasureTheory Filter Set ContinuousLinearMap

/-! # Parabolic equations `v' = -D† (D v - g)` in a Hilbert space

`D` is given by bounded truncations `D n`. The forcing `g` is square-integrable in time. -/

section Ode
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Linear equations with a bounded operator and a continuous forcing have global solutions. -/
theorem exists_linear_ode (A : H →L[ℝ] H) {f : ℝ → H} (hf : Continuous f) (σ : ℝ) (z : H) :
    ∃ u : ℝ → H, u σ = z ∧ ∀ t, HasDerivAt u (A (u t) + f t) t := by
  let _ : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hE : ∀ t : ℝ, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A)) (A * NormedSpace.exp (t • A)) t :=
    fun t => hasDerivAt_exp_smul_const' A t
  have hEc : Continuous (fun r : ℝ => NormedSpace.exp (r • A)) :=
    continuous_iff_continuousAt.2 fun t => (hE t).continuousAt
  have hinv : ∀ r : ℝ, NormedSpace.exp ((r - σ) • A) * NormedSpace.exp ((σ - r) • A) = 1 := by
    intro r
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
    simp
  have hint : Continuous (fun s : ℝ => NormedSpace.exp ((σ - s) • A) (f s)) :=
    (hEc.comp (continuous_const.sub continuous_id)).clm_apply hf
  refine ⟨fun t => NormedSpace.exp ((t - σ) • A) (z + ∫ s in σ..t, NormedSpace.exp ((σ - s) • A) (f s)), ?_, ?_⟩
  · simp
  · intro t
    have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((r - σ) • A)) (A * NormedSpace.exp ((t - σ) • A)) t := by
      simpa using (hE (t - σ)).comp_sub_const t σ
    have h2 : HasDerivAt (fun r : ℝ => z + ∫ s in σ..r, NormedSpace.exp ((σ - s) • A) (f s))
        (NormedSpace.exp ((σ - t) • A) (f t)) t :=
      (intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable _ _)
        (hint.stronglyMeasurableAtFilter _ _) hint.continuousAt).const_add z
    have h3 := h1.clm_apply h2
    convert h3 using 1
    rw [← mul_apply_eq_comp (NormedSpace.exp ((t - σ) • A)), hinv t]
    simp

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The energy identity for a solution with a bounded operator. -/
theorem energy_identity_bounded {D : H →L[ℝ] K} {g : ℝ → K} (hg : Continuous g) {v : ℝ → H}
    (hv : ∀ t, HasDerivAt v (-(adjoint D) (D (v t) - g t)) t) (σ t : ℝ) :
    (1 / 2 : ℝ) * ‖v t‖ ^ 2 + ∫ s in σ..t, ‖D (v s)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖v σ‖ ^ 2 + ∫ s in σ..t, inner ℝ (g s) (D (v s)) := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hDc : Continuous (fun s => D (v s)) := D.continuous.comp hvc
  have hd : ∀ s, HasDerivAt (fun r => (1 / 2 : ℝ) * ‖v r‖ ^ 2)
      (inner ℝ (g s) (D (v s)) - ‖D (v s)‖ ^ 2) s := by
    intro s
    have h := ((hv s).norm_sq).const_mul (1 / 2 : ℝ)
    convert h using 1
    rw [inner_neg_right, adjoint_inner_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm (g s)]
    ring
  have h1 : Continuous (fun s => inner ℝ (g s) (D (v s))) := hg.inner hDc
  have h2 : Continuous (fun s => ‖D (v s)‖ ^ 2) := hDc.norm.pow 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((h1.sub h2).intervalIntegrable σ t)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at h
  linarith

/-- The energy estimate for a solution with a bounded operator. -/
theorem energy_estimate_bounded {D : H →L[ℝ] K} {g : ℝ → K} (hg : Continuous g) {v : ℝ → H}
    (hv : ∀ t, HasDerivAt v (-(adjoint D) (D (v t) - g t)) t) {σ t : ℝ} (ht : σ ≤ t) :
    ‖v t‖ ^ 2 + ∫ s in σ..t, ‖D (v s)‖ ^ 2 ≤ ‖v σ‖ ^ 2 + ∫ s in σ..t, ‖g s‖ ^ 2 := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hDc : Continuous (fun s => D (v s)) := D.continuous.comp hvc
  have h := energy_identity_bounded hg hv σ t
  have h1 : Continuous (fun s => inner ℝ (g s) (D (v s))) := hg.inner hDc
  have h2 : Continuous (fun s => ‖D (v s)‖ ^ 2) := hDc.norm.pow 2
  have h3 : Continuous (fun s => ‖g s‖ ^ 2) := hg.norm.pow 2
  have h4 : ∫ s in σ..t, inner ℝ (g s) (D (v s)) ≤
      ∫ s in σ..t, ((1 / 2 : ℝ) * ‖g s‖ ^ 2 + (1 / 2 : ℝ) * ‖D (v s)‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on ht (h1.intervalIntegrable _ _)
      (((h3.const_mul _).add (h2.const_mul _)).intervalIntegrable _ _) fun s _ => ?_
    have := real_inner_le_norm (g s) (D (v s))
    nlinarith [sq_nonneg (‖g s‖ - ‖D (v s)‖)]
  rw [intervalIntegral.integral_add ((h3.const_mul _).intervalIntegrable _ _)
    ((h2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h4
  linarith

/-- Compatibility of the bounded truncations `D n` of an unbounded operator `D` with truncations `P n`, `Q n`. -/
structure TruncSystem (D : ℕ → H →L[ℝ] K) (P : ℕ → H →L[ℝ] H) (Q : ℕ → K →L[ℝ] K) : Prop where
  D_P : ∀ n m : ℕ, n ≤ m → ∀ x : H, D m (P n x) = D n x
  Q_D : ∀ n m : ℕ, n ≤ m → ∀ x : H, Q n (D m x) = D n x
  Q_idem : ∀ (n : ℕ) (y : K), Q n (Q n y) = Q n y
  P_symm : ∀ (n : ℕ) (x x' : H), inner ℝ (P n x) x' = inner ℝ x (P n x')
  Q_symm : ∀ (n : ℕ) (y y' : K), inner ℝ (Q n y) y' = inner ℝ y (Q n y')
  Q_norm : ∀ (n : ℕ) (y : K), ‖Q n y‖ ≤ ‖y‖
  P_tendsto : ∀ x : H, Tendsto (fun n => P n x) atTop (𝓝 x)
  Q_tendsto : ∀ y : K, Tendsto (fun n => Q n y) atTop (𝓝 y)

variable {D : ℕ → H →L[ℝ] K} {P : ℕ → H →L[ℝ] H} {Q : ℕ → K →L[ℝ] K}

theorem TruncSystem.P_adjoint (h : TruncSystem D P Q) (n : ℕ) (y : K) :
    P n (adjoint (D n) y) = adjoint (D n) y := by
  refine ext_inner_right ℝ fun x => ?_
  rw [h.P_symm, adjoint_inner_left, adjoint_inner_left, h.D_P n n le_rfl]

theorem TruncSystem.adjoint_Q (h : TruncSystem D P Q) {n m : ℕ} (hnm : n ≤ m) (y : K) :
    adjoint (D m) (Q n y) = adjoint (D n) y := by
  refine ext_inner_right ℝ fun x => ?_
  rw [adjoint_inner_left, adjoint_inner_left, h.Q_symm, h.Q_D n m hnm]

/-- Solutions of the truncated problem. -/
theorem TruncSystem.exists_regular (h : TruncSystem D P Q) (n : ℕ) (σ : ℝ) (z : H) {g : ℝ → K} (hg : Continuous g)
    (hQg : ∀ t, Q n (g t) = g t) :
    ∃ v : ℝ → H, v σ = P n z ∧ (∀ m, n ≤ m → ∀ t, D m (v t) = D n (v t)) ∧
      ∀ m, n ≤ m → ∀ t, HasDerivAt v (-(adjoint (D m)) (D m (v t) - g t)) t := by
  obtain ⟨u, hu0, hu⟩ := exists_linear_ode (-((adjoint (D n)) ∘L (D n))) (f := fun t => adjoint (D n) (g t))
    ((adjoint (D n)).continuous.comp hg) σ z
  have hD : ∀ m, n ≤ m → ∀ t, D m (P n (u t)) = D n (P n (u t)) := by
    intro m hm t
    rw [h.D_P n m hm, h.D_P n n le_rfl]
  refine ⟨fun t => P n (u t), by simp [hu0], hD, ?_⟩
  intro m hm t
  have h1 := (P n).hasFDerivAt.comp_hasDerivAt t (hu t)
  refine h1.congr_deriv ?_
  rw [hD m hm]
  have h2 : D n (P n (u t)) - g t = Q n (D n (P n (u t)) - g t) := by
    rw [map_sub, h.Q_D n n le_rfl, hQg]
  rw [h2, h.adjoint_Q hm, h.D_P n n le_rfl]
  simp [h.P_adjoint, map_sub]
  abel

end Ode

end NavierStokesPrevalence.ForcedHeat
