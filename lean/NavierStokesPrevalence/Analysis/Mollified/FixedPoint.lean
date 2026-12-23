-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal NNReal Nat
open MeasureTheory Filter Topology

/-! # A fixed point for maps of Volterra type -/

lemma volterra_step {a t K d : ℝ} (hat : a ≤ t) (n : ℕ) :
    K * ∫ s in Set.Ioo a t, (K * (s - a)) ^ n / n ! * d = (K * (t - a)) ^ (n + 1) / (n + 1)! * d := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat]
  have h1 : ∀ s : ℝ, (K * (s - a)) ^ n / n ! * d = K ^ n / n ! * d * (s - a) ^ n := fun s => by rw [mul_pow]; ring
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun s => s ^ n), integral_pow,
    Nat.factorial_succ]
  have h2 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h3 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero, mul_pow]
  field_simp
  ring

/-- A map on `C([a, b]; H)` that satisfies an integral Lipschitz bound of Volterra type has a fixed point. -/
theorem exists_volterra_fixedPoint {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] {a b : ℝ} (hab : a ≤ b)
    (Φ : C(Set.Icc a b, H) → C(Set.Icc a b, H)) {K : ℝ} (hK : 0 ≤ K)
    (hΦ : ∀ w w' : C(Set.Icc a b, H), ∀ t : Set.Icc a b,
      ‖Φ w t - Φ w' t‖ ^ 2 ≤ K * ∫ s in Set.Ioo a (t : ℝ), ‖w (Set.projIcc a b hab s) - w' (Set.projIcc a b hab s)‖ ^ 2) :
    ∃ w, Φ w = w := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  have hiter : ∀ (n : ℕ) (w w' : C(Set.Icc a b, H)) (t : Set.Icc a b),
      ‖Φ^[n] w t - Φ^[n] w' t‖ ^ 2 ≤ (K * ((t : ℝ) - a)) ^ n / n ! * dist w w' ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro w w' t
      have h1 : ‖w t - w' t‖ ≤ dist w w' := by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist t
      simpa using pow_le_pow_left₀ (norm_nonneg _) h1 2
    | succ n ih =>
      intro w w' t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← volterra_step t.2.1 n]
      refine (hΦ _ _ t).trans (mul_le_mul_of_nonneg_left ?_ hK)
      refine integral_mono_of_nonneg (Eventually.of_forall fun s => sq_nonneg _) ?_ ?_
      · refine (Continuous.integrableOn_Icc (a := a) (b := (t : ℝ)) ?_).mono_set Set.Ioo_subset_Icc_self
        fun_prop
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have h2 := ih w w' (Set.projIcc a b hab s)
        rw [Set.projIcc_of_mem hab ⟨hs.1.le, hs.2.le.trans t.2.2⟩] at h2 ⊢
        exact h2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (K * (b - a)) ^ n / n ! < 1 / 4 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * (b - a))).eventually (gt_mem_nhds (by norm_num))).exists
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hc : ContractingWith (1 / 2 : ℝ≥0) Φ^[n] := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    rw [dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (hiter n w w' t).trans ?_
    have h3 : (K * ((t : ℝ) - a)) ^ n / n ! ≤ 1 / 4 := by
      refine le_trans ?_ hn.le
      have h4 : 0 ≤ K * ((t : ℝ) - a) := mul_nonneg hK (sub_nonneg.2 t.2.1)
      have h5 : K * ((t : ℝ) - a) ≤ K * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hK
      gcongr
    calc _ ≤ 1 / 4 * dist w w' ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = (((1 / 2 : ℝ≥0) : ℝ) * dist w w') ^ 2 := by push_cast; ring
  exact ⟨_, hc.isFixedPt_fixedPoint_iterate⟩

end NavierStokesPrevalence.Mollified
