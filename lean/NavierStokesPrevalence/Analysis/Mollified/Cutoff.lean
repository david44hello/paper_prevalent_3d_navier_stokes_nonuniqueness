-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Cutoff functions that tend to one -/

lemma partialDerivScalar_dilate {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (r c : ℝ) (k : Fin 3) (x : Space3) :
    partialDerivScalar k (fun y => r * f (c • y)) x = r * c * partialDerivScalar k f (c • x) := by
  have h1 : HasFDerivAt (fun y : Space3 => c • y) (c • ContinuousLinearMap.id ℝ Space3) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul c
  have h2 := (((hf.differentiable (by simp)) (c • x)).hasFDerivAt.comp x h1).const_mul r
  have h3 : fderiv ℝ (fun y => r * f (c • y)) x = r • (fderiv ℝ f (c • x)).comp (c • ContinuousLinearMap.id ℝ Space3) :=
    h2.fderiv
  unfold partialDerivScalar
  rw [h3]
  change r * (fderiv ℝ f (c • x)) (c • basis3 k) = _
  rw [map_smul, smul_eq_mul, mul_assoc]

lemma contDiff_partialDerivScalar {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) :
    ContDiff ℝ ∞ (partialDerivScalar k f) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))

lemma laplacianScalar_eq (f : Space3 → ℝ) (x : Space3) :
    laplacianScalar f x = ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k f) x := rfl

lemma laplacianScalar_dilate {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (r c : ℝ) (x : Space3) :
    laplacianScalar (fun y => r * f (c • y)) x = r * c * c * laplacianScalar f (c • x) := by
  rw [laplacianScalar_eq, laplacianScalar_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : partialDerivScalar k (fun y => r * f (c • y)) = fun y => (r * c) * partialDerivScalar k f (c • y) :=
    funext fun y => partialDerivScalar_dilate hf r c k y
  rw [h1, partialDerivScalar_dilate (contDiff_partialDerivScalar hf k)]

lemma hasCompactSupport_partialDerivScalar {f : Space3 → ℝ} (hf : HasCompactSupport f) (k : Fin 3) :
    HasCompactSupport (partialDerivScalar k f) :=
  (hf.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space3 →L[ℝ] ℝ => L (basis3 k)) rfl

lemma continuous_laplacianScalar {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (laplacianScalar f) := by
  rw [show laplacianScalar f = fun x => ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k f) x from
    funext (laplacianScalar_eq f)]
  exact continuous_finsetSum _ fun k _ => (contDiff_partialDerivScalar (contDiff_partialDerivScalar hf k) k).continuous

lemma hasCompactSupport_laplacianScalar {f : Space3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (laplacianScalar f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx => ?_
  by_contra hnot
  apply hx
  rw [laplacianScalar_eq]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : tsupport (partialDerivScalar k (partialDerivScalar k f)) ⊆ tsupport f := by
    have h2 : ∀ g : Space3 → ℝ, tsupport (partialDerivScalar k g) ⊆ tsupport g := fun g =>
      (tsupport_comp_subset (g := fun L : Space3 →L[ℝ] ℝ => L (basis3 k)) rfl _).trans (tsupport_fderiv_subset ℝ)
    exact (h2 _).trans (h2 _)
  exact image_eq_zero_of_notMem_tsupport fun h => hnot (h1 h)

lemma mul_le_one_of_nonneg {r s : ℝ} (hr : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) : r * s ≤ 1 :=
  (mul_le_mul_of_nonneg_right hr hs).trans (by rw [one_mul]; exact hs1)

lemma exists_time_cutoff (a b : ℝ) (hab : a < b) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
    (∀ t, 0 ≤ ρ t) ∧ (∀ t, ρ t ≤ 1) ∧ ∀ t ∈ Set.Ioo (a - 1) (b + 1), ρ t = 1 := by
  let ρ : ContDiffBump ((a + b) / 2 : ℝ) := ⟨(b - a) / 2 + 1, (b - a) / 2 + 2, by linarith, by linarith⟩
  refine ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, fun t => ρ.nonneg, fun t => ρ.le_one, fun t ht => ?_⟩
  refine ρ.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> simp only [ρ] <;> linarith [ht.1, ht.2]

lemma exists_space_cutoff : ∃ χ : Space3 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ χ 0 = 1 ∧ ∀ x, χ x ≠ 0 → ‖x‖ < 2 := by
  let χ : ContDiffBump (0 : Space3) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun t => χ.nonneg, fun t => χ.le_one,
    χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), fun x hx => ?_⟩
  have : x ∈ Function.support (χ : Space3 → ℝ) := hx
  rw [χ.support_eq] at this
  exact mem_ball_zero_iff.1 this

/-- Smooth cutoff functions `φ_n(t, x)` that are constant in time on `[a, b]` and tend to one, while the space derivatives
tend to zero. -/
theorem exists_cutoffs (a b : ℝ) (hab : a < b) : ∃ (φ : ℕ → ℝ × Space3 → ℝ) (C : ℝ),
    (∀ n, ContDiff ℝ ∞ (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n, ∀ t ∈ Set.Icc a b, ∀ x, timeDerivScalar (φ n) t x = 0) ∧
    (∀ n t x, |φ n (t, x)| ≤ C) ∧
    (∀ t ∈ Set.Icc a b, ∀ x, Tendsto (fun n => φ n (t, x)) atTop (𝓝 1)) ∧
    (∀ n, Continuous fun tx : ℝ × Space3 => laplacianScalar (fun y => φ n (tx.1, y)) tx.2) ∧
    (∀ n t x, |laplacianScalar (fun y => φ n (t, y)) x| ≤ C) ∧
    (∀ t x, Tendsto (fun n => laplacianScalar (fun y => φ n (t, y)) x) atTop (𝓝 0)) ∧
    (∀ n k, Continuous fun tx : ℝ × Space3 => partialDerivScalar k (fun y => φ n (tx.1, y)) tx.2) ∧
    (∀ n k t x, |partialDerivScalar k (fun y => φ n (t, y)) x| ≤ C) ∧
    (∀ k t x, Tendsto (fun n => partialDerivScalar k (fun y => φ n (t, y)) x) atTop (𝓝 0)) := by
  obtain ⟨ρ, hρ, hρs, hρ0, hρ1, hρe⟩ := exists_time_cutoff a b hab
  obtain ⟨χ, hχ, hχs, hχ0, hχ1, hχe, hχ2⟩ := exists_space_cutoff
  obtain ⟨c, hc0, hc1, hclim⟩ : ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ (∀ n, c n ≤ 1) ∧ Tendsto c atTop (𝓝 0) :=
    ⟨fun n => 1 / ((n : ℝ) + 1), fun n => by positivity,
      fun n => (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]),
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨C1, hC1⟩ := (hasCompactSupport_laplacianScalar hχs).exists_bound_of_continuous
    (continuous_laplacianScalar hχ)
  have hC2' : ∀ k : Fin 3, ∃ C, ∀ x, ‖partialDerivScalar k χ x‖ ≤ C := fun k =>
    (hasCompactSupport_partialDerivScalar hχs k).exists_bound_of_continuous
      (contDiff_partialDerivScalar hχ k).continuous
  choose C2 hC2 using hC2'
  have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC2p : ∀ k, 0 ≤ C2 k := fun k => (norm_nonneg _).trans (hC2 k 0)
  let C : ℝ := 1 + C1 + ∑ k, C2 k
  have hsum : 0 ≤ ∑ k, C2 k := Finset.sum_nonneg fun k _ => hC2p k
  have hCk : ∀ k, C2 k ≤ C := fun k => by
    have := Finset.single_le_sum (fun k _ => hC2p k) (Finset.mem_univ k)
    simp only [C]; linarith
  let φ : ℕ → ℝ × Space3 → ℝ := fun n tx => ρ tx.1 * χ (c n • tx.2)
  have hlap : ∀ n t x, laplacianScalar (fun y => φ n (t, y)) x = ρ t * c n * c n * laplacianScalar χ (c n • x) :=
    fun n t x => laplacianScalar_dilate hχ (ρ t) (c n) x
  have hpd : ∀ n k t x, partialDerivScalar k (fun y => φ n (t, y)) x = ρ t * c n * partialDerivScalar k χ (c n • x) :=
    fun n k t x => partialDerivScalar_dilate hχ (ρ t) (c n) k x
  refine ⟨φ, C, fun n => ?_, fun n => ?_, fun n t ht x => ?_, fun n t x => ?_, fun t ht x => ?_, fun n => ?_,
    fun n t x => ?_, fun t x => ?_, fun n k => ?_, fun n k t x => ?_, fun k t x => ?_⟩
  · exact (hρ.comp contDiff_fst).mul (hχ.comp (contDiff_snd.const_smul (c n)))
  · refine HasCompactSupport.of_support_subset_isCompact
      ((hρs.isCompact).prod (isCompact_closedBall (0 : Space3) (2 * (c n)⁻¹))) ?_
    rintro ⟨t, x⟩ htx
    have h1 : ρ t ≠ 0 := left_ne_zero_of_mul htx
    have h2 : χ (c n • x) ≠ 0 := right_ne_zero_of_mul htx
    refine ⟨subset_tsupport _ h1, ?_⟩
    have h3 := hχ2 _ h2
    rw [norm_smul, Real.norm_of_nonneg (hc0 n).le] at h3
    rw [mem_closedBall_zero_iff, ← div_eq_mul_inv, le_div_iff₀ (hc0 n), mul_comm]
    exact h3.le
  · have h1 : (fun s : ℝ => φ n (s, x)) =ᶠ[𝓝 t] fun _ => χ (c n • x) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [ht.1], by linarith [ht.2]⟩ : t ∈ Set.Ioo (a - 1) (b + 1))]
        with s hs
      simp only [φ, hρe s hs, one_mul]
    unfold timeDerivScalar
    rw [h1.deriv_eq, deriv_const]
  · have h1 : |ρ t * χ (c n • x)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hρ0 t) (hχ0 _))]
      exact mul_le_one_of_nonneg (hρ1 t) (hχ0 _) (hχ1 _)
    refine h1.trans ?_
    simp only [C]; linarith
  · have h1 : ρ t = 1 := hρe t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : Tendsto (fun n => c n • x) atTop (𝓝 0) := by simpa using hclim.smul_const x
    have h3 : Tendsto (fun n => χ (c n • x)) atTop (𝓝 (χ 0)) := (hχ.continuous.tendsto 0).comp h2
    simpa only [φ, h1, one_mul, hχe] using h3
  · simp only [hlap]
    exact (((hρ.continuous.comp continuous_fst).mul continuous_const).mul continuous_const).mul
      ((continuous_laplacianScalar hχ).comp (continuous_snd.const_smul (c n)))
  · rw [hlap, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (hρ0 t) (hc0 n).le) (hc0 n).le)]
    have h1 : ρ t * c n * c n ≤ 1 := mul_le_one_of_nonneg (mul_le_one_of_nonneg (hρ1 t) (hc0 n).le (hc1 n)) (hc0 n).le (hc1 n)
    calc _ ≤ 1 * C1 := mul_le_mul h1 (hC1 _) (abs_nonneg _) zero_le_one
      _ ≤ C := by simp only [C]; linarith
  · simp only [hlap]
    refine squeeze_zero_norm (a := fun n => c n * C1) (fun n => ?_) (by simpa using hclim.mul_const C1)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hρ0 t) (hc0 n).le) (hc0 n).le)]
    refine mul_le_mul ?_ (hC1 _) (norm_nonneg _) (hc0 n).le
    calc ρ t * c n * c n ≤ 1 * c n :=
          mul_le_mul_of_nonneg_right (mul_le_one_of_nonneg (hρ1 t) (hc0 n).le (hc1 n)) (hc0 n).le
      _ = c n := one_mul _
  · simp only [hpd]
    exact ((hρ.continuous.comp continuous_fst).mul continuous_const).mul
      ((contDiff_partialDerivScalar hχ k).continuous.comp (continuous_snd.const_smul (c n)))
  · rw [hpd, abs_mul, abs_of_nonneg (mul_nonneg (hρ0 t) (hc0 n).le)]
    calc _ ≤ 1 * C2 k := mul_le_mul (mul_le_one_of_nonneg (hρ1 t) (hc0 n).le (hc1 n)) (hC2 k _) (abs_nonneg _) zero_le_one
      _ ≤ C := by rw [one_mul]; exact hCk k
  · simp only [hpd]
    refine squeeze_zero_norm (a := fun n => c n * C2 k) (fun n => ?_) (by simpa using hclim.mul_const (C2 k))
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hρ0 t) (hc0 n).le)]
    refine mul_le_mul ?_ (hC2 k _) (norm_nonneg _) (hc0 n).le
    calc ρ t * c n ≤ 1 * c n := mul_le_mul_of_nonneg_right (hρ1 t) (hc0 n).le
      _ = c n := one_mul _

end NavierStokesPrevalence.Mollified
