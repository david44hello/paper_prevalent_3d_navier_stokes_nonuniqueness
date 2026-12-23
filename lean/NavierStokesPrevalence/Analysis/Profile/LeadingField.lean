-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Profile.Potential
public import NavierStokesPrevalence.Analysis.Profile.Radial
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ProfileAux

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The explicit leading field and its regularizations -/

/-- The cubic numerator `(x₀ (r² - z²), x₁ (r² - z²), -2 z³)`. -/
noncomputable def leadNum (x : Space3) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => x 0 * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2)
    | ⟨1, _⟩ => x 1 * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2)
    | ⟨2, _⟩ => -2 * x 2 ^ 3

/-- The regularized field `130 (|x|² + ε)⁻² N(x)`; at `ε = 0` it is the leading field. -/
noncomputable def leadReg (ε : ℝ) (x : Space3) : Space3 := (130 / (‖x‖ ^ 2 + ε) ^ 2) • leadNum x

lemma leadNum_zero (x : Space3) : leadNum x 0 = x 0 * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) := rfl
lemma leadNum_one (x : Space3) : leadNum x 1 = x 1 * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) := rfl
lemma leadNum_two (x : Space3) : leadNum x 2 = -2 * x 2 ^ 3 := rfl

lemma norm_sq_space3 (x : Space3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space3 => x i) := contDiff_component contDiff_id i

lemma contDiff_leadNum : ContDiff ℝ ∞ leadNum := by
  have hrad : ContDiff ℝ ∞ (fun x : Space3 => x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) :=
    (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).sub ((contDiff_coord 2).pow 2)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_coord 0).mul hrad
  · exact (contDiff_coord 1).mul hrad
  · exact contDiff_const.mul ((contDiff_coord 2).pow 3)

lemma contDiffAt_leadCoef {ε : ℝ} {x : Space3} (hx : ‖x‖ ^ 2 + ε ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Space3 => 130 / (‖y‖ ^ 2 + ε) ^ 2) x :=
  contDiffAt_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2).contDiffAt (pow_ne_zero 2 hx)

lemma contDiffAt_leadReg {ε : ℝ} {x : Space3} (hx : ‖x‖ ^ 2 + ε ≠ 0) : ContDiffAt ℝ ∞ (leadReg ε) x :=
  (contDiffAt_leadCoef hx).smul contDiff_leadNum.contDiffAt

lemma contDiff_leadReg {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (leadReg ε) :=
  contDiff_iff_contDiffAt.2 fun x => contDiffAt_leadReg (by positivity)

lemma norm_leadNum_le (x : Space3) : ‖leadNum x‖ ≤ 2 * ‖x‖ ^ 3 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq : (2 * ‖x‖ ^ 3) ^ 2 = 4 * (‖x‖ ^ 2) ^ 3 := by ring
  rw [hsq, norm_sq_space3 (leadNum x), norm_sq_space3 x, leadNum_zero, leadNum_one, leadNum_two]
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have h2 := sq_nonneg (x 2)
  generalize hp : x 0 ^ 2 = pp at *
  generalize hq : x 1 ^ 2 = qq at *
  generalize hr : x 2 ^ 2 = rr at *
  have hlhs : (x 0 * (pp + qq - rr)) ^ 2 + (x 1 * (pp + qq - rr)) ^ 2 + (-2 * x 2 ^ 3) ^ 2
      = (pp + qq) * (pp + qq - rr) ^ 2 + 4 * rr ^ 3 := by
    rw [← hp, ← hq, ← hr]
    ring
  rw [hlhs]
  have hs : 0 ≤ pp + qq := by positivity
  generalize pp + qq = ss at *
  nlinarith [mul_nonneg hs h2, mul_nonneg (mul_nonneg hs h2) hs, mul_nonneg (mul_nonneg hs h2) h2, pow_nonneg hs 3,
    pow_nonneg h2 3]

lemma norm_leadReg_le {ε : ℝ} (hε : 0 ≤ ε) (x : Space3) : ‖leadReg ε x‖ ≤ 260 * ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hnum : leadNum 0 = 0 := norm_le_zero_iff.1 ((norm_leadNum_le 0).trans (by simp))
    simp [leadReg, hnum]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [leadReg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hden : (‖x‖ ^ 2) ^ 2 ≤ (‖x‖ ^ 2 + ε) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc 130 / (‖x‖ ^ 2 + ε) ^ 2 * ‖leadNum x‖ ≤ 130 / (‖x‖ ^ 2) ^ 2 * (2 * ‖x‖ ^ 3) :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden) (norm_leadNum_le x) (norm_nonneg _) (by positivity)
    _ = 260 * ‖x‖⁻¹ := by
        field_simp
        ring

/-! ## The divergence -/

lemma hasFDerivAt_coord (i : Fin 3) (x : Space3) :
    HasFDerivAt (fun y : Space3 => y i) (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt

lemma proj_basis3 (i j : Fin 3) : (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) (basis3 j) = if i = j then 1 else 0 := by
  simp [basis3]

lemma hasFDerivAt_sqDiff (x : Space3) : HasFDerivAt (fun y : Space3 => y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2)
    ((2 * x 0) • (EuclideanSpace.proj 0 : Space3 →L[ℝ] ℝ) + (2 * x 1) • (EuclideanSpace.proj 1 : Space3 →L[ℝ] ℝ)
      - (2 * x 2) • (EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ)) x := by
  have h0 := (hasFDerivAt_coord 0 x).pow 2
  have h1 := (hasFDerivAt_coord 1 x).pow 2
  have h2 := (hasFDerivAt_coord 2 x).pow 2
  refine ((h0.add h1).sub h2).congr_fderiv ?_
  simp

lemma divVec_leadNum (x : Space3) : divVec leadNum x = 4 * (x 0 ^ 2 + x 1 ^ 2) - 8 * x 2 ^ 2 := by
  have h0 : partialDerivScalar 0 (fun y => leadNum y 0) x = (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) + 2 * x 0 ^ 2 := by
    have hd := ((hasFDerivAt_coord 0 x).mul (hasFDerivAt_sqDiff x)).fderiv
    change fderiv ℝ (fun y : Space3 => y 0 * (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2)) x (basis3 0) = _
    refine (congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 0)) hd).trans ?_
    simp only [add_apply, sub_apply, smul_apply, proj_basis3, smul_eq_mul]
    norm_num
    ring
  have h1 : partialDerivScalar 1 (fun y => leadNum y 1) x = (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) + 2 * x 1 ^ 2 := by
    have hd := ((hasFDerivAt_coord 1 x).mul (hasFDerivAt_sqDiff x)).fderiv
    change fderiv ℝ (fun y : Space3 => y 1 * (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2)) x (basis3 1) = _
    refine (congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 1)) hd).trans ?_
    simp only [add_apply, sub_apply, smul_apply, proj_basis3, smul_eq_mul]
    norm_num
    ring
  have h2 : partialDerivScalar 2 (fun y => leadNum y 2) x = -6 * x 2 ^ 2 := by
    have hd := (((hasFDerivAt_coord 2 x).pow 3).const_mul (-2)).fderiv
    change fderiv ℝ (fun y : Space3 => -2 * y 2 ^ 3) x (basis3 2) = _
    refine (congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 2)) hd).trans ?_
    simp only [smul_apply, proj_basis3, smul_eq_mul]
    norm_num
    ring
  rw [divVec, Fin.sum_univ_three, h0, h1, h2]
  ring

lemma partialDerivScalar_leadCoef {ε : ℝ} {x : Space3} (hx : ‖x‖ ^ 2 + ε ≠ 0) (i : Fin 3) :
    partialDerivScalar i (fun y : Space3 => 130 / (‖y‖ ^ 2 + ε) ^ 2) x = -520 * x i / (‖x‖ ^ 2 + ε) ^ 3 := by
  have hn : HasFDerivAt (fun y : Space3 => ‖y‖ ^ 2 + ε) (2 • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).add_const ε
  have hout : HasDerivAt (fun s : ℝ => 130 / s ^ 2) (-260 / (‖x‖ ^ 2 + ε) ^ 3) (‖x‖ ^ 2 + ε) := by
    have hpow := (hasDerivAt_const (‖x‖ ^ 2 + ε) (130 : ℝ)).div (hasDerivAt_pow 2 (‖x‖ ^ 2 + ε)) (pow_ne_zero 2 hx)
    convert hpow using 1
    field_simp
    norm_num
  have hd := (hout.comp_hasFDerivAt x hn).fderiv
  refine (congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) hd).trans ?_
  have hin : (innerSL ℝ x) (basis3 i) = x i := inner_basis3 x i
  simp only [smul_apply, hin, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

lemma divVec_smul {g : Space3 → ℝ} {v : Space3 → Space3} {x : Space3} (hg : DifferentiableAt ℝ g x) (hv : ContDiff ℝ ∞ v) :
    divVec (fun y => g y • v y) x = g x * divVec v x + ∑ i : Fin 3, partialDerivScalar i g x * v x i := by
  rw [divVec, divVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvi : DifferentiableAt ℝ (fun y => v y i) x := (contDiff_component hv i).differentiable (by simp) x
  have hd := (hg.hasFDerivAt.mul hvi.hasFDerivAt).fderiv
  refine (congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 i)) hd).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  unfold partialDerivScalar
  ring

lemma divVec_leadReg {ε : ℝ} {x : Space3} (hx : ‖x‖ ^ 2 + ε ≠ 0) :
    divVec (leadReg ε) x = 520 * ε * (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2) / (‖x‖ ^ 2 + ε) ^ 3 := by
  have hsplit := divVec_smul ((contDiffAt_leadCoef hx).differentiableAt (by simp)) contDiff_leadNum
  refine hsplit.trans ?_
  rw [Fin.sum_univ_three, partialDerivScalar_leadCoef hx, partialDerivScalar_leadCoef hx, partialDerivScalar_leadCoef hx,
    divVec_leadNum, leadNum_zero, leadNum_one, leadNum_two]
  have hnorm := norm_sq_space3 x
  field_simp
  rw [hnorm]
  ring

/-! ## The weak divergence across the origin -/

lemma integral_inner_gradScalar_eq {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    ∫ x : Space3, inner ℝ (v x) (gradScalar φ x) = -∫ x : Space3, divVec v x * φ x := by
  have hdφ : ∀ i : Fin 3, Continuous (partialDerivScalar i φ) := fun i => (contDiff_partialDerivScalar hφ.1 i).continuous
  have hdv : ∀ i : Fin 3, Continuous (partialDerivScalar i (fun y => v y i)) :=
    fun i => (contDiff_partialDerivScalar (contDiff_component hv i) i).continuous
  have hin : ∀ x : Space3, inner ℝ (v x) (gradScalar φ x) = ∑ i : Fin 3, v x i * partialDerivScalar i φ x := by
    intro x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change partialDerivScalar i φ x * v x i = _
    ring
  simp_rw [hin, divVec, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_mul_of_compact (contDiff_component hv i).continuous (hdφ i)
      (hasCompactSupport_partialDerivScalar hφ.2 i),
    integral_finsetSum _ fun i _ => integrable_mul_of_compact (hdv i) hφ.1.continuous hφ.2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_mul_partialDerivScalar (contDiff_component hv i) hφ i

lemma abs_divVec_leadReg_le {ε : ℝ} (hε : 0 < ε) (x : Space3) (hx : x ≠ 0) :
    |divVec (leadReg ε) x| ≤ 1040 * (‖x‖ ^ 2)⁻¹ := by
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  rw [divVec_leadReg (by positivity), abs_div, abs_of_pos (show 0 < (‖x‖ ^ 2 + ε) ^ 3 by positivity),
    div_le_iff₀ (by positivity), abs_mul, abs_of_pos (show 0 < 520 * ε by positivity)]
  have hquad : |x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2| ≤ 2 * ‖x‖ ^ 2 := by
    rw [norm_sq_space3 x, abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hcube : ε * (‖x‖ ^ 2) ^ 2 ≤ (‖x‖ ^ 2 + ε) ^ 3 := by
    generalize ‖x‖ ^ 2 = nn at *
    nlinarith [mul_pos hn hε, mul_pos (mul_pos hn hε) hn, mul_pos (mul_pos hn hε) hε, pow_pos hn 3, pow_pos hε 3]
  calc 520 * ε * |x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2| ≤ 520 * ε * (2 * ‖x‖ ^ 2) := by gcongr
    _ = 1040 * (‖x‖ ^ 2)⁻¹ * (ε * (‖x‖ ^ 2) ^ 2) := by
        field_simp
        ring
    _ ≤ 1040 * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2 + ε) ^ 3 := by gcongr

/-- A compactly supported continuous function is dominated by a constant on a ball and vanishes off it. -/
lemma exists_ball_bound {F : Type*} [NormedAddCommGroup F] {f : Space3 → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ RR MM : ℝ, 1 ≤ RR ∧ 0 ≤ MM ∧ (∀ x, ‖f x‖ ≤ MM) ∧ ∀ x, x ∉ Metric.ball (0 : Space3) RR → f x = 0 := by
  obtain ⟨MM, hMM⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨rr, hrr⟩ := hc.isCompact.isBounded.subset_ball (0 : Space3)
  refine ⟨max rr 1, MM, le_max_right _ _, (norm_nonneg _).trans (hMM 0), hMM, fun x hx => ?_⟩
  by_contra hne
  exact hx (Metric.ball_subset_ball (le_max_left _ _) (hrr (subset_tsupport f hne)))

lemma tendsto_leadReg {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0)) {x : Space3} (hx : x ≠ 0) :
    Tendsto (fun n => leadReg (eps n) x) atTop (𝓝 (leadReg 0 x)) := by
  have hn : ‖x‖ ^ 2 + 0 ≠ 0 := by
    have := norm_pos_iff.2 hx
    positivity
  have hsum : Tendsto (fun n => (‖x‖ ^ 2 + eps n) ^ 2) atTop (𝓝 ((‖x‖ ^ 2 + 0) ^ 2)) := (tendsto_const_nhds.add heps).pow 2
  exact (tendsto_const_nhds.div hsum (pow_ne_zero 2 hn)).smul_const (leadNum x)

lemma tendsto_divVec_leadReg {eps : ℕ → ℝ} (hpos : ∀ n, 0 < eps n) (heps : Tendsto eps atTop (𝓝 0)) {x : Space3} (hx : x ≠ 0) :
    Tendsto (fun n => divVec (leadReg (eps n)) x) atTop (𝓝 0) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hform : ∀ n, divVec (leadReg (eps n)) x
      = 520 * eps n * (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2) / (‖x‖ ^ 2 + eps n) ^ 3 :=
    fun n => divVec_leadReg (by have := hpos n; positivity)
  simp_rw [hform]
  have hnum : Tendsto (fun n => 520 * eps n * (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2)) atTop
      (𝓝 (520 * 0 * (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2))) := (tendsto_const_nhds.mul heps).mul_const _
  have hden : Tendsto (fun n => (‖x‖ ^ 2 + eps n) ^ 3) atTop (𝓝 ((‖x‖ ^ 2 + 0) ^ 3)) := (tendsto_const_nhds.add heps).pow 3
  have hquot := hnum.div hden (by positivity)
  have hzero : 520 * 0 * (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2) / (‖x‖ ^ 2 + 0) ^ 3 = 0 := by simp
  rw [hzero] at hquot
  exact hquot

lemma integrable_ball_weight (RR AA : ℝ) :
    Integrable ((Metric.ball (0 : Space3) RR).indicator fun x => AA * (‖x‖ ^ 2)⁻¹) :=
  (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 ((integrableOn_inv_norm_sq RR).const_mul AA)

theorem leadReg_weak_div_free {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    ∫ x : Space3, inner ℝ (leadReg 0 x) (gradScalar φ x) = 0 := by
  obtain ⟨R1, M1, hR1, hM1, hb1, hz1⟩ :=
    exists_ball_bound (contDiff_gradScalar hφ.1).continuous (hasCompactSupport_gradScalar hφ)
  obtain ⟨R2, M2, hR2, hM2, hb2, hz2⟩ := exists_ball_bound hφ.1.continuous hφ.2
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hpos : ∀ n, 0 < eps n := fun n => Nat.one_div_pos_of_nat
  have heps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hleft : Tendsto (fun n => ∫ x : Space3, inner ℝ (leadReg (eps n) x) (gradScalar φ x)) atTop
      (𝓝 (∫ x : Space3, inner ℝ (leadReg 0 x) (gradScalar φ x))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (integrable_ball_weight R1 (260 * R1 * M1)) (fun n => ?_) ?_
    · exact ((contDiff_leadReg (hpos n)).continuous.inner (contDiff_gradScalar hφ.1).continuous).aestronglyMeasurable
    · filter_upwards [ae_ne_zero_space3] with x hx
      by_cases hball : x ∈ Metric.ball (0 : Space3) R1
      · rw [Set.indicator_of_mem hball]
        have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hxR : ‖x‖ ≤ R1 := by simpa using (Metric.mem_ball.1 hball).le
        have hinv : ‖x‖⁻¹ ≤ R1 * (‖x‖ ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          calc ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
            _ ≤ R1 := hxR
        calc ‖inner ℝ (leadReg (eps n) x) (gradScalar φ x)‖ ≤ ‖leadReg (eps n) x‖ * ‖gradScalar φ x‖ := norm_inner_le_norm _ _
          _ ≤ (260 * (R1 * (‖x‖ ^ 2)⁻¹)) * M1 :=
              mul_le_mul ((norm_leadReg_le (hpos n).le x).trans (by gcongr)) (hb1 x) (norm_nonneg _) (by positivity)
          _ = 260 * R1 * M1 * (‖x‖ ^ 2)⁻¹ := by ring
      · rw [Set.indicator_of_notMem hball, hz1 x hball, inner_zero_right, norm_zero]
    · filter_upwards [ae_ne_zero_space3] with x hx
      exact (tendsto_leadReg heps hx).inner tendsto_const_nhds
  have hright : Tendsto (fun n => ∫ x : Space3, divVec (leadReg (eps n)) x * φ x) atTop (𝓝 (∫ _ : Space3, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (integrable_ball_weight R2 (1040 * M2)) (fun n => ?_) ?_
    · exact ((contDiff_divVec (contDiff_leadReg (hpos n))).continuous.mul hφ.1.continuous).aestronglyMeasurable
    · filter_upwards [ae_ne_zero_space3] with x hx
      by_cases hball : x ∈ Metric.ball (0 : Space3) R2
      · rw [Set.indicator_of_mem hball, norm_mul, Real.norm_eq_abs]
        calc |divVec (leadReg (eps n)) x| * ‖φ x‖ ≤ (1040 * (‖x‖ ^ 2)⁻¹) * M2 :=
              mul_le_mul (abs_divVec_leadReg_le (hpos n) x hx) (hb2 x) (norm_nonneg _) (by positivity)
          _ = 1040 * M2 * (‖x‖ ^ 2)⁻¹ := by ring
      · rw [Set.indicator_of_notMem hball, hz2 x hball, mul_zero, norm_zero]
    · filter_upwards [ae_ne_zero_space3] with x hx
      simpa using (tendsto_divVec_leadReg hpos heps hx).mul_const (φ x)
  have hsame : ∀ n, ∫ x : Space3, inner ℝ (leadReg (eps n) x) (gradScalar φ x)
      = -∫ x : Space3, divVec (leadReg (eps n)) x * φ x := fun n => integral_inner_gradScalar_eq (contDiff_leadReg (hpos n)) hφ
  simp_rw [hsame] at hleft
  have huniq := tendsto_nhds_unique hleft hright.neg
  simpa using huniq

/-! ## Homogeneity and the gradient bound -/

lemma leadNum_smul (t : ℝ) (x : Space3) : leadNum (t • x) = t ^ 3 • leadNum x := by
  ext i
  fin_cases i
  · change t * x 0 * ((t * x 0) ^ 2 + (t * x 1) ^ 2 - (t * x 2) ^ 2) = t ^ 3 * (x 0 * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2))
    ring
  · change t * x 1 * ((t * x 0) ^ 2 + (t * x 1) ^ 2 - (t * x 2) ^ 2) = t ^ 3 * (x 1 * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2))
    ring
  · change -2 * (t * x 2) ^ 3 = t ^ 3 * (-2 * x 2 ^ 3)
    ring

lemma leadReg_zero_smul {t : ℝ} (ht : 0 < t) (x : Space3) : leadReg 0 (t • x) = t⁻¹ • leadReg 0 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hnum : leadNum 0 = 0 := norm_le_zero_iff.1 ((norm_leadNum_le 0).trans (by simp))
    simp [leadReg, hnum]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [leadReg, leadReg, leadNum_smul, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, smul_smul, add_zero, add_zero]
  congr 1
  field_simp

lemma contDiffOn_leadReg_zero : ContDiffOn ℝ ∞ (leadReg 0) ({(0 : Space3)}ᶜ) := by
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  exact (contDiffAt_leadReg (by positivity)).contDiffWithinAt

lemma fderiv_leadReg_zero_smul {t : ℝ} (ht : 0 < t) (x : Space3) :
    fderiv ℝ (leadReg 0) (t • x) = (t ^ 2)⁻¹ • fderiv ℝ (leadReg 0) x := by
  have hfun : (fun y : Space3 => leadReg 0 (t • y)) = fun y => t⁻¹ • leadReg 0 y := funext fun y => leadReg_zero_smul ht y
  have hleft : fderiv ℝ (fun y : Space3 => leadReg 0 (t • y)) x = t • fderiv ℝ (leadReg 0) (t • x) := fderiv_comp_smul t
  have hright : fderiv ℝ (fun y : Space3 => t⁻¹ • leadReg 0 y) x = t⁻¹ • fderiv ℝ (leadReg 0) x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := leadReg 0) t⁻¹) x
  rw [hfun, hright] at hleft
  have hmul := congrArg (fun L => t⁻¹ • L) hleft
  simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hmul
  rw [← hmul]
  congr 1
  field_simp

lemma exists_fderiv_leadReg_zero_bound :
    ∃ CC : ℝ, 0 ≤ CC ∧ ∀ y : Space3, y ≠ 0 → ‖fderiv ℝ (leadReg 0) y‖ ≤ CC / ‖y‖ ^ 2 := by
  have hcont : ContinuousOn (fderiv ℝ (leadReg 0)) (Metric.sphere (0 : Space3) 1) :=
    (contDiffOn_leadReg_zero.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).mono fun y hy h0 => by
      rw [Set.mem_singleton_iff.1 h0] at hy
      simp at hy
  obtain ⟨MM, hMM⟩ := (isCompact_sphere (0 : Space3) 1).exists_bound_of_continuousOn hcont
  refine ⟨max MM 0, le_max_right _ _, fun y hy => ?_⟩
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hunit : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Space3) 1 := by
    simp [norm_smul, hn.ne']
  have hy' : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hscale : fderiv ℝ (leadReg 0) y = (‖y‖ ^ 2)⁻¹ • fderiv ℝ (leadReg 0) (‖y‖⁻¹ • y) := by
    conv_lhs => rw [hy']
    exact fderiv_leadReg_zero_smul hn _
  rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  gcongr
  exact (hMM _ hunit).trans (le_max_left _ _)

end NavierStokesPrevalence.ProfileAux
