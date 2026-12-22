-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.HeatTests.Calculus
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatTests

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Pairings of locally integrable fields with translated tests -/

lemma exists_bounds {ζ : Space3 → Space3} (hζ : Continuous ζ) (hc : HasCompactSupport ζ) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ (∀ z, ‖ζ z‖ ≤ M) ∧ ∀ z, r < ‖z‖ → ζ z = 0 := by
  obtain ⟨M, hM⟩ := hζ.bounded_above_of_compact_support hc
  obtain ⟨r, hr, hsub⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 0
  refine ⟨r, M, hr, (norm_nonneg _).trans (hM 0), hM, fun z hz => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have := hsub h
  rw [mem_closedBall_zero_iff] at this
  linarith

lemma pair_bound {w ζ : Space3 → Space3} {A : Set Space3} {M : ℝ} (hA : MeasurableSet A)
    (hw : AEStronglyMeasurable w volume) (hwA : IntegrableOn w A) (hζ : Continuous ζ) (hM : ∀ y, ‖ζ y‖ ≤ M)
    (hz : ∀ y, y ∉ A → ζ y = 0) :
    Integrable (fun y => inner ℝ (w y) (ζ y)) ∧
      |∫ y, inner ℝ (w y) (ζ y)| ≤ M * ∫ y in A, ‖w y‖ := by
  have hg : Integrable (A.indicator fun y => M * ‖w y‖) :=
    (integrable_indicator_iff hA).2 (hwA.norm.const_mul M)
  have hle : ∀ y, ‖inner ℝ (w y) (ζ y)‖ ≤ A.indicator (fun y => M * ‖w y‖) y := by
    intro y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy, hz y hy, inner_zero_right, norm_zero]
  refine ⟨hg.mono' (hw.inner hζ.aestronglyMeasurable) (Eventually.of_forall hle), ?_⟩
  have h := norm_integral_le_of_norm_le hg (Eventually.of_forall hle)
  rwa [integral_indicator hA, integral_const_mul, Real.norm_eq_abs] at h

lemma integrable_pair {w ζ : Space3 → Space3} (hw : LocallyIntegrable w volume) (hζ : Continuous ζ)
    (hc : HasCompactSupport ζ) : Integrable (fun y => inner ℝ (w y) (ζ y)) := by
  obtain ⟨M, hM⟩ := hζ.bounded_above_of_compact_support hc
  exact (pair_bound hc.isCompact.measurableSet hw.aestronglyMeasurable
    (hw.integrableOn_isCompact hc.isCompact) hζ hM fun y hy => image_eq_zero_of_notMem_tsupport hy).1

lemma pd_shift (f : Space3 → ℝ) (x y : Space3) (i : Fin 3) :
    partialDerivScalar i (fun z => f (z - x)) y = partialDerivScalar i f (y - x) := by
  have h : fderiv ℝ (fun z => f (z - x)) y = fderiv ℝ f (y - x) := by
    simpa [sub_eq_add_neg] using fderiv_comp_add_right (f := f) (x := y) (-x)
  rw [partialDerivScalar, h, partialDerivScalar]

lemma laplacianVec_shift (η : Space3 → Space3) (x y : Space3) :
    laplacianVec (fun z => η (z - x)) y = laplacianVec η (y - x) := by
  ext j
  change laplacianScalar (fun z => η (z - x) j) y = laplacianScalar (fun z => η z j) (y - x)
  simp only [laplacianScalar_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pd_shift]
  congr 1
  funext z
  exact pd_shift (fun z => η z j) x z k

lemma shift_vec {η : Space3 → Space3} (hη : IsSmoothCompactVec η) (x : Space3) :
    IsSmoothCompactVec (fun y => η (y - x)) :=
  ⟨hη.1.comp (contDiff_id.sub contDiff_const), hη.2.comp_homeomorph (Homeomorph.subRight x)⟩

lemma shift_test {η : Space3 → Space3} (hη : IsSmoothCompactSolenoidal η) (x : Space3) :
    IsSmoothCompactSolenoidal (fun y => η (y - x)) := by
  refine ⟨shift_vec hη.1 x, fun y => ?_⟩
  rw [← hη.2 (y - x)]
  exact Finset.sum_congr rfl fun j _ => pd_shift (fun z => η z j) x y j

lemma divVec_smul {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η) (c : ℝ) (x : Space3) :
    divVec (fun y => c • η y) x = c * divVec η x := by
  unfold divVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => pd_const_mul (contDiff_coord hη j) c j x

lemma laplacianVec_smul {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η) (c : ℝ) (x : Space3) :
    laplacianVec (fun y => c • η y) x = c • laplacianVec η x := by
  ext j
  change laplacianScalar (fun y => c * η y j) x = c * laplacianScalar (fun y => η y j) x
  simp only [laplacianScalar_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : partialDerivScalar k (fun y => c * η y j) = fun y => c * partialDerivScalar k (fun z => η z j) y :=
    funext fun y => pd_const_mul (contDiff_coord hη j) c k y
  rw [h, pd_const_mul (contDiff_pd (contDiff_coord hη j) k)]

lemma smul_test {η : Space3 → Space3} (hη : IsSmoothCompactSolenoidal η) (c : ℝ) :
    IsSmoothCompactSolenoidal (fun y => c • η y) := by
  refine ⟨⟨hη.1.1.const_smul c, hη.1.2.smul_left (f := fun _ => c)⟩, fun x => ?_⟩
  rw [divVec_smul hη.1.1, hη.2 x, mul_zero]

/-- The field `-∂_i ζ`. -/
noncomputable def negD (i : Fin 3) (ζ : Space3 → Space3) (z : Space3) : Space3 := -partialDerivVec i ζ z

lemma negD_vec {ζ : Space3 → Space3} (hζ : IsSmoothCompactVec ζ) (i : Fin 3) : IsSmoothCompactVec (negD i ζ) :=
  ⟨((hζ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).neg,
    (hζ.2.fderiv_apply ℝ (basis3 i)).neg⟩

lemma negD_coord {ζ : Space3 → Space3} (hζ : ContDiff ℝ ∞ ζ) (i j : Fin 3) (z : Space3) :
    negD i ζ z j = -partialDerivScalar i (fun y => ζ y j) z := by
  have h : HasFDerivAt (fun y => ζ y j) ((EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).comp (fderiv ℝ ζ z)) z :=
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp z (differentiable_of_smooth hζ z).hasFDerivAt
  rw [partialDerivScalar, h.fderiv]
  rfl

lemma sum_negD_negD {η : Space3 → Space3} (hη : IsSmoothCompactVec η) (z : Space3) :
    ∑ i : Fin 3, negD i (negD i η) z = laplacianVec η z := by
  ext j
  have h1 : (∑ i : Fin 3, negD i (negD i η) z) j = ∑ i : Fin 3, negD i (negD i η) z j := by simp
  rw [h1]
  change _ = laplacianScalar (fun y => η y j) z
  rw [laplacianScalar_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negD_coord (negD_vec hη i).1]
  have h2 : (fun y => negD i η y j) = fun y => (-1) * partialDerivScalar i (fun z => η z j) y :=
    funext fun y => by rw [negD_coord hη.1]; ring
  rw [h2, pd_const_mul (contDiff_pd (contDiff_coord hη.1 j) i)]
  ring

/-- Differentiation of the pairing with a translated test along a coordinate direction. -/
lemma hasDerivAt_pair {w ζ : Space3 → Space3} (hw : LocallyIntegrable w volume) (hζ : IsSmoothCompactVec ζ)
    (i : Fin 3) (x : Space3) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y, inner ℝ (w y) (ζ (y - (x + t • basis3 i))))
      (∫ y, inner ℝ (w y) (negD i ζ (y - (x + t₀ • basis3 i)))) t₀ := by
  have hζ' := negD_vec hζ i
  obtain ⟨r, M, hr, hM0, hM, hz⟩ := exists_bounds hζ'.1.continuous hζ'.2
  have hb : ‖basis3 i‖ = 1 := by simp [basis3]
  let A : Set Space3 := Metric.closedBall (x + t₀ • basis3 i) (r + 1)
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hwA : IntegrableOn w A := hw.integrableOn_isCompact (isCompact_closedBall _ _)
  have hg : Integrable (A.indicator fun y => M * ‖w y‖) :=
    (integrable_indicator_iff hA).2 (hwA.norm.const_mul M)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Space3))
    (F := fun (t : ℝ) (y : Space3) => inner ℝ (w y) (ζ (y - (x + t • basis3 i))))
    (F' := fun (t : ℝ) (y : Space3) => inner ℝ (w y) (negD i ζ (y - (x + t • basis3 i))))
    (bound := A.indicator fun y => M * ‖w y‖) (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t => ?_) ?_ ?_ (Eventually.of_forall fun y t ht => ?_) hg
    (Eventually.of_forall fun y t ht => ?_)).2
  · exact hw.aestronglyMeasurable.inner (shift_vec hζ _).1.continuous.aestronglyMeasurable
  · exact integrable_pair hw (shift_vec hζ _).1.continuous (shift_vec hζ _).2
  · exact hw.aestronglyMeasurable.inner (shift_vec hζ' _).1.continuous.aestronglyMeasurable
  · by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy, hz, inner_zero_right, norm_zero]
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h1 : y - (x + t₀ • basis3 i) = (y - (x + t • basis3 i)) + (t - t₀) • basis3 i := by
        rw [sub_smul]
        abel
      have h2 : ‖(t - t₀) • basis3 i‖ = |t - t₀| := by rw [norm_smul, hb, mul_one, Real.norm_eq_abs]
      have h3 := norm_add_le (y - (x + t • basis3 i)) ((t - t₀) • basis3 i)
      rw [← h1, h2] at h3
      linarith
  · have h1 : HasDerivAt (fun t : ℝ => y - (x + t • basis3 i)) (-basis3 i) t := by
      have h2 : HasDerivAt (fun t : ℝ => t • basis3 i) (basis3 i) t := by
        simpa using (hasDerivAt_id t).smul_const (basis3 i)
      exact (h2.const_add x).const_sub y
    have h3 := (differentiable_of_smooth hζ.1 (y - (x + t • basis3 i))).hasFDerivAt.comp_hasDerivAt t h1
    have h4 := (innerSL ℝ (w y)).hasFDerivAt.comp_hasDerivAt t h3
    refine h4.congr_deriv ?_
    simp [negD, partialDerivVec]

end NavierStokesPrevalence.HeatTests
