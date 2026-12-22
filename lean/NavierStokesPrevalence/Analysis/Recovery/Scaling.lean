-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Recovery.Tests
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Recovery

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Dilations of square-integrable fields -/

lemma finrank_space3 : Module.finrank ℝ Space3 = 3 := by simp

lemma integral_dilate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space3 → F) {c : ℝ} (hc : 0 < c) :
    ∫ y : Space3, f (c • y) = (c ^ 3)⁻¹ • ∫ y : Space3, f y := by
  rw [Measure.integral_comp_smul_of_nonneg volume f c (hR := hc.le), finrank_space3]

lemma ae_dilate {F : Type} {f g : Space3 → F} (h : f =ᵐ[volume] g) {c : ℝ} (hc : 0 < c) :
    (fun y => f (c • y)) =ᵐ[volume] fun y => g (c • y) :=
  (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hc.ne').ae_eq_comp h

lemma memLp_dilate {F : Type} [NormedAddCommGroup F] {f : Space3 → F} {p : ℝ≥0∞} (hf : MemLp f p volume) {c : ℝ}
    (hc : 0 < c) : MemLp (fun y => f (c • y)) p volume := by
  have hmap : MemLp f p (Measure.map (c • ·) (volume : Measure Space3)) := by
    rw [Measure.map_addHaar_smul volume hc.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map (measurable_const_smul c).aemeasurable

/-- Dilates of weakly divergence-free fields are weakly divergence free. -/
lemma integral_inner_gradScalar_dilate {w : Space3 → Space3}
    (hw : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ y : Space3, inner ℝ (w y) (gradScalar φ y) = 0) {c : ℝ}
    (hc : 0 < c) {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    ∫ y : Space3, inner ℝ (c • w (c • y)) (gradScalar φ y) = 0 := by
  have h2 : ∀ y : Space3, inner ℝ (c • w (c • y)) (gradScalar φ y) =
      (fun x => c ^ 2 * inner ℝ (w x) (gradScalar (fun q => φ (c⁻¹ • q)) x)) (c • y) := by
    intro y
    simp only [gradScalar_comp_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, real_inner_smul_right,
      real_inner_smul_left]
    field_simp
  rw [integral_congr_ae (Eventually.of_forall h2),
    integral_dilate (fun x => c ^ 2 * inner ℝ (w x) (gradScalar (fun q => φ (c⁻¹ • q)) x)) hc, integral_const_mul,
    hw _ (isSmoothCompactScalar_comp_smul hφ (inv_ne_zero hc.ne'))]
  simp

/-- The dilation `u ↦ c u(c ·)` acts on `H`. -/
lemma exists_dilateH {c : ℝ} (hc : 0 < c) (u : EnergySpace) :
    ∃ v : EnergySpace, (v.1 : Space3 → Space3) =ᵐ[volume] fun y => c • u.1 (c • y) := by
  have hm : MemLp (fun y => c • u.1 (c • y)) 2 (volume : Measure Space3) :=
    (memLp_dilate (Lp.memLp u.1) hc).const_smul c
  refine ⟨⟨hm.toLp _, ?_⟩, hm.coeFn_toLp⟩
  intro φ hφ
  rw [← integral_inner_gradScalar_dilate (fun φ hφ => u.2 φ hφ) hc hφ]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with y hy
  rw [hy]

lemma norm_sq_eq_integral (u : EnergySpace) : ‖u‖ ^ 2 = ∫ y : Space3, ‖(u.1 : Space3 → Space3) y‖ ^ 2 := by
  have h : ‖u.1‖ ^ 2 = inner ℝ u.1 u.1 := (real_inner_self_eq_norm_sq u.1).symm
  change ‖u.1‖ ^ 2 = _
  rw [h, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma integrable_norm_sq (u : EnergySpace) : Integrable fun y : Space3 => ‖(u.1 : Space3 → Space3) y‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).1 (Lp.memLp u.1)

/-- The norm of the dilate `c u(c ·)`. -/
lemma integral_norm_sq_dilate {c : ℝ} (hc : 0 < c) (u : EnergySpace) :
    ∫ y : Space3, ‖c • (u.1 : Space3 → Space3) (c • y)‖ ^ 2 = c⁻¹ * ‖u‖ ^ 2 := by
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, integral_dilate (fun y => ‖(u.1 : Space3 → Space3) y‖ ^ 2) hc, ← norm_sq_eq_integral, smul_eq_mul]
  field_simp

/-- Weak continuity of a family of dilates of a continuous curve in `H`. -/
lemma continuousOn_inner_dilate {a b : ℝ} {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Icc a b))
    {m : ℝ} (hm : 0 < m) (hcm : ∀ s ∈ Set.Icc a b, m ≤ c s) {V : ℝ → EnergySpace} (hV : ContinuousOn V (Set.Icc a b))
    {η : Space3 → Space3} (hη : Continuous η) (hcs : HasCompactSupport η) :
    ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ ((V s).1 y) (η (c s • y))) (Set.Icc a b) := by
  have hcpos : ∀ s ∈ Set.Icc a b, 0 < c s := fun s hs => hm.trans_le (hcm s hs)
  obtain ⟨B, hB⟩ := hη.bounded_above_of_compact_support hcs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Space3)
  -- the dominating function
  set D : Space3 → ℝ := Set.indicator (Metric.closedBall 0 (R / m)) fun _ => B with hD
  have hDm : MemLp D 2 volume := memLp_indicator_const 2
    (Metric.isClosed_closedBall (x := (0 : Space3)) (ε := R / m)).measurableSet.nullMeasurableSet B (Or.inr (isCompact_closedBall (0 : Space3) (R / m)).measure_lt_top.ne)
  have hdom : ∀ s ∈ Set.Icc a b, ∀ y : Space3, ‖η (c s • y)‖ ≤ D y := by
    intro s hs y
    by_cases hy : y ∈ Metric.closedBall (0 : Space3) (R / m)
    · simpa [hD, Set.indicator_of_mem hy] using hB _
    · have h0 : η (c s • y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hy ?_
        have h1 := hR hmem
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hcpos s hs).le] at h1
        rw [mem_closedBall_zero_iff, le_div_iff₀ hm]
        nlinarith [norm_nonneg y, hcm s hs]
      simp [hD, Set.indicator_of_notMem hy, h0]
  have hηm : ∀ s ∈ Set.Icc a b, MemLp (fun y => η (c s • y)) 2 volume := fun s hs =>
    memLp_dilate (hη.memLp_of_hasCompactSupport hcs) (hcpos s hs)
  intro s₀ hs₀
  have hVs : Tendsto (fun s => ‖(V s).1 - (V s₀).1‖) (𝓝[Set.Icc a b] s₀) (𝓝 0) := by
    have h1 : Tendsto (fun s => V s - V s₀) (𝓝[Set.Icc a b] s₀) (𝓝 (V s₀ - V s₀)) := (hV s₀ hs₀).sub_const _
    simpa using h1.norm
  have hsplit : ∀ (s : ℝ) (hs : s ∈ Set.Icc a b), ∫ y : Space3, inner ℝ ((V s).1 y) (η (c s • y)) =
      inner ℝ ((V s).1 - (V s₀).1) ((hηm s hs).toLp _) + ∫ y : Space3, inner ℝ ((V s₀).1 y) (η (c s • y)) := by
    intro s hs
    have e1 : ∀ u : L2Field, ∫ y : Space3, inner ℝ (u y) (η (c s • y)) = inner ℝ u ((hηm s hs).toLp _) := by
      intro u
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hηm s hs).coeFn_toLp] with y hy
      rw [hy]
    rw [e1, e1, inner_sub_left]; ring
  have hfirst : Tendsto (fun s => ∫ y : Space3, inner ℝ ((V s).1 y) (η (c s • y)) -
      inner ℝ ((V s₀).1 y) (η (c s • y))) (𝓝[Set.Icc a b] s₀) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => ‖(V s).1 - (V s₀).1‖ * ‖hDm.toLp D‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [integral_sub, hsplit s hs, add_sub_cancel_right]
      · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [(hηm s hs).coeFn_toLp, hDm.coeFn_toLp] with y hy hy'
        rw [hy, hy']
        exact (hdom s hs y).trans (le_abs_self _)
      · exact integrable_inner_memLp (Lp.memLp (V s).1) (hηm s hs)
      · exact integrable_inner_memLp (Lp.memLp (V s₀).1) (hηm s hs)
    · simpa using hVs.mul_const ‖hDm.toLp D‖
  have hsecond : Tendsto (fun s => ∫ y : Space3, inner ℝ ((V s₀).1 y) (η (c s • y))) (𝓝[Set.Icc a b] s₀)
      (𝓝 (∫ y : Space3, inner ℝ ((V s₀).1 y) (η (c s₀ • y)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖(V s₀).1 y‖ * ‖D y‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (integrable_inner_memLp (Lp.memLp (V s₀).1) (hηm s hs)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Eventually.of_forall fun y => (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul_of_nonneg_left ((hdom s hs y).trans (le_abs_self _)) (norm_nonneg _)
    · exact (Lp.memLp (V s₀).1).norm.integrable_mul hDm.norm
    · refine Eventually.of_forall fun y => ?_
      have h1 : Tendsto (fun s => c s • y) (𝓝[Set.Icc a b] s₀) (𝓝 (c s₀ • y)) := (hc s₀ hs₀).smul_const y
      exact tendsto_const_nhds.inner ((hη.tendsto _).comp h1)
  have hsum := hfirst.add hsecond
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [integral_sub (integrable_inner_memLp (Lp.memLp (V s).1) (hηm s hs))
    (integrable_inner_memLp (Lp.memLp (V s₀).1) (hηm s hs))]
  ring

end NavierStokesPrevalence.Recovery
