-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions.Weight
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Weighted fields on space-time -/

/-- Lebesgue measure on the unit time interval. -/
noncomputable abbrev tm : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

instance isProbabilityMeasure_tm : IsProbabilityMeasure tm :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩

/-- Lebesgue measure on the unit time interval times space. -/
noncomputable abbrev stm : Measure (ℝ × Space3) := tm.prod (volume : Measure Space3)

/-- Square-integrable fields on the unit time interval times space. -/
abbrev L2ST : Type := Lp Space3 2 stm

theorem setOf_norm_lt (r : ℝ) : {x : Space3 | ‖x‖ < r} = Metric.ball 0 r := by
  ext x; simp

theorem iUnion_ball : ⋃ n : ℕ, Metric.ball (0 : Space3) ((n : ℝ) + 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⌊‖x‖⌋₊, ?_⟩
  rw [mem_ball_zero_iff]
  exact Nat.lt_floor_add_one _

theorem lintegral_enorm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Space3} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- One time slice with the weight. -/
theorem slice_wt {a M : ℕ → ℝ} (ha : ∀ n, 0 < a n) (haM : ∀ n, a n ^ 2 * M n ≤ (1 / 2 : ℝ) ^ n)
    {f : Space3 → Space3} (hf : ∀ n : ℕ, MemLp f 2 (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1))) ∧
      ∫ y in Metric.ball (0 : Space3) ((n : ℝ) + 1), ‖f y‖ ^ 2 ≤ M n) :
    MemLp (fun x => wt a ‖x‖ • f x) 2 (volume : Measure Space3) ∧
      ∫⁻ x, ‖wt a ‖x‖ • f x‖ₑ ^ 2 ≤ 2 := by
  have hm : AEStronglyMeasurable f (volume : Measure Space3) := by
    have := aestronglyMeasurable_iUnion_iff.2 fun n => (hf n).1.aestronglyMeasurable
    rwa [iUnion_ball, Measure.restrict_univ] at this
  have hle : ∫⁻ x, ‖wt a ‖x‖ • f x‖ₑ ^ 2 ≤ 2 := by
    refine lintegral_wt_le ha measurable_norm hm (fun n => ?_) haM
    rw [setOf_norm_lt, lintegral_enorm_sq (hf n).1]
    exact ENNReal.ofReal_le_ofReal (hf n).2
  exact ⟨memLp_of_lintegral
    (((measurable_wt a).comp measurable_norm).aestronglyMeasurable.smul hm) hle, hle⟩

/-- A field on a time interval, extended by zero and weighted. -/
noncomputable def stf (a : ℕ → ℝ) (σ S : ℝ) (f : ℝ → Space3 → Space3) (p : ℝ × Space3) : Space3 :=
  wt a ‖p.2‖ • (Set.Ioo σ S ×ˢ Set.univ).indicator (fun q : ℝ × Space3 => f q.1 q.2) p

theorem stf_of_mem {a : ℕ → ℝ} {σ S : ℝ} (f : ℝ → Space3 → Space3) {s : ℝ} (hs : s ∈ Set.Ioo σ S) (x : Space3) :
    stf a σ S f (s, x) = wt a ‖x‖ • f s x := by
  rw [stf, Set.indicator_of_mem (by simpa using hs)]

theorem stf_of_notMem {a : ℕ → ℝ} {σ S : ℝ} (f : ℝ → Space3 → Space3) {s : ℝ} (hs : s ∉ Set.Ioo σ S) (x : Space3) :
    stf a σ S f (s, x) = 0 := by
  rw [stf, Set.indicator_of_notMem (by simpa using hs), smul_zero]

theorem stm_restrict {σ S : ℝ} (h0 : 0 ≤ σ) (h1 : S ≤ 1) (B : Set Space3) :
    stm.restrict (Set.Ioo σ S ×ˢ B) = (volume.restrict (Set.Ioo σ S)).prod (volume.restrict B) := by
  rw [stm, ← Measure.prod_restrict, tm, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.2 (Set.Ioo_subset_Ioo h0 h1)]

theorem memLp_stf {a M : ℕ → ℝ} (ha : ∀ n, 0 < a n) (haM : ∀ n, a n ^ 2 * M n ≤ (1 / 2 : ℝ) ^ n)
    {σ S : ℝ} (h0 : 0 ≤ σ) (h1 : S ≤ 1) {f : ℝ → Space3 → Space3}
    (hf : ∀ n : ℕ, MemLp (fun q : ℝ × Space3 => f q.1 q.2) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1)))))
    (hM : ∀ n : ℕ, ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) ((n : ℝ) + 1), ‖f s y‖ ^ 2 ≤ M n) :
    MemLp (stf a σ S f) 2 stm ∧ ∫⁻ p, ‖stf a σ S f p‖ₑ ^ 2 ∂stm ≤ 2 := by
  set F : ℝ × Space3 → Space3 := (Set.Ioo σ S ×ˢ Set.univ).indicator fun q : ℝ × Space3 => f q.1 q.2 with hF
  have hI : MeasurableSet (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hm : AEStronglyMeasurable F stm := by
    rw [hF, aestronglyMeasurable_indicator_iff hI]
    have hU : Set.Ioo σ S ×ˢ (Set.univ : Set Space3) =
        ⋃ n : ℕ, Set.Ioo σ S ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1) := by
      rw [← Set.prod_iUnion, iUnion_ball]
    rw [hU]
    refine aestronglyMeasurable_iUnion_iff.2 fun n => ?_
    rw [stm_restrict h0 h1]
    exact (hf n).aestronglyMeasurable
  have hle : ∫⁻ p, ‖stf a σ S f p‖ₑ ^ 2 ∂stm ≤ 2 := by
    refine lintegral_wt_le ha (r := fun p : ℝ × Space3 => ‖p.2‖) (by fun_prop) hm (fun n => ?_) haM
    have hS : {p : ℝ × Space3 | ‖p.2‖ < (n : ℝ) + 1} = Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1) := by
      ext p; simp
    have e : (fun p => ‖F p‖ₑ ^ 2) =
        (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)).indicator fun q : ℝ × Space3 => ‖f q.1 q.2‖ₑ ^ 2 := by
      ext p
      by_cases hp : p ∈ Set.Ioo σ S ×ˢ (Set.univ : Set Space3)
      · rw [Set.indicator_of_mem hp, hF, Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, hF, Set.indicator_of_notMem hp]
        simp
    rw [e, lintegral_indicator hI, Measure.restrict_restrict hI, hS, Set.prod_inter_prod, Set.inter_univ,
      Set.univ_inter, stm_restrict h0 h1, lintegral_enorm_sq (hf n),
      integral_prod _ (hf n).norm.integrable_sq]
    exact ENNReal.ofReal_le_ofReal (hM n)
  exact ⟨memLp_of_lintegral
    (((measurable_wt a).comp (by fun_prop : Measurable fun p : ℝ × Space3 => ‖p.2‖)).aestronglyMeasurable.smul hm)
    hle, hle⟩

theorem ae_memLp_slice {F : ℝ × Space3 → Space3} (hF : MemLp F 2 stm) :
    ∀ᵐ s ∂tm, MemLp (fun x => F (s, x)) 2 (volume : Measure Space3) := by
  filter_upwards [hF.aestronglyMeasurable.prodMk_left, hF.norm.integrable_sq.prod_right_ae] with s h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1).2 h2

/-- The product of a time indicator and a spatial field. -/
theorem memLp_tensor {θ : Space3 → Space3} (hθ : MemLp θ 2 (volume : Measure Space3)) {A : Set ℝ}
    (hA : MeasurableSet A) :
    MemLp ((A ×ˢ Set.univ).indicator fun p : ℝ × Space3 => θ p.2) 2 stm :=
  (hθ.comp_snd tm).indicator (hA.prod MeasurableSet.univ).nullMeasurableSet

theorem inner_tensor (W : L2ST) {θ : Space3 → Space3} (hθ : MemLp θ 2 (volume : Measure Space3)) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (inner ℝ W ((memLp_tensor hθ hA).toLp _) : ℝ) = ∫ s in A, (∫ x, (inner ℝ (W (s, x)) (θ x) : ℝ)) ∂tm := by
  have hi : Integrable (fun p : ℝ × Space3 => (inner ℝ (W p) (θ p.2) : ℝ)) stm :=
    integrable_inner (Lp.memLp W) (hθ.comp_snd tm)
  rw [inner_toLp_right]
  have e : (fun p : ℝ × Space3 => (inner ℝ (W p) ((A ×ˢ Set.univ).indicator (fun p : ℝ × Space3 => θ p.2) p) : ℝ)) =
      (A ×ˢ (Set.univ : Set Space3)).indicator fun p => (inner ℝ (W p) (θ p.2) : ℝ) := by
    ext p
    by_cases hp : p ∈ A ×ˢ (Set.univ : Set Space3)
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, inner_zero_right]
  rw [e, integral_indicator (hA.prod MeasurableSet.univ), setIntegral_prod _ hi.integrableOn, Measure.restrict_univ]

/-- Time slices of a weak limit. -/
theorem slice_limit {U : ℕ → L2ST} {V : L2ST}
    (hU : ∀ e : L2ST, Tendsto (fun j => (inner ℝ (U j) e : ℝ)) atTop (𝓝 (inner ℝ V e)))
    {θ : Space3 → Space3} (hθ : MemLp θ 2 (volume : Measure Space3)) {h : ℕ → ℝ → ℝ} {h0 : ℝ → ℝ} {K : ℝ}
    (hs : ∀ j, ∀ᵐ s ∂tm, ∫ x, (inner ℝ (U j (s, x)) (θ x) : ℝ) = h j s)
    (hb : ∀ j, ∀ᵐ s ∂tm, |h j s| ≤ K)
    (hl : ∀ᵐ s ∂tm, Tendsto (fun j => h j s) atTop (𝓝 (h0 s))) :
    ∀ᵐ s ∂tm, ∫ x, (inner ℝ (V (s, x)) (θ x) : ℝ) = h0 s := by
  have hi : ∀ W : L2ST, Integrable (fun s => ∫ x, (inner ℝ (W (s, x)) (θ x) : ℝ)) tm := fun W =>
    (integrable_inner (Lp.memLp W) (hθ.comp_snd tm)).integral_prod_left
  have hj : ∀ j, AEStronglyMeasurable (h j) tm := fun j => (hi (U j)).aestronglyMeasurable.congr (hs j)
  have h0m : AEStronglyMeasurable h0 tm := aestronglyMeasurable_of_tendsto_ae atTop hj hl
  have h0b : ∀ᵐ s ∂tm, ‖h0 s‖ ≤ K := by
    filter_upwards [hl, ae_all_iff.2 hb] with s h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  have h0i : Integrable h0 tm := Integrable.of_bound h0m K h0b
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hi V) h0i fun A hA _ => ?_
  have t1 := hU ((memLp_tensor hθ hA).toLp _)
  simp only [inner_tensor _ hθ hA] at t1
  have t2 : Tendsto (fun j => ∫ s in A, h j s ∂tm) atTop (𝓝 (∫ s in A, h0 s ∂tm)) :=
    tendsto_integral_of_dominated_convergence (fun _ => K) (fun j => (hj j).restrict) (integrable_const _)
      (fun j => ae_restrict_of_ae (hb j)) (ae_restrict_of_ae hl)
  refine tendsto_nhds_unique t1 (t2.congr fun j => ?_)
  exact integral_congr_ae (ae_restrict_of_ae ((hs j).mono fun s hs' => hs'.symm))

/-- The indicators of moving intervals converge away from the end points. -/
theorem tendsto_indicator_Ioo {σs Ss : ℕ → ℝ} {σ S : ℝ} (hσ : Tendsto σs atTop (𝓝 σ)) (hS : Tendsto Ss atTop (𝓝 S))
    {s : ℝ} (h1 : s ≠ σ) (h2 : s ≠ S) : ∀ᶠ j in atTop, s ∈ Set.Ioo (σs j) (Ss j) ↔ s ∈ Set.Ioo σ S := by
  have e1 : ∀ᶠ j in atTop, (σs j < s ↔ σ < s) := by
    rcases h1.lt_or_gt with h | h
    · filter_upwards [hσ.eventually_const_lt h] with j hj
      exact ⟨fun h' => absurd (h'.trans hj) (lt_irrefl _), fun h' => absurd (h'.trans h) (lt_irrefl _)⟩
    · filter_upwards [hσ.eventually_lt_const h] with j hj
      exact ⟨fun _ => h, fun _ => hj⟩
  have e2 : ∀ᶠ j in atTop, (s < Ss j ↔ s < S) := by
    rcases h2.lt_or_gt with h | h
    · filter_upwards [hS.eventually_const_lt h] with j hj
      exact ⟨fun _ => h, fun _ => hj⟩
    · filter_upwards [hS.eventually_lt_const h] with j hj
      exact ⟨fun h' => absurd (h'.trans hj) (lt_irrefl _), fun h' => absurd (h'.trans h) (lt_irrefl _)⟩
  filter_upwards [e1, e2] with j a b
  exact and_congr a b

theorem ae_ne_tm (c : ℝ) : ∀ᵐ s ∂tm, s ≠ c := ae_restrict_of_ae (Measure.ae_ne volume c)

end NavierStokesPrevalence.AubinLions
