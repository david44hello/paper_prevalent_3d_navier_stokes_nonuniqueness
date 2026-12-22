-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.LerayHopf.Strip
public import NavierStokesPrevalence.Analysis.LerayHopf.Velocity
public import NavierStokesPrevalence.Analysis.LerayHopf.Tests
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # The weak limit of the gradients is the gradient of the limit -/

/-- A countable family of tests that is dense together with its `i`-th derivatives. -/
theorem exists_countable_graph (i : Fin 3) : ∃ D : Set (Space3 → Space3), D.Countable ∧ (∀ η ∈ D, IsSmoothCompactVec η) ∧
    ∀ (v w : L2Field), (∀ η ∈ D, ∫ x, inner ℝ (v x) (η x) = -∫ x, inner ℝ (w x) (partialDerivVec i η x)) →
      ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x, inner ℝ (v x) (η x) = -∫ x, inner ℝ (w x) (partialDerivVec i η x) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hsc : SecondCountableTopology L2Field := inferInstance
  have hsep : TopologicalSpace.SeparableSpace (L2Field × L2Field) := inferInstance
  let P : {η : Space3 → Space3 // IsSmoothCompactVec η} → L2Field × L2Field := fun η =>
    ((memLp_test η.2).toLp η.1, (memLp_test (isSmoothCompactVec_partial η.2 i)).toLp (partialDerivVec i η.1))
  obtain ⟨c, hcs, hcc, hcd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (Set.range P)).exists_countable_dense_subset
  have hsel : ∀ y : c, ∃ η, P η = y.1 := fun y => hcs y.2
  choose sel hsel using hsel
  have hval : ∀ (v w : L2Field) (η : {η : Space3 → Space3 // IsSmoothCompactVec η}),
      inner ℝ v (P η).1 + inner ℝ w (P η).2 = (∫ x, inner ℝ (v x) (η.1 x)) + ∫ x, inner ℝ (w x) (partialDerivVec i η.1 x) := by
    intro v w η
    rw [inner_eq_integral v _ (memLp_test η.2).coeFn_toLp, inner_eq_integral w _ (memLp_test (isSmoothCompactVec_partial η.2 i)).coeFn_toLp]
  have := hcc.to_subtype
  refine ⟨Set.range fun y : c => (sel y).1, Set.countable_range _, ?_, fun v w h η hη => ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (sel y).2
  · have hcont : Continuous fun y : L2Field × L2Field => inner ℝ v y.1 + inner ℝ w y.2 :=
      (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)
    have hcl : IsClosed {y : L2Field × L2Field | inner ℝ v y.1 + inner ℝ w y.2 = 0} := isClosed_eq hcont continuous_const
    have hsub : c ⊆ {y : L2Field × L2Field | inner ℝ v y.1 + inner ℝ w y.2 = 0} := by
      intro y hy
      have h1 := h _ ⟨⟨y, hy⟩, rfl⟩
      simp only at h1
      have h2 := hval v w (sel ⟨y, hy⟩)
      rw [hsel ⟨y, hy⟩, h1, neg_add_cancel] at h2
      exact h2
    have h3 : P ⟨η, hη⟩ ∈ {y : L2Field × L2Field | inner ℝ v y.1 + inner ℝ w y.2 = 0} :=
      closure_minimal hsub hcl (hcd ⟨_, rfl⟩)
    have h4 := hval v w ⟨η, hη⟩
    have h5 : inner ℝ v (P ⟨η, hη⟩).1 + inner ℝ w (P ⟨η, hη⟩).2 = 0 := h3
    rw [h5] at h4
    linarith

variable {u : ℕ → ℝ → EnergySpace} {g : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ} {u₀ : ℝ → EnergySpace}

/-- Pairings of a square-integrable field on a strip with `1_s(t) η(x)`. -/
lemma pairing_strip {a b : ℝ} {G : ℝ × Space3 → Space3} (hG : MemLp G 2 (strip a b)) {η : Space3 → Space3} (hη : IsSmoothCompactVec η)
    {s : Set ℝ} (hs : MeasurableSet s) :
    MemLp (fun z : ℝ × Space3 => s.indicator (fun _ => η z.2) z.1) 2 (strip a b) ∧
    Integrable (fun t => ∫ x, inner ℝ (G (t, x)) (η x)) (volume.restrict (Set.Ioo a b)) ∧
    ∫ z, inner ℝ (G z) (s.indicator (fun _ => η z.2) z.1) ∂(strip a b) = ∫ t in s, ∫ x, inner ℝ (G (t, x)) (η x) ∂volume ∂(volume.restrict (Set.Ioo a b)) := by
  have hηm : MemLp (fun z : ℝ × Space3 => η z.2) 2 (strip a b) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    exact (memLp_test hη).comp_snd _
  have hS : MeasurableSet (s ×ˢ (Set.univ : Set Space3)) := hs.prod MeasurableSet.univ
  have e : (fun z : ℝ × Space3 => s.indicator (fun _ => η z.2) z.1) = (s ×ˢ (Set.univ : Set Space3)).indicator fun z => η z.2 := by
    funext z
    by_cases hz : z.1 ∈ s
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (Set.mem_prod.2 ⟨hz, Set.mem_univ z.2⟩)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h : z ∈ s ×ˢ (Set.univ : Set Space3) => hz h.1]
  have hφ : MemLp (fun z : ℝ × Space3 => s.indicator (fun _ => η z.2) z.1) 2 (strip a b) := by
    rw [e]; exact hηm.indicator hS.nullMeasurableSet
  have hin : ∀ {φ : ℝ × Space3 → Space3}, MemLp φ 2 (strip a b) → Integrable (fun z => inner ℝ (G z) (φ z)) (strip a b) := by
    intro φ hφ
    have h1 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
    have h2 := (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).1 hφ
    refine (h1.add h2).mono' (hG.aestronglyMeasurable.inner hφ.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖G x‖ - ‖φ x‖), sq_nonneg ‖G x‖, sq_nonneg ‖φ x‖]
  have i1 := hin hηm
  have i2 := hin hφ
  refine ⟨hφ, i1.integral_prod_left, ?_⟩
  unfold strip at i2 ⊢
  rw [integral_prod _ i2, ← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ s
  · simp only [Set.indicator_of_mem ht]
  · simp only [Set.indicator_of_notMem ht, inner_zero_right, integral_zero]

theorem weak_grad_limit_test (h : ApproxSeq u g p)
    (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    {i : Fin 3} {G₀ : ℝ × Space3 → Space3}
    {δ T : ℝ} (hδ : 0 < δ) (hT : δ < T) (hG₀ : MemLp G₀ 2 (strip δ T))
    (hw : ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (g k x.1 x.2 i) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (G₀ x) (φ x) ∂(strip δ T))))
    {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∫ x, inner ℝ (G₀ (t, x)) (η x) = -∫ x, inner ℝ ((u₀ t).1 x) (partialDerivVec i η x) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo δ T)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  obtain ⟨C, -, hC⟩ := h.grad i T (hδ.trans hT)
  obtain ⟨M, hM⟩ := h.bdd T (hδ.trans hT)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hC δ hδ hT).and (hM δ hδ hT)).and (h.wgrad δ T hδ hT))
  have hη' := isSmoothCompactVec_partial hη i
  set d : L2Field := (memLp_test hη').toLp (partialDerivVec i η) with hd
  have hdv : ∀ v : L2Field, inner ℝ v d = ∫ x, inner ℝ (v x) (partialDerivVec i η x) := fun v =>
    inner_eq_integral v d (memLp_test hη').coeFn_toLp
  let F : ℕ → ℝ → ℝ := fun k t => ∫ x, inner ℝ (g k t x i) (η x)
  have hFi : ∀ k ≥ N, Integrable (F k) (volume.restrict (Set.Ioo δ T)) := fun k hk =>
    (pairing_strip (hN k hk).1.1.1 hη MeasurableSet.univ).2.1
  have hFe : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ k ≥ N, F k t = -inner ℝ (u k t).1 d := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k ≥ N
    · filter_upwards [(hN k hk).2] with t ht _
      rw [hdv]
      exact ht i η hη
    · exact Eventually.of_forall fun t h => absurd h hk
  have hFt : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), Tendsto (fun k => F k t) atTop (𝓝 (-inner ℝ (u₀ t).1 d)) := by
    filter_upwards [hFe, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    refine (hlim t (hδ.trans ht'.1) d).neg.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (ht k hk).symm
  have hFb : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ k ≥ N, ‖F k t‖ ≤ M * ‖d‖ := by
    filter_upwards [hFe, ae_restrict_mem measurableSet_Ioo] with t ht ht' k hk
    rw [ht k hk, norm_neg]
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    exact (hN k hk).1.2 t (Set.Ioo_subset_Icc_self ht')
  have hFm : ∀ᶠ k in atTop, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioo δ T)) := by
    filter_upwards [eventually_ge_atTop N] with k hk using (hFi k hk).aestronglyMeasurable
  have hU : Integrable (fun t => -inner ℝ (u₀ t).1 d) (volume.restrict (Set.Ioo δ T)) := by
    refine (integrable_const (M * ‖d‖)).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k : ℕ => (hFi (k + N) (Nat.le_add_left _ _)).aestronglyMeasurable)
      (hFt.mono fun t ht => ht.comp (tendsto_add_atTop_nat N))) ?_
    filter_upwards [hFt, hFb] with t h1 h2
    exact le_of_tendsto h1.norm ((eventually_ge_atTop N).mono fun k hk => h2 k hk)
  have hG := (pairing_strip hG₀ hη MeasurableSet.univ).2.1
  have hz := (hG.sub hU).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  · filter_upwards [hz] with t ht
    have : (∫ x, inner ℝ (G₀ (t, x)) (η x)) - -inner ℝ (u₀ t).1 d = 0 := ht
    rw [hdv] at this
    linarith
  · have l1 := hw _ (pairing_strip hG₀ hη hs).1
    rw [(pairing_strip hG₀ hη hs).2.2] at l1
    have l2 : Tendsto (fun k => ∫ t in s, F k t ∂(volume.restrict (Set.Ioo δ T))) atTop
        (𝓝 (∫ t in s, -inner ℝ (u₀ t).1 d ∂(volume.restrict (Set.Ioo δ T)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * ‖d‖) ?_ ?_ (integrable_const _) (ae_restrict_of_ae hFt)
      · exact hFm.mono fun k hk => hk.restrict
      · filter_upwards [eventually_ge_atTop N] with k hk
        exact ae_restrict_of_ae (hFb.mono fun t ht => ht k hk)
    have l3 : Tendsto (fun k => ∫ t in s, F k t ∂(volume.restrict (Set.Ioo δ T))) atTop
        (𝓝 (∫ t in s, ∫ x, inner ℝ (G₀ (t, x)) (η x) ∂volume ∂(volume.restrict (Set.Ioo δ T)))) := by
      refine l1.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      exact (pairing_strip (hN k hk).1.1.1 hη hs).2.2
    have e := tendsto_nhds_unique l3 l2
    change ∫ t in s, (∫ x, inner ℝ (G₀ (t, x)) (η x)) - -inner ℝ (u₀ t).1 d ∂(volume.restrict (Set.Ioo δ T)) = 0
    rw [integral_sub hG.integrableOn hU.integrableOn, e, sub_self]

/-- Slices of a square-integrable field are square-integrable. -/
lemma ae_memLp_slice {a b : ℝ} {G : ℝ × Space3 → Space3} (hG : MemLp G 2 (strip a b)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), MemLp (fun x => G (t, x)) 2 (volume : Measure Space3) := by
  have k1 := hG.aestronglyMeasurable
  have k2 := (memLp_two_iff_integrable_sq_norm k1).1 hG
  unfold strip at k1 k2
  filter_upwards [k1.prodMk_left, k2.prod_right_ae] with t ht ht'
  exact (memLp_two_iff_integrable_sq_norm ht).2 ht'

theorem weak_grad_limit (h : ApproxSeq u g p)
    (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    {G₀ : Fin 3 → ℝ × Space3 → Space3} (hG₀ : ∀ i, ∀ T : ℝ, 0 < T → MemLp (G₀ i) 2 (strip 0 T))
    (hw : ∀ i, ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (g k x.1 x.2 i) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (G₀ i x) (φ x) ∂(strip δ T))))
    {δ T : ℝ} (hδ : 0 < δ) (hT : δ < T) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x, inner ℝ (G₀ i (t, x)) (η x) = -∫ x, inner ℝ ((u₀ t).1 x) (partialDerivVec i η x) := by
  rw [ae_all_iff]
  intro i
  obtain ⟨D, hDc, hDs, hD⟩ := exists_countable_graph i
  have hG : MemLp (G₀ i) 2 (strip δ T) := (hG₀ i T (hδ.trans hT)).mono_measure (strip_mono hδ.le le_rfl)
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ η ∈ D,
      ∫ x, inner ℝ (G₀ i (t, x)) (η x) = -∫ x, inner ℝ ((u₀ t).1 x) (partialDerivVec i η x) :=
    (ae_ball_iff hDc).2 fun η hη => weak_grad_limit_test h hlim hδ hT hG (hw i δ T hδ hT) (hDs η hη)
  filter_upwards [h1, ae_memLp_slice hG] with t ht ht' η hη
  have e : ∀ ζ : Space3 → Space3, ∫ x, inner ℝ ((ht'.toLp _) x) (ζ x) = ∫ x, inner ℝ (G₀ i (t, x)) (ζ x) := by
    intro ζ
    refine integral_congr_ae ?_
    filter_upwards [ht'.coeFn_toLp] with x hx
    rw [hx]
  rw [← e]
  refine hD _ (u₀ t).1 (fun ζ hζ => ?_) η hη
  rw [e]
  exact ht ζ hζ

/-- The same on the half line. -/
theorem weak_grad_limit_Ioi {G₀ : Fin 3 → ℝ × Space3 → Space3}
    (h : ∀ δ T : ℝ, 0 < δ → δ < T → ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x, inner ℝ (G₀ i (t, x)) (η x) = -∫ x, inner ℝ ((u₀ t).1 x) (partialDerivVec i η x)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x, inner ℝ (G₀ i (t, x)) (η x) = -∫ x, inner ℝ ((u₀ t).1 x) (partialDerivVec i η x) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2) := by
    intro t ht
    have ht : 0 < t := ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    obtain ⟨m, hm⟩ := exists_nat_gt t
    refine Set.mem_iUnion.2 ⟨max n m, ⟨lt_of_le_of_lt ?_ hn, ?_⟩⟩
    · have : (n : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left n m
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
      linarith
  refine ae_restrict_of_ae_restrict_of_subset hsub ((ae_restrict_iUnion_iff _ _).2 fun n => h _ _ (by positivity) ?_)
  rw [div_lt_iff₀ (by positivity)]
  have h1 : (0 : ℝ) ≤ n := by positivity
  nlinarith

end NavierStokesPrevalence.LerayHopf
