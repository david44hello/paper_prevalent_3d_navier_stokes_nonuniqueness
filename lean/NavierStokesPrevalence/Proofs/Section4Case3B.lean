-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.TextbookInputs
public import NavierStokesPrevalence.Proofs.Section2Cutoff
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31Full
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalBound
public import NavierStokesPrevalence.Proofs.Section4Rescaling
public import NavierStokesPrevalence.Proofs.Section4RescalingB
public import NavierStokesPrevalence.Proofs.Section4Case3Bounds
public import NavierStokesPrevalence.Proofs.Section4Case3Rescaled
public import NavierStokesPrevalence.Proofs.Section4Case3Step
public import NavierStokesPrevalence.Proofs.Section4Case3Equicont
public import NavierStokesPrevalence.Proofs.Section4Case3Limit
public import NavierStokesPrevalence.Proofs.Section4Case3GConv
public import NavierStokesPrevalence.Proofs.Section4Case3A
public import NavierStokesPrevalence.Proofs.Section4Case3BHelpers

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Case 3 Subcase 3b (`σ < S`): Limit Linearized PDE, Lemma 3.1, and Local Energy Contradiction -/

/-- Helper: given a continuous compactly supported function `η` with `tsupport η ⊆ Set.Ioo σ S ×ˢ Set.univ`,
there exist `δ1, δ2` with `σ < δ1`, `δ2 < S`, and `tsupport η ⊆ Set.Icc δ1 δ2 ×ˢ Set.univ`. -/
private lemma exists_time_margin_of_tsupport_Ioo {σ S : ℝ} (hσS : σ < S)
    {η : ℝ × Space3 → Space3} (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) :
    ∃ δ1 δ2 : ℝ, σ < δ1 ∧ δ2 < S ∧ tsupport η ⊆ Set.Icc δ1 δ2 ×ˢ (Set.univ : Set Space3) := by
  by_cases hne : (tsupport η).Nonempty
  · have hK : IsCompact (Prod.fst '' tsupport η) := hη_supp.isCompact.image continuous_fst
    have hK_ne : (Prod.fst '' tsupport η).Nonempty := hne.image Prod.fst
    rcases hK.exists_isMinOn hK_ne continuousOn_id with ⟨δ1, hδ1_mem, hδ1_min⟩
    rcases hK.exists_isMaxOn hK_ne continuousOn_id with ⟨δ2, hδ2_mem, hδ2_max⟩
    rcases hδ1_mem with ⟨p1, hp1, rfl⟩
    rcases hδ2_mem with ⟨p2, hp2, rfl⟩
    refine ⟨p1.1, p2.1, (hη_sub hp1).1.1, (hη_sub hp2).1.2, ?_⟩
    rintro ⟨s, y⟩ hsy
    exact ⟨⟨hδ1_min ⟨(s, y), hsy, rfl⟩, hδ2_max ⟨(s, y), hsy, rfl⟩⟩, trivial⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨(2 * σ + S) / 3, (σ + 2 * S) / 3, by linarith, by linarith, ?_⟩
    rw [hne]; exact Set.empty_subset _

/-- Helper: a.e. `s ∈ (0, 1)` avoids any two fixed points `a, b : ℝ`. -/
private lemma ae_ne_pair_Ioo (a b : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ a ∧ s ≠ b := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  have hsub : {s : ℝ | ¬(s ≠ a ∧ s ≠ b)} ⊆ ({a, b} : Set ℝ) := by
    intro s hs; simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hs
    rcases hs with rfl | rfl <;> simp
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

/-- Helper: local `L²` convergence `∫_0^1 ∫_{B_R} ‖1_{(σ_j, s_j)} z_j - 1_{(σ, s_*)} z‖² → 0`
from `local_aubin_lions_compactness`'s `1_{[σ_j, S_j]} z_j → 1_{[σ, S]} z` convergence. -/
lemma tendsto_subinterval_z_strong_L2
    {σ_seq S_seq s_seq : ℕ → ℝ} {σ S s_star R : ℝ} (hR : 0 < R)
    (hdom_j : ∀ j, 0 < σ_seq j ∧ σ_seq j < S_seq j ∧ S_seq j ≤ 1)
    (hs_mem_j : ∀ j, s_seq j ∈ Set.Icc (σ_seq j) (S_seq j))
    (hσ_tend : Filter.Tendsto σ_seq Filter.atTop (nhds σ))
    (hS_tend : Filter.Tendsto S_seq Filter.atTop (nhds S))
    (hs_tend : Filter.Tendsto s_seq Filter.atTop (nhds s_star))
    {z_rep : ℕ → ℝ → Space3 → Space3} {z : ℝ → Space3 → Space3}
    (hz_rep_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => z_rep j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)))
    (hz_mem : MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))))
    (hz_strong : Filter.Tendsto (fun j =>
      ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
         (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j =>
      ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
         (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2) Filter.atTop (nhds 0) := by
  classical
  have hσ_nn : 0 ≤ σ := ge_of_tendsto hσ_tend (Filter.Eventually.of_forall fun j => (hdom_j j).1.le)
  have hS_le1 : S ≤ 1 := le_of_tendsto hS_tend (Filter.Eventually.of_forall fun j => (hdom_j j).2.2)
  have hs_le_S : s_star ≤ S := le_of_tendsto_of_tendsto hs_tend hS_tend (Filter.Eventually.of_forall fun j => (hs_mem_j j).2)
  have hz_sq_01 : IntegrableOn (fun s => ∫ y in Metric.ball (0 : Space3) R,
      ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    have hz_i := ((memLp_two_iff_integrable_sq_norm hz_mem.aestronglyMeasurable).mp hz_mem).integral_prod_left
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr hz_i).integrableOn.congr_fun_ae ?_
    filter_upwards [ae_ne_pair_Ioo σ S] with s ⟨h1, h2⟩
    by_cases h : s ∈ Set.Ioo σ S
    · simp [Set.indicator, h, Set.Ioo_subset_Icc_self h]
    · have hnot : s ∉ Set.Icc σ S := fun hc => h ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
      simp [Set.indicator, h, hnot]
  have hsymm_tend : Filter.Tendsto (fun j =>
      2 * (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
         (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
      2 * (∫ s in Set.Ioo (0 : ℝ) 1,
        (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
         else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2)))
      Filter.atTop (nhds 0) := by
    have h1 := hz_strong.const_mul 2
    have h2 : Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1,
        (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
         else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1,
          (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
           else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2))
          Filter.atTop (nhds (∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) ?_ hz_sq_01 ?_ ?_
        · intro j
          let E : Set ℝ := { s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star }
          have hm_set : MeasurableSet E := by
            have heq : E = (Set.Ioo (σ_seq j) (s_seq j) ∩ Set.Ioo σ s_star) ∪
                ((Set.Ioo (σ_seq j) (s_seq j))ᶜ ∩ (Set.Ioo σ s_star)ᶜ) := by
              ext s; simp only [E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
            rw [heq]; exact (measurableSet_Ioo.inter measurableSet_Ioo).union (measurableSet_Ioo.compl.inter measurableSet_Ioo.compl)
          have hpw : (fun s => if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
              else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) =
              E.piecewise (fun _ => (0 : ℝ)) (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
            ext s; simp [E, Set.piecewise]
          rw [hpw]
          exact AEStronglyMeasurable.piecewise hm_set.nullMeasurableSet aestronglyMeasurable_const hz_sq_01.aestronglyMeasurable.restrict
        · intro j; filter_upwards with s
          by_cases h : (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star)
          · simp only [h, ↓reduceIte, norm_zero]
            exact integral_nonneg fun _ => sq_nonneg _
          · simp only [h, ↓reduceIte]
            exact (Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)).le
        · filter_upwards [ae_ne_pair_Ioo σ s_star] with s ⟨hns1, hns2⟩
          refine tendsto_const_nhds.congr' ?_
          by_cases hmem : s ∈ Set.Ioo σ s_star
          · filter_upwards [hσ_tend.eventually (gt_mem_nhds hmem.1), hs_tend.eventually (lt_mem_nhds hmem.2)] with j hj1 hj2
            have hm_j : s ∈ Set.Ioo (σ_seq j) (s_seq j) := ⟨hj1, hj2⟩
            simp [hmem, hm_j]
          · rcases lt_or_gt_of_ne hns1 with hlt | hgt
            · filter_upwards [hσ_tend.eventually (lt_mem_nhds hlt)] with j hj
              have hm_j : s ∉ Set.Ioo (σ_seq j) (s_seq j) := fun h => by linarith [h.1]
              simp [hmem, hm_j]
            · rcases lt_or_gt_of_ne hns2 with hlt2 | hgt2
              · exact absurd ⟨hgt, hlt2⟩ hmem
              · filter_upwards [hs_tend.eventually (gt_mem_nhds hgt2)] with j hj
                have hm_j : s ∉ Set.Ioo (σ_seq j) (s_seq j) := fun h => by linarith [h.2]
                simp [hmem, hm_j]
      simpa using h0
    simpa using h1.add (h2.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsymm_tend
    (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun j => ?_)
  let μ01R := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))
  have hsub_mem_j : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) 2 μ01R := by
    have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hs_mem_j j).2 (hdom_j j).2.2)
    have hsubS : Set.Ioo (σ_seq j) (s_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) :=
      Set.Ioo_subset_Ioo_right (hs_mem_j j).2
    have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) =
        Set.indicator (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
      ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (s_seq j) <;> simp [Set.indicator, hs]
    rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
    have hrest : μ01R.restrict (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) =
        (volume.restrict (Set.Ioo (σ_seq j) (s_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
      dsimp [μ01R]
      rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
    rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) Measure.restrict_le_self)
  have hsub_mem_lim : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0) 2 μ01R := by
    have hsub01 := Set.Ioo_subset_Ioo hσ_nn (le_trans hs_le_S hS_le1)
    have hsubS : Set.Ioo σ s_star ⊆ Set.Ioo σ S :=
      Set.Ioo_subset_Ioo_right hs_le_S
    have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0) =
        Set.indicator (Set.Ioo σ s_star ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
      ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ s_star <;> simp [Set.indicator, hs]
    rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
    have hrest : μ01R.restrict (Set.Ioo σ s_star ×ˢ Set.univ) =
        (volume.restrict (Set.Ioo σ s_star)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
      dsimp [μ01R]
      rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
    rw [hrest]; exact hz_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
  have ha_m : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) 2 μ01R := by
    have hsub := Set.Ioo_subset_Ioo (hdom_j j).1.le (hdom_j j).2.2
    have hae : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) =ᵐ[μ01R]
        Set.indicator (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_ne_pair_Ioo (σ_seq j) (S_seq j))] with tx ⟨h1, h2⟩
      by_cases hs : tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j)
      · simp [Set.indicator, hs, Set.Ioo_subset_Icc_self hs]
      · have hnot : tx.1 ∉ Set.Icc (σ_seq j) (S_seq j) := fun hc => hs ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
        simp [Set.indicator, hs, hnot]
    refine MemLp.ae_eq hae.symm ?_
    rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
    have hrest : μ01R.restrict (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) =
        (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
      dsimp [μ01R]
      rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.prod_inter_prod, Set.inter_eq_left.mpr hsub, Set.univ_inter, ← Measure.prod_restrict]
    rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hb_m : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) 2 μ01R := by
    have hsub := Set.Ioo_subset_Ioo hσ_nn hS_le1
    have hae : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) =ᵐ[μ01R]
        Set.indicator (Set.Ioo σ S ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_ne_pair_Ioo σ S)] with tx ⟨h1, h2⟩
      by_cases hs : tx.1 ∈ Set.Ioo σ S
      · simp [Set.indicator, hs, Set.Ioo_subset_Icc_self hs]
      · have hnot : tx.1 ∉ Set.Icc σ S := fun hc => hs ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
        simp [Set.indicator, hs, hnot]
    refine MemLp.ae_eq hae.symm ?_
    rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
    have hrest : μ01R.restrict (Set.Ioo σ S ×ˢ Set.univ) =
        (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
      dsimp [μ01R]
      rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.prod_inter_prod, Set.inter_eq_left.mpr hsub, Set.univ_inter, ← Measure.prod_restrict]
    rw [hrest]; exact hz_mem
  have hlhs_prod : Integrable (fun tx : ℝ × Space3 =>
      ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) -
       (if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0)‖ ^ 2) μ01R :=
    (memLp_two_iff_integrable_sq_norm (hsub_mem_j.sub hsub_mem_lim).aestronglyMeasurable).mp (hsub_mem_j.sub hsub_mem_lim)
  have hrhs1_prod : Integrable (fun tx : ℝ × Space3 =>
      ‖(if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) -
       (if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0)‖ ^ 2) μ01R :=
    (memLp_two_iff_integrable_sq_norm (ha_m.sub hb_m).aestronglyMeasurable).mp (ha_m.sub hb_m)
  have hrhs2_prod : Integrable (fun tx : ℝ × Space3 =>
      ‖if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0‖ ^ 2) μ01R :=
    (memLp_two_iff_integrable_sq_norm hb_m.aestronglyMeasurable).mp hb_m
  have h2_i : IntegrableOn (fun s => if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
      else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    let E : Set ℝ := { s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star }
    have hm_set : MeasurableSet E := by
      have heq : E = (Set.Ioo (σ_seq j) (s_seq j) ∩ Set.Ioo σ s_star) ∪
          ((Set.Ioo (σ_seq j) (s_seq j))ᶜ ∩ (Set.Ioo σ s_star)ᶜ) := by
        ext s; simp only [E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      rw [heq]; exact (measurableSet_Ioo.inter measurableSet_Ioo).union (measurableSet_Ioo.compl.inter measurableSet_Ioo.compl)
    have hpw : (fun s => if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
        else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) =
        E.piecewise (fun _ => (0 : ℝ)) (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
      ext s; simp [E, Set.piecewise]
    refine hrhs2_prod.integral_prod_left.mono' (hpw ▸ AEStronglyMeasurable.piecewise hm_set.nullMeasurableSet aestronglyMeasurable_const hrhs2_prod.integral_prod_left.aestronglyMeasurable.restrict) ?_
    filter_upwards with s
    by_cases h : (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star)
    · simp only [h, ↓reduceIte, norm_zero]
      exact integral_nonneg fun _ => sq_nonneg _
    · simp only [h, ↓reduceIte]
      exact (Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)).le
  have hpt_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∫ y in Metric.ball (0 : Space3) R,
        ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
         (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2 ≤
      2 * (∫ y in Metric.ball (0 : Space3) R,
        ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
         (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
      2 * (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
         else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
    filter_upwards [(integrable_prod_iff hlhs_prod.aestronglyMeasurable).mp hlhs_prod |>.1,
      (integrable_prod_iff hrhs1_prod.aestronglyMeasurable).mp hrhs1_prod |>.1,
      (integrable_prod_iff hrhs2_prod.aestronglyMeasurable).mp hrhs2_prod |>.1] with s h1s h2s h3s
    by_cases h1 : s ∈ Set.Ioo (σ_seq j) (s_seq j)
    · have h1c : s ∈ Set.Icc (σ_seq j) (S_seq j) := ⟨h1.1.le, le_trans h1.2.le (hs_mem_j j).2⟩
      by_cases h2 : s ∈ Set.Ioo σ s_star
      · have h2c : s ∈ Set.Icc σ S := ⟨h2.1.le, le_trans h2.2.le hs_le_S⟩
        simp only [h1, h2, h1c, h2c, ↓reduceIte, iff_self, mul_zero, add_zero]
        have hnn : 0 ≤ ∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y - z s y‖ ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        linarith
      · simp only [h1, h2, h1c, ↓reduceIte, sub_zero, true_iff]
        have h1s' : Integrable (fun y => ‖z_rep j s y‖ ^ 2) (volume.restrict (Metric.ball (0 : Space3) R)) := by
          simpa only [h1, h2, ↓reduceIte, sub_zero] using h1s
        have h2s' : Integrable (fun y => ‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) (volume.restrict (Metric.ball (0 : Space3) R)) := by
          simpa only [h1c, ↓reduceIte] using h2s
        calc ∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y‖ ^ 2
            ≤ ∫ y in Metric.ball (0 : Space3) R, (2 * ‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2 +
                2 * ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
              refine integral_mono h1s' ((h2s'.const_mul 2).add (h3s.const_mul 2)) fun y => ?_
              have htri : ‖z_rep j s y‖ ≤ ‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ + ‖if s ∈ Set.Icc σ S then z s y else 0‖ := by
                calc ‖z_rep j s y‖ = ‖(z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)) + (if s ∈ Set.Icc σ S then z s y else 0)‖ := by abel_nf
                  _ ≤ _ := norm_add_le _ _
              nlinarith [sq_nonneg (‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ - ‖if s ∈ Set.Icc σ S then z s y else 0‖),
                norm_nonneg (z_rep j s y), norm_nonneg (z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)),
                norm_nonneg (if s ∈ Set.Icc σ S then z s y else 0)]
          _ = 2 * (∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
              2 * (∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
              rw [integral_add (h2s'.const_mul 2) (h3s.const_mul 2), integral_const_mul, integral_const_mul]
    · by_cases h2 : s ∈ Set.Ioo σ s_star
      · have h2c : s ∈ Set.Icc σ S := ⟨h2.1.le, le_trans h2.2.le hs_le_S⟩
        simp only [h1, h2, h2c, ↓reduceIte, zero_sub, norm_neg, false_iff, not_true_eq_false]
        have hnn1 : 0 ≤ ∫ y in Metric.ball (0 : Space3) R, ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) - z s y‖ ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        have hnn2 : 0 ≤ ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        linarith
      · simp only [h1, h2, ↓reduceIte, sub_self, norm_zero, sq, mul_zero, integral_zero, iff_self, add_zero]
        exact mul_nonneg zero_le_two (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1,
          (2 * (∫ y in Metric.ball (0 : Space3) R,
            ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
          2 * (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
            else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2)) :=
        integral_mono_ae hlhs_prod.integral_prod_left ((hrhs1_prod.integral_prod_left.const_mul 2).add (h2_i.const_mul 2)) hpt_ae
    _ = _ := by
        rw [integral_add (hrhs1_prod.integral_prod_left.const_mul 2) (h2_i.const_mul 2), integral_const_mul, integral_const_mul]

end NavierStokesPrevalence
