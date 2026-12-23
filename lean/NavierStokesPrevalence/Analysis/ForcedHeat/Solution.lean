-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.ForcedHeat.Limit
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ForcedHeat

open scoped Topology ENNReal
open MeasureTheory Filter Set ContinuousLinearMap

/-! # Solutions of `v' = -D† (D v - g)` with a square-integrable forcing -/

section Solution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {D : ℕ → H →L[ℝ] K} {P : ℕ → H →L[ℝ] H} {Q : ℕ → K →L[ℝ] K}

/-- The solutions of the truncated problems with their convergence. -/
theorem TruncSystem.exists_sequence (h : TruncSystem D P Q) {σ S : ℝ} (hσS : σ < S) (z : H) {g : ℝ → K}
    (hg : MemLp g 2 (volume.restrict (Ioo σ S))) :
    ∃ (vn : ℕ → ℝ → H) (gn : ℕ → ℝ → K) (ω γ : ℕ → Lp K 2 (volume.restrict (Ioo σ S))) (v : ℝ → H)
      (w : Lp K 2 (volume.restrict (Ioo σ S))),
      (∀ n, Continuous (gn n)) ∧ (∀ n t, Q n (gn n t) = gn n t) ∧ (∀ n, vn n σ = P n z) ∧
      (∀ n t, HasDerivAt (vn n) (-(adjoint (D n)) (D n (vn n t) - gn n t)) t) ∧
      (∀ n, ω n =ᵐ[volume.restrict (Ioo σ S)] fun t => D n (vn n t)) ∧
      (∀ n, γ n =ᵐ[volume.restrict (Ioo σ S)] gn n) ∧
      Tendsto ω atTop (𝓝 w) ∧ Tendsto γ atTop (𝓝 (hg.toLp g)) ∧
      TendstoUniformlyOn vn v atTop (Icc σ S) := by
  obtain ⟨g₀, hg₀c, hg₀t⟩ := exists_approx_forcing h.Q_norm h.Q_tendsto hg
  let gn : ℕ → ℝ → K := fun n t => Q n (g₀ n t)
  have hgnc : ∀ n, Continuous (gn n) := fun n => (Q n).continuous.comp (hg₀c n)
  have hQgn : ∀ n t, Q n (gn n t) = gn n t := fun n t => h.Q_idem n _
  choose vn hvn0 hvnD hvn' using fun n => h.exists_regular n σ z (hgnc n) (hQgn n)
  have hvnc : ∀ n, Continuous (vn n) := fun n =>
    continuous_iff_continuousAt.2 fun t => (hvn' n n le_rfl t).continuousAt
  have hDvc : ∀ n, Continuous (fun t => D n (vn n t)) := fun n => (D n).continuous.comp (hvnc n)
  have hω2 := fun n => memLp_two_Ioo_of_continuous (hDvc n) σ S
  have hγ2 := fun n => memLp_two_Ioo_of_continuous (hgnc n) σ S
  let ω : ℕ → Lp K 2 (volume.restrict (Ioo σ S)) := fun n => (hω2 n).toLp _
  let γ : ℕ → Lp K 2 (volume.restrict (Ioo σ S)) := fun n => (hγ2 n).toLp _
  have hγt : Tendsto γ atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gn hγ2 g hg).2 hg₀t
  -- the estimate for differences
  have hdiff : ∀ n m, n ≤ m → ∀ t ∈ Icc σ S, ‖vn m t - vn n t‖ ^ 2 +
      ∫ s in Ioo σ t, ‖D m (vn m s) - D n (vn n s)‖ ^ 2 ≤ ‖P m z - P n z‖ ^ 2 + ‖γ m - γ n‖ ^ 2 := by
    intro n m hnm t ht
    have hw : ∀ s, HasDerivAt (fun r => vn m r - vn n r)
        (-(adjoint (D m)) (D m (vn m s - vn n s) - (gn m s - gn n s))) s := by
      intro s
      refine ((hvn' m m le_rfl s).sub (hvn' n m hnm s)).congr_deriv ?_
      simp only [map_sub]
      abel
    have h1 := energy_estimate_bounded ((hgnc m).sub (hgnc n)) hw ht.1
    simp only [intervalIntegral_eq_Ioo ht.1, hvn0, map_sub, hvnD n m hnm] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    have h2 : γ m - γ n = ((hγ2 m).sub (hγ2 n)).toLp _ := rfl
    rw [h2, norm_toLp_sq]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => by positivity)
      (Ioo_subset_Ioo_right ht.2).eventuallyLE
    exact ((hγ2 m).sub (hγ2 n)).integrable_norm_pow two_ne_zero
  have hPc : CauchySeq (fun n => P n z) := (h.P_tendsto z).cauchySeq
  have hγc : CauchySeq γ := hγt.cauchySeq
  have hωd : ∀ n m, n ≤ m → dist (ω m) (ω n) ≤ dist (P m z) (P n z) + dist (γ m) (γ n) := by
    intro n m hnm
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    refine le_add_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_
    have h1 := hdiff n m hnm S (right_mem_Icc.2 hσS.le)
    have h2 : ω m - ω n = ((hω2 m).sub (hω2 n)).toLp _ := rfl
    rw [h2, norm_toLp_sq]
    refine le_trans ?_ h1
    exact le_add_of_nonneg_left (by positivity)
  have hvd : ∀ t ∈ Icc σ S, ∀ n m, n ≤ m → dist (vn m t) (vn n t) ≤ dist (P m z) (P n z) + dist (γ m) (γ n) := by
    intro t ht n m hnm
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    refine le_add_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_
    refine le_trans ?_ (hdiff n m hnm t ht)
    exact le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_add hPc hγc hωd)
  have hvl : ∀ t, ∃ x, t ∈ Icc σ S → Tendsto (fun n => vn n t) atTop (𝓝 x) := by
    intro t
    by_cases ht : t ∈ Icc σ S
    · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_add hPc hγc (hvd t ht))
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose v hv using hvl
  refine ⟨vn, gn, ω, γ, v, w, hgnc, hQgn, hvn0, fun n t => hvn' n n le_rfl t, fun n => (hω2 n).coeFn_toLp,
    fun n => (hγ2 n).coeFn_toLp, hw, hγt, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : Tendsto (fun n => dist z (P n z) + dist (hg.toLp g) (γ n)) atTop (𝓝 0) := by
    have h2 := (tendsto_const_nhds (x := z)).dist (h.P_tendsto z)
    have h3 := (tendsto_const_nhds (x := hg.toLp g)).dist hγt
    simpa using h2.add h3
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn t ht
  refine lt_of_le_of_lt ?_ hn
  refine le_of_tendsto_of_tendsto ((hv t ht).dist tendsto_const_nhds)
    (((h.P_tendsto z).dist tendsto_const_nhds).add (hγt.dist tendsto_const_nhds)) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hvd t ht n m hm

/-- Existence for `v' = -D† (D v - g)`, `v(σ) = z`, with the energy identity. The pair `(v(t), W(t))` lies in the
graph of `D` for almost every `t`, and the equation holds against smooth curves in the graph of `D`. -/
theorem TruncSystem.exists_solution (h : TruncSystem D P Q) {σ S : ℝ} (hσS : σ < S) (z : H) {g : ℝ → K}
    (hg : MemLp g 2 (volume.restrict (Ioo σ S))) :
    ∃ (v : ℝ → H) (W : ℝ → K), ContinuousOn v (Icc σ S) ∧ v σ = z ∧ StronglyMeasurable W ∧
      MemLp W 2 (volume.restrict (Ioo σ S)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo σ S)), ∀ n, D n (v t) = Q n (W t)) ∧
      (∀ t ∈ Icc σ S, (1 / 2 : ℝ) * ‖v t‖ ^ 2 + ∫ q in Ioo σ t, ‖W q‖ ^ 2 =
        (1 / 2 : ℝ) * ‖z‖ ^ 2 + ∫ q in Ioo σ t, inner ℝ (g q) (W q)) ∧
      ∀ (e e' : ℝ → H) (d : ℝ → K), (∀ t, HasDerivAt e (e' t) t) → Continuous e' → Continuous d →
        (∀ t n, D n (e t) = Q n (d t)) → e σ = 0 → e S = 0 →
        ∫ t in Ioo σ S, inner ℝ (v t) (e' t) = ∫ t in Ioo σ S, inner ℝ (W t - g t) (d t) := by
  obtain ⟨vn, gn, ω, γ, v, w, hgnc, hQgn, hvn0, hvn', hω, hγ, hωt, hγt, hvt⟩ := h.exists_sequence hσS z hg
  have hvnc : ∀ n, Continuous (vn n) := fun n => continuous_iff_continuousAt.2 fun t => (hvn' n t).continuousAt
  have hDvc : ∀ n, Continuous (fun t => D n (vn n t)) := fun n => (D n).continuous.comp (hvnc n)
  have hpt : ∀ t ∈ Icc σ S, Tendsto (fun n => vn n t) atTop (𝓝 (v t)) := fun t ht => hvt.tendsto_at ht
  have hvc : ContinuousOn v (Icc σ S) := hvt.continuousOn (Frequently.of_forall fun n => (hvnc n).continuousOn)
  have hsub : ∀ t ∈ Icc σ S, (volume.restrict (Ioo σ S)).restrict (Ioo σ t) = volume.restrict (Ioo σ t) := by
    intro t ht
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo_right ht.2)]
  refine ⟨v, w, hvc, ?_, Lp.stronglyMeasurable w, Lp.memLp w, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hpt σ (left_mem_Icc.2 hσS.le)) ?_
    simp_rw [hvn0]
    exact h.P_tendsto z
  · -- the graph of `D`
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hωt).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.2 hω, ae_restrict_mem measurableSet_Ioo] with t ht hωt' htm n
    have h1 := ((D n).continuous.tendsto _).comp ((hpt t (Ioo_subset_Icc_self htm)).comp hns.tendsto_atTop)
    have h2 := ((Q n).continuous.tendsto _).comp ht
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hns.tendsto_atTop.eventually_ge_atTop n] with k hk
    simp only [Function.comp_apply, hωt', h.Q_D n _ hk]
  · -- the energy identity
    intro t ht
    have h1 : ∀ n, (1 / 2 : ℝ) * ‖vn n t‖ ^ 2 +
        ∫ q in Ioo σ t, inner ℝ (ω n q) (ω n q) ∂(volume.restrict (Ioo σ S)) =
        (1 / 2 : ℝ) * ‖P n z‖ ^ 2 +
        ∫ q in Ioo σ t, inner ℝ (γ n q) (ω n q) ∂(volume.restrict (Ioo σ S)) := by
      intro n
      have h2 := energy_identity_bounded (hgnc n) (hvn' n) σ t
      rw [intervalIntegral_eq_Ioo ht.1, intervalIntegral_eq_Ioo ht.1, hvn0] at h2
      have h3 : ∫ q in Ioo σ t, inner ℝ (ω n q) (ω n q) ∂(volume.restrict (Ioo σ S)) =
          ∫ q in Ioo σ t, ‖D n (vn n q)‖ ^ 2 := by
        rw [← hsub t ht]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hω n] with q hq
        rw [hq, real_inner_self_eq_norm_sq]
      have h4 : ∫ q in Ioo σ t, inner ℝ (γ n q) (ω n q) ∂(volume.restrict (Ioo σ S)) =
          ∫ q in Ioo σ t, inner ℝ (gn n q) (D n (vn n q)) := by
        rw [← hsub t ht]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hω n, hγ n] with q hq hq'
        rw [hq, hq']
      rw [h3, h4, h2]
    have hl := ((((hpt t ht).norm.pow 2).const_mul (1 / 2 : ℝ))).add (tendsto_setIntegral_inner hωt hωt (Ioo σ t))
    have hr := ((((h.P_tendsto z).norm.pow 2).const_mul (1 / 2 : ℝ))).add
      (tendsto_setIntegral_inner hγt hωt (Ioo σ t))
    have h5 := tendsto_nhds_unique (hl.congr h1) hr
    have h6 : ∫ q in Ioo σ t, inner ℝ (w q) (w q) ∂(volume.restrict (Ioo σ S)) = ∫ q in Ioo σ t, ‖w q‖ ^ 2 := by
      rw [hsub t ht]
      simp_rw [real_inner_self_eq_norm_sq]
    have h7 : ∫ q in Ioo σ t, inner ℝ (hg.toLp g q) (w q) ∂(volume.restrict (Ioo σ S)) =
        ∫ q in Ioo σ t, inner ℝ (g q) (w q) := by
      rw [← hsub t ht]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hg.coeFn_toLp] with q hq
      rw [hq]
    rw [← h6, ← h7, h5]
  · -- the equation
    intro e e' d he he'c hdc hed heσ heS
    have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (he t).continuousAt
    have hd2 := memLp_two_Ioo_of_continuous hdc σ S
    have h1 : ∀ n, ∫ t in Ioo σ S, inner ℝ (vn n t) (e' t) =
        (∫ t in Ioo σ S, inner ℝ (ω n t) (hd2.toLp d t)) - ∫ t in Ioo σ S, inner ℝ (γ n t) (hd2.toLp d t) := by
      intro n
      have h2 : ∀ t, HasDerivAt (fun r => inner ℝ (vn n r) (e r))
          (inner ℝ (vn n t) (e' t) - inner ℝ (D n (vn n t) - gn n t) (d t)) t := by
        intro t
        refine ((hvn' n t).inner ℝ (he t)).congr_deriv ?_
        have h3 : D n (vn n t) - gn n t = Q n (D n (vn n t) - gn n t) := by
          rw [map_sub, h.Q_D n n le_rfl, hQgn]
        rw [inner_neg_left, adjoint_inner_left, hed, ← h.Q_symm, ← h3]
        ring
      have hc1 : Continuous (fun t => inner ℝ (vn n t) (e' t)) := (hvnc n).inner he'c
      have hc2 : Continuous (fun t => inner ℝ (D n (vn n t)) (d t)) := (hDvc n).inner hdc
      have hc3 : Continuous (fun t => inner ℝ (gn n t) (d t)) := (hgnc n).inner hdc
      have hc4 : Continuous (fun t => inner ℝ (D n (vn n t)) (d t) - inner ℝ (gn n t) (d t)) := hc2.sub hc3
      have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2 t) (a := σ) (b := S)
        ((hc1.sub (((hDvc n).sub (hgnc n)).inner hdc)).intervalIntegrable _ _)
      simp only [heσ, heS, inner_zero_right, sub_zero, inner_sub_left] at h4
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc4.intervalIntegrable _ _),
        intervalIntegral.integral_sub (hc2.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
        intervalIntegral_eq_Ioo hσS.le, intervalIntegral_eq_Ioo hσS.le, intervalIntegral_eq_Ioo hσS.le] at h4
      have h5 : ∫ t in Ioo σ S, inner ℝ (ω n t) (hd2.toLp d t) = ∫ t in Ioo σ S, inner ℝ (D n (vn n t)) (d t) := by
        refine integral_congr_ae ?_
        filter_upwards [hω n, hd2.coeFn_toLp] with t h6 h7
        rw [h6, h7]
      have h6 : ∫ t in Ioo σ S, inner ℝ (γ n t) (hd2.toLp d t) = ∫ t in Ioo σ S, inner ℝ (gn n t) (d t) := by
        refine integral_congr_ae ?_
        filter_upwards [hγ n, hd2.coeFn_toLp] with t h6 h7
        rw [h6, h7]
      rw [h5, h6]
      linarith
    have hr := (Tendsto.inner (𝕜 := ℝ) hωt (tendsto_const_nhds (x := hd2.toLp d))).sub
      (Tendsto.inner (𝕜 := ℝ) hγt (tendsto_const_nhds (x := hd2.toLp d)))
    have hl : Tendsto (fun n => ∫ t in Ioo σ S, inner ℝ (vn n t) (e' t)) atTop
        (𝓝 (∫ t in Ioo σ S, inner ℝ (v t) (e' t))) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc σ S) he'c.continuousOn
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc σ S) hvc
      have hbd : ∀ᶠ n in atTop, ∀ t ∈ Icc σ S, ‖vn n t‖ ≤ B + 1 := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 hvt 1 one_pos] with n hn t ht
        have h8 := hn t ht
        rw [dist_eq_norm] at h8
        have h9 := norm_sub_norm_le (vn n t) (v t)
        rw [norm_sub_rev] at h9
        linarith [hB t ht]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B + 1) * C) ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun n => ((hvnc n).inner he'c).aestronglyMeasurable
      · filter_upwards [hbd] with n hn
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht' := Ioo_subset_Icc_self ht
        refine (norm_inner_le_norm _ _).trans ?_
        exact mul_le_mul (hn t ht') (hC t ht') (norm_nonneg _) ((norm_nonneg _).trans (hn t ht'))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hpt t (Ioo_subset_Icc_self ht)).inner tendsto_const_nhds
    have h10 : ∀ f : Lp K 2 (volume.restrict (Ioo σ S)), inner ℝ f (hd2.toLp d) =
        ∫ t in Ioo σ S, inner ℝ (f t) (hd2.toLp d t) := fun f => L2.inner_def _ _
    simp_rw [h10] at hr
    have h11 := tendsto_nhds_unique (hl.congr h1) hr
    rw [h11, ← h10, ← h10, ← inner_sub_left, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub w (hg.toLp g), hg.coeFn_toLp, hd2.coeFn_toLp] with t h12 h13 h14
    rw [h12, Pi.sub_apply, h13, h14]

end Solution

end NavierStokesPrevalence.ForcedHeat
