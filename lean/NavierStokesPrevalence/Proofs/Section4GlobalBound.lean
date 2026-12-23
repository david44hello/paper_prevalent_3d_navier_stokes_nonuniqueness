-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section2Cutoff
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalAndDeriv
public import NavierStokesPrevalence.Proofs.EnergySpaceProps
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Global Energy Bound Eq. (9), Multi-Defect `L²` Bound, and Case 1 / Case 2 Convergence -/

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma integrableOn_const_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (C : ℝ) (hs : μ s < ⊤) : IntegrableOn (fun _ : α => C) s μ :=
  ⟨aestronglyMeasurable_const, by
    rw [HasFiniteIntegral, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hs⟩

private lemma memLp_coord_space3 {f : Space3 → Space3} (hf : MemLp f 2 volume) (i : Fin 3) :
    MemLp (fun x : Space3 => f x i) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : Space3 => f x i) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hsq : Integrable (fun x : Space3 => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine (memLp_two_iff_integrable_sq hmeas).mpr (hsq.mono' (hmeas.pow 2) ?_)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (f x) i) 2

/-- General weak-derivative increment bound: if `f` is continuous on `[a, b]`, `h ∈ L¹(a, b)`,
and `∫_a^b (-f t * χ' t - h t * χ t) dt = 0` for all `χ ∈ C_c^∞(a, b)`, then
`|f s2 - f s1| ≤ ∫_{s1}^{s2} |h t| dt` for all `a ≤ s1 ≤ s2 ≤ b`. -/
theorem abs_sub_le_integral_of_weak_deriv
    {a b : ℝ} (_hab : a < b) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hh : IntegrableOn h (Set.Ioo a b))
    (hweak : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo a b →
      ∫ t in Set.Ioo a b, (-f t * deriv χ t - h t * χ t) = 0) :
    ∀ s1 ∈ Set.Icc a b, ∀ s2 ∈ Set.Icc a b, s1 ≤ s2 →
      |f s2 - f s1| ≤ ∫ t in Set.Ioo s1 s2, |h t| := by
  -- First prove the bound for interior points `a < s1 < s2 < b`.
  have hinterior : ∀ s1 ∈ Set.Ioo a b, ∀ s2 ∈ Set.Ioo a b, s1 < s2 →
      |f s2 - f s1| ≤ ∫ t in Set.Ioo s1 s2, |h t| := by
    intro s1 hs1 s2 hs2 hs12
    by_contra hgt
    push Not at hgt
    let ε0 : ℝ := (|f s2 - f s1| - ∫ t in Set.Ioo s1 s2, |h t|) / 4
    have hε0 : 0 < ε0 := by dsimp [ε0]; linarith
    have hc1 := hf.continuousAt (Icc_mem_nhds hs1.1 hs1.2)
    have hc2 := hf.continuousAt (Icc_mem_nhds hs2.1 hs2.2)
    rcases Metric.eventually_nhds_iff.mp (hc1.eventually (Metric.ball_mem_nhds (f s1) hε0)) with ⟨δ1, hδ1, hb1⟩
    rcases Metric.eventually_nhds_iff.mp (hc2.eventually (Metric.ball_mem_nhds (f s2) hε0)) with ⟨δ2, hδ2, hb2⟩
    -- Also shrink radius `r` so `∫_{(s1 - r, s1)} |h| + ∫_{(s2, s2 + r)} |h| < ε0` by DCT.
    have htail : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∫ t in Set.Ioo (s1 - r) (s2 + r), |h t| < (∫ t in Set.Ioo s1 s2, |h t|) + ε0 := by
      have hconv : Filter.Tendsto (fun r : ℝ =>
          ∫ t in Set.Ioo a b, Set.indicator (Set.Ioo (s1 - r) (s2 + r)) (fun q => |h q|) t)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∫ t in Set.Ioo a b, Set.indicator (Set.Ioo s1 s2) (fun q => |h q|) t)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun q => |h q|) ?_ ?_ hh.abs ?_
        · exact Filter.Eventually.of_forall fun r =>
            (hh.abs.aestronglyMeasurable.indicator measurableSet_Ioo)
        · exact Filter.Eventually.of_forall fun r => Filter.Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs]
            by_cases hq : q ∈ Set.Ioo (s1 - r) (s2 + r)
            · simp [Set.indicator, hq]
            · simp [Set.indicator, hq]
        · have hnull_12 : ∀ᵐ q : ℝ, q ≠ s1 ∧ q ≠ s2 := by
            rw [ae_iff]
            have hset : {q : ℝ | ¬(q ≠ s1 ∧ q ≠ s2)} = {s1} ∪ {s2} := by
              ext q; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; tauto
            rw [hset]
            exact measure_union_null (measure_singleton s1) (measure_singleton s2)
          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hnull_12] with q _ hqne
          have hq1 : q ≠ s1 := hqne.1
          have hq2 : q ≠ s2 := hqne.2
          by_cases hmem : q ∈ Set.Ioo s1 s2
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with r hr
            have hq' : q ∈ Set.Ioo (s1 - r) (s2 + r) := ⟨by linarith [hmem.1, hr.out], by linarith [hmem.2, hr.out]⟩
            simp [Set.indicator, hmem, hq']
          · have hdist : q < s1 ∨ s2 < q := by
              by_contra hall; push Not at hall
              exact hmem ⟨lt_of_le_of_ne hall.1 hq1.symm, lt_of_le_of_ne hall.2 hq2⟩
            let d0 : ℝ := min |q - s1| |q - s2|
            have hd0 : 0 < d0 := lt_min (abs_pos.mpr (sub_ne_zero.mpr hq1)) (abs_pos.mpr (sub_ne_zero.mpr hq2))
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hd0] with r hr
            have hnot : q ∉ Set.Ioo (s1 - r) (s2 + r) := by
              intro hq'
              rcases hdist with hl | hu
              · have : r < s1 - q := lt_of_lt_of_le hr.2 (le_trans (min_le_left _ _) (by rw [abs_sub_comm, abs_of_pos (by linarith)]))
                linarith [hq'.1]
              · have : r < q - s2 := lt_of_lt_of_le hr.2 (le_trans (min_le_right _ _) (by rw [abs_of_pos (by linarith)]))
                linarith [hq'.2]
            simp [Set.indicator, hmem, hnot]
      have hsub0 : Set.Ioo s1 s2 ⊆ Set.Ioo a b := fun q hq => ⟨lt_trans hs1.1 hq.1, lt_trans hq.2 hs2.2⟩
      have hlim_eq : ∫ t in Set.Ioo a b, Set.indicator (Set.Ioo s1 s2) (fun q => |h q|) t =
          ∫ t in Set.Ioo s1 s2, |h t| := by
        rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub0]
      rw [hlim_eq] at hconv
      have hmin : 0 < min (s1 - a) (b - s2) := lt_min (by linarith [hs1.1]) (by linarith [hs2.2])
      filter_upwards [hconv.eventually (gt_mem_nhds (by linarith : ∫ t in Set.Ioo s1 s2, |h t| < (∫ t in Set.Ioo s1 s2, |h t|) + ε0)),
        Ioo_mem_nhdsGT hmin] with r hr1 hr2
      have hsubr : Set.Ioo (s1 - r) (s2 + r) ⊆ Set.Ioo a b := fun q hq =>
        ⟨by linarith [hq.1, lt_of_lt_of_le hr2.2 (min_le_left _ _)],
         by linarith [hq.2, lt_of_lt_of_le hr2.2 (min_le_right _ _)]⟩
      rwa [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsubr] at hr1
    rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp htail) with ⟨δ3, hδ3, htail_bd⟩
    let r : ℝ := min (min (δ1 / 2) (δ2 / 2)) (min (min (δ3 / 2) ((s2 - s1) / 4)) (min ((s1 - a) / 2) ((b - s2) / 2)))
    have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by linarith)) (lt_min (by linarith [hs1.1]) (by linarith [hs2.2])))
    have hr_d1 : r ≤ δ1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_d2 : r ≤ δ2 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_d3 : r ≤ δ3 / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hr_mid : r ≤ (s2 - s1) / 4 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hr_a : r ≤ (s1 - a) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr_b : r ≤ (b - s2) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have htail_r : ∫ t in Set.Ioo (s1 - r) (s2 + r), |h t| < (∫ t in Set.Ioo s1 s2, |h t|) + ε0 :=
      htail_bd (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; linarith) hr
    let bump1 : ContDiffBump s1 := ⟨r / 2, r, by positivity, by linarith⟩
    let bump2 : ContDiffBump s2 := ⟨r / 2, r, by positivity, by linarith⟩
    have hI1_pos : 0 < ∫ t : ℝ, bump1 t := by
      have hint : Integrable (bump1 : ℝ → ℝ) volume := bump1.continuous.integrable_of_hasCompactSupport bump1.hasCompactSupport
      have hge := setIntegral_le_integral hint (Filter.Eventually.of_forall bump1.nonneg') (s := Metric.ball s1 (r / 2))
      have hlow : ∫ t in Metric.ball s1 (r / 2), (1 : ℝ) ≤ ∫ t in Metric.ball s1 (r / 2), bump1 t :=
        setIntegral_mono_on (integrableOn_const_lt_top 1 measure_ball_lt_top) hint.integrableOn measurableSet_ball
          (fun t ht => by rw [bump1.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)])
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one, Real.volume_ball] at hlow
      have hvol : 0 < (ENNReal.ofReal (2 * (r / 2))).toReal := by rw [ENNReal.toReal_ofReal (by positivity)]; positivity
      linarith
    have hI2_pos : 0 < ∫ t : ℝ, bump2 t := by
      have hint : Integrable (bump2 : ℝ → ℝ) volume := bump2.continuous.integrable_of_hasCompactSupport bump2.hasCompactSupport
      have hge := setIntegral_le_integral hint (Filter.Eventually.of_forall bump2.nonneg') (s := Metric.ball s2 (r / 2))
      have hlow : ∫ t in Metric.ball s2 (r / 2), (1 : ℝ) ≤ ∫ t in Metric.ball s2 (r / 2), bump2 t :=
        setIntegral_mono_on (integrableOn_const_lt_top 1 measure_ball_lt_top) hint.integrableOn measurableSet_ball
          (fun t ht => by rw [bump2.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)])
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one, Real.volume_ball] at hlow
      have hvol : 0 < (ENNReal.ofReal (2 * (r / 2))).toReal := by rw [ENNReal.toReal_ofReal (by positivity)]; positivity
      linarith
    let ρ1 : ℝ → ℝ := fun t => (∫ q : ℝ, bump1 q)⁻¹ * bump1 t
    let ρ2 : ℝ → ℝ := fun t => (∫ q : ℝ, bump2 q)⁻¹ * bump2 t
    let χ : ℝ → ℝ := fun t => ∫ q in a..t, (ρ1 q - ρ2 q)
    have hsub1 : tsupport bump1 ⊆ Set.Ioo a b := by
      rw [bump1.tsupport_eq]; intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      exact ⟨by linarith, by linarith⟩
    have hsub2 : tsupport bump2 ⊆ Set.Ioo a b := by
      rw [bump2.tsupport_eq]; intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      exact ⟨by linarith, by linarith⟩
    have hρ_smooth : ContDiff ℝ ∞ (fun q => ρ1 q - ρ2 q) :=
      (contDiff_const.mul bump1.contDiff).sub (contDiff_const.mul bump2.contDiff)
    have hχ_deriv : ∀ t : ℝ, HasDerivAt χ (ρ1 t - ρ2 t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hρ_smooth.continuous.intervalIntegrable _ _)
        (hρ_smooth.continuous.stronglyMeasurableAtFilter _ _) hρ_smooth.continuous.continuousAt
    have hχ_smooth : ContDiff ℝ ∞ χ :=
      contDiff_infty_iff_deriv.mpr ⟨fun q => (hχ_deriv q).differentiableAt,
        by have heq : deriv χ = fun q => ρ1 q - ρ2 q := funext fun q => (hχ_deriv q).deriv; rw [heq]; exact hρ_smooth⟩
    have hχ_zero_out : ∀ t : ℝ, t ∉ Set.Icc (s1 - r) (s2 + r) → χ t = 0 := by
      intro t ht
      have hcases : t < s1 - r ∨ s2 + r < t := by
        by_contra hall; push Not at hall; exact ht ⟨hall.1, hall.2⟩
      have hρ0 : ∀ q : ℝ, q ∉ Set.Icc (s1 - r) (s2 + r) → ρ1 q - ρ2 q = 0 := by
        intro q hq
        have h1 : bump1 q = 0 := image_eq_zero_of_notMem_tsupport (by
          rw [bump1.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le]; intro ⟨hl, hu⟩; apply hq; exact ⟨by linarith, by linarith⟩)
        have h2 : bump2 q = 0 := image_eq_zero_of_notMem_tsupport (by
          rw [bump2.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le]; intro ⟨hl, hu⟩; apply hq; exact ⟨by linarith, by linarith⟩)
        simp [ρ1, ρ2, h1, h2]
      rcases hcases with hlt | hgt
      · dsimp [χ]
        have hz : ∀ q ∈ Set.uIcc a t, ρ1 q - ρ2 q = 0 := fun q hq => hρ0 q fun hmem => by
          have hqle : q ≤ max a t := (Set.mem_uIcc.mp hq).elim (fun h => le_trans h.2 (le_max_right _ _))
            (fun h => le_trans h.2 (le_max_left _ _))
          have hlt2 : max a t < s1 - r := max_lt (by linarith) hlt
          linarith [hmem.1]
        rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
      · have hint1 : Integrable ρ1 volume := (bump1.continuous.integrable_of_hasCompactSupport bump1.hasCompactSupport).const_mul _
        have hint2 : Integrable ρ2 volume := (bump2.continuous.integrable_of_hasCompactSupport bump2.hasCompactSupport).const_mul _
        have htot : ∫ q : ℝ, (ρ1 q - ρ2 q) = 0 := by
          rw [integral_sub hint1 hint2]; dsimp [ρ1, ρ2]
          rw [integral_const_mul, integral_const_mul, inv_mul_cancel₀ hI1_pos.ne', inv_mul_cancel₀ hI2_pos.ne', sub_self]
        dsimp [χ]
        rw [intervalIntegral.integral_of_le (by linarith), ← htot]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => hρ0 q fun hmem =>
          hq ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hχ_supp : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
        by_contra hnot; exact ht (hχ_zero_out t hnot)
    have hχ_sub : tsupport χ ⊆ Set.Ioo a b :=
      Set.Subset.trans (closure_minimal (fun t ht => by by_contra hnot; exact ht (hχ_zero_out t hnot)) isClosed_Icc)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    -- Also `0 ≤ χ t ≤ 1` everywhere!
    have hχ_bd : ∀ t : ℝ, |χ t| ≤ 1 := by
      intro t
      by_cases hmem : t ∈ Set.Icc (s1 - r) (s2 + r)
      · have hle : a ≤ t := by linarith [hmem.1]
        have hint1 : Integrable ρ1 volume := (bump1.continuous.integrable_of_hasCompactSupport bump1.hasCompactSupport).const_mul _
        have hint2 : Integrable ρ2 volume := (bump2.continuous.integrable_of_hasCompactSupport bump2.hasCompactSupport).const_mul _
        have h1_nn : ∀ q, 0 ≤ ρ1 q := fun q => mul_nonneg (inv_nonneg.mpr hI1_pos.le) (bump1.nonneg' q)
        have h2_nn : ∀ q, 0 ≤ ρ2 q := fun q => mul_nonneg (inv_nonneg.mpr hI2_pos.le) (bump2.nonneg' q)
        have h1_le : ∫ q in Set.Ioc a t, ρ1 q ≤ 1 := by
          calc ∫ q in Set.Ioc a t, ρ1 q ≤ ∫ q : ℝ, ρ1 q :=
                setIntegral_le_integral hint1 (Filter.Eventually.of_forall h1_nn)
            _ = 1 := by dsimp [ρ1]; rw [integral_const_mul, inv_mul_cancel₀ hI1_pos.ne']
        have h2_le : ∫ q in Set.Ioc a t, ρ2 q ≤ 1 := by
          calc ∫ q in Set.Ioc a t, ρ2 q ≤ ∫ q : ℝ, ρ2 q :=
                setIntegral_le_integral hint2 (Filter.Eventually.of_forall h2_nn)
            _ = 1 := by dsimp [ρ2]; rw [integral_const_mul, inv_mul_cancel₀ hI2_pos.ne']
        have h1_ge : 0 ≤ ∫ q in Set.Ioc a t, ρ1 q := setIntegral_nonneg measurableSet_Ioc (fun q _ => h1_nn q)
        have h2_ge : 0 ≤ ∫ q in Set.Ioc a t, ρ2 q := setIntegral_nonneg measurableSet_Ioc (fun q _ => h2_nn q)
        have hχ_eq : χ t = (∫ q in Set.Ioc a t, ρ1 q) - (∫ q in Set.Ioc a t, ρ2 q) := by
          dsimp [χ]; rw [intervalIntegral.integral_of_le hle, integral_sub hint1.integrableOn hint2.integrableOn]
        rw [hχ_eq, abs_le]; constructor <;> linarith
      · rw [hχ_zero_out t hmem, abs_zero]; exact zero_le_one
    have hw0 := hweak χ hχ_smooth hχ_supp hχ_sub
    have hderiv_eq : ∀ t : ℝ, deriv χ t = ρ1 t - ρ2 t := fun t => (hχ_deriv t).deriv
    simp_rw [hderiv_eq] at hw0
    have hint_ρ1 : IntegrableOn ρ1 (Set.Ioo a b) :=
      (continuous_const.mul bump1.continuous).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_ρ2 : IntegrableOn ρ2 (Set.Ioo a b) :=
      (continuous_const.mul bump2.continuous).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_f1 : IntegrableOn (fun t => f t * ρ1 t) (Set.Ioo a b) :=
      (hf.mul (continuous_const.mul bump1.continuous).continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_f2 : IntegrableOn (fun t => f t * ρ2 t) (Set.Ioo a b) :=
      (hf.mul (continuous_const.mul bump2.continuous).continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_hχ : IntegrableOn (fun t => h t * χ t) (Set.Ioo a b) := by
      refine hh.abs.mono' (hh.aestronglyMeasurable.mul hχ_smooth.continuous.aestronglyMeasurable.restrict) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hχ_bd t)
    have hw0' : ∫ t in Set.Ioo a b, ((f t * ρ2 t - f t * ρ1 t) - h t * χ t) = 0 := by
      rw [← hw0]; refine setIntegral_congr_ae measurableSet_Ioo (Filter.Eventually.of_forall fun t _ => by ring)
    have hsub1_int : ∫ t in Set.Ioo a b, ((f t * ρ2 t - f t * ρ1 t) - h t * χ t) =
        (∫ t in Set.Ioo a b, (f t * ρ2 t - f t * ρ1 t)) - ∫ t in Set.Ioo a b, h t * χ t :=
      integral_sub (hint_f2.sub hint_f1) hint_hχ
    have hsub2_int : ∫ t in Set.Ioo a b, (f t * ρ2 t - f t * ρ1 t) =
        (∫ t in Set.Ioo a b, f t * ρ2 t) - ∫ t in Set.Ioo a b, f t * ρ1 t :=
      integral_sub hint_f2 hint_f1
    have hw0 : (∫ t in Set.Ioo a b, f t * ρ2 t) - (∫ t in Set.Ioo a b, f t * ρ1 t) -
        ∫ t in Set.Ioo a b, h t * χ t = 0 := by rw [← hsub2_int, ← hsub1_int]; exact hw0'
    have hIρ1 : ∫ t in Set.Ioo a b, ρ1 t = 1 := by
      have heq : ∫ t in Set.Ioo a b, ρ1 t = ∫ t : ℝ, ρ1 t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          simp [ρ1, image_eq_zero_of_notMem_tsupport (fun h => ht (hsub1 h))]
      rw [heq]; dsimp [ρ1]; rw [integral_const_mul, inv_mul_cancel₀ hI1_pos.ne']
    have hIρ2 : ∫ t in Set.Ioo a b, ρ2 t = 1 := by
      have heq : ∫ t in Set.Ioo a b, ρ2 t = ∫ t : ℝ, ρ2 t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          simp [ρ2, image_eq_zero_of_notMem_tsupport (fun h => ht (hsub2 h))]
      rw [heq]; dsimp [ρ2]; rw [integral_const_mul, inv_mul_cancel₀ hI2_pos.ne']
    have hclose1 : |(∫ t in Set.Ioo a b, f t * ρ1 t) - f s1| ≤ ε0 := by
      have h1 : (∫ t in Set.Ioo a b, f t * ρ1 t) - f s1 = ∫ t in Set.Ioo a b, (f t - f s1) * ρ1 t := by
        have hrw : (fun t => (f t - f s1) * ρ1 t) = fun t => f t * ρ1 t - f s1 * ρ1 t := by ext t; ring
        rw [hrw, integral_sub hint_f1 (hint_ρ1.const_mul _), integral_const_mul, hIρ1, mul_one]
      rw [h1]
      have hint_sub : IntegrableOn (fun t => (f t - f s1) * ρ1 t) (Set.Ioo a b) := by
        have hrw : (fun t => (f t - f s1) * ρ1 t) = fun t => f t * ρ1 t - f s1 * ρ1 t := by ext t; ring
        rw [hrw]; exact hint_f1.sub (hint_ρ1.const_mul _)
      calc |∫ t in Set.Ioo a b, (f t - f s1) * ρ1 t|
          ≤ ∫ t in Set.Ioo a b, |(f t - f s1) * ρ1 t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioo a b, ε0 * ρ1 t := by
            refine setIntegral_mono_on hint_sub.abs (hint_ρ1.const_mul _) measurableSet_Ioo fun t _ => ?_
            have hρnn : 0 ≤ ρ1 t := mul_nonneg (inv_nonneg.mpr hI1_pos.le) (bump1.nonneg' t)
            rw [abs_mul, abs_of_nonneg hρnn]
            by_cases hmem : t ∈ tsupport bump1
            · rw [bump1.tsupport_eq, Metric.mem_closedBall] at hmem
              have hlt : |f t - f s1| < ε0 := by simpa [Metric.mem_ball, Real.dist_eq] using hb1 (lt_of_le_of_lt hmem (by linarith))
              exact mul_le_mul_of_nonneg_right hlt.le hρnn
            · simp [ρ1, image_eq_zero_of_notMem_tsupport hmem]
        _ = ε0 := by rw [integral_const_mul, hIρ1, mul_one]
    have hclose2 : |(∫ t in Set.Ioo a b, f t * ρ2 t) - f s2| ≤ ε0 := by
      have h1 : (∫ t in Set.Ioo a b, f t * ρ2 t) - f s2 = ∫ t in Set.Ioo a b, (f t - f s2) * ρ2 t := by
        have hrw : (fun t => (f t - f s2) * ρ2 t) = fun t => f t * ρ2 t - f s2 * ρ2 t := by ext t; ring
        rw [hrw, integral_sub hint_f2 (hint_ρ2.const_mul _), integral_const_mul, hIρ2, mul_one]
      rw [h1]
      have hint_sub : IntegrableOn (fun t => (f t - f s2) * ρ2 t) (Set.Ioo a b) := by
        have hrw : (fun t => (f t - f s2) * ρ2 t) = fun t => f t * ρ2 t - f s2 * ρ2 t := by ext t; ring
        rw [hrw]; exact hint_f2.sub (hint_ρ2.const_mul _)
      calc |∫ t in Set.Ioo a b, (f t - f s2) * ρ2 t|
          ≤ ∫ t in Set.Ioo a b, |(f t - f s2) * ρ2 t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioo a b, ε0 * ρ2 t := by
            refine setIntegral_mono_on hint_sub.abs (hint_ρ2.const_mul _) measurableSet_Ioo fun t _ => ?_
            have hρnn : 0 ≤ ρ2 t := mul_nonneg (inv_nonneg.mpr hI2_pos.le) (bump2.nonneg' t)
            rw [abs_mul, abs_of_nonneg hρnn]
            by_cases hmem : t ∈ tsupport bump2
            · rw [bump2.tsupport_eq, Metric.mem_closedBall] at hmem
              have hlt : |f t - f s2| < ε0 := by simpa [Metric.mem_ball, Real.dist_eq] using hb2 (lt_of_le_of_lt hmem (by linarith))
              exact mul_le_mul_of_nonneg_right hlt.le hρnn
            · simp [ρ2, image_eq_zero_of_notMem_tsupport hmem]
        _ = ε0 := by rw [integral_const_mul, hIρ2, mul_one]
    have hsubr : Set.Ioo (s1 - r) (s2 + r) ⊆ Set.Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hrhs_le : |∫ t in Set.Ioo a b, h t * χ t| ≤ ∫ t in Set.Ioo (s1 - r) (s2 + r), |h t| := by
      have heq_int : ∫ t in Set.Ioo a b, h t * χ t = ∫ t in Set.Ioo (s1 - r) (s2 + r), h t * χ t := by
        symm
        have hinter : Set.Ioo (s1 - r) (s2 + r) = Set.Ioo a b ∩ Set.Ioo (s1 - r) (s2 + r) :=
          (Set.inter_eq_right.mpr hsubr).symm
        rw [hinter, ← setIntegral_indicator measurableSet_Ioo]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        have hnull_lr : ∀ᵐ q : ℝ, q ≠ s1 - r ∧ q ≠ s2 + r := by
          rw [ae_iff]
          have hset : {q : ℝ | ¬(q ≠ s1 - r ∧ q ≠ s2 + r)} = {s1 - r} ∪ {s2 + r} := by
            ext q; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; tauto
          rw [hset]
          exact measure_union_null (measure_singleton (s1 - r)) (measure_singleton (s2 + r))
        filter_upwards [hnull_lr] with q hqne _
        by_cases hmem : q ∈ Set.Ioo (s1 - r) (s2 + r)
        · simp [Set.indicator, hmem]
        · have hnot : q ∉ Set.Icc (s1 - r) (s2 + r) := fun hm =>
            hmem ⟨lt_of_le_of_ne hm.1 hqne.1.symm, lt_of_le_of_ne hm.2 hqne.2⟩
          simp [Set.indicator, hmem, hχ_zero_out q hnot]
      rw [heq_int]
      calc |∫ t in Set.Ioo (s1 - r) (s2 + r), h t * χ t|
          ≤ ∫ t in Set.Ioo (s1 - r) (s2 + r), |h t * χ t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioo (s1 - r) (s2 + r), |h t| := by
            refine setIntegral_mono_on (IntegrableOn.mono_set hint_hχ hsubr).abs
              (IntegrableOn.mono_set hh.abs hsubr) measurableSet_Ioo fun t _ => ?_
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hχ_bd t)
    have hdiff_eq : (∫ t in Set.Ioo a b, f t * ρ2 t) - (∫ t in Set.Ioo a b, f t * ρ1 t) =
        ∫ t in Set.Ioo a b, h t * χ t := sub_eq_zero.mp hw0
    have h1 := abs_le.mp hclose1
    have h2 := abs_le.mp hclose2
    have h3 := abs_le.mp hrhs_le
    have habs : |f s2 - f s1| ≤ (∫ t in Set.Ioo (s1 - r) (s2 + r), |h t|) + 2 * ε0 := by
      rw [abs_le]; constructor <;> linarith
    dsimp [ε0] at htail_r habs
    linarith
  -- Extend from interior points `(s1, s2) ⊂ (a, b)` to all `a ≤ s1 ≤ s2 ≤ b` by continuity of `f`.
  intro s1 hs1 s2 hs2 hs12
  rcases eq_or_lt_of_le hs12 with rfl | hlt
  · simp
  · have hseq : ∀ n : ℕ, ∃ p1 p2 : ℝ, p1 ∈ Set.Ioo s1 s2 ∧ p2 ∈ Set.Ioo s1 s2 ∧ p1 < p2 ∧
        p1 - s1 < (s2 - s1) / (n + 3 : ℝ) ∧ s2 - p2 < (s2 - s1) / (n + 3 : ℝ) := by
      intro n
      let δ : ℝ := (s2 - s1) / (n + 4 : ℝ)
      have hδ : 0 < δ := by positivity
      have hsub1 : (s2 - s1) / (n + 4 : ℝ) ≤ (s2 - s1) / 4 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      refine ⟨s1 + δ, s2 - δ, ⟨by linarith, by dsimp [δ]; linarith⟩,
        ⟨by dsimp [δ]; linarith, by linarith⟩, by dsimp [δ]; linarith, ?_, ?_⟩
      · have hlt' : (n : ℝ) + 3 < (n : ℝ) + 4 := by linarith
        have hpos : 0 < (n : ℝ) + 3 := by positivity
        have := div_lt_div_of_pos_left (by linarith : 0 < s2 - s1) hpos hlt'
        dsimp [δ]; linarith
      · have hlt' : (n : ℝ) + 3 < (n : ℝ) + 4 := by linarith
        have hpos : 0 < (n : ℝ) + 3 := by positivity
        have := div_lt_div_of_pos_left (by linarith : 0 < s2 - s1) hpos hlt'
        dsimp [δ]; linarith
    choose p1 p2 hp1 hp2 hp12 hd1 hd2 using hseq
    have hp1_tend : Filter.Tendsto p1 Filter.atTop (nhdsWithin s1 (Set.Icc a b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n => ⟨le_trans hs1.1 (hp1 n).1.le, le_trans (hp1 n).2.le hs2.2⟩)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun n : ℕ => s1 + (s2 - s1) / (n + 3 : ℝ)) ?_
        (Filter.Eventually.of_forall fun n => (hp1 n).1.le)
        (Filter.Eventually.of_forall fun n => by linarith [hd1 n])
      have h0 : Filter.Tendsto (fun n : ℕ => (s2 - s1) / ((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hp2_tend : Filter.Tendsto p2 Filter.atTop (nhdsWithin s2 (Set.Icc a b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n => ⟨le_trans hs1.1 (hp2 n).1.le, le_trans (hp2 n).2.le hs2.2⟩)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ => s2 - (s2 - s1) / (n + 3 : ℝ)) (h := fun _ => s2) ?_ tendsto_const_nhds
        (Filter.Eventually.of_forall fun n => by linarith [hd2 n])
        (Filter.Eventually.of_forall fun n => (hp2 n).2.le)
      have h0 : Filter.Tendsto (fun n : ℕ => (s2 - s1) / ((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hflim : Filter.Tendsto (fun n => |f (p2 n) - f (p1 n)|) Filter.atTop (nhds |f s2 - f s1|) := by
      have h1 : Filter.Tendsto (fun n => f (p1 n)) Filter.atTop (nhds (f s1)) :=
        Filter.Tendsto.comp (hf s1 hs1) hp1_tend
      have h2 : Filter.Tendsto (fun n => f (p2 n)) Filter.atTop (nhds (f s2)) :=
        Filter.Tendsto.comp (hf s2 hs2) hp2_tend
      exact (h2.sub h1).abs
    refine le_of_tendsto hflim (Filter.Eventually.of_forall fun n => ?_)
    have hp1_ab : p1 n ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hs1.1 (hp1 n).1, lt_of_lt_of_le (hp1 n).2 hs2.2⟩
    have hp2_ab : p2 n ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hs1.1 (hp2 n).1, lt_of_lt_of_le (hp2 n).2 hs2.2⟩
    have hsub_n : Set.Ioo (p1 n) (p2 n) ⊆ Set.Ioo s1 s2 :=
      fun q hq => ⟨lt_trans (hp1 n).1 hq.1, lt_trans hq.2 (hp2 n).2⟩
    have hsub_ab : Set.Ioo s1 s2 ⊆ Set.Ioo a b :=
      fun q hq => ⟨lt_of_le_of_lt hs1.1 hq.1, lt_of_lt_of_le hq.2 hs2.2⟩
    have hhh_s : IntegrableOn (fun t => |h t|) (Set.Ioo s1 s2) :=
      IntegrableOn.mono_set hh.abs hsub_ab
    exact le_trans (hinterior (p1 n) hp1_ab (p2 n) hp2_ab (hp12 n))
      (setIntegral_mono_set hhh_s (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall hsub_n))

/-- Standard `L²` approximation to the identity for `mollify ker ε`:
`∫ ‖J_ε g - g‖² → 0` as `ε ↓ 0`. -/
lemma mollify_tendsto_L2 (ker : MollifierKernel) (g : L2Field) :
    Filter.Tendsto (fun ε : ℝ => ∫ x : Space3, ‖mollify ker ε g x - g x‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont_tau : Continuous (fun z : Space3 => ‖tauL2 z g - g‖ ^ 2) :=
    ((continuous_tauL2 g).sub continuous_const).norm.pow 2
  have hzero_tau : ‖tauL2 0 g - g‖ ^ 2 = 0 := by simp [tauL2_zero]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have h0_nhds : ∀ᶠ z : Space3 in 𝓝 0, ‖tauL2 z g - g‖ ^ 2 < δ := by
    have h1 := hcont_tau.tendsto 0
    rw [hzero_tau] at h1
    exact h1.eventually (gt_mem_nhds hδ)
  rcases Metric.eventually_nhds_iff.mp h0_nhds with ⟨r, hr, hball⟩
  refine ⟨r, hr, fun ε hε hεr => ?_⟩
  have hε_pos : 0 < ε := hε
  have hε_lt : ε < r := by
    have : |ε| < r := by simpa [Real.dist_eq] using hεr
    rwa [abs_of_pos hε_pos] at this
  let K : Space3 → ℝ := fun z => ε ^ (-(3 : ℝ)) * ker.j (ε⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hε_pos.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul ε⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) ε)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hε_pos) Metric.ball_subset_closedBall)
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hK_one : ∫ z : Space3, K z = 1 := mollifier_kernel_integral_one ker hε_pos
  have hg_mem : MemLp (g : Space3 → Space3) 2 volume := Lp.memLp g
  have hg_sq : Integrable (fun x : Space3 => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
  have hmoll_mem := (integral_mollify_sq_le ker hε_pos hg_mem).1
  have hdiff_int : Integrable (fun x : Space3 => ‖mollify ker ε g x - g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hmoll_mem.sub hg_mem).aestronglyMeasurable).mp (hmoll_mem.sub hg_mem)
  have hpt : ∀ x : Space3,
      ‖mollify ker ε g x - g x‖ ^ 2 ≤ ∫ z : Space3, K z * ‖g (x - z) - g x‖ ^ 2 := by
    intro x
    have hrew : mollify ker ε g x - g x = ∫ z : Space3, K z • (g (x - z) - g x) := by
      have h1 : mollify ker ε g x = ∫ z : Space3, K z • g (x - z) := by
        unfold mollify
        have := integral_sub_left_eq_self (μ := (volume : Measure Space3)) (fun y => K (x - y) • g y) x
        simpa [K, sub_sub_cancel] using this.symm
      have h2 : g x = ∫ z : Space3, K z • g x := by
        rw [integral_smul_const, hK_one, one_smul]
      have hint1 : Integrable (fun z : Space3 => K z • g (x - z)) volume := by
        have hgs : MemLp (fun z : Space3 => g (x - z)) 2 volume :=
          hg_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
        have hK2 : MemLp K 2 volume := hK_cont.memLp_of_hasCompactSupport hK_supp
        refine (hK2.integrable_mul hgs.norm).mono' (hK_cont.aestronglyMeasurable.smul hgs.aestronglyMeasurable) ?_
        filter_upwards with z
        rw [norm_smul, Real.norm_of_nonneg (hK_nn z)]
        exact le_rfl
      calc mollify ker ε g x - g x
          = (∫ z : Space3, K z • g (x - z)) - ∫ z : Space3, K z • g x := by rw [← h1, ← h2]
        _ = ∫ z : Space3, (K z • g (x - z) - K z • g x) := (integral_sub hint1 (hK_int.smul_const (g x))).symm
        _ = ∫ z : Space3, K z • (g (x - z) - g x) := by congr 1; ext z; rw [smul_sub]
    rw [hrew]
    have hnorm_le : ‖∫ z : Space3, K z • (g (x - z) - g x)‖ ≤ ∫ z : Space3, K z * ‖g (x - z) - g x‖ := by
      refine le_trans (norm_integral_le_integral_norm _)
        (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)))
      change ‖K z • (g (x - z) - g x)‖ = K z * ‖g (x - z) - g x‖
      rw [norm_smul, Real.norm_of_nonneg (hK_nn z)]
    have hsqrtK : MemLp (fun z : Space3 => Real.sqrt (K z)) 2 volume := by
      refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp hK_cont).aestronglyMeasurable).mpr ?_
      change Integrable (fun z : Space3 => (Real.sqrt (K z)) ^ 2) volume
      have hsq : (fun z : Space3 => (Real.sqrt (K z)) ^ 2) = K := by ext z; exact Real.sq_sqrt (hK_nn z)
      rw [hsq]; exact hK_int
    have hKw : MemLp (fun z : Space3 => Real.sqrt (K z) * ‖g (x - z) - g x‖) 2 volume := by
      have hgs : MemLp (fun z : Space3 => g (x - z)) 2 volume :=
        hg_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      have hmeas : AEStronglyMeasurable (fun z : Space3 => Real.sqrt (K z) * ‖g (x - z) - g x‖) volume :=
        (Real.continuous_sqrt.comp hK_cont).aestronglyMeasurable.mul
          (hgs.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
      refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
      rcases hK_supp.isCompact.exists_bound_of_continuousOn hK_cont.continuousOn with ⟨MK, hMK⟩
      have hdom : Integrable (fun z : Space3 => 2 * (max MK 0) * ‖g (x - z)‖ ^ 2 + (2 * ‖g x‖ ^ 2) * K z) volume :=
        ((hg_sq.comp_sub_left x).const_mul _).add (hK_int.const_mul _)
      refine hdom.mono' (hmeas.pow 2) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (hK_nn z)]
      have hKz : K z ≤ max MK 0 := by
        by_cases hz : z ∈ tsupport K
        · exact le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMK z hz)) (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hz]; exact le_max_right _ _
      have htri : ‖g (x - z) - g x‖ ^ 2 ≤ 2 * ‖g (x - z)‖ ^ 2 + 2 * ‖g x‖ ^ 2 := by
        have := norm_sub_le (g (x - z)) (g x)
        nlinarith [sq_nonneg (‖g (x - z)‖ - ‖g x‖), norm_nonneg (g (x - z)), norm_nonneg (g x), norm_nonneg (g (x - z) - g x)]
      calc K z * ‖g (x - z) - g x‖ ^ 2
          ≤ K z * (2 * ‖g (x - z)‖ ^ 2 + 2 * ‖g x‖ ^ 2) := mul_le_mul_of_nonneg_left htri (hK_nn z)
        _ = 2 * K z * ‖g (x - z)‖ ^ 2 + (2 * ‖g x‖ ^ 2) * K z := by ring
        _ ≤ 2 * max MK 0 * ‖g (x - z)‖ ^ 2 + (2 * ‖g x‖ ^ 2) * K z := by gcongr
    let f1 : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := hsqrtK.toLp _
    let f2 : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := hKw.toLp _
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm f1 f2) 2
    rw [sq_abs, mul_pow] at hcs
    have h12 : inner ℝ f1 f2 = ∫ z : Space3, K z * ‖g (x - z) - g x‖ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsqrtK.coeFn_toLp, hKw.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, real_inner_eq_re_inner]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      calc Real.sqrt (K z) * ‖g (x - z) - g x‖ * Real.sqrt (K z)
          = (Real.sqrt (K z) * Real.sqrt (K z)) * ‖g (x - z) - g x‖ := by ring
        _ = K z * ‖g (x - z) - g x‖ := by rw [Real.mul_self_sqrt (hK_nn z)]
    have hn1 : ‖f1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ z : Space3, inner ℝ (f1 z) (f1 z) = ∫ z : Space3, K z := by
            refine integral_congr_ae ?_
            filter_upwards [hsqrtK.coeFn_toLp] with z hz1
            rw [hz1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hK_nn z)]
        _ = 1 := hK_one
    have hn2 : ‖f2‖ ^ 2 = ∫ z : Space3, K z * ‖g (x - z) - g x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hKw.coeFn_toLp] with z hz2
      rw [hz2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hK_nn z)]
    rw [h12, hn1, hn2, one_mul] at hcs
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hcs
  have hprod_int : Integrable (fun p : Space3 × Space3 => K p.2 * ‖g (p.1 - p.2) - g p.1‖ ^ 2)
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    have hqmp : QuasiMeasurePreserving (fun p : Space3 × Space3 => p.1 - p.2) (volume.prod volume) volume := by
      have hsub_meas : Measurable (fun p : Space3 × Space3 => p.1 - p.2) :=
        continuous_fst.measurable.sub continuous_snd.measurable
      refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
      have hsec : ∀ x : Space3, volume {y : Space3 | x - y ∈ s} = 0 := fun x => by
        have h1 := (Measure.measurePreserving_sub_left (volume : Measure Space3) x).measure_preimage hs.nullMeasurableSet
        simpa [Set.preimage, h0] using h1
      change ∫⁻ x : Space3, volume {y : Space3 | x - y ∈ s} = 0; simp [hsec]
    have hmeas : AEStronglyMeasurable (fun p : Space3 × Space3 => K p.2 * ‖g (p.1 - p.2) - g p.1‖ ^ 2)
        (volume.prod volume) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul
        (((hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).sub
          hg_mem.aestronglyMeasurable.comp_fst).norm.pow 2)
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · have hdom : Integrable (fun x : Space3 => K z * (2 * ‖g (x - z)‖ ^ 2 + 2 * ‖g x‖ ^ 2)) volume :=
        (((hg_sq.comp_sub_right z).const_mul 2).add (hg_sq.const_mul 2)).const_mul (K z)
      have hgz_m : AEStronglyMeasurable (fun x : Space3 => g (x - z)) volume :=
        (hg_mem.comp_measurePreserving (measurePreserving_sub_right volume z)).aestronglyMeasurable
      have hmeas_x : AEStronglyMeasurable (fun x : Space3 => K z * ‖g (x - z) - g x‖ ^ 2) volume :=
        aestronglyMeasurable_const.mul ((hgz_m.sub hg_mem.aestronglyMeasurable).norm.pow 2)
      refine hdom.mono' hmeas_x ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))]
      have := norm_sub_le (g (x - z)) (g x)
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖g (x - z)‖ - ‖g x‖), norm_nonneg (g (x - z)), norm_nonneg (g x), norm_nonneg (g (x - z) - g x)]) (hK_nn z)
    · have hdom_z : Integrable (fun z : Space3 => (4 * ∫ x : Space3, ‖g x‖ ^ 2) * K z) volume :=
        hK_int.const_mul _
      have hmeas_z : AEStronglyMeasurable (fun z : Space3 => ∫ x : Space3, ‖K z * ‖g (x - z) - g x‖ ^ 2‖) volume :=
        (hmeas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      refine hdom_z.mono' hmeas_z ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      have hptz : (fun x : Space3 => ‖K z * ‖g (x - z) - g x‖ ^ 2‖) = fun x => K z * ‖g (x - z) - g x‖ ^ 2 := by
        ext x; exact Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))
      rw [hptz]
      have hdomx : Integrable (fun x : Space3 => K z * (2 * ‖g (x - z)‖ ^ 2 + 2 * ‖g x‖ ^ 2)) volume :=
        (((hg_sq.comp_sub_right z).const_mul 2).add (hg_sq.const_mul 2)).const_mul (K z)
      have hgz_m : AEStronglyMeasurable (fun x : Space3 => g (x - z)) volume :=
        (hg_mem.comp_measurePreserving (measurePreserving_sub_right volume z)).aestronglyMeasurable
      have hmeas_x : AEStronglyMeasurable (fun x : Space3 => K z * ‖g (x - z) - g x‖ ^ 2) volume :=
        aestronglyMeasurable_const.mul ((hgz_m.sub hg_mem.aestronglyMeasurable).norm.pow 2)
      have hintx : Integrable (fun x : Space3 => K z * ‖g (x - z) - g x‖ ^ 2) volume := by
        refine hdomx.mono' hmeas_x ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))]
        have := norm_sub_le (g (x - z)) (g x)
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖g (x - z)‖ - ‖g x‖), norm_nonneg (g (x - z)), norm_nonneg (g x), norm_nonneg (g (x - z) - g x)]) (hK_nn z)
      calc ∫ x : Space3, K z * ‖g (x - z) - g x‖ ^ 2
          ≤ ∫ x : Space3, K z * (2 * ‖g (x - z)‖ ^ 2 + 2 * ‖g x‖ ^ 2) :=
            integral_mono hintx hdomx fun x => mul_le_mul_of_nonneg_left (by
              have := norm_sub_le (g (x - z)) (g x)
              nlinarith [sq_nonneg (‖g (x - z)‖ - ‖g x‖), norm_nonneg (g (x - z)), norm_nonneg (g x), norm_nonneg (g (x - z) - g x)]) (hK_nn z)
        _ = K z * ((2 * ∫ x : Space3, ‖g (x - z)‖ ^ 2) + (2 * ∫ x : Space3, ‖g x‖ ^ 2)) := by
            have hcm : ∫ x : Space3, K z * (2 * ‖g (x - z)‖ ^ 2 + 2 * ‖g x‖ ^ 2) =
                K z * ∫ x : Space3, (2 * ‖g (x - z)‖ ^ 2 + 2 * ‖g x‖ ^ 2) := integral_const_mul _ _
            have hadd : ∫ x : Space3, (2 * ‖g (x - z)‖ ^ 2 + 2 * ‖g x‖ ^ 2) =
                (∫ x : Space3, 2 * ‖g (x - z)‖ ^ 2) + ∫ x : Space3, 2 * ‖g x‖ ^ 2 :=
              integral_add ((hg_sq.comp_sub_right z).const_mul 2) (hg_sq.const_mul 2)
            have h1 : ∫ x : Space3, 2 * ‖g (x - z)‖ ^ 2 = 2 * ∫ x : Space3, ‖g (x - z)‖ ^ 2 := integral_const_mul _ _
            have h2 : ∫ x : Space3, 2 * ‖g x‖ ^ 2 = 2 * ∫ x : Space3, ‖g x‖ ^ 2 := integral_const_mul _ _
            rw [hcm, hadd, h1, h2]
        _ = (4 * ∫ x : Space3, ‖g x‖ ^ 2) * K z := by
            have hsh : ∫ x : Space3, ‖g (x - z)‖ ^ 2 = ∫ y : Space3, ‖g y‖ ^ 2 :=
              integral_sub_right_eq_self (fun y => ‖g y‖ ^ 2) z
            rw [hsh]; ring
  have htau_eq : ∀ z : Space3, ∫ x : Space3, ‖g (x - z) - g x‖ ^ 2 = ‖tauL2 z g - g‖ ^ 2 := by
    intro z
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (tauL2 z g) g, tauL2_ae z g] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, real_inner_self_eq_norm_sq]
  have hle_delta : ∫ x : Space3, ‖mollify ker ε g x - g x‖ ^ 2 ≤ ∫ z : Space3, K z * ‖tauL2 z g - g‖ ^ 2 := by
    calc ∫ x : Space3, ‖mollify ker ε g x - g x‖ ^ 2
        ≤ ∫ x : Space3, ∫ z : Space3, K z * ‖g (x - z) - g x‖ ^ 2 :=
          integral_mono hdiff_int hprod_int.integral_prod_left hpt
      _ = ∫ z : Space3, ∫ x : Space3, K z * ‖g (x - z) - g x‖ ^ 2 := integral_integral_swap hprod_int
      _ = ∫ z : Space3, K z * ‖tauL2 z g - g‖ ^ 2 := by
          congr 1; ext z; rw [integral_const_mul, htau_eq z]
  have hstrict : ∫ z : Space3, K z * ‖tauL2 z g - g‖ ^ 2 < δ := by
    rcases (isCompact_closedBall (0 : Space3) ε).exists_isMaxOn (Metric.nonempty_closedBall.mpr hε_pos.le)
      hcont_tau.continuousOn with ⟨z0, hz0_mem, hz0_max⟩
    have hz0_lt : ‖tauL2 z0 g - g‖ ^ 2 < δ := by
      apply hball
      have : ‖z0‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz0_mem
      rw [dist_zero_right]; linarith
    have hint_lhs : Integrable (fun z : Space3 => K z * ‖tauL2 z g - g‖ ^ 2) volume :=
      (hK_cont.mul hcont_tau).integrable_of_hasCompactSupport hK_supp.mul_right
    calc ∫ z : Space3, K z * ‖tauL2 z g - g‖ ^ 2
        ≤ ∫ z : Space3, K z * ‖tauL2 z0 g - g‖ ^ 2 := by
          refine integral_mono hint_lhs (hK_int.mul_const _) fun z => ?_
          by_cases hKz : K z = 0
          · simp [hKz]
          · exact mul_le_mul_of_nonneg_left (hz0_max (Metric.ball_subset_closedBall (mollifier_kernel_support_subset ker hε_pos hKz))) (hK_nn z)
      _ = ‖tauL2 z0 g - g‖ ^ 2 := by rw [integral_mul_const, hK_one, one_mul]
      _ < δ := hz0_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact lt_of_le_of_lt hle_delta hstrict

/-- Uniform spatial `L²` bound on `multiDefectTensor c θ cfg b t` for all `b ∈ [-1, 1]^m` and `0 < t ≤ 1`. -/
lemma multiDefectTensor_L2_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ), 0 < t → t ≤ 1 →
        (∀ p q : Fin 3, MemLp (fun x : Space3 => multiDefectTensor c θ cfg b t x p q) 2 volume) ∧
        ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b t x) ≤ C_D := by
  have hsingle : ∀ i : Fin m, ∃ C : ℝ, 0 < C ∧
      ∀ b0 : ℝ, |b0| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
        (∀ p q : Fin 3, MemLp (fun x : Space3 => defectTensor c (θ.dilate (cfg.radii i)) b0 t x p q) 2 volume) ∧
        ∫ x : Space3, tensorNormSq (defectTensor c (θ.dilate (cfg.radii i)) b0 t x) ≤ C :=
    fun i => defectTensor_uniform_L2_bound c θ (cfg.radii_pos i)
  choose CDi hCDi_pos hCDi using hsingle
  have hVi : ∀ i : Fin m, ∃ CV : ℝ, 0 < CV ∧
      ∀ b0 : ℝ, |b0| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : Space3,
        ‖approxProfile c (θ.dilate (cfg.radii i)) b0 t z‖ ≤ CV / (Real.sqrt t + ‖z‖) :=
    fun i => approxProfile_pointwise_bound c θ (cfg.radii_pos i)
  choose CVi hCVi_pos hCVi using hVi
  have hcont_ap : ∀ (i : Fin m) (b0 t : ℝ), 0 < t →
      Continuous (fun x : Space3 => approxProfile c (θ.dilate (cfg.radii i)) b0 t (x - cfg.centers i)) := by
    intro i b0 t ht
    have h1 : Continuous (fun z : Space3 => uStar c t z) :=
      (c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹)).const_smul (Real.sqrt t)⁻¹
    have h2 : Continuous (fun z : Space3 => XMode c b0 t z) :=
      (c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹)).const_smul (b0 * t ^ (c.lam - (1 : ℝ) / 2))
    have h3 : Continuous (cutoffTail c.U0 (θ.dilate (cfg.radii i))) :=
      (cutoffTail_contDiff' c θ (cfg.radii_pos i)).continuous
    exact ((h1.add h2).sub h3).comp (continuous_id.sub continuous_const)
  have hcross : ∀ (i j : Fin m), ∃ Cij : ℝ, 0 < Cij ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ), 0 < t → t ≤ 1 →
        (∀ p q : Fin 3, MemLp (fun x : Space3 =>
          if i = j then 0
          else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) 2 volume) ∧
        ∫ x : Space3, tensorNormSq (fun p q =>
          if i = j then 0
          else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ≤ Cij := by
    intro i j
    by_cases hij : i = j
    · refine ⟨1, zero_lt_one, fun b t _ _ => ⟨fun p q => by simp [hij], ?_⟩⟩
      simp [hij, tensorNormSq]
    · have hne : cfg.centers i ≠ cfg.centers j := by
        intro heq
        exact Set.disjoint_left.mp (cfg.disjoint_balls i j hij)
          (Metric.mem_closedBall_self (cfg.radii_pos i).le)
          (by rw [heq]; exact Metric.mem_closedBall_self (cfg.radii_pos j).le)
      let δ : ℝ := ‖cfg.centers i - cfg.centers j‖ / 2
      have hδ : 0 < δ := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hne)]
      let I2 : ℝ := ∫ z in Metric.ball (0 : Space3) δ, (‖z‖ ^ 2)⁻¹
      let I4 : ℝ := ∫ z in (Metric.ball (0 : Space3) δ)ᶜ, (‖z‖ ^ 4)⁻¹
      have hI2_int : IntegrableOn (fun z : Space3 => (‖z‖ ^ 2)⁻¹) (Metric.ball (0 : Space3) δ) :=
        integrableOn_inv_norm_sq_ball hδ
      have hI4_int : IntegrableOn (fun z : Space3 => (‖z‖ ^ 4)⁻¹) (Metric.ball (0 : Space3) δ)ᶜ :=
        integrableOn_inv_norm_pow4_compl_ball hδ
      have hI2_nn : 0 ≤ I2 := integral_nonneg (fun _ => by positivity)
      have hI4_nn : 0 ≤ I4 := integral_nonneg (fun _ => by positivity)
      let Cij : ℝ := (CVi i * CVi j) ^ 2 * (2 * (δ ^ 2)⁻¹ * I2 + I4) + 1
      refine ⟨Cij, by positivity [hCVi_pos i, hCVi_pos j], fun b t ht ht1 => ?_⟩
      have hbi : |(b i).1| ≤ 1 := abs_le.mpr ⟨(b i).2.1, (b i).2.2⟩
      have hbj : |(b j).1| ≤ 1 := abs_le.mpr ⟨(b j).2.1, (b j).2.2⟩
      let Vi : Space3 → Space3 := fun x => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)
      let Vj : Space3 → Space3 := fun x => approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)
      have hcont_Vi : Continuous Vi := hcont_ap i (b i).1 t ht
      have hcont_Vj : Continuous Vj := hcont_ap j (b j).1 t ht
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      -- Build an explicit integrable dominating function for `‖Vi x‖² * ‖Vj x‖²` on `ℝ³`.
      let dom : Space3 → ℝ := fun x =>
        (CVi i * CVi j) ^ 2 * (
          Set.indicator (Metric.ball (cfg.centers i) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers i‖ ^ 2)⁻¹) x +
          Set.indicator (Metric.ball (cfg.centers j) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers j‖ ^ 2)⁻¹) x +
          Set.indicator (Metric.ball (cfg.centers i) δ)ᶜ (fun y => (1 / 2 : ℝ) * (‖y - cfg.centers i‖ ^ 4)⁻¹) x +
          Set.indicator (Metric.ball (cfg.centers j) δ)ᶜ (fun y => (1 / 2 : ℝ) * (‖y - cfg.centers j‖ ^ 4)⁻¹) x)
      have hshift_ball : ∀ x0 : Space3,
          Integrable (Set.indicator (Metric.ball x0 δ) (fun y : Space3 => (δ ^ 2)⁻¹ * (‖y - x0‖ ^ 2)⁻¹)) volume ∧
          ∫ y : Space3, Set.indicator (Metric.ball x0 δ) (fun y : Space3 => (δ ^ 2)⁻¹ * (‖y - x0‖ ^ 2)⁻¹) y =
            (δ ^ 2)⁻¹ * I2 := by
        intro x0
        have h1 : IntegrableOn (fun y : Space3 => (δ ^ 2)⁻¹ * (‖y - x0‖ ^ 2)⁻¹) (Metric.ball x0 δ) := by
          have hmp := measurePreserving_sub_right (volume : Measure Space3) x0
          have hpre : (fun y : Space3 => y - x0) ⁻¹' Metric.ball (0 : Space3) δ = Metric.ball x0 δ := by
            ext y; simp [Metric.mem_ball, dist_eq_norm]
          rw [IntegrableOn, ← hpre]
          exact ((hmp.restrict_preimage_emb (measurableEmbedding_subRight x0) (Metric.ball (0 : Space3) δ)).integrable_comp_emb
            (measurableEmbedding_subRight x0)).mpr (hI2_int.const_mul (δ ^ 2)⁻¹)
        refine ⟨(integrable_indicator_iff measurableSet_ball).mpr h1, ?_⟩
        rw [integral_indicator measurableSet_ball, integral_const_mul]
        congr 1
        have hmp := measurePreserving_sub_right (volume : Measure Space3) x0
        have hpre : (fun y : Space3 => y - x0) ⁻¹' Metric.ball (0 : Space3) δ = Metric.ball x0 δ := by
          ext y; simp [Metric.mem_ball, dist_eq_norm]
        rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_subRight x0) (fun z : Space3 => (‖z‖ ^ 2)⁻¹) _]
      have hshift_compl : ∀ x0 : Space3,
          Integrable (Set.indicator (Metric.ball x0 δ)ᶜ (fun y : Space3 => (1 / 2 : ℝ) * (‖y - x0‖ ^ 4)⁻¹)) volume ∧
          ∫ y : Space3, Set.indicator (Metric.ball x0 δ)ᶜ (fun y : Space3 => (1 / 2 : ℝ) * (‖y - x0‖ ^ 4)⁻¹) y =
            (1 / 2 : ℝ) * I4 := by
        intro x0
        have h1 : IntegrableOn (fun y : Space3 => (1 / 2 : ℝ) * (‖y - x0‖ ^ 4)⁻¹) (Metric.ball x0 δ)ᶜ := by
          have hmp := measurePreserving_sub_right (volume : Measure Space3) x0
          have hpre : (fun y : Space3 => y - x0) ⁻¹' (Metric.ball (0 : Space3) δ)ᶜ = (Metric.ball x0 δ)ᶜ := by
            ext y; simp [Metric.mem_ball, dist_eq_norm]
          rw [IntegrableOn, ← hpre]
          exact ((hmp.restrict_preimage_emb (measurableEmbedding_subRight x0) (Metric.ball (0 : Space3) δ)ᶜ).integrable_comp_emb
            (measurableEmbedding_subRight x0)).mpr (hI4_int.const_mul (1 / 2 : ℝ))
        refine ⟨(integrable_indicator_iff measurableSet_ball.compl).mpr h1, ?_⟩
        rw [integral_indicator measurableSet_ball.compl, integral_const_mul]
        congr 1
        have hmp := measurePreserving_sub_right (volume : Measure Space3) x0
        have hpre : (fun y : Space3 => y - x0) ⁻¹' (Metric.ball (0 : Space3) δ)ᶜ = (Metric.ball x0 δ)ᶜ := by
          ext y; simp [Metric.mem_ball, dist_eq_norm]
        rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_subRight x0) (fun z : Space3 => (‖z‖ ^ 4)⁻¹) _]
      have hdom_int : Integrable dom volume :=
        ((((hshift_ball (cfg.centers i)).1.add (hshift_ball (cfg.centers j)).1).add
          (hshift_compl (cfg.centers i)).1).add (hshift_compl (cfg.centers j)).1).const_mul _
      have hdom_val : ∫ x : Space3, dom x = (CVi i * CVi j) ^ 2 * (2 * (δ ^ 2)⁻¹ * I2 + I4) := by
        dsimp [dom]
        rw [integral_const_mul]
        have hadd1 := integral_add (((hshift_ball (cfg.centers i)).1.add (hshift_ball (cfg.centers j)).1).add
          (hshift_compl (cfg.centers i)).1) (hshift_compl (cfg.centers j)).1
        have hadd2 := integral_add ((hshift_ball (cfg.centers i)).1.add (hshift_ball (cfg.centers j)).1)
          (hshift_compl (cfg.centers i)).1
        have hadd3 := integral_add (hshift_ball (cfg.centers i)).1 (hshift_ball (cfg.centers j)).1
        have hsum_eq : ∫ x : Space3,
            (Set.indicator (Metric.ball (cfg.centers i) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers i‖ ^ 2)⁻¹) x +
             Set.indicator (Metric.ball (cfg.centers j) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers j‖ ^ 2)⁻¹) x +
             Set.indicator (Metric.ball (cfg.centers i) δ)ᶜ (fun y => (1 / 2 : ℝ) * (‖y - cfg.centers i‖ ^ 4)⁻¹) x +
             Set.indicator (Metric.ball (cfg.centers j) δ)ᶜ (fun y => (1 / 2 : ℝ) * (‖y - cfg.centers j‖ ^ 4)⁻¹) x) =
            ((δ ^ 2)⁻¹ * I2 + (δ ^ 2)⁻¹ * I2) + (1 / 2 : ℝ) * I4 + (1 / 2 : ℝ) * I4 := by
          have ha1 := (hshift_ball (cfg.centers i)).1
          have ha2 := (hshift_ball (cfg.centers j)).1
          have ha3 := (hshift_compl (cfg.centers i)).1
          have ha4 := (hshift_compl (cfg.centers j)).1
          have h12 : ∫ x : Space3,
              (Set.indicator (Metric.ball (cfg.centers i) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers i‖ ^ 2)⁻¹) x +
               Set.indicator (Metric.ball (cfg.centers j) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers j‖ ^ 2)⁻¹) x) =
              (δ ^ 2)⁻¹ * I2 + (δ ^ 2)⁻¹ * I2 := by
            rw [integral_add ha1 ha2, (hshift_ball (cfg.centers i)).2, (hshift_ball (cfg.centers j)).2]
          have h123 : ∫ x : Space3,
              ((Set.indicator (Metric.ball (cfg.centers i) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers i‖ ^ 2)⁻¹) x +
                Set.indicator (Metric.ball (cfg.centers j) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers j‖ ^ 2)⁻¹) x) +
               Set.indicator (Metric.ball (cfg.centers i) δ)ᶜ (fun y => (1 / 2 : ℝ) * (‖y - cfg.centers i‖ ^ 4)⁻¹) x) =
              ((δ ^ 2)⁻¹ * I2 + (δ ^ 2)⁻¹ * I2) + (1 / 2 : ℝ) * I4 := by
            have hadd := integral_add (ha1.add ha2) ha3
            dsimp only [Pi.add_apply] at hadd
            rw [hadd, h12, (hshift_compl (cfg.centers i)).2]
          have hadd := integral_add ((ha1.add ha2).add ha3) ha4
          dsimp only [Pi.add_apply] at hadd
          rw [hadd, h123, (hshift_compl (cfg.centers j)).2]
        rw [hsum_eq]; ring
      have hpt_ae : ∀ᵐ x : Space3, ‖Vi x‖ ^ 2 * ‖Vj x‖ ^ 2 ≤ dom x := by
        have hnull_ij : ∀ᵐ x : Space3, x ≠ cfg.centers i ∧ x ≠ cfg.centers j := by
          rw [ae_iff]
          have hset : {x : Space3 | ¬(x ≠ cfg.centers i ∧ x ≠ cfg.centers j)} = {cfg.centers i} ∪ {cfg.centers j} := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; tauto
          rw [hset]
          exact measure_union_null (measure_singleton (cfg.centers i)) (measure_singleton (cfg.centers j))
        filter_upwards [hnull_ij] with x hxne
        have hxi_pos : 0 < ‖x - cfg.centers i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne.1)
        have hxj_pos : 0 < ‖x - cfg.centers j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne.2)
        have hVi_bd : ‖Vi x‖ ≤ CVi i / ‖x - cfg.centers i‖ :=
          le_trans (hCVi i (b i).1 hbi t ht ht1 _) (div_le_div_of_nonneg_left (hCVi_pos i).le hxi_pos (by linarith))
        have hVj_bd : ‖Vj x‖ ≤ CVi j / ‖x - cfg.centers j‖ :=
          le_trans (hCVi j (b j).1 hbj t ht ht1 _) (div_le_div_of_nonneg_left (hCVi_pos j).le hxj_pos (by linarith))
        have hprod_bd : ‖Vi x‖ ^ 2 * ‖Vj x‖ ^ 2 ≤ (CVi i * CVi j) ^ 2 * ((‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹) := by
          have h1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hVi_bd 2)
            (pow_le_pow_left₀ (norm_nonneg _) hVj_bd 2) (sq_nonneg _) (by positivity)
          refine le_trans h1 (le_of_eq ?_)
          rw [div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
        refine le_trans hprod_bd (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        have hnn1 : 0 ≤ Set.indicator (Metric.ball (cfg.centers i) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers i‖ ^ 2)⁻¹) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        have hnn2 : 0 ≤ Set.indicator (Metric.ball (cfg.centers j) δ) (fun y => (δ ^ 2)⁻¹ * (‖y - cfg.centers j‖ ^ 2)⁻¹) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        have hnn3 : 0 ≤ Set.indicator (Metric.ball (cfg.centers i) δ)ᶜ (fun y => (1 / 2 : ℝ) * (‖y - cfg.centers i‖ ^ 4)⁻¹) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        have hnn4 : 0 ≤ Set.indicator (Metric.ball (cfg.centers j) δ)ᶜ (fun y => (1 / 2 : ℝ) * (‖y - cfg.centers j‖ ^ 4)⁻¹) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        by_cases hi : x ∈ Metric.ball (cfg.centers i) δ
        · have hxj_ge : δ ≤ ‖x - cfg.centers j‖ := by
            have hlt : ‖x - cfg.centers i‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hi
            have htri : ‖cfg.centers i - cfg.centers j‖ ≤ ‖x - cfg.centers i‖ + ‖x - cfg.centers j‖ := by
              calc ‖cfg.centers i - cfg.centers j‖ = ‖(x - cfg.centers j) - (x - cfg.centers i)‖ := by abel_nf
                _ ≤ ‖x - cfg.centers j‖ + ‖x - cfg.centers i‖ := norm_sub_le _ _
                _ = ‖x - cfg.centers i‖ + ‖x - cfg.centers j‖ := add_comm _ _
            dsimp [δ] at hlt ⊢; linarith
          have hinv : (‖x - cfg.centers j‖ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le hxj_ge 2)
          have hle1 : (‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹ ≤
              (δ ^ 2)⁻¹ * (‖x - cfg.centers i‖ ^ 2)⁻¹ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hinv (by positivity)
          rw [Set.indicator_of_mem hi]; linarith
        · by_cases hj : x ∈ Metric.ball (cfg.centers j) δ
          · have hxi_ge : δ ≤ ‖x - cfg.centers i‖ := by
              have hlt : ‖x - cfg.centers j‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hj
              have htri : ‖cfg.centers i - cfg.centers j‖ ≤ ‖x - cfg.centers i‖ + ‖x - cfg.centers j‖ := by
                calc ‖cfg.centers i - cfg.centers j‖ = ‖(x - cfg.centers j) - (x - cfg.centers i)‖ := by abel_nf
                  _ ≤ ‖x - cfg.centers j‖ + ‖x - cfg.centers i‖ := norm_sub_le _ _
                  _ = ‖x - cfg.centers i‖ + ‖x - cfg.centers j‖ := add_comm _ _
              dsimp [δ] at hlt ⊢; linarith
            have hinv : (‖x - cfg.centers i‖ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le hxi_ge 2)
            have hle2 : (‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹ ≤
                (δ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
            rw [Set.indicator_of_mem hj]; linarith
          · have ham : (‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹ ≤
                (1 / 2 : ℝ) * (‖x - cfg.centers i‖ ^ 4)⁻¹ + (1 / 2 : ℝ) * (‖x - cfg.centers j‖ ^ 4)⁻¹ := by
              have hsq := sq_nonneg ((‖x - cfg.centers i‖ ^ 2)⁻¹ - (‖x - cfg.centers j‖ ^ 2)⁻¹)
              have hp4i : ((‖x - cfg.centers i‖ ^ 2)⁻¹) ^ 2 = (‖x - cfg.centers i‖ ^ 4)⁻¹ := by
                rw [inv_pow, ← pow_mul]
              have hp4j : ((‖x - cfg.centers j‖ ^ 2)⁻¹) ^ 2 = (‖x - cfg.centers j‖ ^ 4)⁻¹ := by
                rw [inv_pow, ← pow_mul]
              nlinarith
            rw [Set.indicator_of_mem (Set.mem_compl hi), Set.indicator_of_mem (Set.mem_compl hj)]
            linarith
      have hprod_int : Integrable (fun x : Space3 => ‖Vi x‖ ^ 2 * ‖Vj x‖ ^ 2) volume := by
        refine hdom_int.mono' ((hcont_Vi.norm.pow 2).mul (hcont_Vj.norm.pow 2)).aestronglyMeasurable ?_
        filter_upwards [hpt_ae] with x hx
        rw [Real.norm_of_nonneg (by positivity)]; exact hx
      have htens_eq : ∀ x : Space3,
          tensorNormSq (fun p q => if i = j then 0 else outerProd (Vi x) (Vj x) p q) =
            ‖Vi x‖ ^ 2 * ‖Vj x‖ ^ 2 := by
        intro x
        simp only [hij, ↓reduceIte, tensorNormSq, outerProd]
        have hVi_sq : ∑ p : Fin 3, (Vi x p) ^ 2 = ‖Vi x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        have hVj_sq : ∑ q : Fin 3, (Vj x q) ^ 2 = ‖Vj x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [← hVi_sq, ← hVj_sq]; simp [Fin.sum_univ_three]; ring
      refine ⟨fun p q => ?_, ?_⟩
      · simp only [hij, ↓reduceIte]
        have hcont_pq : Continuous (fun x : Space3 => outerProd (Vi x) (Vj x) p q) :=
          ((EuclideanSpace.proj p).continuous.comp hcont_Vi).mul ((EuclideanSpace.proj q).continuous.comp hcont_Vj)
        refine (memLp_two_iff_integrable_sq hcont_pq.aestronglyMeasurable).mpr ?_
        refine hprod_int.mono' (hcont_pq.pow 2).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _), outerProd, mul_pow]
        exact mul_le_mul (by
          have := EuclideanSpace.norm_sq_eq (Vi x)
          have h1 : (Vi x p) ^ 2 ≤ ∑ k : Fin 3, ‖Vi x k‖ ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p) |> fun h => by simpa [Real.norm_eq_abs, sq_abs] using h
          linarith) (by
          have := EuclideanSpace.norm_sq_eq (Vj x)
          have h1 : (Vj x q) ^ 2 ≤ ∑ k : Fin 3, ‖Vj x k‖ ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ q) |> fun h => by simpa [Real.norm_eq_abs, sq_abs] using h
          linarith) (sq_nonneg _) (sq_nonneg _)
      · have heq_int : ∫ x : Space3, tensorNormSq (fun p q => if i = j then 0 else outerProd (Vi x) (Vj x) p q) =
            ∫ x : Space3, ‖Vi x‖ ^ 2 * ‖Vj x‖ ^ 2 := integral_congr_ae (Filter.Eventually.of_forall htens_eq)
        change ∫ x : Space3, tensorNormSq (fun p q => if i = j then 0 else outerProd (Vi x) (Vj x) p q) ≤ Cij
        rw [heq_int]
        calc ∫ x : Space3, ‖Vi x‖ ^ 2 * ‖Vj x‖ ^ 2
            ≤ ∫ x : Space3, dom x := integral_mono_ae hprod_int hdom_int hpt_ae
          _ = (CVi i * CVi j) ^ 2 * (2 * (δ ^ 2)⁻¹ * I2 + I4) := hdom_val
          _ ≤ Cij := by dsimp [Cij]; linarith
  choose Cij hCij_pos hCij using hcross
  let C_D : ℝ := 2 * (m : ℝ) * (∑ i : Fin m, CDi i) +
    2 * ((m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, Cij i j) + 1
  have hsum_nn1 : 0 ≤ ∑ i : Fin m, CDi i := Finset.sum_nonneg fun i _ => (hCDi_pos i).le
  have hsum_nn2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, Cij i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hCij_pos i j).le
  refine ⟨C_D, by positivity, fun b t ht ht1 => ?_⟩
  have hsingle_shift : ∀ i : Fin m,
      (∀ p q : Fin 3, MemLp (fun x : Space3 =>
        defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) 2 volume) ∧
      ∫ x : Space3, tensorNormSq (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)) ≤ CDi i := by
    intro i
    have hbi : |(b i).1| ≤ 1 := abs_le.mpr ⟨(b i).2.1, (b i).2.2⟩
    have h1 := hCDi i (b i).1 hbi t ht ht1
    refine ⟨fun p q => (h1.1 p q).comp_measurePreserving (measurePreserving_sub_right volume (cfg.centers i)), ?_⟩
    rw [integral_sub_right_eq_self (fun z => tensorNormSq (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t z)) (cfg.centers i)]
    exact h1.2
  have hmem : ∀ p q : Fin 3, MemLp (fun x : Space3 => multiDefectTensor c θ cfg b t x p q) 2 volume := by
    intro p q
    unfold multiDefectTensor
    refine MemLp.add ?_ ?_
    · exact memLp_finsetSum Finset.univ fun i _ => (hsingle_shift i).1 p q
    · exact memLp_finsetSum Finset.univ fun i _ =>
        memLp_finsetSum Finset.univ fun j _ => (hCij i j b t ht ht1).1 p q
  refine ⟨hmem, ?_⟩
  have htsq_int : Integrable (fun x : Space3 => tensorNormSq (multiDefectTensor c θ cfg b t x)) volume :=
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      (memLp_two_iff_integrable_sq (hmem p q).aestronglyMeasurable).mp (hmem p q)
  have hsingle_int : ∀ i : Fin m,
      Integrable (fun x : Space3 => tensorNormSq (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))) volume :=
    fun i => integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      (memLp_two_iff_integrable_sq ((hsingle_shift i).1 p q).aestronglyMeasurable).mp ((hsingle_shift i).1 p q)
  have hcross_int : ∀ i j : Fin m,
      Integrable (fun x : Space3 => tensorNormSq (fun p q =>
        if i = j then 0
        else outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)) volume :=
    fun i j => integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      (memLp_two_iff_integrable_sq ((hCij i j b t ht ht1).1 p q).aestronglyMeasurable).mp ((hCij i j b t ht ht1).1 p q)
  have hpt_le : ∀ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b t x) ≤
      2 * (m : ℝ) * (∑ i : Fin m, tensorNormSq (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))) +
      2 * ((m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, tensorNormSq (fun p q =>
        if i = j then 0
        else outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)) := by
    intro x
    unfold tensorNormSq multiDefectTensor
    have hcomp : ∀ p q : Fin 3,
        ((∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) +
         (∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)) ^ 2 ≤
        2 * (m : ℝ) * (∑ i : Fin m, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2) +
        2 * ((m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2) := by
      intro p q
      have h1 : (∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 ≤
          (m : ℝ) * ∑ i : Fin m, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin m))
          (fun i => defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q)
      have h2 : (∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤
          (m : ℝ) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := by
        have ha := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin m))
          (fun i => ∑ j : Fin m, if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)
        have hb : ∀ i : Fin m, (∑ j : Fin m, if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤
          (m : ℝ) * ∑ j : Fin m, (if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := fun i => by
          simpa using sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin m))
            (fun j => if i = j then 0 else outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)
        have hc : ∑ i : Fin m, (∑ j : Fin m, if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤
          (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hb i
        simp only [Finset.card_univ, Fintype.card_fin] at ha
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [sq_nonneg ((∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) -
        (∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q))]
    calc ∑ p : Fin 3, ∑ q : Fin 3, _
        ≤ ∑ p : Fin 3, ∑ q : Fin 3, (2 * (m : ℝ) * (∑ i : Fin m, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2) +
          2 * ((m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2)) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hcomp p q
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · congr 1
            calc ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin m, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2
                = ∑ p : Fin 3, ∑ i : Fin m, ∑ q : Fin 3, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 :=
                  Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ i : Fin m, ∑ p : Fin 3, ∑ q : Fin 3, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 :=
                  Finset.sum_comm
          · congr 1
            calc ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else outerProd
                  (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
                  (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2
                = ∑ p : Fin 3, ∑ i : Fin m, ∑ q : Fin 3, ∑ j : Fin m, (if i = j then 0 else outerProd
                  (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
                  (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := by
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ i : Fin m, ∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin m, (if i = j then 0 else outerProd
                  (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
                  (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 :=
                    Finset.sum_comm
              _ = ∑ i : Fin m, ∑ p : Fin 3, ∑ j : Fin m, ∑ q : Fin 3, (if i = j then 0 else outerProd
                  (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
                  (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin 3, ∑ q : Fin 3, (if i = j then 0 else outerProd
                  (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
                  (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hrhs_int : Integrable (fun x : Space3 =>
      2 * (m : ℝ) * (∑ i : Fin m, tensorNormSq (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))) +
      2 * ((m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, tensorNormSq (fun p q =>
        if i = j then 0
        else outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q))) volume :=
    ((integrable_finsetSum _ fun i _ => hsingle_int i).const_mul _).add
      ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcross_int i j).const_mul _)
  calc ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b t x)
      ≤ ∫ x : Space3, (2 * (m : ℝ) * (∑ i : Fin m, tensorNormSq (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))) +
          2 * ((m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, tensorNormSq (fun p q =>
            if i = j then 0
            else outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q))) :=
        integral_mono htsq_int hrhs_int hpt_le
    _ = 2 * (m : ℝ) * (∑ i : Fin m, ∫ x : Space3, tensorNormSq (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))) +
        2 * ((m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, ∫ x : Space3, tensorNormSq (fun p q =>
          if i = j then 0
          else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)) := by
        rw [integral_add ((integrable_finsetSum _ fun i _ => hsingle_int i).const_mul _)
          ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcross_int i j).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun i _ => hsingle_int i,
          integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcross_int i j]
        congr 2; refine Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hcross_int i j
    _ ≤ 2 * (m : ℝ) * (∑ i : Fin m, CDi i) + 2 * ((m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, Cij i j) := by
        gcongr
        · exact (hsingle_shift _).2
        · exact (hCij _ _ b t ht ht1).2
    _ ≤ C_D := by dsimp [C_D]; linarith

/-! ## Unpacking `centeredEnergy` and `supCenteredEnergy` for Regularized Solutions -/

lemma energySpace_norm_sq_eq' (u : EnergySpace) :
    ‖u‖ ^ 2 = ∫ y : Space3, ‖(u.1 : Space3 → Space3) y‖ ^ 2 := by
  change ‖u.1‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma gradNormSq_integrable_of_reg
    {ker : MollifierKernel} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    {w0 : EnergySpace} {ε h : ℝ} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker V D w0 ε h w gradW p) {t : ℝ} (ht : t ≤ 1) :
    Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
      ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) := by
  have hsub : (volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3) ≤
      (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht) le_rfl) le_rfl
  refine integrable_finsetSum _ fun i _ => ?_
  have hmi := (hreg.grad_memLp2 i).mono_measure hsub
  exact (memLp_two_iff_integrable_sq_norm hmi.aestronglyMeasurable).mp hmi

lemma centeredEnergy_inner_bddAbove
    {ker : MollifierKernel} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    {w0 : EnergySpace} {ε h : ℝ} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker V D w0 ε h w gradW p)
    (center : Space3) {t : ℝ} (hεt : ε ≤ t) (ht1 : t ≤ 1) (r : ℝ) :
    BddAbove { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } := by
  have hcont : ContinuousOn (fun q => ‖w q‖ ^ 2) (Set.Icc ε t) :=
    (hreg.continuous_H.mono (Set.Icc_subset_Icc_right ht1)).norm.pow 2
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hεt) hcont with ⟨q0, _, hq0⟩
  refine ⟨‖w q0‖ ^ 2, ?_⟩
  rintro val ⟨q, hq, rfl⟩
  have hw_sq : Integrable (fun y : Space3 => ‖(w q).1 y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (w q).1).aestronglyMeasurable).mp (Lp.memLp (w q).1)
  calc ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2
      ≤ ∫ y : Space3, ‖(w q).1 y‖ ^ 2 := setIntegral_le_integral hw_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    _ = ‖w q‖ ^ 2 := (energySpace_norm_sq_eq' (w q)).symm
    _ ≤ ‖w q0‖ ^ 2 := hq0 hq

lemma supCenteredEnergy_bddAbove
    {ker : MollifierKernel} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    {w0 : EnergySpace} {ε h : ℝ} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker V D w0 ε h w gradW p)
    (center : Space3) {a t : ℝ} (ha : -(1 / 4 : ℝ) < a) (hε : 0 < ε) (hεt : ε ≤ t) (ht1 : t ≤ 1) :
    BddAbove { val : ℝ | ∃ r : ℝ, Real.sqrt t ≤ r ∧ val = centeredEnergy w gradW center a ε r t } := by
  have ht_pos : 0 < t := lt_of_lt_of_le hε hεt
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hd_pos : 0 < (1 : ℝ) / 2 + 2 * a := by linarith
  have hcont : ContinuousOn (fun q => ‖w q‖ ^ 2) (Set.Icc ε t) :=
    (hreg.continuous_H.mono (Set.Icc_subset_Icc_right ht1)).norm.pow 2
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hεt) hcont with ⟨q0, _, hq0⟩
  let Gtot : ℝ := ∫ q in Set.Ioo ε t, ∫ y : Space3, gradNormSq gradW q y
  have hG_int := gradNormSq_integrable_of_reg hreg ht1
  have hG_nn : 0 ≤ Gtot := integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(Real.sqrt t) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * (‖w q0‖ ^ 2 + Gtot), ?_⟩
  rintro val ⟨r, hr, rfl⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hst_pos hr
  have hpow_le : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤ (Real.sqrt t) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
    rw [Real.rpow_neg hr_pos.le, Real.rpow_neg hst_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hst_pos _) (Real.rpow_le_rpow hst_pos.le hr (by linarith))
  have hsup_le : sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } ≤ ‖w q0‖ ^ 2 := by
    refine csSup_le ⟨∫ y in Metric.ball center r, ‖(w ε).1 y‖ ^ 2, ε, Set.left_mem_Icc.mpr hεt, rfl⟩ ?_
    rintro v ⟨q, hq, rfl⟩
    have hw_sq : Integrable (fun y : Space3 => ‖(w q).1 y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (w q).1).aestronglyMeasurable).mp (Lp.memLp (w q).1)
    calc ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2
        ≤ ∫ y : Space3, ‖(w q).1 y‖ ^ 2 := setIntegral_le_integral hw_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = ‖w q‖ ^ 2 := (energySpace_norm_sq_eq' (w q)).symm
      _ ≤ ‖w q0‖ ^ 2 := hq0 hq
  have hgrad_le : ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y ≤ Gtot := by
    have hrest : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε t)).prod (volume.restrict (Metric.ball center r))) :=
      hG_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    refine integral_mono_ae hrest.integral_prod_left hG_int.integral_prod_left ?_
    filter_upwards [(integrable_prod_iff hG_int.aestronglyMeasurable).mp hG_int |>.1] with q hq_int
    exact setIntegral_le_integral hq_int (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hinner_nn : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } +
      ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y := by
    have h1 : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } :=
      le_trans (integral_nonneg fun _ => sq_nonneg _)
        (le_csSup (centeredEnergy_inner_bddAbove hreg center hεt ht1 r) ⟨ε, Set.left_mem_Icc.mpr hεt, rfl⟩)
    have h2 : 0 ≤ ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y :=
      integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  unfold centeredEnergy
  exact mul_le_mul hpow_le (add_le_add hsup_le hgrad_le) hinner_nn (Real.rpow_nonneg hst_pos.le _)

lemma centeredEnergy_le_supCenteredEnergy
    {ker : MollifierKernel} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    {w0 : EnergySpace} {ε h : ℝ} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker V D w0 ε h w gradW p)
    (center : Space3) {a t r : ℝ} (ha : -(1 / 4 : ℝ) < a) (hε : 0 < ε) (hεt : ε ≤ t) (ht1 : t ≤ 1)
    (hr : Real.sqrt t ≤ r) :
    centeredEnergy w gradW center a ε r t ≤ supCenteredEnergy w gradW center a ε t :=
  le_csSup (supCenteredEnergy_bddAbove hreg center ha hε hεt ht1) ⟨r, hr, rfl⟩

lemma ball_L2_and_grad_le_of_supCenteredEnergy
    {ker : MollifierKernel} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    {w0 : EnergySpace} {ε h : ℝ} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker V D w0 ε h w gradW p)
    (center : Space3) {a t r B : ℝ} (ha : -(1 / 4 : ℝ) < a) (hε : 0 < ε) (hεt : ε ≤ t) (ht1 : t ≤ 1)
    (hr : Real.sqrt t ≤ r) (hsup : supCenteredEnergy w gradW center a ε t ≤ B) :
    (∀ q ∈ Set.Icc ε t, ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 ≤ B * r ^ (2 * ((1 : ℝ) / 2 + 2 * a))) ∧
    (∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y ≤ B * r ^ (2 * ((1 : ℝ) / 2 + 2 * a))) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le hε hεt)) hr
  have hce : centeredEnergy w gradW center a ε r t ≤ B :=
    le_trans (centeredEnergy_le_supCenteredEnergy hreg center ha hε hεt ht1 hr) hsup
  unfold centeredEnergy at hce
  have hmul : sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } +
      ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y ≤
      B * r ^ (2 * ((1 : ℝ) / 2 + 2 * a)) := by
    have hpos := Real.rpow_pos_of_pos hr_pos (2 * ((1 : ℝ) / 2 + 2 * a))
    have hinv : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * r ^ (2 * ((1 : ℝ) / 2 + 2 * a)) = 1 := by
      rw [Real.rpow_neg hr_pos.le, inv_mul_cancel₀ hpos.ne']
    have h1 := mul_le_mul_of_nonneg_right hce hpos.le
    calc _ = (r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) *
            (sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } +
             ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y)) *
            r ^ (2 * ((1 : ℝ) / 2 + 2 * a)) := by
          rw [mul_comm, ← mul_assoc, mul_comm (r ^ _), hinv, one_mul]
      _ ≤ B * r ^ (2 * ((1 : ℝ) / 2 + 2 * a)) := h1
  have hgrad_nn : 0 ≤ ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y :=
    integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsup_nn : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } :=
    le_trans (integral_nonneg fun _ => sq_nonneg _)
      (le_csSup (centeredEnergy_inner_bddAbove hreg center hεt ht1 r) ⟨ε, Set.left_mem_Icc.mpr hεt, rfl⟩)
  refine ⟨fun q hq => ?_, by linarith⟩
  have hle_sSup := le_csSup (centeredEnergy_inner_bddAbove hreg center hεt ht1 r) ⟨q, hq, rfl⟩
  linarith

/-! ## Dyadic Drift Bound and Global Energy Bound Eq. (9) -/

/-- Dyadic-shell `L²` bound on `multiApproxProfile * w(q)` using the centered energy bound at every center `k`. -/
lemma dyadic_multiApproxProfile_w_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    {a : ℝ} (_ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) :
    ∃ C_drift : ℝ, 0 < C_drift ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (M q : ℝ) (u : EnergySpace),
        0 ≤ M → 0 < q → q ≤ 1 →
        (∀ k : Fin m, ∀ r : ℝ, Real.sqrt q ≤ r →
          ∫ y in Metric.ball (cfg.centers k) r, ‖(u.1 : Space3 → Space3) y‖ ^ 2 ≤
            M ^ 2 * r ^ (2 * ((1 : ℝ) / 2 + 2 * a))) →
        Integrable (fun x : Space3 => ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) volume ∧
        ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2 ≤
          C_drift * M ^ 2 * q ^ (((1 : ℝ) / 2 + 2 * a) - 1) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have h4a_neg : 4 * a - 1 < 0 := by linarith
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (4 * a - 1) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h4a_neg; linarith
  have hVi : ∀ k : Fin m, ∃ CV : ℝ, 0 < CV ∧
      ∀ b0 : ℝ, |b0| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : Space3,
        ‖approxProfile c (θ.dilate (cfg.radii k)) b0 t z‖ ≤ CV / (Real.sqrt t + ‖z‖) :=
    fun k => approxProfile_pointwise_bound c θ (cfg.radii_pos k)
  choose CVi hCVi_pos hCVi using hVi
  let C_ann : ℝ := 1 + (2 : ℝ) ^ (2 * d) / (1 - (2 : ℝ) ^ (4 * a - 1))
  let C_drift : ℝ := (m : ℝ) * (∑ k : Fin m, CVi k ^ 2) * C_ann + 1
  have hsum_CV_nn : 0 ≤ ∑ k : Fin m, CVi k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (CVi k)
  refine ⟨C_drift, by positivity, fun b M q u hM hq hq1 hball => ?_⟩
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  -- Prove the bound for each single center `k : Fin m`.
  have hsingle_k : ∀ k : Fin m,
      Integrable (fun x : Space3 => ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2 *
        ‖(u.1 : Space3 → Space3) x‖ ^ 2) volume ∧
      ∫ x : Space3, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2 *
        ‖(u.1 : Space3 → Space3) x‖ ^ 2 ≤ CVi k ^ 2 * C_ann * M ^ 2 * q ^ (d - 1) := by
    intro k
    have hbk : |(b k).1| ≤ 1 := abs_le.mpr ⟨(b k).2.1, (b k).2.2⟩
    let Vk : Space3 → Space3 := fun x => approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)
    have hVk_cont : Continuous Vk := by
      have h1 : Continuous (fun z : Space3 => uStar c q z) :=
        (c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt q)⁻¹)).const_smul (Real.sqrt q)⁻¹
      have h2 : Continuous (fun z : Space3 => XMode c (b k).1 q z) :=
        (c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt q)⁻¹)).const_smul ((b k).1 * q ^ (c.lam - (1 : ℝ) / 2))
      have h3 : Continuous (cutoffTail c.U0 (θ.dilate (cfg.radii k))) :=
        (cutoffTail_contDiff' c θ (cfg.radii_pos k)).continuous
      exact ((h1.add h2).sub h3).comp (continuous_id.sub continuous_const)
    have hu_sq : Integrable (fun x : Space3 => ‖(u.1 : Space3 → Space3) x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
    have hVk_bd_unif : ∀ x : Space3, ‖Vk x‖ ≤ CVi k / Real.sqrt q := fun x =>
      le_trans (hCVi k (b k).1 hbk q hq hq1 _)
        (div_le_div_of_nonneg_left (hCVi_pos k).le hsq (by linarith [norm_nonneg (x - cfg.centers k)]))
    have hint_k : Integrable (fun x : Space3 => ‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) volume := by
      refine (hu_sq.const_mul ((CVi k / Real.sqrt q) ^ 2)).mono'
        ((hVk_cont.norm.pow 2).aestronglyMeasurable.mul hu_sq.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hVk_bd_unif x) 2) (sq_nonneg _)
    refine ⟨hint_k, ?_⟩
    -- Dyadic annular lintegral bound centered at `cfg.centers k`.
    let B0 : Set Space3 := Metric.ball (cfg.centers k) (Real.sqrt q)
    let Ann : ℕ → Set Space3 := fun n =>
      { x : Space3 | (2 : ℝ) ^ n * Real.sqrt q ≤ ‖x - cfg.centers k‖ ∧
        ‖x - cfg.centers k‖ < (2 : ℝ) ^ (n + 1) * Real.sqrt q }
    have hcov : (Set.univ : Set Space3) ⊆ B0 ∪ ⋃ n : ℕ, Ann n := by
      intro x _
      by_cases hlt : ‖x - cfg.centers k‖ < Real.sqrt q
      · exact Or.inl (by simpa [B0, Metric.mem_ball, dist_eq_norm] using hlt)
      · push Not at hlt; right
        have hex : ∃ n : ℕ, ‖x - cfg.centers k‖ < (2 : ℝ) ^ (n + 1) * Real.sqrt q := by
          have hlim : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 1) * Real.sqrt q) Filter.atTop Filter.atTop :=
            Filter.Tendsto.atTop_mul_const hsq
              ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
          exact (hlim.eventually (Filter.eventually_gt_atTop ‖x - cfg.centers k‖)).exists
        classical
        cases hn : Nat.find hex with
        | zero =>
          have hlt' : ‖x - cfg.centers k‖ < (2 : ℝ) ^ (0 + 1) * Real.sqrt q := by simpa [hn] using Nat.find_spec hex
          exact Set.mem_iUnion.mpr ⟨0, by simpa using hlt, hlt'⟩
        | succ m0 =>
          have hlt' : ‖x - cfg.centers k‖ < (2 : ℝ) ^ (m0 + 1 + 1) * Real.sqrt q := by simpa [hn] using Nat.find_spec hex
          have hge' : (2 : ℝ) ^ (m0 + 1) * Real.sqrt q ≤ ‖x - cfg.centers k‖ :=
            not_lt.mp (Nat.find_min hex (show m0 < Nat.find hex by rw [hn]; exact Nat.lt_succ_self m0))
          exact Set.mem_iUnion.mpr ⟨m0 + 1, hge', hlt'⟩
    have hsplit : ∫⁻ x : Space3, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
        (∫⁻ x in B0, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2)) +
        ∑' n : ℕ, ∫⁻ x in Ann n, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) := by
      calc ∫⁻ x : Space3, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2)
          = ∫⁻ x in (Set.univ : Set Space3), ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) := by
            rw [Measure.restrict_univ]
        _ ≤ ∫⁻ x in (B0 ∪ ⋃ n : ℕ, Ann n), ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) :=
            lintegral_mono_set hcov
        _ ≤ (∫⁻ x in B0, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2)) +
            ∫⁻ x in (⋃ n : ℕ, Ann n), ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) :=
            lintegral_union_le _ _ _
        _ ≤ (∫⁻ x in B0, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2)) +
            ∑' n : ℕ, ∫⁻ x in Ann n, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) :=
            add_le_add_right (lintegral_iUnion_le _ _) _
    have hB0_le : ∫⁻ x in B0, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
        ENNReal.ofReal (CVi k ^ 2 * M ^ 2 * q ^ (d - 1)) := by
      have h1 : ∫⁻ x in B0, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
          ENNReal.ofReal ((CVi k / Real.sqrt q) ^ 2) * ∫⁻ x in B0, ENNReal.ofReal (‖(u.1 : Space3 → Space3) x‖ ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hVk_bd_unif x) 2) (sq_nonneg _))
      have hball0 : ∫⁻ x in B0, ENNReal.ofReal (‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
          ENNReal.ofReal (M ^ 2 * (Real.sqrt q) ^ (2 * d)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hu_sq.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hball k (Real.sqrt q) le_rfl)
      have hcalc : (CVi k / Real.sqrt q) ^ 2 * (M ^ 2 * (Real.sqrt q) ^ (2 * d)) = CVi k ^ 2 * M ^ 2 * q ^ (d - 1) := by
        rw [div_pow, Real.sq_sqrt hq.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le,
          show (1 / 2 : ℝ) * (2 * d) = d by ring,
          Real.rpow_sub hq, Real.rpow_one]; ring
      calc _ ≤ ENNReal.ofReal ((CVi k / Real.sqrt q) ^ 2) * ENNReal.ofReal (M ^ 2 * (Real.sqrt q) ^ (2 * d)) :=
            le_trans h1 (by gcongr)
        _ = ENNReal.ofReal (CVi k ^ 2 * M ^ 2 * q ^ (d - 1)) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), hcalc]
    have hAnn_le : ∀ n : ℕ,
        ∫⁻ x in Ann n, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
          ENNReal.ofReal (CVi k ^ 2 * (2 : ℝ) ^ (2 * d) * M ^ 2 * ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) := by
      intro n
      let rn : ℝ := (2 : ℝ) ^ n * Real.sqrt q
      have hrn_pos : 0 < rn := by positivity
      have h2rn_ge : Real.sqrt q ≤ 2 * rn := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
        dsimp [rn]; nlinarith
      have hsub_ball : Ann n ⊆ Metric.ball (cfg.centers k) (2 * rn) := by
        intro x hx
        rw [Metric.mem_ball, dist_eq_norm]
        have : (2 : ℝ) ^ (n + 1) * Real.sqrt q = 2 * rn := by dsimp [rn]; rw [pow_succ]; ring
        linarith [hx.2]
      have h1 : ∫⁻ x in Ann n, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
          ENNReal.ofReal ((CVi k / rn) ^ 2) * ∫⁻ x in Metric.ball (cfg.centers k) (2 * rn),
            ENNReal.ofReal (‖(u.1 : Space3 → Space3) x‖ ^ 2) := by
        calc ∫⁻ x in Ann n, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2)
            ≤ ∫⁻ x in Ann n, ENNReal.ofReal ((CVi k / rn) ^ 2) * ENNReal.ofReal (‖(u.1 : Space3 → Space3) x‖ ^ 2) := by
              refine setLIntegral_mono_ae' (measurableSet_Ici.preimage (continuous_norm.comp (continuous_id.sub continuous_const)).measurable |>.inter
                (measurableSet_Iio.preimage (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)) ?_
              filter_upwards with x hx
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]
              have hVkx : ‖Vk x‖ ≤ CVi k / rn :=
                le_trans (hCVi k (b k).1 hbk q hq hq1 _)
                  (div_le_div_of_nonneg_left (hCVi_pos k).le hrn_pos (by linarith [hx.1]))
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) hVkx 2) (sq_nonneg _))
          _ = ENNReal.ofReal ((CVi k / rn) ^ 2) * ∫⁻ x in Ann n, ENNReal.ofReal (‖(u.1 : Space3 → Space3) x‖ ^ 2) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal ((CVi k / rn) ^ 2) * ∫⁻ x in Metric.ball (cfg.centers k) (2 * rn),
              ENNReal.ofReal (‖(u.1 : Space3 → Space3) x‖ ^ 2) := by
              gcongr
      have hballn : ∫⁻ x in Metric.ball (cfg.centers k) (2 * rn), ENNReal.ofReal (‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
          ENNReal.ofReal (M ^ 2 * (2 * rn) ^ (2 * d)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hu_sq.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hball k (2 * rn) h2rn_ge)
      have hcalc : (CVi k / rn) ^ 2 * (M ^ 2 * (2 * rn) ^ (2 * d)) =
          CVi k ^ 2 * (2 : ℝ) ^ (2 * d) * M ^ 2 * rn ^ (2 * d - 2) := by
        rw [div_pow, Real.mul_rpow zero_le_two hrn_pos.le, Real.rpow_sub hrn_pos, Real.rpow_two]; ring
      calc _ ≤ ENNReal.ofReal ((CVi k / rn) ^ 2) * ENNReal.ofReal (M ^ 2 * (2 * rn) ^ (2 * d)) :=
            le_trans h1 (by gcongr)
        _ = ENNReal.ofReal (CVi k ^ 2 * (2 : ℝ) ^ (2 * d) * M ^ 2 * rn ^ (2 * d - 2)) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), hcalc]
    have hsum_ann : ∑' n : ℕ, ∫⁻ x in Ann n, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
        ENNReal.ofReal (CVi k ^ 2 * ((2 : ℝ) ^ (2 * d) / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1)) := by
      have hsumm : Summable (fun n : ℕ => ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) := by
        have hr_lt : (2 : ℝ) ^ (4 * a - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h4a_neg
        have hr_nn : 0 ≤ (2 : ℝ) ^ (4 * a - 1) := (Real.rpow_pos_of_pos two_pos _).le
        have hterm : ∀ n : ℕ, ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2) =
            ((2 : ℝ) ^ (4 * a - 1)) ^ n * q ^ (d - 1) := by
          intro n
          rw [Real.mul_rpow (pow_nonneg zero_le_two n) hsq.le]
          have h1 : ((2 : ℝ) ^ n) ^ (2 * d - 2) = ((2 : ℝ) ^ (4 * a - 1)) ^ n := by
            rw [show 2 * d - 2 = 4 * a - 1 by dsimp [d]; ring, ← Real.rpow_natCast (2 : ℝ) n,
              ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
          have h2 : (Real.sqrt q) ^ (2 * d - 2) = q ^ (d - 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]; congr 1; ring
          rw [h1, h2]
        simp_rw [hterm]
        exact (summable_geometric_of_lt_one hr_nn hr_lt).mul_right _
      calc ∑' n : ℕ, ∫⁻ x in Ann n, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2)
          ≤ ∑' n : ℕ, ENNReal.ofReal (CVi k ^ 2 * (2 : ℝ) ^ (2 * d) * M ^ 2 * ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) :=
            ENNReal.tsum_le_tsum hAnn_le
        _ = ENNReal.ofReal (∑' n : ℕ, CVi k ^ 2 * (2 : ℝ) ^ (2 * d) * M ^ 2 * ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsumm.mul_left _)]
        _ = ENNReal.ofReal (CVi k ^ 2 * ((2 : ℝ) ^ (2 * d) / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1)) := by
            rw [tsum_mul_left, dyadic_annular_sum_eq ha2 hq]; congr 1; ring
    have htot_lin : ∫⁻ x : Space3, ENNReal.ofReal (‖Vk x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) ≤
        ENNReal.ofReal (CVi k ^ 2 * C_ann * M ^ 2 * q ^ (d - 1)) := by
      calc _ ≤ ENNReal.ofReal (CVi k ^ 2 * M ^ 2 * q ^ (d - 1)) +
              ENNReal.ofReal (CVi k ^ 2 * ((2 : ℝ) ^ (2 * d) / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1)) :=
            le_trans hsplit (add_le_add hB0_le hsum_ann)
        _ = ENNReal.ofReal (CVi k ^ 2 * C_ann * M ^ 2 * q ^ (d - 1)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; dsimp [C_ann]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (Filter.Eventually.of_forall fun _ => by positivity)] at htot_lin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot_lin
  have hcont_V : Continuous (multiApproxProfile c θ cfg b q) := by
    unfold multiApproxProfile
    refine continuous_finsetSum _ fun k _ => ?_
    have h1 : Continuous (fun z : Space3 => uStar c q z) :=
      (c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt q)⁻¹)).const_smul (Real.sqrt q)⁻¹
    have h2 : Continuous (fun z : Space3 => XMode c (b k).1 q z) :=
      (c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt q)⁻¹)).const_smul ((b k).1 * q ^ (c.lam - (1 : ℝ) / 2))
    have h3 : Continuous (cutoffTail c.U0 (θ.dilate (cfg.radii k))) :=
      (cutoffTail_contDiff' c θ (cfg.radii_pos k)).continuous
    exact ((h1.add h2).sub h3).comp (continuous_id.sub continuous_const)
  have hpt_sum : ∀ x : Space3,
      ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2 ≤
        (m : ℝ) * ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2 *
          ‖(u.1 : Space3 → Space3) x‖ ^ 2 := by
    intro x
    have h1 : ‖multiApproxProfile c θ cfg b q x‖ ≤
        ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ :=
      norm_sum_le _ _
    have h2 : ‖multiApproxProfile c θ cfg b q x‖ ^ 2 ≤
        (m : ℝ) * ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin m))
        (fun k => ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖)
      simp only [Finset.card_univ, Fintype.card_fin] at hcs
      exact le_trans hsq hcs
    calc ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2
        ≤ ((m : ℝ) * ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2) *
          ‖(u.1 : Space3 → Space3) x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (m : ℝ) * ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2 *
          ‖(u.1 : Space3 → Space3) x‖ ^ 2 := by rw [mul_assoc, Finset.sum_mul]
  have hrhs_int : Integrable (fun x : Space3 =>
      (m : ℝ) * ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2 *
        ‖(u.1 : Space3 → Space3) x‖ ^ 2) volume :=
    (integrable_finsetSum _ fun k _ => (hsingle_k k).1).const_mul _
  have hu_sq : Integrable (fun x : Space3 => ‖(u.1 : Space3 → Space3) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
  have hlhs_int : Integrable (fun x : Space3 => ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2) volume := by
    refine hrhs_int.mono' ((hcont_V.norm.pow 2).aestronglyMeasurable.mul hu_sq.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt_sum x
  refine ⟨hlhs_int, ?_⟩
  calc ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(u.1 : Space3 → Space3) x‖ ^ 2
      ≤ ∫ x : Space3, (m : ℝ) * ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2 *
          ‖(u.1 : Space3 → Space3) x‖ ^ 2 := integral_mono hlhs_int hrhs_int hpt_sum
    _ = (m : ℝ) * ∑ k : Fin m, ∫ x : Space3, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 q (x - cfg.centers k)‖ ^ 2 *
          ‖(u.1 : Space3 → Space3) x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => (hsingle_k k).1]
    _ ≤ (m : ℝ) * ∑ k : Fin m, CVi k ^ 2 * C_ann * M ^ 2 * q ^ (d - 1) := by
        gcongr; exact (hsingle_k _).2
    _ = ((m : ℝ) * (∑ k : Fin m, CVi k ^ 2) * C_ann) * M ^ 2 * q ^ (d - 1) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ ≤ C_drift * M ^ 2 * q ^ (d - 1) := by
        have hnn : 0 ≤ M ^ 2 * q ^ (d - 1) := by positivity
        dsimp [C_drift]; nlinarith

/-- If `u : ℝ → Lp E 2 volume` is continuous on `[a, b]` (`a < b`), there exists a jointly
measurable space-time representative `u_rep : ℝ → Space3 → E` in `L²((a, b) × ℝ³)` that agrees
a.e. in `Space3` with `u s` for EVERY `s ∈ [a, b]`. -/
theorem exists_joint_measurable_rep_of_continuousOn
    {a b : ℝ} (hab : a < b) {u : ℝ → L2Field}
    (hu : ContinuousOn u (Set.Icc a b)) :
    ∃ u_rep : ℝ → Space3 → Space3,
      MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
      ∀ s ∈ Set.Icc a b, u_rep s =ᵐ[volume] (u s : Space3 → Space3) := by
  let μT : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  have huc : UniformContinuousOn u (Set.Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hu
  -- For each `k : ℕ`, choose `N k ≥ 1` so grid mesh `(b - a) / N k` keeps `‖u s - u t‖ < 2⁻ᵏ`.
  have hgrid : ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |s - t| ≤ (b - a) / (N : ℝ) →
        ‖u s - u t‖ ≤ ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rcases Metric.uniformContinuousOn_iff.mp huc ((1 / 2 : ℝ) ^ k) hpos with ⟨δ, hδ, hδ_bd⟩
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨max N0 1, le_max_right _ _, fun s hs t ht hst => ?_⟩
    have hN_pos : (0 : ℝ) < (max N0 1 : ℕ) := by positivity
    have hmesh : (b - a) / (max N0 1 : ℕ) < δ := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : (b - a) / δ < (max N0 1 : ℕ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left _ _))
      rwa [div_lt_iff₀ hδ, mul_comm] at h1
    have hlt := hδ_bd s hs t ht (by rw [Real.dist_eq]; exact lt_of_le_of_lt hst hmesh)
    rw [dist_eq_norm] at hlt
    exact hlt.le
  choose N hN_pos hN_bd using hgrid
  let cell : (k : ℕ) → Fin (N k) → Set ℝ := fun k j =>
    Set.Ico (a + (j : ℝ) * (b - a) / (N k : ℝ)) (a + ((j : ℝ) + 1) * (b - a) / (N k : ℝ))
  let pt : (k : ℕ) → Fin (N k) → ℝ := fun k j => a + (j : ℝ) * (b - a) / (N k : ℝ)
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hpt_mem : ∀ k (j : Fin (N k)), pt k j ∈ Set.Icc a b := fun k j => by
    have hNk : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hN_pos k))
    have hj1 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hj2 : (j : ℝ) ≤ (N k : ℝ) := Nat.cast_le.mpr j.isLt.le
    constructor
    · dsimp [pt]
      have hterm_nn : 0 ≤ (j : ℝ) * (b - a) / (N k : ℝ) := by positivity
      linarith
    · dsimp [pt]
      have : (j : ℝ) * (b - a) / (N k : ℝ) ≤ b - a := by rw [div_le_iff₀ hNk]; nlinarith
      linarith
  let F : ℕ → ℝ × Space3 → Space3 := fun k tx =>
    ∑ j : Fin (N k), Set.indicator (cell k j) (fun _ => (u (pt k j) : Space3 → Space3) tx.2) tx.1
  have hcell_uniq : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Ioo a b →
      ∃ j : Fin (N k), s ∈ cell k j ∧ ∀ j' : Fin (N k), s ∈ cell k j' → j' = j := by
    intro k s hs
    have hNk : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hN_pos k))
    let q : ℝ := (s - a) * (N k : ℝ) / (b - a)
    have hsa_nn : 0 ≤ s - a := sub_nonneg.mpr hs.1.le
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < (N k : ℝ) := by
      dsimp [q]; rw [div_lt_iff₀ hba_pos]
      have hs_lt : s - a < b - a := by linarith [hs.2]
      have h1 : (s - a) * (N k : ℝ) < (b - a) * (N k : ℝ) := mul_lt_mul_of_pos_right hs_lt hNk
      rwa [mul_comm (b - a) (N k : ℝ)] at h1
    have hfl_lt : Nat.floor q < N k := (Nat.floor_lt hq_nn).mpr hq_lt
    let j0 : Fin (N k) := ⟨Nat.floor q, hfl_lt⟩
    have hj0_mem : s ∈ cell k j0 := by
      have h1 : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_nn
      have h2 : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
      dsimp [cell, j0, q] at h1 h2 ⊢
      constructor
      · rw [le_div_iff₀ hba_pos] at h1
        have : (Nat.floor q : ℝ) * (b - a) / (N k : ℝ) ≤ s - a := by rw [div_le_iff₀ hNk]; linarith
        linarith
      · rw [div_lt_iff₀ hba_pos] at h2
        have : s - a < ((Nat.floor q : ℝ) + 1) * (b - a) / (N k : ℝ) := by rw [lt_div_iff₀ hNk]; linarith
        linarith
    refine ⟨j0, hj0_mem, fun j' hj' => ?_⟩
    by_contra hne
    have hord : (j' : ℕ) < (j0 : ℕ) ∨ (j0 : ℕ) < (j' : ℕ) := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hord with hlt | hgt
    · have hle : (j' : ℝ) + 1 ≤ (j0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : a + ((j' : ℝ) + 1) * (b - a) / (N k : ℝ) ≤ a + (j0 : ℝ) * (b - a) / (N k : ℝ) := by gcongr
      linarith [hj'.2, hj0_mem.1]
    · have hle : (j0 : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : a + ((j0 : ℝ) + 1) * (b - a) / (N k : ℝ) ≤ a + (j' : ℝ) * (b - a) / (N k : ℝ) := by gcongr
      linarith [hj0_mem.2, hj'.1]
  have hF_mem : ∀ k : ℕ, MemLp (F k) 2 μT := by
    intro k
    refine memLp_finsetSum Finset.univ fun j _ => ?_
    have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space3 =>
        Set.indicator (cell k j) (fun _ => (u (pt k j) : Space3 → Space3) tx.2) tx.1) μT := by
      have heq : (fun tx : ℝ × Space3 => Set.indicator (cell k j) (fun _ => (u (pt k j) : Space3 → Space3) tx.2) tx.1) =
          Set.indicator ((cell k j) ×ˢ (Set.univ : Set Space3)) (fun tx => (u (pt k j) : Space3 → Space3) tx.2) := by
        ext ⟨s, x⟩; by_cases hs : s ∈ cell k j <;> simp [Set.indicator, hs]
      rw [heq]
      exact (Lp.memLp (u (pt k j))).aestronglyMeasurable.comp_snd.indicator (measurableSet_Ico.prod MeasurableSet.univ)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hdom : Integrable (fun tx : ℝ × Space3 => ‖(u (pt k j) : Space3 → Space3) tx.2‖ ^ 2) μT := by
      have hu2 : Integrable (fun x : Space3 => ‖(u (pt k j) : Space3 → Space3) x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp (u (pt k j))).aestronglyMeasurable).mp (Lp.memLp (u (pt k j)))
      exact (integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioo a b))).mul_prod hu2 |>.congr
        (Filter.Eventually.of_forall fun tx => by simp)
    refine hdom.mono' (hmeas.norm.pow 2) ?_
    filter_upwards with tx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hs : tx.1 ∈ cell k j
    · simp [Set.indicator, hs]
    · simp [Set.indicator, hs]
  let FLp : ℕ → MeasureTheory.Lp Space3 2 μT := fun k => (hF_mem k).toLp (F k)
  have hF_slice : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Ioo a b →
      ∃ j : Fin (N k), (∀ x : Space3, F k (s, x) = (u (pt k j) : Space3 → Space3) x) ∧
        ‖u (pt k j) - u s‖ ≤ ((1 / 2 : ℝ) ^ k) := by
    intro k s hs
    rcases hcell_uniq k hs with ⟨j, hj, huniq⟩
    refine ⟨j, fun x => ?_, ?_⟩
    · dsimp [F]
      rw [Finset.sum_eq_single j]
      · simp [Set.indicator, hj]
      · intro j' _ hne
        have hnot : s ∉ cell k j' := fun h => hne (huniq j' h)
        simp [Set.indicator, hnot]
      · intro h; exact absurd (Finset.mem_univ j) h
    · refine hN_bd k (pt k j) (hpt_mem k j) s (Set.Ioo_subset_Icc_self hs) ?_
      have hdiff : (a + ((j : ℝ) + 1) * (b - a) / (N k : ℝ)) - (a + (j : ℝ) * (b - a) / (N k : ℝ)) =
          (b - a) / (N k : ℝ) := by ring
      dsimp [cell, pt] at hj ⊢
      rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
  have hdiff_sq : ∀ k l : ℕ, ‖FLp k - FLp l‖ ^ 2 ≤ (b - a) * (((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2) := by
    intro k l
    have hsub_mem : MemLp (fun tx => F k tx - F l tx) 2 μT := (hF_mem k).sub (hF_mem l)
    have hsub_int : Integrable (fun tx => ‖F k tx - F l tx‖ ^ 2) μT :=
      (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
    have hnorm_eq : ‖FLp k - FLp l‖ ^ 2 = ∫ tx : ℝ × Space3, ‖F k tx - F l tx‖ ^ 2 ∂μT := by
      have h1 : ‖FLp k - FLp l‖ ^ 2 = ∫ tx : ℝ × Space3, ‖(FLp k - FLp l) tx‖ ^ 2 ∂μT := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (FLp k) (FLp l), (hF_mem k).coeFn_toLp, (hF_mem l).coeFn_toLp] with tx h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [hnorm_eq, integral_prod _ hsub_int]
    have hsec : ∀ s ∈ Set.Ioo a b, ∫ x : Space3, ‖F k (s, x) - F l (s, x)‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2 := by
      intro s hs
      rcases hF_slice k hs with ⟨jk, hFk, hdk⟩
      rcases hF_slice l hs with ⟨jl, hFl, hdl⟩
      have heq_x : (fun x : Space3 => ‖F k (s, x) - F l (s, x)‖ ^ 2) =ᵐ[volume]
          fun x => ‖((u (pt k jk) - u (pt l jl) : L2Field) : Space3 → Space3) x‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (u (pt k jk)) (u (pt l jl))] with x hx
        rw [hFk x, hFl x, hx, Pi.sub_apply]
      rw [integral_congr_ae heq_x]
      have hnsq : ∫ x : Space3, ‖((u (pt k jk) - u (pt l jl) : L2Field) : Space3 → Space3) x‖ ^ 2 =
          ‖u (pt k jk) - u (pt l jl)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
      rw [hnsq]
      have htri : ‖u (pt k jk) - u (pt l jl)‖ ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l := by
        calc ‖u (pt k jk) - u (pt l jl)‖ = ‖(u (pt k jk) - u s) - (u (pt l jl) - u s)‖ := by abel_nf
          _ ≤ ‖u (pt k jk) - u s‖ + ‖u (pt l jl) - u s‖ := norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l := add_le_add hdk hdl
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc ∫ s in Set.Ioo a b, ∫ x : Space3, ‖F k (s, x) - F l (s, x)‖ ^ 2
        ≤ ∫ _ in Set.Ioo a b, ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2 :=
          setIntegral_mono_on hsub_int.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo hsec
      _ = (b - a) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_nn, smul_eq_mul]
  have hcauchy : CauchySeq FLp := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlim : Filter.Tendsto (fun k : ℕ => Real.sqrt (b - a) * (2 * (1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa using (h0.const_mul 2).const_mul (Real.sqrt (b - a))
    rcases (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop with ⟨K, hK⟩
    refine ⟨K, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    have h1 := Real.sqrt_le_sqrt (hdiff_sq k l)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hba_nn, Real.sqrt_sq (by positivity)] at h1
    have hle_k : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_of_le_one (by positivity) (by norm_num) hk
    have hle_l : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_of_le_one (by positivity) (by norm_num) hl
    have h2 : Real.sqrt (b - a) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ≤ Real.sqrt (b - a) * (2 * (1 / 2 : ℝ) ^ K) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    exact lt_of_le_of_lt (le_trans h1 h2) (hK K le_rfl)
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨F_lim, hF_lim⟩
  have hsec_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      (fun x : Space3 => (F_lim : ℝ × Space3 → Space3) (s, x)) =ᵐ[volume] (u s : Space3 → Space3) := by
    have hsum_int : ∀ k : ℕ, ‖FLp k - F_lim‖ ^ 2 ≤ (b - a) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      intro k
      have hlim_l : Filter.Tendsto (fun l : ℕ => ‖FLp k - FLp l‖ ^ 2) Filter.atTop (nhds (‖FLp k - F_lim‖ ^ 2)) :=
        ((tendsto_const_nhds.sub hF_lim).norm).pow 2
      have hrhs_l : Filter.Tendsto (fun l : ℕ => (b - a) * (((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2))
          Filter.atTop (nhds ((b - a) * ((1 / 2 : ℝ) ^ k) ^ 2)) := by
        have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have h1 : Filter.Tendsto (fun l : ℕ => (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) Filter.atTop (nhds ((1 / 2 : ℝ) ^ k)) := by
          simpa using tendsto_const_nhds.add h0
        exact (h1.pow 2).const_mul (b - a)
      exact le_of_tendsto_of_tendsto hlim_l hrhs_l (Filter.Eventually.of_forall fun l => hdiff_sq k l)
    have htsum_fin : ∫⁻ s in Set.Ioo a b, ∑' k : ℕ,
        ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) ≠ ⊤ := by
      have htsum_eq : (∫⁻ s in Set.Ioo a b, ∑' k : ℕ,
          ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)) =
          ∑' k : ℕ, ∫⁻ s in Set.Ioo a b,
            ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) :=
        lintegral_tsum fun k =>
          ((((hF_mem k).sub (Lp.memLp F_lim)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal).lintegral_prod_right'
      rw [htsum_eq]
      have hterm : ∀ k : ℕ, ∫⁻ s in Set.Ioo a b, ∫⁻ x : Space3,
          ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) ≤
          ENNReal.ofReal ((b - a) * ((1 / 4 : ℝ) ^ k)) := by
        intro k
        have hm := (hF_mem k).sub (Lp.memLp F_lim)
        have hint : Integrable (fun tx => ‖F k tx - (F_lim : ℝ × Space3 → Space3) tx‖ ^ 2) μT :=
          (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
        have hlp_eq : ∫⁻ tx, ENNReal.ofReal (‖F k tx - (F_lim : ℝ × Space3 → Space3) tx‖ ^ 2) ∂μT =
            ∫⁻ s in Set.Ioo a b, ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) :=
          lintegral_prod _ (hm.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
        rw [← hlp_eq, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        have heq : ∫ tx, ‖F k tx - (F_lim : ℝ × Space3 → Space3) tx‖ ^ 2 ∂μT = ‖FLp k - F_lim‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (FLp k) F_lim, (hF_mem k).coeFn_toLp] with tx h1 h2
          rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq]
        rw [heq]
        have h4 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [← h4]
        exact ENNReal.ofReal_le_ofReal (hsum_int k)
      have hsumm : Summable (fun k : ℕ => (b - a) * ((1 / 4 : ℝ) ^ k)) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (b - a)
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
        (∑' k : ℕ, ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum fun k =>
        ((((hF_mem k).sub (Lp.memLp F_lim)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal).lintegral_prod_right')
        htsum_fin
    have hF_lim_sec_meas : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
        AEStronglyMeasurable (fun x : Space3 => (F_lim : ℝ × Space3 → Space3) (s, x)) volume := by
      let g_sm := (Lp.memLp F_lim).aestronglyMeasurable.mk (F_lim : ℝ × Space3 → Space3)
      have hsm : StronglyMeasurable g_sm := (Lp.memLp F_lim).aestronglyMeasurable.stronglyMeasurable_mk
      have hae_prod : ∀ᵐ tx ∂μT, (F_lim : ℝ × Space3 → Space3) tx = g_sm tx :=
        (Lp.memLp F_lim).aestronglyMeasurable.ae_eq_mk
      filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with s hs_eq
      exact (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (Filter.EventuallyEq.symm hs_eq)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_fin, hF_lim_sec_meas] with s hs hs_fin hs_meas
    let ak : ℕ → ℝ≥0∞ := fun k => ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)
    have hak_lt : ∀ k : ℕ, ak k ≠ ⊤ := fun k => ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum k) hs_fin)
    have hsumm_r : Summable (fun k : ℕ => (ak k).toReal) :=
      ENNReal.summable_toReal hs_fin.ne
    have hak_tend : Filter.Tendsto (fun k : ℕ => (ak k).toReal) Filter.atTop (nhds 0) :=
      hsumm_r.tendsto_atTop_zero
    have hlim_zero : ∫⁻ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) = 0 := by
      have hle_k : ∀ k : ℕ,
          ∫⁻ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) ≤
            ENNReal.ofReal (2 * (ak k).toReal + 2 * ((1 / 4 : ℝ) ^ k)) := by
        intro k
        rcases hF_slice k hs with ⟨jk, hFk, hdk⟩
        have htri : ∀ x : Space3,
            ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) ≤
              2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) +
              2 * ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) := by
          intro x
          have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          calc ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2)
              ≤ ENNReal.ofReal (2 * ‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2 +
                  2 * ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) := ENNReal.ofReal_le_ofReal (by
                have h1 : ‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ≤
                    ‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ + ‖F k (s, x) - (u s : Space3 → Space3) x‖ := by
                  calc ‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖
                      = ‖(F k (s, x) - (u s : Space3 → Space3) x) - (F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x))‖ := by abel_nf
                    _ ≤ ‖F k (s, x) - (u s : Space3 → Space3) x‖ + ‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ := norm_sub_le _ _
                    _ = _ := add_comm _ _
                nlinarith [sq_nonneg (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ - ‖F k (s, x) - (u s : Space3 → Space3) x‖),
                  norm_nonneg (F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)), norm_nonneg (F k (s, x) - (u s : Space3 → Space3) x),
                  norm_nonneg ((F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x)])
            _ = ENNReal.ofReal (2 * ‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) +
                ENNReal.ofReal (2 * ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) :=
                ENNReal.ofReal_add (by positivity) (by positivity)
            _ = 2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) +
                2 * ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) := by
                rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ← h2eq]
        have hbk : ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) ≤
            ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
          have hsub_int : Integrable (fun x : Space3 => ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) volume := by
            have heq : (fun x : Space3 => ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) =ᵐ[volume]
                fun x => ‖((u (pt k jk) - u s : L2Field) : Space3 → Space3) x‖ ^ 2 := by
              filter_upwards [Lp.coeFn_sub (u (pt k jk)) (u s)] with x hx
              rw [hFk x, hx, Pi.sub_apply]
            exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u (pt k jk) - u s)).aestronglyMeasurable).mp
              (Lp.memLp (u (pt k jk) - u s))).congr heq.symm
          rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
          have heq_int : ∫ x : Space3, ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2 = ‖u (pt k jk) - u s‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (u (pt k jk)) (u s)] with x hx
            rw [hFk x, hx, Pi.sub_apply, real_inner_self_eq_norm_sq]
          rw [heq_int]
          have h4 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [← h4]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hdk 2)
        have hFk_meas : AEStronglyMeasurable (fun x : Space3 => F k (s, x)) volume := by
          have heq : (fun x : Space3 => F k (s, x)) = (u (pt k jk) : Space3 → Space3) := funext hFk
          rw [heq]; exact (Lp.memLp (u (pt k jk))).aestronglyMeasurable
        have hm1 : AEMeasurable (fun x : Space3 => 2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)) volume :=
          (((hFk_meas.sub hs_meas).norm.pow 2).aemeasurable.ennreal_ofReal).const_mul 2
        calc ∫⁻ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2)
            ≤ ∫⁻ x : Space3, (2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) +
                2 * ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2)) := lintegral_mono htri
          _ = (∫⁻ x : Space3, 2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)) +
              (∫⁻ x : Space3, 2 * ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2)) :=
              lintegral_add_left' hm1 _
          _ = 2 * ak k + 2 * ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) := by
              rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
          _ ≤ 2 * ENNReal.ofReal (ak k).toReal + 2 * ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
              rw [ENNReal.ofReal_toReal (hak_lt k)]; gcongr
          _ = ENNReal.ofReal (2 * (ak k).toReal + 2 * ((1 / 4 : ℝ) ^ k)) := by
              have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
              rw [h2eq, ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have htend0 : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (ak k).toReal + 2 * ((1 / 4 : ℝ) ^ k)))
          Filter.atTop (nhds 0) := by
        have hr0 : Filter.Tendsto (fun k : ℕ => 2 * (ak k).toReal + 2 * ((1 / 4 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
          have h1 := hak_tend.const_mul 2
          have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul 2
          simpa using h1.add h2
        have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hr0
        rwa [ENNReal.ofReal_zero] at hcomp
      have hle0 : ∫⁻ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) ≤ 0 :=
        ge_of_tendsto htend0 (Filter.Eventually.of_forall hle_k)
      exact le_antisymm hle0 bot_le
    have hae_zero : ∀ᵐ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) = 0 := by
      have hmeas_sec : AEMeasurable (fun x : Space3 => ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2)) volume :=
        ((hs_meas.sub (Lp.memLp (u s)).aestronglyMeasurable).norm.pow 2).aemeasurable.ennreal_ofReal
      exact (lintegral_eq_zero_iff' hmeas_sec).mp hlim_zero
    filter_upwards [hae_zero] with x hx
    have hsq0 : ‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2 ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hx
    have hnorm0 : ‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ = 0 := by
      nlinarith [norm_nonneg ((F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  classical
  let S_good : Set ℝ := { s : ℝ | s ∈ Set.Ioo a b ∧
    (fun x : Space3 => (F_lim : ℝ × Space3 → Space3) (s, x)) =ᵐ[volume] (u s : Space3 → Space3) }
  let u_rep : ℝ → Space3 → Space3 := fun s x =>
    if s ∈ S_good then (F_lim : ℝ × Space3 → Space3) (s, x) else (u s : Space3 → Space3) x
  have hrep_ae : (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) =ᵐ[μT] (F_lim : ℝ × Space3 → Space3) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : { tx : ℝ × Space3 | ¬ u_rep tx.1 tx.2 = (F_lim : ℝ × Space3 → Space3) tx } ⊆
        S_goodᶜ ×ˢ (Set.univ : Set Space3) := by
      intro tx htx
      refine ⟨?_, Set.mem_univ _⟩
      intro hmem; exact htx (by simp [u_rep, hmem])
    have hnull_s : volume.restrict (Set.Ioo a b) S_goodᶜ = 0 := by
      have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), s ∈ S_good := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hsec_ae] with s hs1 hs2
        exact ⟨hs1, hs2⟩
      exact ae_iff.mp hae
    have hnull : (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3) (S_goodᶜ ×ˢ (Set.univ : Set Space3)) = 0 := by
      rw [Measure.prod_prod, hnull_s, zero_mul]
    exact measure_mono_null hsub hnull
  refine ⟨u_rep, (Lp.memLp F_lim).ae_eq hrep_ae.symm, fun s _ => ?_⟩
  by_cases hs : s ∈ S_good
  · simp only [u_rep, hs, ↓reduceIte]; exact hs.2
  · simp only [u_rep, hs, ↓reduceIte]; rfl

set_option maxHeartbeats 600000 in
/-- Global energy bound Eq. (9) and global linear-flux `L²` bound on `[ε, t]`,
with constant `C_glob > 0` completely independent of `M, b, ε, h, t, w0, w, gradW, p`. -/
theorem global_energy_bound_eq9
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m)
    {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) :
    ∃ C_glob : ℝ, 0 < C_glob ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (M ε h t : ℝ)
        (w0 : EnergySpace) (w : ℝ → EnergySpace)
        (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        0 ≤ M → 0 < ε → ε ≤ t → t ≤ 1 →
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
          w0 ε h w gradW p →
        (∀ k : Fin m, ∀ q ∈ Set.Icc ε t,
          supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2) →
        ∀ q ∈ Set.Icc ε t,
          let G := fun s x i k =>
            outerProd ((w s).1 x) (multiApproxProfile c θ cfg b s x) i k +
            outerProd (multiApproxProfile c θ cfg b s x) ((w s).1 x) i k +
            multiDefectTensor c θ cfg b s x i k
          IntegrableOn (fun s : ℝ => ∫ x : Space3, tensorNormSq (G s x)) (Set.Ioo ε q) ∧
          (∫ s in Set.Ioo ε q, ∫ x : Space3, tensorNormSq (G s x) ≤
            C_glob * (M ^ 2 * q ^ ((1 : ℝ) / 2 + 2 * a) + q)) ∧
          (‖w q‖ ^ 2 + ∫ s in Set.Ioo ε q, ∫ x : Space3, gradNormSq gradW s x ≤
            ‖w0‖ ^ 2 + C_glob * (M ^ 2 * q ^ ((1 : ℝ) / 2 + 2 * a) + q)) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  rcases dyadic_multiApproxProfile_w_bound c θ cfg ha1 ha2 with ⟨C_drift, hC_drift, hdrift⟩
  rcases multiDefectTensor_L2_bound c θ cfg with ⟨C_D, hC_D, hD_bd⟩
  let C_glob : ℝ := max (6 * C_drift / d) (3 * C_D) + 1
  refine ⟨C_glob, by positivity, fun b M ε h t w0 w gradW p hM hε hεt ht1 hreg hboot q hq => ?_⟩
  dsimp only
  have hεd_nn : 0 ≤ ε ^ d := Real.rpow_nonneg hε.le d
  rcases eq_or_lt_of_le hq.1 with rfl | hεq
  · simp only [Set.Ioo_self, Measure.restrict_empty, integral_zero_measure, add_zero, hreg.init_eq]
    have hnn : 0 ≤ C_glob * (M ^ 2 * ε ^ d + ε) := by positivity
    exact ⟨integrableOn_empty, hnn, by linarith⟩
  let V := multiApproxProfile c θ cfg b
  let D := multiDefectTensor c θ cfg b
  let G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s x i k =>
    outerProd ((w s).1 x) (V s x) i k + outerProd (V s x) ((w s).1 x) i k + D s x i k
  let μq : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε q)).prod (volume : Measure Space3)
  have ha_gt : -(1 / 4 : ℝ) < a := by linarith [c.lam_bounds.1]
  have hcont_w : ContinuousOn (fun s => (w s).1) (Set.Icc ε q) :=
    continuous_subtype_val.comp_continuousOn (hreg.continuous_H.mono (Set.Icc_subset_Icc_right (le_trans hq.2 ht1)))
  rcases exists_joint_measurable_rep_of_continuousOn hεq hcont_w with ⟨w_rep, hw_rep_mem, hw_rep_ae⟩
  let G_rep : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s x i k =>
    outerProd (w_rep s x) (V s x) i k + outerProd (V s x) (w_rep s x) i k + D s x i k
  -- Joint continuity of `V` and `D` on `Set.Ioo ε q ×ˢ Set.univ`.
  have hV_contOn : ContinuousOn (fun tx : ℝ × Space3 => V tx.1 tx.2) (Set.Ioo ε q ×ˢ Set.univ) := by
    unfold V multiApproxProfile
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hsr : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioo ε q ×ˢ Set.univ) :=
      (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun tx htx => (Real.sqrt_pos.mpr (lt_trans hε htx.1.1)).ne'
    have harg : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers j)) (Set.Ioo ε q ×ˢ Set.univ) :=
      hsr.smul (continuous_snd.sub continuous_const).continuousOn
    have hu : ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - cfg.centers j)) (Set.Ioo ε q ×ˢ Set.univ) :=
      hsr.smul (c.U_smooth.continuous.comp_continuousOn harg)
    have hX : ContinuousOn (fun tx : ℝ × Space3 => XMode c (b j).1 tx.1 (tx.2 - cfg.centers j)) (Set.Ioo ε q ×ˢ Set.univ) :=
      (continuousOn_const.mul (continuous_fst.continuousOn.rpow_const fun tx htx => Or.inl (lt_trans hε htx.1.1).ne')).smul
        (c.Phi_smooth.continuous.comp_continuousOn harg)
    have hW : ContinuousOn (fun tx : ℝ × Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii j)) (tx.2 - cfg.centers j))
        (Set.Ioo ε q ×ˢ Set.univ) :=
      ((cutoffTail_contDiff' c θ (cfg.radii_pos j)).continuous.comp (continuous_snd.sub continuous_const)).continuousOn
    exact (hu.add hX).sub hW
  have hD_contOn : ∀ i k : Fin 3, ContinuousOn (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) (Set.Ioo ε q ×ˢ Set.univ) := by
    intro i k
    have hsr : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioo ε q ×ˢ Set.univ) :=
      (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun tx htx => (Real.sqrt_pos.mpr (lt_trans hε htx.1.1)).ne'
    have harg : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers j)) (Set.Ioo ε q ×ˢ Set.univ) :=
      fun j => hsr.smul (continuous_snd.sub continuous_const).continuousOn
    have hu : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - cfg.centers j)) (Set.Ioo ε q ×ˢ Set.univ) :=
      fun j => hsr.smul (c.U_smooth.continuous.comp_continuousOn (harg j))
    have hX : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 => XMode c (b j).1 tx.1 (tx.2 - cfg.centers j)) (Set.Ioo ε q ×ˢ Set.univ) :=
      fun j => (continuousOn_const.mul (continuous_fst.continuousOn.rpow_const fun tx htx => Or.inl (lt_trans hε htx.1.1).ne')).smul
        (c.Phi_smooth.continuous.comp_continuousOn (harg j))
    have hW : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii j)) (tx.2 - cfg.centers j))
        (Set.Ioo ε q ×ˢ Set.univ) :=
      fun j => ((cutoffTail_contDiff' c θ (cfg.radii_pos j)).continuous.comp (continuous_snd.sub continuous_const)).continuousOn
    have hdW : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 =>
        partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii j)) y i) (tx.2 - cfg.centers j))
        (Set.Ioo ε q ×ˢ Set.univ) := fun j => by
      have hsm : ContDiff ℝ ∞ (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii j)) y i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (cutoffTail_contDiff' c θ (cfg.radii_pos j))
      have hcont : Continuous (partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii j)) y i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp (hsm.continuous_fderiv (by simp))
      exact (hcont.comp (continuous_snd.sub continuous_const)).continuousOn
    have hc : ∀ (f : ℝ × Space3 → Space3) (idx : Fin 3), ContinuousOn f (Set.Ioo ε q ×ˢ Set.univ) →
        ContinuousOn (fun tx => f tx idx) (Set.Ioo ε q ×ˢ Set.univ) :=
      fun f idx hf => (EuclideanSpace.proj idx).continuous.comp_continuousOn hf
    unfold D multiDefectTensor
    refine (continuousOn_finsetSum _ fun j _ => ?_).add
      (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ => ?_)
    · unfold defectTensor outerProd
      exact ((((hdW j).add ((hc _ i (hX j)).mul (hc _ k (hX j)))).sub
        ((hc _ i ((hu j).add (hX j))).mul (hc _ k (hW j)))).sub
        ((hc _ i (hW j)).mul (hc _ k ((hu j).add (hX j))))).add
        ((hc _ i (hW j)).mul (hc _ k (hW j)))
    · by_cases hjl : j = l
      · simp only [hjl, ↓reduceIte]; exact continuousOn_const
      · simp only [hjl, ↓reduceIte]; unfold outerProd
        exact (hc _ i (((hu j).add (hX j)).sub (hW j))).mul (hc _ k (((hu l).add (hX l)).sub (hW l)))
  have hG_rep_meas : ∀ i k : Fin 3, AEStronglyMeasurable (fun tx : ℝ × Space3 => G_rep tx.1 tx.2 i k) μq := by
    intro i k
    have hμq_eq : μq = ((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε q ×ˢ (Set.univ : Set Space3)) := by
      dsimp [μq]; rw [Measure.restrict_prod_eq_prod_univ]
    have hV_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) μq := by
      rw [hμq_eq]; exact hV_contOn.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    have hD_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) μq := by
      rw [hμq_eq]; exact (hD_contOn i k).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    have hwi := (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hw_rep_mem.aestronglyMeasurable
    have hwk := (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hw_rep_mem.aestronglyMeasurable
    have hVi := (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hV_m
    have hVk := (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hV_m
    exact ((hwi.mul hVk).add (hVi.mul hwk)).add hD_m
  have hG_pt : ∀ s x, tensorNormSq (G s x) ≤ 6 * (‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2) + 3 * tensorNormSq (D s x) := by
    intro s x; unfold tensorNormSq G outerProd
    have h1 : ∀ i k : Fin 3, ((w s).1 x i * V s x k + V s x i * (w s).1 x k + D s x i k) ^ 2 ≤
        3 * (((w s).1 x i) ^ 2 * (V s x k) ^ 2 + (V s x i) ^ 2 * ((w s).1 x k) ^ 2 + (D s x i k) ^ 2) := fun i k => by
      nlinarith [sq_nonneg ((w s).1 x i * V s x k - V s x i * (w s).1 x k),
        sq_nonneg ((w s).1 x i * V s x k - D s x i k), sq_nonneg (V s x i * (w s).1 x k - D s x i k)]
    calc ∑ i : Fin 3, ∑ k : Fin 3, _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, 3 * (((w s).1 x i) ^ 2 * (V s x k) ^ 2 +
            (V s x i) ^ 2 * ((w s).1 x k) ^ 2 + (D s x i k) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k
      _ = 3 * ((∑ i : Fin 3, ((w s).1 x i) ^ 2) * (∑ k : Fin 3, (V s x k) ^ 2) +
            (∑ i : Fin 3, (V s x i) ^ 2) * (∑ k : Fin 3, ((w s).1 x k) ^ 2) +
            ∑ i : Fin 3, ∑ k : Fin 3, (D s x i k) ^ 2) := by simp [Fin.sum_univ_three]; ring
      _ = 6 * (‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2) + 3 * ∑ i : Fin 3, ∑ k : Fin 3, (D s x i k) ^ 2 := by
          have hw2 : ∑ i : Fin 3, ((w s).1 x i) ^ 2 = ‖(w s).1 x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          have hV2 : ∑ i : Fin 3, (V s x i) ^ 2 = ‖V s x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          rw [hw2, hV2]; ring
  have hG_sp : ∀ s ∈ Set.Ioo ε q,
      Integrable (fun x : Space3 => tensorNormSq (G s x)) volume ∧
      ∫ x : Space3, tensorNormSq (G s x) ≤ 6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hε hs.1
    have hs_le_t : s ≤ t := le_trans hs.2.le hq.2
    have hs_le1 : s ≤ 1 := le_trans hs_le_t ht1
    have hball_s : ∀ k : Fin m, ∀ r : ℝ, Real.sqrt s ≤ r →
        ∫ y in Metric.ball (cfg.centers k) r, ‖(w s).1 y‖ ^ 2 ≤ M ^ 2 * r ^ (2 * d) := fun k r hr =>
      (ball_L2_and_grad_le_of_supCenteredEnergy hreg (cfg.centers k) ha_gt hε hs.1.le hs_le1 hr
        (hboot k s ⟨hs.1.le, hs_le_t⟩)).1 s (Set.right_mem_Icc.mpr hs.1.le)
    have hd_s := hdrift b M s (w s) hM hs_pos hs_le1 hball_s
    have hD_s := hD_bd b s hs_pos hs_le1
    have hD_int : Integrable (fun x : Space3 => tensorNormSq (D s x)) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq (hD_s.1 i k).aestronglyMeasurable).mp (hD_s.1 i k)
    have hG_meas : AEStronglyMeasurable (fun x : Space3 => tensorNormSq (G s x)) volume := by
      have hV_c : Continuous (V s) := by
        unfold V multiApproxProfile
        refine continuous_finsetSum Finset.univ fun l _ => ?_
        exact ((((c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt s)⁻¹)).const_smul (Real.sqrt s)⁻¹).add
          ((c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt s)⁻¹)).const_smul ((b l).1 * s ^ (c.lam - (1 : ℝ) / 2)))).sub
          (cutoffTail_contDiff' c θ (cfg.radii_pos l)).continuous).comp (continuous_id.sub continuous_const)
      have hcomp_m : ∀ i k : Fin 3, AEStronglyMeasurable (fun x : Space3 => (G s x i k) ^ 2) volume := fun i k => by
        have hwi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (Lp.memLp (w s).1).aestronglyMeasurable
        have hwk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable (Lp.memLp (w s).1).aestronglyMeasurable
        have hVi : AEStronglyMeasurable (fun x : Space3 => V s x i) volume :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hV_c).aestronglyMeasurable
        have hVk : AEStronglyMeasurable (fun x : Space3 => V s x k) volume :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hV_c).aestronglyMeasurable
        exact (((hwi.mul hVk).add (hVi.mul hwk)).add (hD_s.1 i k).aestronglyMeasurable).pow 2
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ => hcomp_m i k
    have hG_int : Integrable (fun x : Space3 => tensorNormSq (G s x)) volume := by
      have h1 : Integrable (fun x : Space3 => 6 * (‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2)) volume := hd_s.1.const_mul 6
      have h2 : Integrable (fun x : Space3 => 3 * tensorNormSq (D s x)) volume := hD_int.const_mul 3
      refine (h1.add h2).mono' hG_meas (Filter.Eventually.of_forall fun x => ?_)
      change ‖tensorNormSq (G s x)‖ ≤ 6 * (‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2) + 3 * tensorNormSq (D s x)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hG_pt s x
    refine ⟨hG_int, ?_⟩
    calc ∫ x : Space3, tensorNormSq (G s x)
        ≤ ∫ x : Space3, (6 * (‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2) + 3 * tensorNormSq (D s x)) :=
          integral_mono hG_int ((hd_s.1.const_mul 6).add (hD_int.const_mul 3)) (hG_pt s)
      _ = 6 * (∫ x : Space3, ‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2) + 3 * (∫ x : Space3, tensorNormSq (D s x)) := by
          rw [integral_add (hd_s.1.const_mul 6) (hD_int.const_mul 3), integral_const_mul, integral_const_mul]
      _ ≤ 6 * (C_drift * M ^ 2 * s ^ (d - 1)) + 3 * C_D := by gcongr; exact hd_s.2; exact hD_s.2
      _ = 6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D := by ring
  have hG_rep_eq : ∀ s ∈ Set.Ioo ε q, (fun x : Space3 => G_rep s x) =ᵐ[volume] (fun x : Space3 => G s x) := by
    intro s hs
    filter_upwards [hw_rep_ae s (Set.Ioo_subset_Icc_self hs)] with x hx
    ext i k; simp [G_rep, G, hx]
  have hpow_int : IntegrableOn (fun s : ℝ => s ^ (d - 1)) (Set.Ioo ε q) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.1).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Set.Ioo_subset_Ioc_self
  have hpow_le : ∫ s in Set.Ioo ε q, s ^ (d - 1) ≤ q ^ d / d := by
    have heq : ∫ s in Set.Ioo ε q, s ^ (d - 1) = ∫ s in ε..q, s ^ (d - 1) := by
      rw [intervalIntegral.integral_of_le hq.1, integral_Ioc_eq_integral_Ioo]
    rw [heq, integral_rpow (Or.inl (by linarith : -1 < d - 1)), show d - 1 + 1 = d by ring]
    exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hε.le d]) hd_pos.le
  have hdom_t : IntegrableOn (fun s : ℝ => 6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D) (Set.Ioo ε q) :=
    (hpow_int.const_mul _).add (integrableOn_const_lt_top (3 * C_D) measure_Ioo_lt_top)
  have hGrep_tsq_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => tensorNormSq (G_rep tx.1 tx.2)) μq :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hG_rep_meas i k).pow 2
  have hGrep_joint_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_rep tx.1 tx.2)) μq := by
    refine (integrable_prod_iff hGrep_tsq_meas).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hG_sp s hs).1.congr ((hG_rep_eq s hs).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
    · refine hdom_t.mono' hGrep_tsq_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnn : ∀ x : Space3, 0 ≤ tensorNormSq (G_rep s x) := fun x =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have heq_s : ∫ x : Space3, ‖tensorNormSq (G_rep s x)‖ = ∫ x : Space3, tensorNormSq (G s x) := by
        have h1 : (fun x : Space3 => ‖tensorNormSq (G_rep s x)‖) = fun x => tensorNormSq (G_rep s x) :=
          funext fun x => Real.norm_of_nonneg (hnn x)
        rw [h1]
        exact integral_congr_ae ((hG_rep_eq s hs).mono fun x hx => by dsimp only at hx ⊢; rw [hx])
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq_s]
      exact (hG_sp s hs).2
  have hG_eq_t : (fun s : ℝ => ∫ x : Space3, tensorNormSq (G s x)) =ᵐ[volume.restrict (Set.Ioo ε q)]
      fun s => ∫ x : Space3, tensorNormSq (G_rep s x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integral_congr_ae ((hG_rep_eq s hs).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
  have hG_time_int : IntegrableOn (fun s : ℝ => ∫ x : Space3, tensorNormSq (G s x)) (Set.Ioo ε q) :=
    hGrep_joint_int.integral_prod_left.congr hG_eq_t.symm
  have hG_bound : ∫ s in Set.Ioo ε q, ∫ x : Space3, tensorNormSq (G s x) ≤ C_glob * (M ^ 2 * q ^ d + q) := by
    have hconst_int : ∫ _ in Set.Ioo ε q, (3 * C_D : ℝ) = (3 * C_D) * (q - ε) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    calc ∫ s in Set.Ioo ε q, ∫ x : Space3, tensorNormSq (G s x)
        ≤ ∫ s in Set.Ioo ε q, (6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D) :=
          setIntegral_mono_on hG_time_int hdom_t measurableSet_Ioo fun s hs => (hG_sp s hs).2
      _ = 6 * C_drift * M ^ 2 * (∫ s in Set.Ioo ε q, s ^ (d - 1)) + ∫ _ in Set.Ioo ε q, (3 * C_D : ℝ) := by
          rw [integral_add (hpow_int.const_mul _) (integrableOn_const_lt_top (3 * C_D) measure_Ioo_lt_top), integral_const_mul]
      _ ≤ 6 * C_drift * M ^ 2 * (q ^ d / d) + 3 * C_D * q := by
          rw [hconst_int]
          have h1 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 6 * C_drift * M ^ 2)
          have h2 : 3 * C_D * (q - ε) ≤ 3 * C_D * q := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      _ = (6 * C_drift / d) * (M ^ 2 * q ^ d) + (3 * C_D) * q := by ring
      _ ≤ C_glob * (M ^ 2 * q ^ d + q) := by
          have h1 : 6 * C_drift / d ≤ C_glob := le_trans (le_max_left _ _) (by dsimp [C_glob]; linarith)
          have h2 : 3 * C_D ≤ C_glob := le_trans (le_max_right _ _) (by dsimp [C_glob]; linarith)
          have hq_pos : 0 < q := lt_trans hε hεq
          have hnn1 : 0 ≤ M ^ 2 * q ^ d := by positivity
          have hnn2 : 0 ≤ q := hq_pos.le
          nlinarith
  refine ⟨hG_time_int, hG_bound, ?_⟩
  -- Apply `hreg.energy_identity` + Young's inequality using `G_rep` jointly integrable against `gradW`.
  have hid := hreg.energy_identity q ⟨hq.1, le_trans hq.2 ht1⟩
  have hgrad_int : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2) μq :=
    gradNormSq_integrable_of_reg hreg (le_trans hq.2 ht1)
  have hsub_meas : μq ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right (le_trans hq.2 ht1)) le_rfl) le_rfl
  have hpair_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 =>
      ∑ i : Fin 3, ∑ k : Fin 3, G_rep tx.1 tx.2 i k * (gradW tx.1 tx.2 k) i) μq :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (hG_rep_meas i k).mul ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        ((hreg.grad_memLp2 k).mono_measure hsub_meas).aestronglyMeasurable)
  have hpt_young : ∀ tx : ℝ × Space3,
      |∑ i : Fin 3, ∑ k : Fin 3, G_rep tx.1 tx.2 i k * (gradW tx.1 tx.2 k) i| ≤
        (1 / 2 : ℝ) * tensorNormSq (G_rep tx.1 tx.2) + (1 / 2 : ℝ) * gradNormSq gradW tx.1 tx.2 := by
    intro tx
    have h1 : ∀ i k : Fin 3, |G_rep tx.1 tx.2 i k * (gradW tx.1 tx.2 k) i| ≤
        (1 / 2 : ℝ) * (G_rep tx.1 tx.2 i k) ^ 2 + (1 / 2 : ℝ) * ((gradW tx.1 tx.2 k) i) ^ 2 := fun i k => by
      rw [abs_mul]; nlinarith [sq_nonneg (|G_rep tx.1 tx.2 i k| - |(gradW tx.1 tx.2 k) i|), sq_abs (G_rep tx.1 tx.2 i k), sq_abs ((gradW tx.1 tx.2 k) i)]
    calc |∑ i : Fin 3, ∑ k : Fin 3, G_rep tx.1 tx.2 i k * (gradW tx.1 tx.2 k) i|
        ≤ ∑ i : Fin 3, ∑ k : Fin 3, |G_rep tx.1 tx.2 i k * (gradW tx.1 tx.2 k) i| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, ((1 / 2 : ℝ) * (G_rep tx.1 tx.2 i k) ^ 2 + (1 / 2 : ℝ) * ((gradW tx.1 tx.2 k) i) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k
      _ = (1 / 2 : ℝ) * tensorNormSq (G_rep tx.1 tx.2) + (1 / 2 : ℝ) * gradNormSq gradW tx.1 tx.2 := by
          unfold tensorNormSq gradNormSq
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hpair_joint_int : Integrable (fun tx : ℝ × Space3 =>
      ∑ i : Fin 3, ∑ k : Fin 3, G_rep tx.1 tx.2 i k * (gradW tx.1 tx.2 k) i) μq :=
    ((hGrep_joint_int.const_mul (1 / 2 : ℝ)).add (hgrad_int.const_mul (1 / 2 : ℝ))).mono' hpair_meas
      (Filter.Eventually.of_forall fun tx => by rw [Real.norm_eq_abs]; exact hpt_young tx)
  have hpair_eq_t : ∫ s in Set.Ioo ε q, ∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G s x i k * (gradW s x k) i =
      ∫ s in Set.Ioo ε q, ∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_rep s x i k * (gradW s x k) i := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with s hs
    exact integral_congr_ae ((hG_rep_eq s hs).symm.mono fun x hx => by simp [hx])
  have hpair_le : ∫ s in Set.Ioo ε q, ∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G s x i k * (gradW s x k) i ≤
      (1 / 2 : ℝ) * (∫ s in Set.Ioo ε q, ∫ x : Space3, tensorNormSq (G s x)) +
      (1 / 2 : ℝ) * (∫ s in Set.Ioo ε q, ∫ x : Space3, gradNormSq gradW s x) := by
    rw [hpair_eq_t, ← integral_prod _ hpair_joint_int, integral_congr_ae hG_eq_t,
      ← integral_prod _ hGrep_joint_int, ← integral_prod _ hgrad_int,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hGrep_joint_int.const_mul (1 / 2 : ℝ)) (hgrad_int.const_mul (1 / 2 : ℝ))]
    exact integral_mono hpair_joint_int ((hGrep_joint_int.const_mul (1 / 2 : ℝ)).add (hgrad_int.const_mul (1 / 2 : ℝ)))
      fun tx => le_trans (le_abs_self _) (hpt_young tx)
  linarith

/-! ## Initial-Data Strong Convergence and Case 2 Uniform Strong Convergence + Vanishing Dissipation -/

/-- Strong convergence `w0_j → g` in `H` as `ε_j ↓ 0`, uniformly for `|f_j k|_* ≤ 2`. -/
lemma w0_tendsto_g_strong
    {c : CIJPProfileData} {a : ℝ} (ha1 : c.lam < a) (sp : SpectralSplitAt c a)
    (ker : MollifierKernel) {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    {ε : ℕ → ℝ} {f : ℕ → Fin m → sp.F} {w0 : ℕ → EnergySpace}
    (hε_pos : ∀ j, 0 < ε j) (hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))) :
    Filter.Tendsto w0 Filter.atTop (nhds g) := by
  rcases lyapNorm_equiv sp with ⟨c1, _, hc1, _, hlyap_eq⟩
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have hnorm_tend : Filter.Tendsto (fun j : ℕ => ‖w0 j - g‖ ^ 2) Filter.atTop (nhds 0) := by
    have hmoll_tend : Filter.Tendsto (fun j : ℕ => ∫ x : Space3, ‖mollify ker (ε j) g.1 x - g.1 x‖ ^ 2)
        Filter.atTop (nhds 0) :=
      (mollify_tendsto_L2 ker g.1).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tend
        (Filter.Eventually.of_forall hε_pos))
    have hpow_tend : Filter.Tendsto (fun j : ℕ => (ε j) ^ d) Filter.atTop (nhds 0) := by
      have h1 := ((Real.continuous_rpow_const hd_pos.le).tendsto 0).comp hε_tend
      rwa [Real.zero_rpow hd_pos.ne'] at h1
    have hle : ∀ j : ℕ, ‖w0 j - g‖ ^ 2 ≤
        2 * (∫ x : Space3, ‖mollify ker (ε j) g.1 x - g.1 x‖ ^ 2) +
        2 * ((m : ℝ) ^ 2) * (2 / c1) ^ 2 * (ε j) ^ d := by
      intro j
      have hεj : 0 < ε j := hε_pos j
      have hsq : 0 < Real.sqrt (ε j) := Real.sqrt_pos.mpr hεj
      have hsub_ae : ((w0 j - g).1 : Space3 → Space3) =ᵐ[volume] fun x =>
          (mollify ker (ε j) g.1 x - g.1 x) +
            ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)) := by
        filter_upwards [Lp.coeFn_sub (w0 j).1 g.1, hw0 j] with x hx1 hx2
        rw [show ((w0 j - g).1 : Space3 → Space3) x = (w0 j).1 x - g.1 x from hx1, hx2]; abel
      have hcorr_int : ∀ k : Fin m,
          Integrable (fun x : Space3 => ‖(ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2) volume ∧
          ∫ x : Space3, ‖(ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2 =
              (ε j) ^ d * ‖f j k‖ ^ 2 := by
        intro k
        have hfk_sq : Integrable (fun y : Space3 => ‖(sp.embed (f j k)).1 y‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed (f j k)).1).aestronglyMeasurable).mp
            (Lp.memLp (sp.embed (f j k)).1)
        have hpt : (fun x : Space3 => ‖(ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2) =
            fun x => ((ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2 := by
          ext x
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hεj.le _), mul_pow]
        rw [hpt]
        have hint_sc : Integrable (fun x : Space3 => ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2) volume :=
          (hfk_sq.comp_smul (inv_ne_zero hsq.ne')).comp_sub_right (cfg.centers k)
        refine ⟨hint_sc.const_mul _, ?_⟩
        rw [integral_const_mul, integral_sub_right_eq_self (fun z => ‖(sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • z)‖ ^ 2) (cfg.centers k),
          space3_smul_integral (Real.sqrt (ε j))⁻¹ (inv_pos.mpr hsq) (fun y => ‖(sp.embed (f j k)).1 y‖ ^ 2),
          smul_eq_mul, Real.inv_rpow hsq.le, Real.rpow_neg hsq.le, inv_inv, ← energySpace_norm_sq_eq' (sp.embed (f j k)),
          sp.embed.norm_map]
        have hpow_eq : ((ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt (ε j)) ^ (3 : ℝ) = (ε j) ^ d := by
          rw [← Real.rpow_natCast ((ε j) ^ _) 2, ← Real.rpow_mul hεj.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hεj.le, ← Real.rpow_add hεj]
          congr 1; dsimp [d]; norm_num; ring
        calc ((ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 * ((Real.sqrt (ε j)) ^ (3 : ℝ) * ‖f j k‖ ^ 2)
            = (((ε j) ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt (ε j)) ^ (3 : ℝ)) * ‖f j k‖ ^ 2 := by ring
          _ = (ε j) ^ d * ‖f j k‖ ^ 2 := by rw [hpow_eq]
      have hdiff_int : Integrable (fun x : Space3 => ‖mollify ker (ε j) g.1 x - g.1 x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (((integral_mollify_sq_le ker hεj (Lp.memLp g.1)).1).sub (Lp.memLp g.1)).aestronglyMeasurable).mp
          (((integral_mollify_sq_le ker hεj (Lp.memLp g.1)).1).sub (Lp.memLp g.1))
      have hw0_int : Integrable (fun x : Space3 => ‖((w0 j - g).1 : Space3 → Space3) x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp (w0 j - g).1).aestronglyMeasurable).mp (Lp.memLp (w0 j - g).1)
      have hdom_int : Integrable (fun x : Space3 => 2 * ‖mollify ker (ε j) g.1 x - g.1 x‖ ^ 2 +
          2 * (m : ℝ) * ∑ k : Fin m, ‖(ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2) volume :=
        (hdiff_int.const_mul 2).add ((integrable_finsetSum _ fun k _ => (hcorr_int k).1).const_mul _)
      rw [energySpace_norm_sq_eq' (w0 j - g)]
      calc ∫ x : Space3, ‖((w0 j - g).1 : Space3 → Space3) x‖ ^ 2
          ≤ ∫ x : Space3, (2 * ‖mollify ker (ε j) g.1 x - g.1 x‖ ^ 2 +
              2 * (m : ℝ) * ∑ k : Fin m, ‖(ε j) ^ (a - (1 / 2 : ℝ)) •
                (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2) := by
            refine integral_mono_ae hw0_int hdom_int ?_
            filter_upwards [hsub_ae] with x hx
            rw [hx]
            have h1 := norm_add_le (mollify ker (ε j) g.1 x - g.1 x) (∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))
            have h2 : ‖∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
                (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2 ≤
                (m : ℝ) * ∑ k : Fin m, ‖(ε j) ^ (a - (1 / 2 : ℝ)) •
                  (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖ ^ 2 := by
              have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.univ : Finset (Fin m))
                (fun k => (ε j) ^ (a - (1 / 2 : ℝ)) • (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))) 2
              have hb := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin m))
                (fun k => ‖(ε j) ^ (a - (1 / 2 : ℝ)) • (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖)
              simp only [Finset.card_univ, Fintype.card_fin] at hb
              exact le_trans ha hb
            nlinarith [sq_nonneg (‖mollify ker (ε j) g.1 x - g.1 x‖ - ‖∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))‖),
              norm_nonneg (mollify ker (ε j) g.1 x - g.1 x),
              norm_nonneg (∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) • (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))),
              norm_nonneg (mollify ker (ε j) g.1 x - g.1 x + ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
                (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))]
        _ = 2 * (∫ x : Space3, ‖mollify ker (ε j) g.1 x - g.1 x‖ ^ 2) +
            2 * (m : ℝ) * ∑ k : Fin m, ((ε j) ^ d * ‖f j k‖ ^ 2) := by
            rw [integral_add (hdiff_int.const_mul 2) ((integrable_finsetSum _ fun k _ => (hcorr_int k).1).const_mul _),
              integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => (hcorr_int k).1]
            congr 2; refine Finset.sum_congr rfl fun k _ => (hcorr_int k).2
        _ ≤ 2 * (∫ x : Space3, ‖mollify ker (ε j) g.1 x - g.1 x‖ ^ 2) +
            2 * ((m : ℝ) ^ 2) * (2 / c1) ^ 2 * (ε j) ^ d := by
            have hsum_le : ∑ k : Fin m, ((ε j) ^ d * ‖f j k‖ ^ 2) ≤ (m : ℝ) * ((2 / c1) ^ 2 * (ε j) ^ d) := by
              calc ∑ k : Fin m, ((ε j) ^ d * ‖f j k‖ ^ 2)
                  ≤ ∑ _k : Fin m, ((2 / c1) ^ 2 * (ε j) ^ d) := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    have hfk : ‖f j k‖ ≤ 2 / c1 := by
                      rw [le_div_iff₀ hc1, mul_comm]; exact le_trans (hlyap_eq (f j k)).1 (hf_bd j k)
                    rw [mul_comm]
                    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfk 2) (Real.rpow_nonneg hεj.le d)
                _ = (m : ℝ) * ((2 / c1) ^ 2 * (ε j) ^ d) := by simp
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun j => 2 * (∫ x : Space3, ‖mollify ker (ε j) g.1 x - g.1 x‖ ^ 2) +
        2 * ((m : ℝ) ^ 2) * (2 / c1) ^ 2 * (ε j) ^ d)
      ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hle)
    simpa using (hmoll_tend.const_mul 2).add (hpow_tend.const_mul (2 * ((m : ℝ) ^ 2) * (2 / c1) ^ 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Filter.Tendsto (fun j : ℕ => Real.sqrt (‖w0 j - g‖ ^ 2)) Filter.atTop (nhds 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hnorm_tend
    rwa [Real.sqrt_zero] at h1
  refine hsqrt.congr fun j => Real.sqrt_sq (norm_nonneg _)


set_option maxHeartbeats 800000 in
/-- Single-solution increment bound for any smooth compact solenoidal test `η`:
`|∫ ⟨w(sj), η⟩ - ∫ ⟨w0, η⟩| ≤ C_η(Bw) * t + C'_η * √t * √(C_glob (M² t^d + t))`. -/
private lemma regularized_solenoidal_test_increment_le
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m)
    {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (η : Space3 → Space3) (hη : IsSmoothCompactSolenoidal η)
    {C_glob : ℝ} (hC_glob : 0 < C_glob) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (M Bw ε h t sj : ℝ)
        (w0 : EnergySpace) (w : ℝ → EnergySpace)
        (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        0 < M → 0 < Bw → 0 < ε → ε ≤ sj → sj ≤ t → t ≤ 1 → 0 < h → h ≤ Real.sqrt ε →
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
          w0 ε h w gradW p →
        (∀ q ∈ Set.Icc ε t, ‖w q‖ ≤ Bw) →
        (let G := fun s x i k =>
          outerProd ((w s).1 x) (multiApproxProfile c θ cfg b s x) i k +
          outerProd (multiApproxProfile c θ cfg b s x) ((w s).1 x) i k +
          multiDefectTensor c θ cfg b s x i k
        IntegrableOn (fun s : ℝ => ∫ x : Space3, tensorNormSq (G s x)) (Set.Ioo ε sj) ∧
        (∫ s in Set.Ioo ε sj, ∫ x : Space3, tensorNormSq (G s x) ≤
          C_glob * (M ^ 2 * sj ^ ((1 : ℝ) / 2 + 2 * a) + sj))) →
        (∀ k : Fin m, ∀ q ∈ Set.Icc ε t, supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2) →
        |(∫ x : Space3, inner ℝ ((w sj).1 x) (η x)) - (∫ x : Space3, inner ℝ (w0.1 x) (η x))| ≤
          (C1 * Bw + C1 * Bw ^ 2) * t +
          C2 * Real.sqrt t * Real.sqrt (C_glob * (M ^ 2 * t ^ ((1 : ℝ) / 2 + 2 * a) + t)) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have hη_L2 : MemLp η 2 volume := hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2
  have hΔη_cont : Continuous (laplacianVec η) := by
    have hcomp : ∀ i : Fin 3, Continuous (fun x => laplacianVec η x i) := fun i => by
      unfold laplacianVec laplacianScalar
      have hterm : ∀ k : Fin 3, Continuous (fun x : Space3 => partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x) := fun k => by
        have h1 : ContDiff ℝ ∞ (fun x => partialDerivScalar k (fun y => η y i) x) :=
          (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1).fderiv_right (m := ∞) (by simp))
        exact (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp (h1.continuous_fderiv (by simp))
      exact continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => hterm k
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi hcomp)
  have hΔη_supp : HasCompactSupport (laplacianVec η) := by
    refine HasCompactSupport.of_support_subset_isCompact hη.1.2.isCompact ?_
    intro x hx; by_contra hnot
    have h0 : laplacianVec η x = 0 := by
      ext i; unfold laplacianVec laplacianScalar
      change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have heq2 : partialDerivScalar k (fun y => η y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        have heqy : (fun z => η z i) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        unfold partialDerivScalar; rw [heqy.fderiv_eq]; simp
      change fderiv ℝ (partialDerivScalar k fun y => η y i) x (basis3 k) = 0
      rw [heq2.fderiv_eq]; simp
    exact hx h0
  have hΔη_mem : MemLp (laplacianVec η) 2 volume := hΔη_cont.memLp_of_hasCompactSupport hΔη_supp
  have hgrad_cont : ∀ i k : Fin 3, Continuous (fun x => partialDerivScalar k (fun y => η y i) x) := fun i k =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1).continuous_fderiv (by simp))
  have hgrad_supp : ∀ i k : Fin 3, HasCompactSupport (fun x => partialDerivScalar k (fun y => η y i) x) := by
    intro i k
    refine HasCompactSupport.of_support_subset_isCompact hη.1.2.isCompact ?_
    intro x hx; by_contra hnot
    have heq : (fun y => η y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    apply hx
    change fderiv ℝ (fun y => η y i) x (basis3 k) = 0
    rw [heq.fderiv_eq]; simp
  let CΔ : ℝ := ‖hΔη_mem.toLp (laplacianVec η)‖
  have hgrad_bd : ∀ i k : Fin 3, ∃ M0 : ℝ, ∀ x : Space3, |partialDerivScalar k (fun y => η y i) x| ≤ M0 := by
    intro i k
    rcases (hgrad_supp i k).isCompact.exists_bound_of_continuousOn (hgrad_cont i k).continuousOn with ⟨M0, hM0⟩
    refine ⟨max M0 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (fun y => partialDerivScalar k (fun z => η z i) y)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM0 x hx) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  choose Mgrad hMgrad using hgrad_bd
  let Cgrad_inf : ℝ := ∑ i : Fin 3, ∑ k : Fin 3, max (Mgrad i k) 0
  let Cgrad_L2 : ℝ := Real.sqrt (∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2)
  let C1 : ℝ := max CΔ Cgrad_inf
  have hCΔ_nn : 0 ≤ CΔ := norm_nonneg _
  have hCgi_nn : 0 ≤ Cgrad_inf := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hC1_nn : 0 ≤ C1 := le_trans hCΔ_nn (le_max_left _ _)
  have hC2_nn : 0 ≤ Cgrad_L2 := Real.sqrt_nonneg _
  rcases dyadic_multiApproxProfile_w_bound c θ cfg ha1 ha2 with ⟨C_drift, _, hCd⟩
  rcases multiDefectTensor_L2_bound c θ cfg with ⟨C_D, _, hCD⟩
  refine ⟨C1, Cgrad_L2, hC1_nn, hC2_nn, fun b M Bw ε h t sj w0 w gradW p hM hBw hε hεs hst ht1 hh hhε hreg hw_unif hG_sj hboot => ?_⟩
  rcases eq_or_lt_of_le hεs with rfl | hs_gt
  · rw [hreg.init_eq, sub_self, abs_zero]
    have ht_pos : 0 < t := lt_of_lt_of_le hε hst
    have htd_nn : 0 ≤ t ^ d := Real.rpow_nonneg ht_pos.le d
    positivity
  have hsj_le1 : sj ≤ 1 := le_trans hst ht1
  let V := multiApproxProfile c θ cfg b
  let D := multiDefectTensor c θ cfg b
  let G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s x i k =>
    outerProd ((w s).1 x) (V s x) i k + outerProd (V s x) ((w s).1 x) i k + D s x i k
  let f_fn : ℝ → ℝ := fun s => ∫ x : Space3, inner ℝ ((w s).1 x) (η x)
  let h_fn : ℝ → ℝ := fun s => ∫ x : Space3,
    (inner ℝ ((w s).1 x) (laplacianVec η x) +
      ∑ i : Fin 3, ∑ k : Fin 3,
        (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
          partialDerivScalar k (fun y => η y i) x)
  have hf_cont : ContinuousOn f_fn (Set.Icc ε sj) := by
    have heq : f_fn = fun s => inner ℝ (w s).1 (hη_L2.toLp η) := funext fun s => by
      dsimp [f_fn]; rw [L2.inner_def]
      exact integral_congr_ae (hη_L2.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
    rw [heq]
    exact (continuous_subtype_val.comp_continuousOn (hreg.continuous_H.mono (Set.Icc_subset_Icc_right hsj_le1))).inner
      continuousOn_const
  have hG_sp_mem : ∀ s ∈ Set.Ioo ε sj,
      Integrable (fun x : Space3 => tensorNormSq (G s x)) volume ∧
      (∀ i k : Fin 3, MemLp (fun x : Space3 => G s x i k) 2 volume) := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hε hs.1
    have hs_Icc : s ∈ Set.Icc ε t := ⟨hs.1.le, le_trans hs.2.le hst⟩
    have hs_le1 : s ≤ 1 := le_trans hs_Icc.2 ht1
    have hball_s : ∀ l : Fin m, ∀ r : ℝ, Real.sqrt s ≤ r →
        ∫ y in Metric.ball (cfg.centers l) r, ‖(w s).1 y‖ ^ 2 ≤ M ^ 2 * r ^ (2 * d) := fun l r hr =>
      (ball_L2_and_grad_le_of_supCenteredEnergy hreg (cfg.centers l) (by linarith [c.lam_bounds.1, ha1])
        hε hs.1.le hs_le1 hr (hboot l s hs_Icc)).1 s (Set.right_mem_Icc.mpr hs.1.le)
    have hd_s := hCd b M s (w s) hM.le hs_pos hs_le1 hball_s
    have hD_s := hCD b s hs_pos hs_le1
    have hV_c : Continuous (V s) := by
      unfold V multiApproxProfile
      refine continuous_finsetSum _ fun l _ => ?_
      exact ((((c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt s)⁻¹)).const_smul (Real.sqrt s)⁻¹).add
        ((c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt s)⁻¹)).const_smul ((b l).1 * s ^ (c.lam - (1 : ℝ) / 2)))).sub
        (cutoffTail_contDiff' c θ (cfg.radii_pos l)).continuous).comp (continuous_id.sub continuous_const)
    have hG_ik : ∀ i k : Fin 3, MemLp (fun x => G s x i k) 2 volume := by
      intro i k
      have hwi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (Lp.memLp (w s).1).aestronglyMeasurable
      have hwk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable (Lp.memLp (w s).1).aestronglyMeasurable
      have hVi : AEStronglyMeasurable (fun x : Space3 => V s x i) volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hV_c).aestronglyMeasurable
      have hVk : AEStronglyMeasurable (fun x : Space3 => V s x k) volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hV_c).aestronglyMeasurable
      have hmeas : AEStronglyMeasurable (fun x => G s x i k) volume :=
        ((hwi.mul hVk).add (hVi.mul hwk)).add (hD_s.1 i k).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
      have hD_ik : Integrable (fun x => (D s x i k) ^ 2) volume :=
        (memLp_two_iff_integrable_sq (hD_s.1 i k).aestronglyMeasurable).mp (hD_s.1 i k)
      refine ((hd_s.1.const_mul 6).add (hD_ik.const_mul 3)).mono' (hmeas.pow 2) (Filter.Eventually.of_forall fun x => ?_)
      change ‖(G s x i k) ^ 2‖ ≤ 6 * (‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2) + 3 * (D s x i k) ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hc : ∀ (v : Space3) (idx : Fin 3), (v idx) ^ 2 ≤ ‖v‖ ^ 2 := fun v idx => by
        simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v idx) 2
      have h1 : ((w s).1 x i * V s x k) ^ 2 ≤ ‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2 := by
        rw [mul_pow, mul_comm]
        exact mul_le_mul (hc (V s x) k) (hc ((w s).1 x) i) (sq_nonneg _) (sq_nonneg _)
      have h2 : (V s x i * (w s).1 x k) ^ 2 ≤ ‖V s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul (hc (V s x) i) (hc ((w s).1 x) k) (sq_nonneg _) (sq_nonneg _)
      unfold G outerProd
      nlinarith [sq_nonneg ((w s).1 x i * V s x k - V s x i * (w s).1 x k),
        sq_nonneg ((w s).1 x i * V s x k - D s x i k), sq_nonneg (V s x i * (w s).1 x k - D s x i k)]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq (hG_ik i k).aestronglyMeasurable).mp (hG_ik i k), hG_ik⟩
  have hh_pt : ∀ s ∈ Set.Ioo ε sj,
      |h_fn s| ≤ C1 * Bw + C1 * Bw ^ 2 + Cgrad_L2 * Real.sqrt (∫ x : Space3, tensorNormSq (G s x)) := by
    intro s hs
    have hw_s : ‖w s‖ ≤ Bw := hw_unif s ⟨hs.1.le, le_trans hs.2.le hst⟩
    have hmoll_s := integral_mollify_sq_le ker hh (Lp.memLp (w s).1)
    have h1 : |∫ x : Space3, inner ℝ ((w s).1 x) (laplacianVec η x)| ≤ CΔ * Bw := by
      have heq : ∫ x : Space3, inner ℝ ((w s).1 x) (laplacianVec η x) =
          inner ℝ (w s).1 (hΔη_mem.toLp (laplacianVec η)) := by
        rw [L2.inner_def]
        exact integral_congr_ae (hΔη_mem.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
      rw [heq]
      calc |inner ℝ (w s).1 (hΔη_mem.toLp (laplacianVec η))|
          ≤ ‖(w s).1‖ * CΔ := abs_real_inner_le_norm _ _
        _ ≤ Bw * CΔ := mul_le_mul_of_nonneg_right hw_s hCΔ_nn
        _ = CΔ * Bw := mul_comm _ _
    have hint_moll : ∀ i k : Fin 3, Integrable (fun x : Space3 =>
        outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x) volume := by
      intro i k
      have hwi : MemLp (fun x => (w s).1 x i) 2 volume := memLp_coord_space3 (Lp.memLp (w s).1) i
      have hmk : MemLp (fun x => mollify ker h (w s).1 x k) 2 volume := memLp_coord_space3 hmoll_s.1 k
      have hprod := hwi.integrable_mul hmk
      refine (hprod.abs.const_mul (max (Mgrad i k) 0)).mono'
        (hprod.aestronglyMeasurable.mul (hgrad_cont i k).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
      change ‖outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x‖ ≤
        max (Mgrad i k) 0 * ‖(w s).1 x i * mollify ker h (w s).1 x k‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm (max _ _)]
      exact mul_le_mul_of_nonneg_left (le_trans (hMgrad i k x) (le_max_left _ _)) (abs_nonneg _)
    have h2 : |∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x| ≤
        Cgrad_inf * Bw ^ 2 := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint_moll i k]
      have hsum_rew : ∑ i : Fin 3, ∫ x : Space3, ∑ k : Fin 3,
            outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x =
          ∑ i : Fin 3, ∑ k : Fin 3, ∫ x : Space3,
            outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x :=
        Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hint_moll i k
      rw [hsum_rew]
      calc |∑ i : Fin 3, ∑ k : Fin 3, ∫ x : Space3,
              outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x|
          ≤ ∑ i : Fin 3, ∑ k : Fin 3, |∫ x : Space3,
              outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, max (Mgrad i k) 0 * Bw ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
            have hwi : MemLp (fun x => (w s).1 x i) 2 volume := memLp_coord_space3 (Lp.memLp (w s).1) i
            have hmk : MemLp (fun x => mollify ker h (w s).1 x k) 2 volume := memLp_coord_space3 hmoll_s.1 k
            have hcs : ∫ x : Space3, |(w s).1 x i * mollify ker h (w s).1 x k| ≤ Bw ^ 2 := by
              let v1 := hwi.norm.toLp _
              let v2 := hmk.norm.toLp _
              have h12 : ∫ x : Space3, |(w s).1 x i * mollify ker h (w s).1 x k| = inner ℝ v1 v2 := by
                rw [L2.inner_def]
                refine integral_congr_ae ?_
                filter_upwards [hwi.norm.coeFn_toLp, hmk.norm.coeFn_toLp] with x hx1 hx2
                rw [hx1, hx2, abs_mul, real_inner_eq_re_inner]
                simp [RCLike.inner_apply, mul_comm]
              have hn1 : ‖v1‖ ≤ Bw := by
                have hsq1 : ‖v1‖ ^ 2 ≤ ‖w s‖ ^ 2 := by
                  rw [← real_inner_self_eq_norm_sq, L2.inner_def, energySpace_norm_sq_eq' (w s)]
                  have hv1_int : Integrable (fun x : Space3 => inner ℝ (v1 x) (v1 x)) volume :=
                    L2.integrable_inner v1 v1
                  refine integral_mono_ae hv1_int
                    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w s).1).aestronglyMeasurable).mp (Lp.memLp (w s).1)) ?_
                  filter_upwards [hwi.norm.coeFn_toLp] with x hx
                  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
                  have hle := PiLp.norm_apply_le ((w s).1 x) i
                  simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
                nlinarith [norm_nonneg v1, norm_nonneg (w s)]
              have hn2 : ‖v2‖ ≤ Bw := by
                have hsq2 : ‖v2‖ ^ 2 ≤ ‖w s‖ ^ 2 := by
                  rw [← real_inner_self_eq_norm_sq, L2.inner_def, energySpace_norm_sq_eq' (w s)]
                  have hv2_int : Integrable (fun x : Space3 => inner ℝ (v2 x) (v2 x)) volume :=
                    L2.integrable_inner v2 v2
                  refine le_trans (integral_mono_ae hv2_int
                    ((memLp_two_iff_integrable_sq_norm hmoll_s.1.aestronglyMeasurable).mp hmoll_s.1) ?_) hmoll_s.2
                  filter_upwards [hmk.norm.coeFn_toLp] with x hx
                  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
                  have hle := PiLp.norm_apply_le (mollify ker h (w s).1 x) k
                  simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
                nlinarith [norm_nonneg v2, norm_nonneg (w s)]
              rw [h12]
              calc inner ℝ v1 v2 ≤ |inner ℝ v1 v2| := le_abs_self _
                _ ≤ ‖v1‖ * ‖v2‖ := abs_real_inner_le_norm v1 v2
                _ ≤ Bw * Bw := mul_le_mul hn1 hn2 (norm_nonneg _) hBw.le
                _ = Bw ^ 2 := by ring
            calc |∫ x : Space3, outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k *
                    partialDerivScalar k (fun y => η y i) x|
                ≤ ∫ x : Space3, |outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k *
                    partialDerivScalar k (fun y => η y i) x| := abs_integral_le_integral_abs
              _ ≤ ∫ x : Space3, max (Mgrad i k) 0 * |(w s).1 x i * mollify ker h (w s).1 x k| := by
                  refine integral_mono (hint_moll i k).abs ((hwi.integrable_mul hmk).abs.const_mul _) fun x => ?_
                  unfold outerProd; rw [abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (le_trans (hMgrad i k x) (le_max_left _ _)) (abs_nonneg _)
              _ = max (Mgrad i k) 0 * ∫ x : Space3, |(w s).1 x i * mollify ker h (w s).1 x k| := integral_const_mul _ _
              _ ≤ max (Mgrad i k) 0 * Bw ^ 2 := mul_le_mul_of_nonneg_left hcs (le_max_right _ _)
        _ = Cgrad_inf * Bw ^ 2 := by
            dsimp [Cgrad_inf]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have hint_G : Integrable (fun x : Space3 => ∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        ((hG_sp_mem s hs).2 i k).integrable_mul (((hgrad_cont i k).memLp_of_hasCompactSupport (hgrad_supp i k)) : MemLp _ 2 volume)
    have h3 : |∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x| ≤
        Cgrad_L2 * Real.sqrt (∫ x : Space3, tensorNormSq (G s x)) := by
      have hG_sp := (hG_sp_mem s hs).1
      have hG_rt : MemLp (fun x => Real.sqrt (tensorNormSq (G s x))) 2 volume := by
        refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hG_sp.aestronglyMeasurable)).mpr ?_
        have heq : (fun x : Space3 => (Real.sqrt (tensorNormSq (G s x))) ^ 2) = fun x => tensorNormSq (G s x) :=
          funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        change Integrable (fun x : Space3 => (Real.sqrt (tensorNormSq (G s x))) ^ 2) volume
        rw [heq]; exact hG_sp
      have hη_sq_int : Integrable (fun x : Space3 => ∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2) volume :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
          ((hgrad_cont i k).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hgrad_supp i k).isCompact fun x hx =>
              subset_tsupport _ (fun h0 => hx (by simp [h0])))
      have hη_rt : MemLp (fun x => Real.sqrt (∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2)) 2 volume := by
        refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hη_sq_int.aestronglyMeasurable)).mpr ?_
        have heq : (fun x : Space3 => (Real.sqrt (∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2)) ^ 2) =
            fun x => ∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2 :=
          funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        change Integrable (fun x : Space3 => (Real.sqrt (∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2)) ^ 2) volume
        rw [heq]; exact hη_sq_int
      have hpt3 : ∀ x : Space3,
          |∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x| ≤
            Real.sqrt (tensorNormSq (G s x)) *
              Real.sqrt (∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2) := by
        intro x
        have hsq : (∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x) ^ 2 ≤
            tensorNormSq (G s x) * (∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2) := by
          let g1 : Fin 3 × Fin 3 → ℝ := fun q => G s x q.1 q.2
          let g2 : Fin 3 × Fin 3 → ℝ := fun q => partialDerivScalar q.2 (fun y => η y q.1) x
          simpa [Fintype.sum_prod_type, tensorNormSq, g1, g2] using
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3)) g1 g2
        have hts_nn : 0 ≤ tensorNormSq (G s x) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hts_nn] at hrt
        exact hrt
      let f1 := hG_rt.toLp _
      let f2 := hη_rt.toLp _
      have h12 : ∫ x : Space3, Real.sqrt (tensorNormSq (G s x)) *
          Real.sqrt (∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2) = inner ℝ f1 f2 := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hG_rt.coeFn_toLp, hη_rt.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
      have hn1 : ‖f1‖ = Real.sqrt (∫ x : Space3, tensorNormSq (G s x)) := by
        have hsq : ‖f1‖ ^ 2 = ∫ x : Space3, tensorNormSq (G s x) := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hG_rt.coeFn_toLp] with x hx
          have hts_nn : 0 ≤ tensorNormSq (G s x) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hts_nn]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : ‖f2‖ = Cgrad_L2 := by
        have hsq : ‖f2‖ ^ 2 = ∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hη_rt.coeFn_toLp] with x hx
          rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        dsimp [Cgrad_L2]; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      calc |∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x|
          ≤ ∫ x : Space3, |∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : Space3, Real.sqrt (tensorNormSq (G s x)) *
              Real.sqrt (∑ i : Fin 3, ∑ k : Fin 3, (partialDerivScalar k (fun y => η y i) x) ^ 2) :=
            integral_mono hint_G.abs (hG_rt.integrable_mul hη_rt) hpt3
        _ = inner ℝ f1 f2 := h12
        _ ≤ |inner ℝ f1 f2| := le_abs_self _
        _ ≤ ‖f1‖ * ‖f2‖ := abs_real_inner_le_norm f1 f2
        _ = Cgrad_L2 * Real.sqrt (∫ x : Space3, tensorNormSq (G s x)) := by rw [hn1, hn2, mul_comm]
    have hint1 : Integrable (fun x : Space3 => inner ℝ ((w s).1 x) (laplacianVec η x)) volume :=
      (L2.integrable_inner (w s).1 (hΔη_mem.toLp (laplacianVec η))).congr
        (hΔη_mem.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
    have hint2 : Integrable (fun x : Space3 => ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint_moll i k
    have hsplit : h_fn s = (∫ x : Space3, inner ℝ ((w s).1 x) (laplacianVec η x)) +
        (∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x) +
        (∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x) := by
      have hfun : (fun x : Space3 => inner ℝ ((w s).1 x) (laplacianVec η x) +
          ∑ i : Fin 3, ∑ k : Fin 3, (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
            partialDerivScalar k (fun y => η y i) x) =
          fun x => (inner ℝ ((w s).1 x) (laplacianVec η x) +
            ∑ i : Fin 3, ∑ k : Fin 3, outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k *
              partialDerivScalar k (fun y => η y i) x) +
            ∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x := by
        ext x; simp only [add_mul, Finset.sum_add_distrib]; ring
      change ∫ x : Space3, (inner ℝ ((w s).1 x) (laplacianVec η x) +
          ∑ i : Fin 3, ∑ k : Fin 3, (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
            partialDerivScalar k (fun y => η y i) x) = _
      rw [hfun]
      exact (integral_add (hint1.add hint2) hint_G).trans (congrArg (· + _) (integral_add hint1 hint2))
    rw [hsplit]
    have hC1_a : CΔ * Bw ≤ C1 * Bw := mul_le_mul_of_nonneg_right (le_max_left _ _) hBw.le
    have hC1_b : Cgrad_inf * Bw ^ 2 ≤ C1 * Bw ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have htri1 := abs_add_le
      ((∫ x : Space3, inner ℝ ((w s).1 x) (laplacianVec η x)) +
        ∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x)
      (∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G s x i k * partialDerivScalar k (fun y => η y i) x)
    have htri2 := abs_add_le
      (∫ x : Space3, inner ℝ ((w s).1 x) (laplacianVec η x))
      (∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x)
    linarith
  -- Weak equation on `(ε, sj)` from `hreg.distributional_eq`.
  have hweak_fn : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo ε sj →
      ∫ s in Set.Ioo ε sj, (-f_fn s * deriv χ s - h_fn s * χ s) = 0 := by
    intro χ hχ1 hχ2 hχ3
    let Ψ : ℝ × Space3 → Space3 := fun tx => χ tx.1 • η tx.2
    have hΨ_smooth : ContDiff ℝ ∞ Ψ := (hχ1.comp contDiff_fst).smul (hη.1.1.comp contDiff_snd)
    have hΨ_supp : HasCompactSupport Ψ :=
      HasCompactSupport.of_support_subset_isCompact (hχ2.isCompact.prod hη.1.2.isCompact) fun tx htx =>
        show tx ∈ tsupport χ ×ˢ tsupport η from
          ⟨subset_tsupport χ (fun h0 => htx (by simp [Ψ, h0])),
           subset_tsupport η (fun h0 => htx (by simp [Ψ, h0]))⟩
    have hΨ_sub : tsupport Ψ ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) :=
      Set.Subset.trans (closure_minimal (fun tx htx => show tx ∈ tsupport χ ×ˢ Set.univ from
          ⟨subset_tsupport χ (fun h0 => htx (by simp [Ψ, h0])), Set.mem_univ _⟩)
        ((isClosed_tsupport χ).prod isClosed_univ))
        (Set.prod_mono (Set.Subset.trans hχ3 (Set.Ioo_subset_Ioo_right hsj_le1)) Set.Subset.rfl)
    have hdist := hreg.distributional_eq Ψ hΨ_smooth hΨ_supp hΨ_sub
    have htd : ∀ s x, timeDerivVec Ψ s x = deriv χ s • η x := fun s x =>
      ((hχ1.differentiable (by simp) s).hasDerivAt.smul_const (η x)).deriv
    have hpd : ∀ s x (i k : Fin 3), partialDerivScalar k (fun y => Ψ (s, y) i) x =
        χ s * partialDerivScalar k (fun y => η y i) x := fun s x i k => by
      unfold Ψ partialDerivScalar
      have hd : DifferentiableAt ℝ (fun y : Space3 => η y i) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1).differentiable (by simp) x
      have hfd := (hd.hasFDerivAt.const_mul (χ s)).fderiv
      change fderiv ℝ (fun z => χ s * η z i) x (basis3 k) = χ s * fderiv ℝ (fun z => η z i) x (basis3 k)
      rw [hfd]; simp
    have hlap : ∀ s x, laplacianVec (fun y => Ψ (s, y)) x = χ s • laplacianVec η x := fun s x => by
      ext i; unfold laplacianVec laplacianScalar Ψ
      have hpd2 : ∀ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => χ s * η y i)) x =
          χ s * partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x := by
        intro k
        have h1 : partialDerivScalar k (fun y => χ s * η y i) = fun y => χ s * partialDerivScalar k (fun z => η z i) y :=
          funext fun y => hpd s y i k
        rw [h1]; unfold partialDerivScalar
        have hsm : ContDiff ℝ ∞ (fun y => partialDerivScalar k (fun z => η z i) y) :=
          (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1).fderiv_right (m := ∞) (by simp))
        have hfd := ((hsm.differentiable (by simp) x).hasFDerivAt.const_mul (χ s)).fderiv
        change fderiv ℝ (fun z => χ s * partialDerivScalar k (fun w => η w i) z) x (basis3 k) =
          χ s * fderiv ℝ (fun z => partialDerivScalar k (fun w => η w i) z) x (basis3 k)
        rw [hfd]; simp
      change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => χ s * η y i)) x =
        χ s * ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x
      simp_rw [hpd2, ← Finset.mul_sum]
    have hdiv : ∀ s x, divVec (fun y => Ψ (s, y)) x = 0 := fun s x => by
      unfold divVec; simp_rw [hpd s x, ← Finset.mul_sum]
      rw [show ∑ i : Fin 3, partialDerivScalar i (fun y => η y i) x = divVec η x from rfl, hη.2 x, mul_zero]
    have hzero_out : ∀ s : ℝ, s ∉ Set.Ioo ε sj →
        ∫ x : Space3, (-inner ℝ ((w s).1 x) (timeDerivVec Ψ s x + laplacianVec (fun y => Ψ (s, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
                partialDerivScalar k (fun y => Ψ (s, y) i) x
          - p s x * divVec (fun y => Ψ (s, y)) x) = 0 := by
      intro s hs_not
      have hχ0 : χ s = 0 := image_eq_zero_of_notMem_tsupport fun hm => hs_not (hχ3 hm)
      have hdχ0 : deriv χ s = 0 := by
        have heq : χ =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun hm => hs_not (hχ3 hm)] with q hq
          exact image_eq_zero_of_notMem_tsupport hq
        rw [heq.deriv_eq, deriv_const]
      simp [htd, hlap, hpd, hdiv, hχ0, hdχ0]
    have hrestrict : ∫ s in Set.Ioo ε 1, (fun s => ∫ x : Space3,
          (-inner ℝ ((w s).1 x) (timeDerivVec Ψ s x + laplacianVec (fun y => Ψ (s, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
                  partialDerivScalar k (fun y => Ψ (s, y) i) x
            - p s x * divVec (fun y => Ψ (s, y)) x)) s =
        ∫ s in Set.Ioo ε sj, (-f_fn s * deriv χ s - h_fn s * χ s) := by
      have h1 : ∫ s in Set.Ioo ε 1, (fun s => ∫ x : Space3,
            (-inner ℝ ((w s).1 x) (timeDerivVec Ψ s x + laplacianVec (fun y => Ψ (s, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
                    partialDerivScalar k (fun y => Ψ (s, y) i) x
              - p s x * divVec (fun y => Ψ (s, y)) x)) s =
          ∫ s in Set.Ioo ε 1, Set.indicator (Set.Ioo ε sj) (fun s => ∫ x : Space3,
            (-inner ℝ ((w s).1 x) (timeDerivVec Ψ s x + laplacianVec (fun y => Ψ (s, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
                    partialDerivScalar k (fun y => Ψ (s, y) i) x
              - p s x * divVec (fun y => Ψ (s, y)) x)) s := by
        refine setIntegral_congr_ae measurableSet_Ioo (Filter.Eventually.of_forall fun s _ => ?_)
        by_cases hm : s ∈ Set.Ioo ε sj <;> simp [Set.indicator, hm, hzero_out s]
      rw [h1, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hsj_le1)]
      refine setIntegral_congr_ae measurableSet_Ioo (Filter.Eventually.of_forall fun s hs => ?_)
      have hpt : (fun x : Space3 =>
          -inner ℝ ((w s).1 x) (timeDerivVec Ψ s x + laplacianVec (fun y => Ψ (s, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
                  partialDerivScalar k (fun y => Ψ (s, y) i) x
            - p s x * divVec (fun y => Ψ (s, y)) x) =
          fun x => (-deriv χ s) * inner ℝ ((w s).1 x) (η x) -
            χ s * (inner ℝ ((w s).1 x) (laplacianVec η x) +
              ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
                  partialDerivScalar k (fun y => η y i) x) := by
        ext x; simp only [htd, hlap, hpd, hdiv, mul_zero, sub_zero, inner_add_right, real_inner_smul_right]
        have hsum_eq : ∑ i : Fin 3, ∑ k : Fin 3,
            (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
              (χ s * partialDerivScalar k (fun y => η y i) x) =
            χ s * ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
                partialDerivScalar k (fun y => η y i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_eq]; ring
      rw [hpt]
      have hi1 : Integrable (fun x : Space3 => inner ℝ ((w s).1 x) (η x)) volume :=
        (L2.integrable_inner (w s).1 (hη_L2.toLp η)).congr (hη_L2.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
      have hi2 : Integrable (fun x : Space3 => inner ℝ ((w s).1 x) (laplacianVec η x) +
          ∑ i : Fin 3, ∑ k : Fin 3,
            (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
              partialDerivScalar k (fun y => η y i) x) volume := by
        have hmoll_s := integral_mollify_sq_le ker hh (Lp.memLp (w s).1)
        refine ((L2.integrable_inner (w s).1 (hΔη_mem.toLp (laplacianVec η))).congr
          (hΔη_mem.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])).add
          (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_)
        have hwi := memLp_coord_space3 (Lp.memLp (w s).1) i
        have hmk := memLp_coord_space3 hmoll_s.1 k
        have ha : Integrable (fun x => outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k *
            partialDerivScalar k (fun y => η y i) x) volume := by
          have hprod := hwi.integrable_mul hmk
          refine (hprod.abs.const_mul (max (Mgrad i k) 0)).mono'
            (hprod.aestronglyMeasurable.mul (hgrad_cont i k).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
          change ‖outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k * partialDerivScalar k (fun y => η y i) x‖ ≤
            max (Mgrad i k) 0 * ‖(w s).1 x i * mollify ker h (w s).1 x k‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm (max _ _)]
          exact mul_le_mul_of_nonneg_left (le_trans (hMgrad i k x) (le_max_left _ _)) (abs_nonneg _)
        have hb := ((hG_sp_mem s hs).2 i k).integrable_mul (((hgrad_cont i k).memLp_of_hasCompactSupport (hgrad_supp i k)) : MemLp _ 2 volume)
        exact (ha.add hb).congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply, Pi.mul_apply]; ring)
      rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
      dsimp [f_fn, h_fn]; ring
    have hdist' : ∫ s in Set.Ioo ε 1, ∫ x : Space3,
          (-inner ℝ ((w s).1 x) (timeDerivVec Ψ s x + laplacianVec (fun y => Ψ (s, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w s).1 x) (mollify ker h (w s).1 x) i k + G s x i k) *
                  partialDerivScalar k (fun y => Ψ (s, y) i) x
            - p s x * divVec (fun y => Ψ (s, y)) x) = 0 := by
      rw [← hdist]
      refine setIntegral_congr_ae measurableSet_Ioo (Filter.Eventually.of_forall fun s _ => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      unfold G V D; simp only [Fin.sum_univ_three]; ring
    rw [← hrestrict, hdist']
  -- Integrability of `h_fn` on `(ε, sj)` via `exists_joint_measurable_rep_of_continuousOn`.
  have hrt_int : IntegrableOn (fun s => Real.sqrt (∫ x : Space3, tensorNormSq (G s x))) (Set.Ioo ε sj) := by
    refine ((integrableOn_const_lt_top (1 : ℝ) measure_Ioo_lt_top).add hG_sj.1).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hG_sj.1.aestronglyMeasurable) ?_
    filter_upwards with s
    change ‖Real.sqrt (∫ x : Space3, tensorNormSq (G s x))‖ ≤ 1 + ∫ x : Space3, tensorNormSq (G s x)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hnn : 0 ≤ ∫ x : Space3, tensorNormSq (G s x) :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [Real.sq_sqrt hnn, sq_nonneg (Real.sqrt (∫ x : Space3, tensorNormSq (G s x)) - 1)]
  have hdom_sj : IntegrableOn (fun s => C1 * Bw + C1 * Bw ^ 2 +
      Cgrad_L2 * Real.sqrt (∫ x : Space3, tensorNormSq (G s x))) (Set.Ioo ε sj) :=
    (integrableOn_const_lt_top (C1 * Bw + C1 * Bw ^ 2) measure_Ioo_lt_top).add (hrt_int.const_mul Cgrad_L2)
  have hh_int : IntegrableOn h_fn (Set.Ioo ε sj) := by
    have hcw : ContinuousOn (fun s => (w s).1) (Set.Icc ε sj) :=
      continuous_subtype_val.comp_continuousOn (hreg.continuous_H.mono (Set.Icc_subset_Icc_right hsj_le1))
    rcases exists_joint_measurable_rep_of_continuousOn hs_gt hcw with ⟨wr, hwr_mem, hwr_ae⟩
    let μsj := (volume.restrict (Set.Ioo ε sj)).prod (volume : Measure Space3)
    have hμsj_eq : μsj = ((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε sj ×ˢ Set.univ) := by
      dsimp [μsj]; rw [Measure.restrict_prod_eq_prod_univ]
    have hV_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) μsj := by
      rw [hμsj_eq]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
      unfold V multiApproxProfile
      refine continuousOn_finsetSum _ fun l _ => ?_
      have hsr : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioo ε sj ×ˢ Set.univ) :=
        (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun tx htx => (Real.sqrt_pos.mpr (lt_trans hε htx.1.1)).ne'
      have harg : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers l))
          (Set.Ioo ε sj ×ˢ Set.univ) := hsr.smul (continuous_snd.sub continuous_const).continuousOn
      exact ((hsr.smul (c.U_smooth.continuous.comp_continuousOn harg)).add
        ((continuousOn_const.mul (continuous_fst.continuousOn.rpow_const fun tx htx =>
          Or.inl (lt_trans hε htx.1.1).ne')).smul (c.Phi_smooth.continuous.comp_continuousOn harg))).sub
        ((cutoffTail_contDiff' c θ (cfg.radii_pos l)).continuous.comp (continuous_snd.sub continuous_const)).continuousOn
    have hD_m : ∀ i k : Fin 3, AEStronglyMeasurable (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) μsj := by
      intro i k; rw [hμsj_eq]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
      have hsr : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioo ε sj ×ˢ Set.univ) :=
        (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun tx htx => (Real.sqrt_pos.mpr (lt_trans hε htx.1.1)).ne'
      have harg : ∀ l : Fin m, ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers l))
          (Set.Ioo ε sj ×ˢ Set.univ) := fun l => hsr.smul (continuous_snd.sub continuous_const).continuousOn
      have hu : ∀ l : Fin m, ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - cfg.centers l))
          (Set.Ioo ε sj ×ˢ Set.univ) := fun l => hsr.smul (c.U_smooth.continuous.comp_continuousOn (harg l))
      have hX : ∀ l : Fin m, ContinuousOn (fun tx : ℝ × Space3 => XMode c (b l).1 tx.1 (tx.2 - cfg.centers l))
          (Set.Ioo ε sj ×ˢ Set.univ) := fun l =>
        (continuousOn_const.mul (continuous_fst.continuousOn.rpow_const fun tx htx =>
          Or.inl (lt_trans hε htx.1.1).ne')).smul (c.Phi_smooth.continuous.comp_continuousOn (harg l))
      have hW : ∀ l : Fin m, ContinuousOn (fun tx : ℝ × Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii l)) (tx.2 - cfg.centers l))
          (Set.Ioo ε sj ×ˢ Set.univ) := fun l =>
        ((cutoffTail_contDiff' c θ (cfg.radii_pos l)).continuous.comp (continuous_snd.sub continuous_const)).continuousOn
      have hdW : ∀ l : Fin m, ContinuousOn (fun tx : ℝ × Space3 =>
          partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii l)) y i) (tx.2 - cfg.centers l))
          (Set.Ioo ε sj ×ˢ Set.univ) := fun l =>
        (((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (cutoffTail_contDiff' c θ (cfg.radii_pos l))).continuous_fderiv (by simp))).comp
          (continuous_snd.sub continuous_const)).continuousOn
      have hc : ∀ (ff : ℝ × Space3 → Space3) (idx : Fin 3), ContinuousOn ff (Set.Ioo ε sj ×ˢ Set.univ) →
          ContinuousOn (fun tx => ff tx idx) (Set.Ioo ε sj ×ˢ Set.univ) :=
        fun ff idx hff => (EuclideanSpace.proj idx).continuous.comp_continuousOn hff
      unfold D multiDefectTensor
      refine (continuousOn_finsetSum _ fun l _ => ?_).add
        (continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun l' _ => ?_)
      · unfold defectTensor outerProd
        exact ((((hdW l).add ((hc _ i (hX l)).mul (hc _ k (hX l)))).sub
          ((hc _ i ((hu l).add (hX l))).mul (hc _ k (hW l)))).sub
          ((hc _ i (hW l)).mul (hc _ k ((hu l).add (hX l))))).add ((hc _ i (hW l)).mul (hc _ k (hW l)))
      · by_cases hll : l = l'
        · simp only [hll, ↓reduceIte]; exact continuousOn_const
        · simp only [hll, ↓reduceIte]; unfold outerProd
          exact (hc _ i (((hu l).add (hX l)).sub (hW l))).mul (hc _ k (((hu l').add (hX l')).sub (hW l')))
    have hmoll_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2) μsj := by
      rw [hμsj_eq]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
      let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
      have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
      have hK_supp : HasCompactSupport K :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
          (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
      have hK_mem : MemLp K 2 volume := hK_c.memLp_of_hasCompactSupport hK_supp
      let KLp : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := hK_mem.toLp K
      let Krev : Space3 → MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := fun x =>
        Lp.compMeasurePreserving (fun y : Space3 => x - y) (Measure.measurePreserving_sub_left volume x) KLp
      have hKrev_cont : Continuous Krev := by
        let gmap : Space3 → C(Space3, Space3) := fun x => ⟨fun y => x - y, continuous_const.sub continuous_id⟩
        have hgmap : Continuous gmap := ContinuousMap.continuous_of_continuous_uncurry gmap (continuous_fst.sub continuous_snd)
        exact Continuous.compMeasurePreservingLp continuous_const hgmap
          (fun x => Measure.measurePreserving_sub_left volume x) (by norm_num)
      have hcoord : ∀ idx : Fin 3, ContinuousOn (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2 idx)
          (Set.Ioo ε sj ×ˢ Set.univ) := by
        intro idx
        let Pidx : L2Field →L[ℝ] MeasureTheory.Lp ℝ 2 (volume : Measure Space3) :=
          (EuclideanSpace.proj (𝕜 := ℝ) idx).compLpL 2 volume
        have heq_in : ∀ tx ∈ Set.Ioo ε sj ×ˢ (Set.univ : Set Space3),
            mollify ker h (w tx.1).1 tx.2 idx = inner ℝ (Krev tx.2) (Pidx (w tx.1).1) := by
          intro ⟨s, x⟩ _
          have hint_m : Integrable (fun y : Space3 => K (x - y) • (w s).1 y) volume := by
            have hKx := hK_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
            refine (hKx.norm.integrable_mul (Lp.memLp (w s).1).norm).mono'
              (hKx.aestronglyMeasurable.smul (Lp.memLp (w s).1).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
            rw [norm_smul]; exact le_rfl
          unfold mollify
          change (EuclideanSpace.proj (𝕜 := ℝ) idx) (∫ y : Space3, K (x - y) • (w s).1 y) = inner ℝ (Krev x) (Pidx (w s).1)
          rw [← ContinuousLinearMap.integral_comp_comm _ hint_m, L2.inner_def]
          refine integral_congr_ae ?_
          have hmp := Measure.measurePreserving_sub_left (volume : Measure Space3) x
          filter_upwards [Lp.coeFn_compMeasurePreserving KLp hmp,
            hmp.quasiMeasurePreserving.ae_eq_comp hK_mem.coeFn_toLp,
            ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj (𝕜 := ℝ) idx) (w s).1] with y hy1 hy2 hy3
          rw [hy1, hy2, hy3, map_smul, real_inner_eq_re_inner]
          simp [RCLike.inner_apply, smul_eq_mul, mul_comm]
        refine ((hKrev_cont.comp continuous_snd).continuousOn.inner
          ((Pidx.continuous.comp_continuousOn (hcw.mono Set.Ioo_subset_Icc_self)).comp continuous_fst.continuousOn
            (fun tx htx => htx.1))).congr heq_in
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr hcoord)
    let integrand_rep : ℝ × Space3 → ℝ := fun tx =>
      inner ℝ (wr tx.1 tx.2) (laplacianVec η tx.2) +
        ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (wr tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
            outerProd (wr tx.1 tx.2) (V tx.1 tx.2) i k +
            outerProd (V tx.1 tx.2) (wr tx.1 tx.2) i k +
            D tx.1 tx.2 i k) * partialDerivScalar k (fun y => η y i) tx.2
    have hint_m : AEStronglyMeasurable integrand_rep μsj := by
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => inner ℝ (wr tx.1 tx.2) (laplacianVec η tx.2)) μsj :=
        hwr_mem.aestronglyMeasurable.inner (hΔη_cont.comp continuous_snd).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (wr tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
            outerProd (wr tx.1 tx.2) (V tx.1 tx.2) i k +
            outerProd (V tx.1 tx.2) (wr tx.1 tx.2) i k +
            D tx.1 tx.2 i k) * partialDerivScalar k (fun y => η y i) tx.2) μsj := by
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
        have hwi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hwr_mem.aestronglyMeasurable
        have hwk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hwr_mem.aestronglyMeasurable
        have hmk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hmoll_m
        have hVi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hV_m
        have hVk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hV_m
        exact ((((hwi.mul hmk).add (hwi.mul hVk)).add (hVi.mul hwk)).add (hD_m i k)).mul
          ((hgrad_cont i k).comp continuous_snd).aestronglyMeasurable
      exact h1.add h2
    have hh_meas : AEStronglyMeasurable h_fn (volume.restrict (Set.Ioo ε sj)) := by
      refine hint_m.integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine integral_congr_ae ?_
      filter_upwards [hwr_ae s (Set.Ioo_subset_Icc_self hs)] with x hx
      dsimp [integrand_rep, G, outerProd]; rw [hx]; simp only [Fin.sum_univ_three]; ring
    refine hdom_sj.mono' hh_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]; exact hh_pt s hs
  -- Apply `abs_sub_le_integral_of_weak_deriv` and Cauchy-Schwarz in `s ∈ (ε, sj)`.
  have habs := abs_sub_le_integral_of_weak_deriv hs_gt hf_cont hh_int hweak_fn
    ε (Set.left_mem_Icc.mpr hs_gt.le) sj (Set.right_mem_Icc.mpr hs_gt.le) hs_gt.le
  rw [show f_fn ε = ∫ x : Space3, inner ℝ (w0.1 x) (η x) by simp [f_fn, hreg.init_eq]] at habs
  have hcs_s : ∫ s in Set.Ioo ε sj, Real.sqrt (∫ x : Space3, tensorNormSq (G s x)) ≤
      Real.sqrt t * Real.sqrt (C_glob * (M ^ 2 * t ^ d + t)) := by
    let μs := volume.restrict (Set.Ioo ε sj)
    have h1_mem : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μs := memLp_const (1 : ℝ)
    have h2_mem : MemLp (fun s : ℝ => Real.sqrt (∫ x : Space3, tensorNormSq (G s x))) 2 μs := by
      refine (memLp_two_iff_integrable_sq hrt_int.aestronglyMeasurable).mpr ?_
      have heq : (fun s : ℝ => (Real.sqrt (∫ x : Space3, tensorNormSq (G s x))) ^ 2) =
          fun s => ∫ x : Space3, tensorNormSq (G s x) :=
        funext fun s => Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      change Integrable (fun s : ℝ => (Real.sqrt (∫ x : Space3, tensorNormSq (G s x))) ^ 2) μs
      rw [heq]; exact hG_sj.1
    let u1 := h1_mem.toLp (fun _ : ℝ => (1 : ℝ))
    let u2 := h2_mem.toLp (fun s : ℝ => Real.sqrt (∫ x : Space3, tensorNormSq (G s x)))
    have h12 : ∫ s in Set.Ioo ε sj, Real.sqrt (∫ x : Space3, tensorNormSq (G s x)) = inner ℝ u1 u2 := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1_mem.coeFn_toLp, h2_mem.coeFn_toLp] with s hs1 hs2
      rw [hs1, hs2, real_inner_eq_re_inner]; simp [RCLike.inner_apply]
    have hn1 : ‖u1‖ ≤ Real.sqrt t := by
      have hsq1 : ‖u1‖ ^ 2 = sj - ε := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        calc ∫ s in Set.Ioo ε sj, inner ℝ (u1 s) (u1 s) = ∫ _ in Set.Ioo ε sj, (1 : ℝ) := by
              refine integral_congr_ae ?_
              filter_upwards [h1_mem.coeFn_toLp] with s hs1
              rw [hs1, real_inner_self_eq_norm_sq]; norm_num
          _ = sj - ε := by rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_gt.le), smul_eq_mul, mul_one]
      have hrt := Real.sqrt_le_sqrt (show ‖u1‖ ^ 2 ≤ t by rw [hsq1]; linarith)
      rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
    have hn2 : ‖u2‖ ≤ Real.sqrt (C_glob * (M ^ 2 * t ^ d + t)) := by
      have hsq2 : ‖u2‖ ^ 2 = ∫ s in Set.Ioo ε sj, ∫ x : Space3, tensorNormSq (G s x) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h2_mem.coeFn_toLp] with s hs2
        have hnn : 0 ≤ ∫ x : Space3, tensorNormSq (G s x) :=
          integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [hs2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnn]
      have hsd : sj ^ d ≤ t ^ d := Real.rpow_le_rpow (lt_trans hε hs_gt).le hst hd_pos.le
      have h3 : M ^ 2 * sj ^ d + sj ≤ M ^ 2 * t ^ d + t := by nlinarith [sq_nonneg M]
      have hrt := Real.sqrt_le_sqrt (show ‖u2‖ ^ 2 ≤ C_glob * (M ^ 2 * t ^ d + t) by
        rw [hsq2]; exact le_trans hG_sj.2 (mul_le_mul_of_nonneg_left h3 hC_glob.le))
      rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
    rw [h12]
    calc inner ℝ u1 u2 ≤ |inner ℝ u1 u2| := le_abs_self _
      _ ≤ ‖u1‖ * ‖u2‖ := abs_real_inner_le_norm u1 u2
      _ ≤ Real.sqrt t * Real.sqrt (C_glob * (M ^ 2 * t ^ d + t)) :=
          mul_le_mul hn1 hn2 (norm_nonneg _) (Real.sqrt_nonneg _)
  have hC_nn : 0 ≤ C1 * Bw + C1 * Bw ^ 2 := by positivity
  calc |f_fn sj - ∫ x : Space3, inner ℝ (w0.1 x) (η x)|
      ≤ ∫ s in Set.Ioo ε sj, |h_fn s| := habs
    _ ≤ ∫ s in Set.Ioo ε sj, (C1 * Bw + C1 * Bw ^ 2 +
          Cgrad_L2 * Real.sqrt (∫ x : Space3, tensorNormSq (G s x))) :=
        setIntegral_mono_on hh_int.abs hdom_sj measurableSet_Ioo fun s hs => hh_pt s hs
    _ = (sj - ε) * (C1 * Bw + C1 * Bw ^ 2) +
        Cgrad_L2 * ∫ s in Set.Ioo ε sj, Real.sqrt (∫ x : Space3, tensorNormSq (G s x)) := by
        rw [integral_add (integrableOn_const_lt_top (C1 * Bw + C1 * Bw ^ 2) measure_Ioo_lt_top) (hrt_int.const_mul Cgrad_L2),
          setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_gt.le), smul_eq_mul,
          integral_const_mul]
    _ ≤ (C1 * Bw + C1 * Bw ^ 2) * t + Cgrad_L2 * Real.sqrt t * Real.sqrt (C_glob * (M ^ 2 * t ^ d + t)) := by
        have h1 : (sj - ε) * (C1 * Bw + C1 * Bw ^ 2) ≤ (C1 * Bw + C1 * Bw ^ 2) * t := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hC_nn
        have h2 := mul_le_mul_of_nonneg_left hcs_s hC2_nn
        linarith

/-- Case 2 strong convergence & vanishing dissipation along any bootstrap-bounded sequence with
fixed `M > 0` and `t_j → 0`. -/
theorem uniform_strong_conv_and_dissip_zero
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    {M : ℝ} (hM : 0 < M)
    {b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1} {ε h t : ℕ → ℝ} {f : ℕ → Fin m → sp.F}
    {w0 : ℕ → EnergySpace} {w : ℕ → ℝ → EnergySpace}
    {gradW : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ}
    (hparams : ∀ j, 0 < ε j ∧ ε j ≤ t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j))
    (ht_tend : Filter.Tendsto t Filter.atTop (nhds 0))
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))
    (hreg : ∀ j, IsRegularizedSolution ker (multiApproxProfile c θ cfg (b j))
      (multiDefectTensor c θ cfg (b j)) (w0 j) (ε j) (h j) (w j) (gradW j) (p j))
    (hboot : ∀ j, ∀ k : Fin m, ∀ q ∈ Set.Icc (ε j) (t j),
      supCenteredEnergy (w j) (gradW j) (cfg.centers k) a (ε j) q ≤ M ^ 2) :
    (∀ s_seq : ℕ → ℝ, (∀ j, s_seq j ∈ Set.Icc (ε j) (t j)) →
      Filter.Tendsto (fun j => w j (s_seq j)) Filter.atTop (nhds g)) ∧
    Filter.Tendsto (fun j => ∫ s in Set.Ioo (ε j) (t j), ∫ x : Space3, gradNormSq (gradW j) s x)
      Filter.atTop (nhds 0) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_tend
      (Filter.Eventually.of_forall fun j => (hparams j).1.le)
      (Filter.Eventually.of_forall fun j => (hparams j).2.1)
  have hw0_tend : Filter.Tendsto w0 Filter.atTop (nhds g) :=
    w0_tendsto_g_strong ha1 sp ker cfg g (fun j => (hparams j).1) hε_tend hf_bd hw0
  rcases global_energy_bound_eq9 c θ ker cfg ha1 ha2 with ⟨C_glob, hC_glob, hglob⟩
  have hglob_j : ∀ j, ∀ q ∈ Set.Icc (ε j) (t j),
      let G := fun s x i k =>
        outerProd ((w j s).1 x) (multiApproxProfile c θ cfg (b j) s x) i k +
        outerProd (multiApproxProfile c θ cfg (b j) s x) ((w j s).1 x) i k +
        multiDefectTensor c θ cfg (b j) s x i k
      IntegrableOn (fun s : ℝ => ∫ x : Space3, tensorNormSq (G s x)) (Set.Ioo (ε j) q) ∧
      (∫ s in Set.Ioo (ε j) q, ∫ x : Space3, tensorNormSq (G s x) ≤
        C_glob * (M ^ 2 * q ^ d + q)) ∧
      (‖w j q‖ ^ 2 + ∫ s in Set.Ioo (ε j) q, ∫ x : Space3, gradNormSq (gradW j) s x ≤
        ‖w0 j‖ ^ 2 + C_glob * (M ^ 2 * q ^ d + q)) :=
    fun j q hq => hglob (b j) M (ε j) (h j) (t j) (w0 j) (w j) (gradW j) (p j) hM.le
      (hparams j).1 (hparams j).2.1 (hparams j).2.2.1 (hreg j) (hboot j) q hq
  have hw0_bdd : ∃ B0 : ℝ, 0 < B0 ∧ ∀ j, ‖w0 j‖ ^ 2 ≤ B0 := by
    rcases (hw0_tend.norm.pow 2).isBoundedUnder_le with ⟨B, hB⟩
    rcases Filter.eventually_atTop.mp hB with ⟨N0, hN0⟩
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N0, ‖w0 j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (‖w0 j‖)
    let M0 : ℝ := max B (∑ j ∈ Finset.range N0, ‖w0 j‖ ^ 2) + 1
    refine ⟨M0, by positivity, fun j => ?_⟩
    by_cases hj : N0 ≤ j
    · exact le_trans (hN0 j hj) (le_trans (le_max_left _ _) (by dsimp [M0]; linarith))
    · have hmem : j ∈ Finset.range N0 := Finset.mem_range.mpr (not_le.mp hj)
      have h1 : ‖w0 j‖ ^ 2 ≤ ∑ i ∈ Finset.range N0, ‖w0 i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖w0 i‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
      have h2 : ∑ i ∈ Finset.range N0, ‖w0 i‖ ^ 2 ≤ max B (∑ i ∈ Finset.range N0, ‖w0 i‖ ^ 2) := le_max_right _ _
      exact le_trans h1 (le_trans h2 (by dsimp [M0]; linarith))
  rcases hw0_bdd with ⟨B0, hB0, hB0_le⟩
  let Bw : ℝ := Real.sqrt (B0 + C_glob * (M ^ 2 + 1)) + 1
  have hBw_pos : 0 < Bw := by positivity
  have hw_unif : ∀ j, ∀ q ∈ Set.Icc (ε j) (t j), ‖w j q‖ ≤ Bw := by
    intro j q hq
    have h1 := (hglob_j j q hq).2.2
    have hgrad_nn : 0 ≤ ∫ s in Set.Ioo (ε j) q, ∫ x : Space3, gradNormSq (gradW j) s x :=
      integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hqd : q ^ d ≤ 1 := Real.rpow_le_one (lt_of_lt_of_le (hparams j).1 hq.1).le
      (le_trans hq.2 (hparams j).2.2.1) hd_pos.le
    have hq1 : q ≤ 1 := le_trans hq.2 (hparams j).2.2.1
    have hsq : ‖w j q‖ ^ 2 ≤ B0 + C_glob * (M ^ 2 + 1) := by
      have h3 : M ^ 2 * q ^ d + q ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M]
      nlinarith [hB0_le j]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg (w j q))] at hrt
    exact le_trans hrt (by dsimp [Bw]; linarith)
  have htd_tend : Filter.Tendsto (fun j => (t j) ^ d) Filter.atTop (nhds 0) := by
    have h1 := ((Real.continuous_rpow_const hd_pos.le).tendsto 0).comp ht_tend
    rwa [Real.zero_rpow hd_pos.ne'] at h1
  have herr_tend : Filter.Tendsto (fun j => C_glob * (M ^ 2 * (t j) ^ d + t j)) Filter.atTop (nhds 0) := by
    simpa using ((htd_tend.const_mul (M ^ 2)).add ht_tend).const_mul C_glob
  have hstrong : ∀ s_seq : ℕ → ℝ, (∀ j, s_seq j ∈ Set.Icc (ε j) (t j)) →
      Filter.Tendsto (fun j => w j (s_seq j)) Filter.atTop (nhds g) := by
    intro s_seq hs_mem
    have hsol_tend : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
        Filter.Tendsto (fun j => ∫ x : Space3, inner ℝ ((w j (s_seq j)).1 x) (η x))
          Filter.atTop (nhds (∫ x : Space3, inner ℝ (g.1 x) (η x))) := by
      intro η hη
      have hη_L2 : MemLp η 2 volume := hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2
      rcases regularized_solenoidal_test_increment_le c θ ker cfg ha1 ha2 η hη hC_glob with ⟨C1, C2, _, _, hinc⟩
      have hw0_pair : Filter.Tendsto (fun j => ∫ x : Space3, inner ℝ ((w0 j).1 x) (η x))
          Filter.atTop (nhds (∫ x : Space3, inner ℝ (g.1 x) (η x))) := by
        have heq : ∀ u : EnergySpace, ∫ x : Space3, inner ℝ (u.1 x) (η x) = inner ℝ u.1 (hη_L2.toLp η) := fun u => by
          rw [L2.inner_def]; exact integral_congr_ae (hη_L2.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
        simp_rw [heq]
        exact ((continuous_subtype_val.tendsto g).comp hw0_tend).inner tendsto_const_nhds
      have hdiff_zero : Filter.Tendsto (fun j =>
          (∫ x : Space3, inner ℝ ((w j (s_seq j)).1 x) (η x)) -
          (∫ x : Space3, inner ℝ ((w0 j).1 x) (η x))) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (h := fun j => (C1 * Bw + C1 * Bw ^ 2) * t j +
            C2 * Real.sqrt (t j) * Real.sqrt (C_glob * (M ^ 2 * (t j) ^ d + t j)))
          ?_ (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun j => by
            rw [Real.norm_eq_abs]
            exact hinc (b j) M Bw (ε j) (h j) (t j) (s_seq j) (w0 j) (w j) (gradW j) (p j)
              hM hBw_pos (hparams j).1 (hs_mem j).1 (hs_mem j).2 (hparams j).2.2.1
              (hparams j).2.2.2.1 (hparams j).2.2.2.2 (hreg j) (hw_unif j)
              ⟨(hglob_j j (s_seq j) (hs_mem j)).1, (hglob_j j (s_seq j) (hs_mem j)).2.1⟩ (hboot j))
        have h1 : Filter.Tendsto (fun j => (C1 * Bw + C1 * Bw ^ 2) * t j) Filter.atTop (nhds 0) := by
          simpa using ht_tend.const_mul (C1 * Bw + C1 * Bw ^ 2)
        have h2 : Filter.Tendsto (fun j => C2 * Real.sqrt (t j) * Real.sqrt (C_glob * (M ^ 2 * (t j) ^ d + t j)))
            Filter.atTop (nhds 0) := by
          have ha : Filter.Tendsto (fun j => Real.sqrt (t j)) Filter.atTop (nhds 0) := by
            have h0 := (Real.continuous_sqrt.tendsto 0).comp ht_tend; rwa [Real.sqrt_zero] at h0
          have hb : Filter.Tendsto (fun j => Real.sqrt (C_glob * (M ^ 2 * (t j) ^ d + t j))) Filter.atTop (nhds 0) := by
            have h0 := (Real.continuous_sqrt.tendsto 0).comp herr_tend; rwa [Real.sqrt_zero] at h0
          simpa using (ha.const_mul C2).mul hb
        simpa using h1.add h2
      simpa using hdiff_zero.add hw0_pair
    have hweak_g : Filter.Tendsto (fun j => inner ℝ (w j (s_seq j)) g) Filter.atTop (nhds (‖g‖ ^ 2)) := by
      have : SolenoidalSubmodule.HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace (K := SolenoidalSubmodule)
      let PH : L2Field →L[ℝ] EnergySpace := SolenoidalSubmodule.orthogonalProjectionOnto
      let gens : Set EnergySpace := { φ : EnergySpace | ∃ η : Space3 → Space3, ∃ hη : IsSmoothCompactSolenoidal η,
        φ = PH ((hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2).toLp η) }
      let S : Submodule ℝ EnergySpace := Submodule.span ℝ gens
      have hpair_PH : ∀ (u : EnergySpace) (η : Space3 → Space3) (hη : IsSmoothCompactSolenoidal η),
          inner ℝ u (PH ((hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2 : MemLp η 2 volume).toLp η)) =
            ∫ x : Space3, inner ℝ (u.1 x) (η x) := by
        intro u η hη
        have hmem : MemLp η 2 volume := hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2
        have h1 : inner ℝ u (PH (hmem.toLp η)) = inner ℝ u.1 (hmem.toLp η) :=
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := SolenoidalSubmodule) u (hmem.toLp η)
        rw [h1, L2.inner_def]
        exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
      have horth_bot : Sᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro u hu
        apply hf.solenoidal_tests_separate u; intro η hη
        rw [← hpair_PH u η hη, real_inner_comm]
        exact hu _ (Submodule.subset_span ⟨η, hη, rfl⟩)
      have hdense : S.topologicalClosure = ⊤ := by
        have h1 : (S.topologicalClosure)ᗮ = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro u hu
          have huS : u ∈ Sᗮ := fun x hx => hu x (Submodule.le_topologicalClosure S hx)
          rwa [horth_bot] at huS
        have : (S.topologicalClosure).HasOrthogonalProjection :=
          Submodule.HasOrthogonalProjection.ofCompleteSpace (K := S.topologicalClosure)
        have h2 := Submodule.orthogonal_orthogonal (K := S.topologicalClosure)
        rw [h1] at h2
        rw [← h2, Submodule.eq_top_iff']
        intro u v hv
        rw [(Submodule.mem_bot ℝ).mp hv, inner_zero_left]
      have hS_tend : ∀ φ ∈ S, Filter.Tendsto (fun j => inner ℝ (w j (s_seq j)) φ) Filter.atTop (nhds (inner ℝ g φ)) := by
        intro φ hφ
        refine Submodule.span_induction (p := fun φ _ => Filter.Tendsto (fun j => inner ℝ (w j (s_seq j)) φ) Filter.atTop (nhds (inner ℝ g φ)))
          ?_ ?_ ?_ ?_ hφ
        · rintro _ ⟨η, hη, rfl⟩; simp_rw [hpair_PH _ η hη]; exact hsol_tend η hη
        · simp
        · intro x y _ _ hx hy; simp_rw [inner_add_right]; exact hx.add hy
        · intro r x _ hx; simp_rw [real_inner_smul_right]; exact hx.const_mul r
      rw [Metric.tendsto_nhds]; intro δ hδ
      have hg_cl : g ∈ closure (S : Set EnergySpace) := by
        have : g ∈ (S.topologicalClosure : Set EnergySpace) := by rw [hdense]; trivial
        exact this
      let r0 : ℝ := δ / (3 * (Bw + ‖g‖ + 1))
      have hr0 : 0 < r0 := by positivity [norm_nonneg g]
      rcases Metric.mem_closure_iff.mp hg_cl r0 hr0 with ⟨φ, hφ_S, hφ_dist⟩
      rw [dist_eq_norm] at hφ_dist
      filter_upwards [Metric.tendsto_nhds.mp (hS_tend φ hφ_S) (δ / 3) (by positivity)] with j hj
      rw [Real.dist_eq] at hj ⊢
      have h1 : |inner ℝ (w j (s_seq j)) (g - φ)| ≤ Bw * r0 :=
        le_trans (abs_real_inner_le_norm _ _) (mul_le_mul (hw_unif j (s_seq j) (hs_mem j)) hφ_dist.le (norm_nonneg _) hBw_pos.le)
      have h2 : |inner ℝ g (g - φ)| ≤ ‖g‖ * r0 :=
        le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left hφ_dist.le (norm_nonneg _))
      have hsplit : inner ℝ (w j (s_seq j)) g - ‖g‖ ^ 2 =
          inner ℝ (w j (s_seq j)) (g - φ) + (inner ℝ (w j (s_seq j)) φ - inner ℝ g φ) - inner ℝ g (g - φ) := by
        rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]; ring
      rw [hsplit]
      have htri : |inner ℝ (w j (s_seq j)) (g - φ) + (inner ℝ (w j (s_seq j)) φ - inner ℝ g φ) - inner ℝ g (g - φ)| ≤
          |inner ℝ (w j (s_seq j)) (g - φ)| + |inner ℝ (w j (s_seq j)) φ - inner ℝ g φ| + |inner ℝ g (g - φ)| := by
        linarith [abs_sub (inner ℝ (w j (s_seq j)) (g - φ) + (inner ℝ (w j (s_seq j)) φ - inner ℝ g φ)) (inner ℝ g (g - φ)),
          abs_add_le (inner ℝ (w j (s_seq j)) (g - φ)) (inner ℝ (w j (s_seq j)) φ - inner ℝ g φ)]
      have h3 : Bw * r0 + ‖g‖ * r0 < δ / 3 := by
        dsimp [r0]
        calc Bw * (δ / (3 * (Bw + ‖g‖ + 1))) + ‖g‖ * (δ / (3 * (Bw + ‖g‖ + 1)))
            = (Bw + ‖g‖) / (Bw + ‖g‖ + 1) * (δ / 3) := by
                have hpos : Bw + ‖g‖ + 1 ≠ 0 := by positivity [norm_nonneg g]
                field_simp
          _ < 1 * (δ / 3) := mul_lt_mul_of_pos_right (by rw [div_lt_one (by positivity [norm_nonneg g])]; linarith) (by positivity)
          _ = δ / 3 := one_mul _
      linarith
    have hsq_tend : Filter.Tendsto (fun j => ‖w j (s_seq j) - g‖ ^ 2) Filter.atTop (nhds 0) := by
      have hle : ∀ j, ‖w j (s_seq j) - g‖ ^ 2 ≤
          ‖w0 j‖ ^ 2 + C_glob * (M ^ 2 * (t j) ^ d + t j) - 2 * inner ℝ (w j (s_seq j)) g + ‖g‖ ^ 2 := by
        intro j
        rw [norm_sub_sq_real]
        have h1 := (hglob_j j (s_seq j) (hs_mem j)).2.2
        have hgrad_nn : 0 ≤ ∫ s in Set.Ioo (ε j) (s_seq j), ∫ x : Space3, gradNormSq (gradW j) s x :=
          integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsd_le : (s_seq j) ^ d ≤ (t j) ^ d :=
          Real.rpow_le_rpow (lt_of_lt_of_le (hparams j).1 (hs_mem j).1).le (hs_mem j).2 hd_pos.le
        have h3 : M ^ 2 * (s_seq j) ^ d + s_seq j ≤ M ^ 2 * (t j) ^ d + t j := by nlinarith [sq_nonneg M, (hs_mem j).2]
        nlinarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun j => ‖w0 j‖ ^ 2 + C_glob * (M ^ 2 * (t j) ^ d + t j) - 2 * inner ℝ (w j (s_seq j)) g + ‖g‖ ^ 2)
        ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hle)
      have h0 : Filter.Tendsto (fun j => ‖w0 j‖ ^ 2 + C_glob * (M ^ 2 * (t j) ^ d + t j) -
          2 * inner ℝ (w j (s_seq j)) g + ‖g‖ ^ 2) Filter.atTop
          (nhds (‖g‖ ^ 2 + 0 - 2 * ‖g‖ ^ 2 + ‖g‖ ^ 2)) :=
        (((hw0_tend.norm.pow 2).add herr_tend).sub (hweak_g.const_mul 2)).add tendsto_const_nhds
      rwa [show ‖g‖ ^ 2 + 0 - 2 * ‖g‖ ^ 2 + ‖g‖ ^ 2 = 0 by ring] at h0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrt : Filter.Tendsto (fun j => Real.sqrt (‖w j (s_seq j) - g‖ ^ 2)) Filter.atTop (nhds 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq_tend; rwa [Real.sqrt_zero] at h0
    exact hrt.congr fun j => Real.sqrt_sq (norm_nonneg _)
  refine ⟨hstrong, ?_⟩
  have hwt_tend : Filter.Tendsto (fun j => w j (t j)) Filter.atTop (nhds g) :=
    hstrong t fun j => Set.right_mem_Icc.mpr (hparams j).2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun j => ‖w0 j‖ ^ 2 - ‖w j (t j)‖ ^ 2 + C_glob * (M ^ 2 * (t j) ^ d + t j))
    ?_ (Filter.Eventually.of_forall fun j =>
      integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun j => by
      have h1 := (hglob_j j (t j) (Set.right_mem_Icc.mpr (hparams j).2.1)).2.2
      linarith)
  have h0 := ((hw0_tend.norm.pow 2).sub (hwt_tend.norm.pow 2)).add herr_tend
  simpa using h0

end NavierStokesPrevalence
