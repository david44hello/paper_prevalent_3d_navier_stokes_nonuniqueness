-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31
public import NavierStokesPrevalence.Proofs.Section3Lemma31Full
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalAndDeriv
public import NavierStokesPrevalence.Proofs.Section4PartBDeriv
public import NavierStokesPrevalence.Proofs.Section4PartBFormula
public import NavierStokesPrevalence.Proofs.Section4PartBEqui
public import NavierStokesPrevalence.Proofs.Section4PartBPress
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Part (b): Proof of Second Conjunct of Lemma 4.1 (`lemma_4_1_partB_proof`) -/

namespace Section4PartB

set_option maxHeartbeats 400000 in
/-- Smooth compactly supported duality on a ball `B_R(0)`:
if `u ∈ L²(B_R)` satisfies `|∫ ⟨u, η⟩| ≤ C * ‖η‖_{L²}` for all `η ∈ C_c^∞(B_R)`,
then `∫_{B_R} ‖u‖² ≤ C²`. -/
lemma ball_L2_le_of_smooth_compact_pairing {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {u : Space3 → Space3} (hu : MemLp u 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hpair : ∀ η : Space3 → Space3, IsSmoothCompactVec η → tsupport η ⊆ Metric.ball (0 : Space3) R →
      |∫ y : Space3, inner ℝ (u y) (η y)| ≤ C * Real.sqrt (∫ y : Space3, ‖η y‖ ^ 2)) :
    ∫ y in Metric.ball (0 : Space3) R, ‖u y‖ ^ 2 ≤ C ^ 2 := by
  let u_cut : Space3 → Space3 := (Metric.ball (0 : Space3) R).indicator u
  have hu_cut_mem : MemLp u_cut 2 volume := by
    have hmeas : AEStronglyMeasurable u_cut volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hu.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hint : Integrable ((Metric.ball (0 : Space3) R).indicator (fun y => ‖u y‖ ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr hu.norm.integrable_sq
    refine hint.congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hmem : y ∈ Metric.ball (0 : Space3) R <;> simp [u_cut, hmem]
  let uL2 : L2Field := hu_cut_mem.toLp u_cut
  have huL2_sq : ‖uL2‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, ‖u y‖ ^ 2 := by
    rw [← LaneA.integral_norm_sq_eq_norm_sq]
    have h1 : (fun y : Space3 => ‖(uL2 : Space3 → Space3) y‖ ^ 2) =ᵐ[volume]
        (Metric.ball (0 : Space3) R).indicator (fun y => ‖u y‖ ^ 2) := by
      filter_upwards [hu_cut_mem.coeFn_toLp] with y hy
      rw [hy]; by_cases hmem : y ∈ Metric.ball (0 : Space3) R <;> simp [u_cut, hmem]
    rw [integral_congr_ae h1, integral_indicator measurableSet_ball]
  rw [← huL2_sq]
  suffices hnorm : ‖uL2‖ ≤ C by exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  by_contra hgt
  push Not at hgt
  let ε0 : ℝ := (‖uL2‖ - C) / 4
  have hε0 : 0 < ε0 := by dsimp [ε0]; linarith
  -- Choose `r' ∈ (0, R)` so that the tail `∫_{B_R \ B_{r'}} ‖u‖² < ε0²`
  have htail_lim : Filter.Tendsto (fun n : ℕ =>
      ∫ y in Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2))), ‖u y‖ ^ 2)
      Filter.atTop (nhds (∫ y in Metric.ball (0 : Space3) R, ‖u y‖ ^ 2)) := by
    have hu_sq_int : Integrable (fun y : Space3 => ‖u_cut y‖ ^ 2) volume := hu_cut_mem.norm.integrable_sq
    have hconv : Filter.Tendsto (fun n : ℕ =>
        ∫ y : Space3, (Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2)))).indicator (fun z => ‖u_cut z‖ ^ 2) y)
        Filter.atTop (nhds (∫ y : Space3, ‖u_cut y‖ ^ 2)) := by
      let Bn : ℕ → Set Space3 := fun n => Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2)))
      have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable ((Bn n).indicator (fun z => ‖u_cut z‖ ^ 2)) volume := fun n =>
        hu_sq_int.aestronglyMeasurable.indicator measurableSet_ball
      have hdom_n : ∀ n : ℕ, ∀ᵐ y : Space3, ‖(Bn n).indicator (fun z => ‖u_cut z‖ ^ 2) y‖ ≤ ‖u_cut y‖ ^ 2 := fun n =>
        Filter.Eventually.of_forall fun y => by
          by_cases hmem : y ∈ Bn n
          · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact sq_nonneg _
      have hlim_pt : ∀ᵐ y : Space3, Filter.Tendsto (fun n : ℕ => (Bn n).indicator (fun z => ‖u_cut z‖ ^ 2) y)
          Filter.atTop (nhds (‖u_cut y‖ ^ 2)) := Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ Metric.ball (0 : Space3) R
        · have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
          obtain ⟨N, hN⟩ := exists_nat_gt (R / (R - ‖y‖))
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hmem_n : y ∈ Bn n := by
            dsimp [Bn]; rw [Metric.mem_ball, dist_zero_right]
            have hpos : 0 < R - ‖y‖ := by linarith
            have h1 : R / (R - ‖y‖) < (n : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 2))
            rw [div_lt_iff₀ hpos] at h1
            have hden : 0 < (n : ℝ) + 2 := by positivity
            have h2 : R / ((n : ℝ) + 2) < R - ‖y‖ := (div_lt_iff₀ hden).mpr (by linarith)
            rw [mul_sub, mul_one, mul_one_div]; linarith
          rw [Set.indicator_of_mem hmem_n]
        · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          have hnot_n : y ∉ Bn n := fun hm =>
            hy (Metric.ball_subset_ball (by
              have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
              nlinarith) hm)
          rw [Set.indicator_of_notMem hnot_n]
          simp [u_cut, Set.indicator_of_notMem hy]
      exact tendsto_integral_of_dominated_convergence (fun y => ‖u_cut y‖ ^ 2) hmeas_n hu_sq_int hdom_n hlim_pt
    have hrew_n : ∀ n : ℕ, ∫ y : Space3, (Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2)))).indicator
        (fun z => ‖u_cut z‖ ^ 2) y = ∫ y in Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2))), ‖u y‖ ^ 2 := by
      intro n; rw [integral_indicator measurableSet_ball]
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hsub : y ∈ Metric.ball (0 : Space3) R :=
        Metric.ball_subset_ball (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith) hy
      simp [u_cut, Set.indicator_of_mem hsub]
    have hrew_lim : ∫ y : Space3, ‖u_cut y‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, ‖u y‖ ^ 2 := by
      have h1 : (fun y : Space3 => ‖u_cut y‖ ^ 2) = (Metric.ball (0 : Space3) R).indicator (fun y => ‖u y‖ ^ 2) := by
        funext y; by_cases hy : y ∈ Metric.ball (0 : Space3) R <;> simp [u_cut, hy]
      rw [h1, integral_indicator measurableSet_ball]
    simpa only [hrew_n, hrew_lim] using hconv
  rcases Metric.tendsto_atTop.mp htail_lim (ε0 ^ 2) (sq_pos_of_pos hε0) with ⟨N0, hN0⟩
  let r' : ℝ := R * (1 - 1 / ((N0 : ℝ) + 2))
  have hr'_pos : 0 < r' := by
    dsimp [r']; have h1 : 1 / ((N0 : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) N0])
    nlinarith
  have hr'_lt : r' < R := by
    calc r' = R - R * (1 / ((N0 : ℝ) + 2)) := by dsimp [r']; ring
      _ < R := sub_lt_self R (mul_pos hR (by positivity))
  have htail_lt : ∫ y in Metric.ball (0 : Space3) R \ Metric.ball (0 : Space3) r', ‖u y‖ ^ 2 < ε0 ^ 2 := by
    have h1 := hN0 N0 le_rfl; rw [Real.dist_eq, abs_lt] at h1
    have hsplit := setIntegral_union (s := Metric.ball (0 : Space3) r')
      (t := Metric.ball (0 : Space3) R \ Metric.ball (0 : Space3) r')
      disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
      (hu.norm.integrable_sq.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hr'_lt.le) le_rfl))
      (hu.norm.integrable_sq.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl))
    have hunion : Metric.ball (0 : Space3) r' ∪ (Metric.ball (0 : Space3) R \ Metric.ball (0 : Space3) r') =
        Metric.ball (0 : Space3) R := Set.union_sdiff_cancel (Metric.ball_subset_ball hr'_lt.le)
    rw [hunion] at hsplit; linarith [h1.1]
  -- Smooth approximation of `u_cut` within `ε0` in `L²(ℝ³)`, then multiply by 1D radial `ContDiffBump` supported in `B_R`!
  obtain ⟨g, hg_supp, hg_cd, hg_err⟩ := hu_cut_mem.exist_eLpNorm_sub_le (by norm_num) one_le_two hε0
  let b1 : ContDiffBump (0 : ℝ) := ⟨r' ^ 2, ((r' + R) / 2) ^ 2, sq_pos_of_pos hr'_pos, by nlinarith⟩
  let bump : Space3 → ℝ := fun y => b1 (‖y‖ ^ 2)
  have hbump_cd : ContDiff ℝ ∞ bump := by
    have hnsq : ContDiff ℝ ∞ (fun y : Space3 => ‖y‖ ^ 2) := by
      have heq : (fun y : Space3 => ‖y‖ ^ 2) = fun y => inner ℝ y y := by
        funext y; exact (real_inner_self_eq_norm_sq y).symm
      rw [heq]; exact contDiff_id.inner ℝ contDiff_id
    exact b1.contDiff.comp hnsq
  have hbump_nn : ∀ y : Space3, 0 ≤ bump y := fun y => b1.nonneg' (‖y‖ ^ 2)
  have hbump_le1 : ∀ y : Space3, bump y ≤ 1 := fun y => b1.le_one
  have hbump_one : ∀ y ∈ Metric.ball (0 : Space3) r', bump y = 1 := fun y hy => by
    apply b1.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    have hlt : ‖y‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hy
    exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
  have hbump_zero : ∀ y ∉ Metric.closedBall (0 : Space3) ((r' + R) / 2), bump y = 0 := fun y hy => by
    dsimp [bump]
    apply image_eq_zero_of_notMem_tsupport
    rw [b1.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), not_le]
    have hgt : (r' + R) / 2 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact pow_lt_pow_left₀ hgt (by linarith) (by norm_num)
  let η : Space3 → Space3 := fun y => bump y • g y
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun y hy =>
      subset_tsupport g fun h0 => hy (by simp [η, h0])
  have hη_sc : IsSmoothCompactVec η := ⟨hbump_cd.smul hg_cd, hη_supp⟩
  have hη_tsupp : tsupport η ⊆ Metric.ball (0 : Space3) R := by
    have h1 : Function.support η ⊆ Metric.closedBall (0 : Space3) ((r' + R) / 2) := by
      intro y hy
      by_contra hnot
      have hb0 : bump y = 0 := hbump_zero y hnot
      apply hy; simp [η, hb0]
    exact (closure_minimal h1 Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith))
  have hη_mem : MemLp η 2 volume := hη_sc.1.continuous.memLp_of_hasCompactSupport hη_sc.2
  let ηL2 : L2Field := hη_mem.toLp η
  -- Bound `‖uL2 - ηL2‖ ≤ 2 * ε0`
  have hdist_le : ‖uL2 - ηL2‖ ≤ 2 * ε0 := by
    have hbg_mem : MemLp (fun y : Space3 => bump y • u_cut y) 2 volume :=
      hu_cut_mem.norm.mono' (hbump_cd.continuous.aestronglyMeasurable.smul hu_cut_mem.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_smul, Real.norm_of_nonneg (hbump_nn y)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hbump_le1 y))
    let buL2 : L2Field := hbg_mem.toLp (fun y => bump y • u_cut y)
    have htri : ‖uL2 - ηL2‖ ≤ ‖uL2 - buL2‖ + ‖buL2 - ηL2‖ := by
      simpa using norm_add_le (uL2 - buL2) (buL2 - ηL2)
    have hpart1 : ‖uL2 - buL2‖ ≤ ε0 := by
      have hsq : ‖uL2 - buL2‖ ^ 2 ≤ ε0 ^ 2 := by
        rw [← LaneA.integral_norm_sq_eq_norm_sq]
        have hcongr : (fun y : Space3 => ‖((uL2 - buL2 : L2Field) : Space3 → Space3) y‖ ^ 2) =ᵐ[volume]
            fun y => (1 - bump y) ^ 2 * ‖u_cut y‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub uL2 buL2, hu_cut_mem.coeFn_toLp, hbg_mem.coeFn_toLp] with y hy1 hy2 hy3
          have : ((uL2 - buL2 : L2Field) : Space3 → Space3) y = uL2 y - buL2 y := hy1
          have hsub_u : u_cut y - bump y • u_cut y = (1 - bump y) • u_cut y := by rw [sub_smul, one_smul]
          rw [this, hy2, hy3, hsub_u, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr (hbump_le1 y)), mul_pow]
        rw [integral_congr_ae hcongr,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : Space3) R \ Metric.ball (0 : Space3) r') fun y hy => by
            by_cases hR' : y ∈ Metric.ball (0 : Space3) R
            · have hr' : y ∈ Metric.ball (0 : Space3) r' := by by_contra hnot; exact hy ⟨hR', hnot⟩
              rw [hbump_one y hr']; simp
            · simp [u_cut, Set.indicator_of_notMem hR']]
        have hle : ∫ y in Metric.ball (0 : Space3) R \ Metric.ball (0 : Space3) r', (1 - bump y) ^ 2 * ‖u_cut y‖ ^ 2 ≤
            ∫ y in Metric.ball (0 : Space3) R \ Metric.ball (0 : Space3) r', ‖u y‖ ^ 2 :=
          setIntegral_mono_on
            (((hu_cut_mem.sub hbg_mem).norm.integrable_sq).congr (Filter.Eventually.of_forall fun y => by
              change ‖u_cut y - bump y • u_cut y‖ ^ 2 = (1 - bump y) ^ 2 * ‖u_cut y‖ ^ 2
              have hsub_u : u_cut y - bump y • u_cut y = (1 - bump y) • u_cut y := by rw [sub_smul, one_smul]
              rw [hsub_u, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hbump_le1 y)), mul_pow])).integrableOn
            (hu.norm.integrable_sq.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl))
            (measurableSet_ball.diff measurableSet_ball) fun y hy => by
              have hb0 : 0 ≤ 1 - bump y := sub_nonneg.mpr (hbump_le1 y)
              have hb1 : 1 - bump y ≤ 1 := by linarith [hbump_nn y]
              have hsq1 : (1 - bump y) ^ 2 ≤ 1 := by nlinarith
              dsimp only [u_cut]; rw [Set.indicator_of_mem hy.1]
              exact mul_le_of_le_one_left (sq_nonneg _) hsq1
        exact hle.trans htail_lt.le
      nlinarith [norm_nonneg (uL2 - buL2), sq_nonneg (‖uL2 - buL2‖ - ε0)]
    have hpart2 : ‖buL2 - ηL2‖ ≤ ε0 := by
      have hdiff_le : eLpNorm ((fun y => bump y • u_cut y) - η) 2 volume ≤ eLpNorm (u_cut - g) 2 volume :=
        eLpNorm_mono (hbg_mem.sub hη_mem).aestronglyMeasurable fun y => by
          change ‖bump y • u_cut y - bump y • g y‖ ≤ ‖u_cut y - g y‖
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hbump_nn y)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hbump_le1 y)
      have hnorm_eq : ENNReal.ofReal ‖buL2 - ηL2‖ = eLpNorm ((fun y => bump y • u_cut y) - η) 2 volume := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub buL2 ηL2, hbg_mem.coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2 hy3
        change ((buL2 - ηL2 : L2Field) : Space3 → Space3) y = bump y • u_cut y - η y
        have h1 : ((buL2 - ηL2 : L2Field) : Space3 → Space3) y = buL2 y - ηL2 y := hy1
        rw [h1, hy2, hy3]
      have htot : ENNReal.ofReal ‖buL2 - ηL2‖ ≤ ENNReal.ofReal ε0 := by
        rw [hnorm_eq]; exact hdiff_le.trans hg_err
      exact (ENNReal.ofReal_le_ofReal_iff hε0.le).mp htot
    linarith
  -- Apply `hpair η` to contradict `‖uL2‖ > C`!
  have hinner_eq : inner ℝ uL2 ηL2 = ∫ y : Space3, inner ℝ (u y) (η y) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_cut_mem.coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2]
    by_cases hy : y ∈ Metric.ball (0 : Space3) R
    · simp [u_cut, Set.indicator_of_mem hy]
    · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hη_tsupp hm)
      simp [hη0]
  have hη_norm_eq : ‖ηL2‖ = Real.sqrt (∫ y : Space3, ‖η y‖ ^ 2) := by
    have hsq : ‖ηL2‖ ^ 2 = ∫ y : Space3, ‖η y‖ ^ 2 := by
      rw [← LaneA.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hη_mem.coeFn_toLp] with y hy; rw [hy]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hpair_bd : |inner ℝ uL2 ηL2| ≤ C * ‖ηL2‖ := by
    rw [hinner_eq, hη_norm_eq]; exact hpair η hη_sc hη_tsupp
  have hη_le : ‖ηL2‖ ≤ ‖uL2‖ + 2 * ε0 := by
    have h1 : ‖ηL2‖ ≤ ‖ηL2 - uL2‖ + ‖uL2‖ := by simpa using norm_add_le (ηL2 - uL2) uL2
    rw [norm_sub_rev] at h1; linarith
  have hsq_u : ‖uL2‖ ^ 2 ≤ C * (‖uL2‖ + 2 * ε0) + ‖uL2‖ * (2 * ε0) := by
    have h1 : ‖uL2‖ ^ 2 = inner ℝ uL2 ηL2 + inner ℝ uL2 (uL2 - ηL2) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right]; ring
    have h2 : inner ℝ uL2 ηL2 ≤ C * (‖uL2‖ + 2 * ε0) :=
      (le_abs_self _).trans (hpair_bd.trans (mul_le_mul_of_nonneg_left hη_le hC))
    have h3 : inner ℝ uL2 (uL2 - ηL2) ≤ ‖uL2‖ * (2 * ε0) :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdist_le (norm_nonneg _)))
    linarith
  have hsq_pos : 0 < (‖uL2‖ - C) ^ 2 := sq_pos_of_pos (sub_pos.mpr hgt)
  have hrew : (‖uL2‖ - C) ^ 2 = 2 * (‖uL2‖ ^ 2 - (C * (‖uL2‖ + 2 * ε0) + ‖uL2‖ * (2 * ε0))) := by
    dsimp [ε0]; ring
  linarith

/-- Extract a strictly monotone subsequence from a frequently holding predicate on `ℕ`. -/
private lemma exists_strictMono_of_frequently {P : ℕ → Prop} (hfreq : ∀ N : ℕ, ∃ j ≥ N, P j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, P (φ j) := by
  choose next hnext_ge hnext_P using hfreq
  let go : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  refine ⟨go, strictMono_nat_of_lt_succ fun n => Nat.lt_of_succ_le (hnext_ge (go n + 1)), fun n => ?_⟩
  cases n with
  | zero => exact hnext_P 0
  | succ m => exact hnext_P (go m + 1)

end Section4PartB

set_option maxHeartbeats 2000000 in
/-- Exact second conjunct of Lemma 4.1 (`Paper/Statements.lean`):
along any bootstrap-bounded sequence with fixed `M > 0` and `t_j ↓ 0`, a common subsequence gives
an existing time derivative `d_j` on `[ε_j, 1]` (including the right derivative at `t_j = ε_j`)
such that `P Y_j(t_j) → v` and `t_j d_j → (L - a I) v` for some `v ∈ F`. -/
theorem lemma_4_1_partB_proof
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    (ns : MollifiedNSFacts)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) :
    ∀ (M : ℝ), 0 < M →
      ∀ (b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℕ → ℝ) (f : ℕ → Fin m → sp.F)
        (w0 : ℕ → EnergySpace) (w : ℕ → ℝ → EnergySpace)
        (gradW : ℕ → ℝ → Space3 → Fin 3 → Space3) (p : ℕ → ℝ → Space3 → ℝ)
        (i : Fin m),
        (∀ j, 0 < ε j ∧ ε j ≤ t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j)) →
        Filter.Tendsto t Filter.atTop (nhds 0) →
        (∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2) →
        (∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
          mollify ker (ε j) g.1 x +
            ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))) →
        (∀ j, IsRegularizedSolution ker (multiApproxProfile c θ cfg (b j))
          (multiDefectTensor c θ cfg (b j)) (w0 j) (ε j) (h j) (w j) (gradW j) (p j)) →
        (∀ j, ∀ k : Fin m, ∀ q ∈ Set.Icc (ε j) (t j),
          supCenteredEnergy (w j) (gradW j) (cfg.centers k) a (ε j) q ≤ M ^ 2 ∧
          sp.lyapNorm (rescaledProjCoord sp (w j) (cfg.centers k) q) ≤ 1) →
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧
          ∃ (v : sp.F) (d_seq : ℕ → sp.F),
            (∀ j : ℕ, HasDerivWithinAt
              (fun q => rescaledProjCoord sp (w (φ j)) (cfg.centers i) q)
              (d_seq j) (Set.Icc (ε (φ j)) 1) (t (φ j))) ∧
            Filter.Tendsto
              (fun j => rescaledProjCoord sp (w (φ j)) (cfg.centers i) (t (φ j)))
              Filter.atTop (nhds v) ∧
            Filter.Tendsto
              (fun j => t (φ j) • d_seq j)
              Filter.atTop (nhds (sp.A v)) := by
  intro M hM b ε h t f w0 w gradW p i ht_pos ht_zero hf_bd hw0_ae hreg hboot
  have ha_pos : 0 < a := lt_trans (by linarith [c.lam_bounds.1]) ha1
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  -- Step 1: Tail shift so `t (φ0 j) < 1 / 2` (in particular `ε (φ0 j) < 1`)
  rcases Metric.tendsto_atTop.mp ht_zero (1 / 2) (by norm_num) with ⟨N0, hN0⟩
  let φ0 : ℕ → ℕ := fun j => j + N0
  have hφ0_mono : StrictMono φ0 := fun _ _ hlt => Nat.add_lt_add_right hlt N0
  have ht0_lt : ∀ j, t (φ0 j) < 1 / 2 := fun j => by
    have h1 := hN0 (φ0 j) (Nat.le_add_left N0 j)
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le (ht_pos _).1 (ht_pos _).2.1)] at h1
    exact h1
  -- Step 2: Compactness in `σ_j = ε / t ∈ [0, 1]` and `f : Fin m → sp.F`
  rcases lyapNorm_equiv sp with ⟨c1, _, hc1, _, hlyap_eq⟩
  have hcomp_set : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin m → sp.F) (2 / c1)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 (2 / c1))
  have hpair_mem : ∀ j, (ε (φ0 j) / t (φ0 j), f (φ0 j)) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin m → sp.F) (2 / c1) := by
    intro j
    have hεj : 0 < ε (φ0 j) := (ht_pos _).1
    have htj : 0 < t (φ0 j) := lt_of_lt_of_le hεj (ht_pos _).2.1
    refine ⟨⟨div_nonneg hεj.le htj.le, (div_le_one htj).mpr (ht_pos _).2.1⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have h1 := (hlyap_eq (f (φ0 j) k)).1
    have h2 := hf_bd (φ0 j) k
    rw [le_div_iff₀ hc1]; linarith
  obtain ⟨⟨σ, f_lim⟩, hlim_mem, φ1, hφ1_mono, hpair_lim⟩ :=
    hcomp_set.tendsto_subseq hpair_mem
  have hσ0 : 0 ≤ σ := hlim_mem.1.1
  have hσ1 : σ ≤ 1 := hlim_mem.1.2
  let ψ1 : ℕ → ℕ := φ0 ∘ φ1
  have hψ1_mono : StrictMono ψ1 := hφ0_mono.comp hφ1_mono
  have hσ_lim : Filter.Tendsto (fun j => ε (ψ1 j) / t (ψ1 j)) Filter.atTop (nhds σ) :=
    continuous_fst.continuousAt.tendsto.comp hpair_lim
  have hf_lim : ∀ k : Fin m, Filter.Tendsto (fun j => f (ψ1 j) k) Filter.atTop (nhds (f_lim k)) := fun k =>
    (continuous_apply k).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hpair_lim)
  have ht1_zero : Filter.Tendsto (fun j => t (ψ1 j)) Filter.atTop (nhds 0) :=
    ht_zero.comp hψ1_mono.tendsto_atTop
  -- Step 3: Branch split on whether `ε (ψ1 j) = t (ψ1 j)` holds infinitely often!
  by_cases hfreq : ∀ N : ℕ, ∃ j ≥ N, ε (ψ1 j) = t (ψ1 j)
  · -- Branch A: Infinitely many `j` have `ε = t` -> direct initial-value limit!
    obtain ⟨φ2, hφ2_mono, hε_eq_t⟩ := Section4PartB.exists_strictMono_of_frequently hfreq
    let φ : ℕ → ℕ := ψ1 ∘ φ2
    have hφ_mono : StrictMono φ := hψ1_mono.comp hφ2_mono
    have hσ_one : Filter.Tendsto (fun j => ε (φ j) / t (φ j)) Filter.atTop (nhds 1) := by
      have hconst : (fun j => ε (φ j) / t (φ j)) = fun _ => (1 : ℝ) := by
        funext j; rw [show ε (φ j) = t (φ j) from hε_eq_t j,
          div_self (lt_of_lt_of_le (ht_pos (φ j)).1 (ht_pos (φ j)).2.1).ne']
      rw [hconst]; exact tendsto_const_nhds
    have hinit_lim := Section4PartB.rescaled_initial_weak_limit ha1 ha2 sp ker cfg g hg i
      (fun j => ε (φ j)) (fun j => t (φ j)) (fun j => f (φ j)) (fun j => w0 (φ j)) f_lim 1 zero_le_one le_rfl
      (fun j => ⟨(ht_pos (φ j)).1, (ht_pos (φ j)).2.1, (ht_pos (φ j)).2.2.1⟩)
      (ht1_zero.comp hφ2_mono.tendsto_atTop) hσ_one
      (fun k => (hf_lim k).comp hφ2_mono.tendsto_atTop) (fun j => hw0_ae (φ j))
    have hweak : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ ((t (φ j)) ^ ((1 : ℝ) / 2 - a) •
            (w (φ j) (t (φ j))).1 (cfg.centers i + Real.sqrt (t (φ j)) • y)) (η y))
          Filter.atTop (nhds (∫ y : Space3, inner ℝ ((sp.embed (f_lim i)).1 y) (η y))) := by
      intro η hη
      have h1 := hinit_lim η hη
      simp only [one_ne_zero, ↓reduceIte, Real.one_rpow, Real.sqrt_one, inv_one, one_smul] at h1
      refine h1.congr fun j => ?_
      have htj : 0 < t (φ j) := lt_of_lt_of_le (ht_pos (φ j)).1 (ht_pos (φ j)).2.1
      have hw_eq : w (φ j) (t (φ j)) = w0 (φ j) := by
        change w (ψ1 (φ2 j)) (t (ψ1 (φ2 j))) = w0 (ψ1 (φ2 j))
        rw [← hε_eq_t j]; exact (hreg (ψ1 (φ2 j))).init_eq
      rw [hw_eq]
      congr 1; funext y; congr 2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htj.le]; congr 1; ring
    let d_seq : ℕ → sp.F := fun j =>
      Section4PartB.rescaledProjCoordDeriv sp ker (multiApproxProfile c θ cfg (b (φ j)))
        (multiDefectTensor c θ cfg (b (φ j))) (h (φ j)) (w (φ j)) (cfg.centers i) (t (φ j))
    have hderiv : ∀ j, HasDerivWithinAt (fun q => rescaledProjCoord sp (w (φ j)) (cfg.centers i) q)
        (d_seq j) (Set.Icc (ε (φ j)) 1) (t (φ j)) := fun j =>
      Section4PartB.rescaledProjCoord_hasDerivWithinAt sp θ ker cfg (b (φ j)) (ε (φ j)) (h (φ j))
        (ht_pos (φ j)).1 (lt_trans (lt_of_le_of_lt (ht_pos (φ j)).2.1 (ht0_lt (φ1 (φ2 j)))) (by norm_num))
        (ht_pos (φ j)).2.2.2.1 (hreg (φ j)) (cfg.centers i) (t (φ j))
        ⟨(ht_pos (φ j)).2.1, (ht_pos (φ j)).2.2.1⟩
    have htend := Section4PartB.tendsto_rescaledProjCoord_and_logDeriv ha1 ha2 sp θ ker cfg i M hM
      (fun j => b (φ j)) (fun j => ε (φ j)) (fun j => h (φ j)) (fun j => t (φ j))
      (fun j => w (φ j)) (fun j => gradW (φ j)) (fun j => ht_pos (φ j))
      (ht1_zero.comp hφ2_mono.tendsto_atTop) (fun j => (hreg (φ j)).continuous_H)
      (fun j => (hreg (φ j)).grad_memLp2)
      (fun j => (hboot (φ j) i (t (φ j)) ⟨(ht_pos (φ j)).2.1, le_rfl⟩).1) (f_lim i) hweak
    exact ⟨φ, hφ_mono, f_lim i, d_seq, hderiv, htend.1, htend.2⟩
  · -- Branch B: Eventually `ε < t`, so `0 < σ_j < 1` strictly!
    push Not at hfreq
    rcases hfreq with ⟨N1, hN1⟩
    let ψ2 : ℕ → ℕ := fun j => ψ1 (j + N1)
    have hψ2_mono : StrictMono ψ2 := hψ1_mono.comp fun _ _ hlt => Nat.add_lt_add_right hlt N1
    have hε_lt_t : ∀ j, ε (ψ2 j) < t (ψ2 j) := fun j =>
      lt_of_le_of_ne (ht_pos (ψ2 j)).2.1 (hN1 (j + N1) (Nat.le_add_left N1 j))
    have ht2_zero : Filter.Tendsto (fun j => t (ψ2 j)) Filter.atTop (nhds 0) :=
      ht1_zero.comp (tendsto_add_atTop_nat N1)
    have hσ2_lim : Filter.Tendsto (fun j => ε (ψ2 j) / t (ψ2 j)) Filter.atTop (nhds σ) :=
      hσ_lim.comp (tendsto_add_atTop_nat N1)
    have hf2_lim : ∀ k : Fin m, Filter.Tendsto (fun j => f (ψ2 j) k) Filter.atTop (nhds (f_lim k)) := fun k =>
      (hf_lim k).comp (tendsto_add_atTop_nat N1)
    -- Apply `rescaled_sol_properties` for each `j`!
    have hprops_j : ∀ j, ∃ (zH : ℝ → EnergySpace) (z_meas : ℝ → Space3 → Space3),
        ContinuousOn zH (Set.Icc (ε (ψ2 j) / t (ψ2 j)) 1) ∧
        AEStronglyMeasurable (fun sy : ℝ × Space3 => z_meas sy.1 sy.2)
          ((volume.restrict (Set.Ioo (ε (ψ2 j) / t (ψ2 j)) 1)).prod (volume : Measure Space3)) ∧
        (∀ s ∈ Set.Icc (ε (ψ2 j) / t (ψ2 j)) 1, z_meas s =ᵐ[volume]
          fun y => (Real.sqrt (t (ψ2 j))) ^ (1 - 2 * a) • (w (ψ2 j) (t (ψ2 j) * s)).1 (cfg.centers i + Real.sqrt (t (ψ2 j)) • y)) ∧
        (∀ s ∈ Set.Icc (ε (ψ2 j) / t (ψ2 j)) 1, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z_meas s) ∧
        (∀ k : Fin 3, MemLp (fun sy : ℝ × Space3 =>
            (Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a) • gradW (ψ2 j) (t (ψ2 j) * sy.1) (cfg.centers i + Real.sqrt (t (ψ2 j)) • sy.2) k) 2
          ((volume.restrict (Set.Ioo (ε (ψ2 j) / t (ψ2 j)) 1)).prod (volume : Measure Space3))) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioo (ε (ψ2 j) / t (ψ2 j)) 1)),
          ∀ k : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
            ∫ y : Space3, inner ℝ ((Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a) •
              gradW (ψ2 j) (t (ψ2 j) * s) (cfg.centers i + Real.sqrt (t (ψ2 j)) • y) k) (η y) =
              -(∫ y : Space3, inner ℝ (z_meas s y) (partialDerivVec k η y))) ∧
        (let F_res : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
            (t (ψ2 j)) ^ a * outerProd (z_meas s y) (mollify ker (h (ψ2 j) / Real.sqrt (t (ψ2 j))) (z_meas s) y) r0 k0
            + outerProd (z_meas s y) (Real.sqrt (t (ψ2 j)) • multiApproxProfile c θ cfg (b (ψ2 j)) (t (ψ2 j) * s)
                (cfg.centers i + Real.sqrt (t (ψ2 j)) • y)) r0 k0
            + outerProd (Real.sqrt (t (ψ2 j)) • multiApproxProfile c θ cfg (b (ψ2 j)) (t (ψ2 j) * s)
                (cfg.centers i + Real.sqrt (t (ψ2 j)) • y)) (z_meas s y) r0 k0
            + (t (ψ2 j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (ψ2 j)) (t (ψ2 j) * s)
                (cfg.centers i + Real.sqrt (t (ψ2 j)) • y) r0 k0;
          (∀ r0 k0 : Fin 3, MemLp (fun sy : ℝ × Space3 => F_res sy.1 sy.2 r0 k0) 2
            ((volume.restrict (Set.Ioo (ε (ψ2 j) / t (ψ2 j)) 1)).prod (volume : Measure Space3))) ∧
          MemLp (fun sy : ℝ × Space3 => (Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a) *
              p (ψ2 j) (t (ψ2 j) * sy.1) (cfg.centers i + Real.sqrt (t (ψ2 j)) • sy.2)) 2
            ((volume.restrict (Set.Ioo (ε (ψ2 j) / t (ψ2 j)) 1)).prod (volume : Measure Space3)) ∧
          (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
            tsupport η ⊆ Set.Ioo (ε (ψ2 j) / t (ψ2 j)) 1 ×ˢ (Set.univ : Set Space3) →
            ∫ s in Set.Ioo (ε (ψ2 j) / t (ψ2 j)) 1, ∫ y : Space3,
              (-inner ℝ (z_meas s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
               - ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η (s, u) r0) y
               - ((Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a) * p (ψ2 j) (t (ψ2 j) * s) (cfg.centers i + Real.sqrt (t (ψ2 j)) • y)) *
                   divVec (fun u => η (s, u)) y) = 0) ∧
          (∀ᵐ s ∂(volume.restrict (Set.Ioo (ε (ψ2 j) / t (ψ2 j)) 1)),
            (fun y => (Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a) * p (ψ2 j) (t (ψ2 j) * s) (cfg.centers i + Real.sqrt (t (ψ2 j)) • y)) =ᵐ[volume]
              ns.rieszPressure (F_res s))) := fun j =>
      Section4PartB.rescaled_sol_properties c hf ns ha1 ha2 θ ker cfg i (b (ψ2 j))
        (ht_pos (ψ2 j)).1 (hε_lt_t j) (ht_pos (ψ2 j)).2.2.1 (ht_pos (ψ2 j)).2.2.2.1 (ht_pos (ψ2 j)).2.2.2.2 hM
        (hreg (ψ2 j)) (hboot (ψ2 j) i (t (ψ2 j)) ⟨(ht_pos (ψ2 j)).2.1, le_rfl⟩).1
    choose zH_seq z_seq hzH_cont hz_asm hz_ae hzH_ae hg_mem hwg hF_props using hprops_j
    let σ_seq : ℕ → ℝ := fun j => ε (ψ2 j) / t (ψ2 j)
    let S_seq : ℕ → ℝ := fun _ => (1 : ℝ)
    let g_seq : ℕ → ℝ → Space3 → Fin 3 → Space3 := fun j s y k =>
      (Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a) • gradW (ψ2 j) (t (ψ2 j) * s) (cfg.centers i + Real.sqrt (t (ψ2 j)) • y) k
    -- Uniform ball bounds for `local_aubin_lions_compactness`
    have hz_ball_j : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) 1, ∀ R : ℝ, Real.sqrt s ≤ R → 0 < R →
        ∫ y in Metric.ball (0 : Space3) R, ‖z_seq j s y‖ ^ 2 ≤ (M * R ^ d) ^ 2 := by
      intro j s hs R hRs hR_pos
      have hεj : 0 < ε (ψ2 j) := (ht_pos (ψ2 j)).1
      have htj : 0 < t (ψ2 j) := lt_trans hεj (hε_lt_t j)
      have hrj : 0 < Real.sqrt (t (ψ2 j)) := Real.sqrt_pos.mpr htj
      have hts_ge : ε (ψ2 j) ≤ t (ψ2 j) * s := by
        have h1 := mul_le_mul_of_nonneg_left hs.1 htj.le
        rwa [mul_div_cancel₀ _ htj.ne'] at h1
      have hts_le : t (ψ2 j) * s ≤ t (ψ2 j) := by nlinarith [hs.2]
      have hts_pos : 0 < t (ψ2 j) * s := lt_of_lt_of_le hεj hts_ge
      have hE_q := (hboot (ψ2 j) i (t (ψ2 j) * s) ⟨hts_ge, hts_le⟩).1
      -- Extract `∫_{B_{R √t}(x_i)} ‖w(t s)‖² ≤ M² (R √t)^{2d}` from `supCenteredEnergy ... (t * s) ≤ M²`!
      have hres_q := Section4PartB.rescaled_ball_energy_le_of_supCenteredEnergy ha_pos hεj hts_ge
        (hts_le.trans (ht_pos (ψ2 j)).2.2.1) hM (hreg (ψ2 j)).continuous_H (hreg (ψ2 j)).grad_memLp2
        (cfg.centers i) hE_q
      have hRs_div : 1 ≤ R / Real.sqrt s := by
        have hsq_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr (lt_of_lt_of_le (div_pos hεj htj) hs.1)
        exact (one_le_div hsq_s).mpr hRs
      have h1 := hres_q.1 (t (ψ2 j) * s) ⟨hts_ge, le_rfl⟩ (R / Real.sqrt s) hRs_div
      have hcongr : ∫ y in Metric.ball (0 : Space3) R, ‖z_seq j s y‖ ^ 2 =
          ∫ y in Metric.ball (0 : Space3) R, ‖(Real.sqrt (t (ψ2 j))) ^ (1 - 2 * a) •
            (w (ψ2 j) (t (ψ2 j) * s)).1 (cfg.centers i + Real.sqrt (t (ψ2 j)) • y)‖ ^ 2 := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hz_ae j s hs] with y hy; rw [hy]
      rw [hcongr]
      have hsq_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr (lt_of_lt_of_le (div_pos hεj htj) hs.1)
      have hchg1 := Section4PartB.setIntegral_ball_comp_add_smul (cfg.centers i) hrj hR_pos
        (fun x : Space3 => ‖(w (ψ2 j) (t (ψ2 j) * s)).1 x‖ ^ 2)
      have hchg2 := Section4PartB.setIntegral_ball_comp_add_smul (cfg.centers i) (Real.sqrt_pos.mpr hts_pos)
        (div_pos hR_pos hsq_s) (fun x : Space3 => ‖(w (ψ2 j) (t (ψ2 j) * s)).1 x‖ ^ 2)
      have hnorm1 : (fun y : Space3 => ‖(Real.sqrt (t (ψ2 j))) ^ (1 - 2 * a) •
            (w (ψ2 j) (t (ψ2 j) * s)).1 (cfg.centers i + Real.sqrt (t (ψ2 j)) • y)‖ ^ 2) =
          fun y => ((Real.sqrt (t (ψ2 j))) ^ (1 - 2 * a)) ^ 2 *
            ‖(w (ψ2 j) (t (ψ2 j) * s)).1 (cfg.centers i + Real.sqrt (t (ψ2 j)) • y)‖ ^ 2 := by
        funext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hrj.le _), mul_pow]
      have hnorm2 : (fun y : Space3 => ‖(t (ψ2 j) * s) ^ ((1 : ℝ) / 2 - a) •
            (w (ψ2 j) (t (ψ2 j) * s)).1 (cfg.centers i + Real.sqrt (t (ψ2 j) * s) • y)‖ ^ 2) =
          fun y => ((t (ψ2 j) * s) ^ ((1 : ℝ) / 2 - a)) ^ 2 *
            ‖(w (ψ2 j) (t (ψ2 j) * s)).1 (cfg.centers i + Real.sqrt (t (ψ2 j) * s) • y)‖ ^ 2 := by
        funext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts_pos.le _), mul_pow]
      rw [hnorm1, integral_const_mul, hchg1, smul_eq_mul, ← mul_assoc]
      rw [hnorm2, integral_const_mul, hchg2, smul_eq_mul, ← mul_assoc] at h1
      have hrad_eq : Real.sqrt (t (ψ2 j) * s) * (R / Real.sqrt s) = Real.sqrt (t (ψ2 j)) * R := by
        rw [Real.sqrt_mul htj.le s]; field_simp [hsq_s.ne']
      rw [hrad_eq] at h1
      have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hεj htj) hs.1
      have hcoeff_rel : ((Real.sqrt (t (ψ2 j))) ^ (1 - 2 * a)) ^ 2 * (Real.sqrt (t (ψ2 j))) ^ (-(3 : ℝ)) =
          s ^ d * (((t (ψ2 j) * s) ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Real.sqrt (t (ψ2 j) * s)) ^ (-(3 : ℝ))) := by
        have hl : ((Real.sqrt (t (ψ2 j))) ^ (1 - 2 * a)) ^ 2 * (Real.sqrt (t (ψ2 j))) ^ (-(3 : ℝ)) =
            (t (ψ2 j)) ^ (-(1 : ℝ) / 2 - 2 * a) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hrj.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul htj.le, ← Real.rpow_mul htj.le, ← Real.rpow_add htj]
          congr 1; ring
        have hr : ((t (ψ2 j) * s) ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Real.sqrt (t (ψ2 j) * s)) ^ (-(3 : ℝ)) =
            (t (ψ2 j) * s) ^ (-(1 : ℝ) / 2 - 2 * a) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hts_pos.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hts_pos.le, ← Real.rpow_add hts_pos]
          congr 1; ring
        rw [hl, hr, Real.mul_rpow htj.le hs_pos.le, mul_left_comm (s ^ d), ← Real.rpow_add hs_pos,
          show d + (-(1 : ℝ) / 2 - 2 * a) = 0 by dsimp [d]; ring, Real.rpow_zero, mul_one]
      have hsd_eq : s ^ d * (M * (R / Real.sqrt s) ^ d) ^ 2 = (M * R ^ d) ^ 2 := by
        rw [mul_pow, mul_pow, Real.div_rpow hR_pos.le hsq_s.le, div_pow,
          ← Real.rpow_natCast (Real.sqrt s ^ d) 2, ← Real.rpow_mul hsq_s.le,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le,
          show (1 : ℝ) / 2 * (d * (2 : ℕ)) = d by push_cast; ring]
        field_simp [(Real.rpow_pos_of_pos hs_pos d).ne']
      rw [hcoeff_rel, mul_assoc, ← hsd_eq]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs_pos.le d)
    -- Apply `ns.local_aubin_lions_compactness`!
    obtain ⟨sub, hsub_mono, z, gradZ, hz_memLp, hz_prod_mem, hgradZ_mem, hgradZ_weak,
      hz_weak_cont, hz_strong_L2, _⟩ :=
      ns.local_aubin_lions_compactness σ_seq S_seq σ 1 z_seq g_seq
        (fun j => ⟨div_nonneg (ht_pos (ψ2 j)).1.le (lt_trans (ht_pos (ψ2 j)).1 (hε_lt_t j)).le,
          (div_le_one (lt_trans (ht_pos (ψ2 j)).1 (hε_lt_t j))).mpr (hε_lt_t j).le, le_rfl⟩)
        hσ2_lim tendsto_const_nhds
        (fun j R _ => ⟨(hz_asm j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self),
          fun k => (hg_mem j k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)⟩)
        hwg
        (fun R hR => by
          let R1 : ℝ := max R 1
          have hR1_ge1 : 1 ≤ R1 := le_max_right R 1
          refine ⟨(M * R1 ^ d) ^ 2, fun j => ⟨fun s hs => ?_, ?_⟩⟩
          · refine ⟨((Lp.memLp (zH_seq j s).1).ae_eq (hzH_ae j s hs)).restrict (s := Metric.ball 0 R), ?_⟩
            have h1 : ∫ y in Metric.ball (0 : Space3) R, ‖z_seq j s y‖ ^ 2 ≤
                ∫ y in Metric.ball (0 : Space3) R1, ‖z_seq j s y‖ ^ 2 :=
              setIntegral_mono_set (((Lp.memLp (zH_seq j s).1).ae_eq (hzH_ae j s hs)).norm.integrable_sq).integrableOn
                (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                (Filter.Eventually.of_forall (Metric.ball_subset_ball (le_max_left R 1)))
            have hsq_le : Real.sqrt s ≤ R1 := by
              calc Real.sqrt s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs.2
                _ = 1 := Real.sqrt_one
                _ ≤ R1 := hR1_ge1
            exact h1.trans (hz_ball_j j s hs R1 hsq_le (lt_of_lt_of_le one_pos hR1_ge1))
          · -- Gradient bound on `(σ_j, 1) × B_R` from `rescaled_ball_energy_le_of_supCenteredEnergy`
            have hεj : 0 < ε (ψ2 j) := (ht_pos (ψ2 j)).1
            have htj : 0 < t (ψ2 j) := lt_trans hεj (hε_lt_t j)
            have hrj : 0 < Real.sqrt (t (ψ2 j)) := Real.sqrt_pos.mpr htj
            have hres := Section4PartB.rescaled_ball_energy_le_of_supCenteredEnergy ha_pos hεj (hε_lt_t j).le
              (ht_pos (ψ2 j)).2.2.1 hM (hreg (ψ2 j)).continuous_H (hreg (ψ2 j)).grad_memLp2 (cfg.centers i)
              (hboot (ψ2 j) i (t (ψ2 j)) ⟨(ht_pos (ψ2 j)).2.1, le_rfl⟩).1
            have hmono_R : ∫ s in Set.Ioo (σ_seq j) 1, ∫ y in Metric.ball (0 : Space3) R, gradNormSq (g_seq j) s y ≤
                ∫ s in Set.Ioo (σ_seq j) 1, ∫ y in Metric.ball (0 : Space3) R1, gradNormSq (g_seq j) s y := by
              have hg_int_R1 : Integrable (fun sy : ℝ × Space3 => gradNormSq (g_seq j) sy.1 sy.2)
                  ((volume.restrict (Set.Ioo (σ_seq j) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R1))) :=
                integrable_finsetSum _ fun k _ => ((hg_mem j k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).norm.integrable_sq
              have hg_int_R : Integrable (fun sy : ℝ × Space3 => gradNormSq (g_seq j) sy.1 sy.2)
                  ((volume.restrict (Set.Ioo (σ_seq j) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
                integrable_finsetSum _ fun k _ => ((hg_mem j k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).norm.integrable_sq
              refine integral_mono_ae hg_int_R.integral_prod_left hg_int_R1.integral_prod_left ?_
              filter_upwards [hg_int_R1.prod_right_ae] with s hs_int
              exact setIntegral_mono_set hs_int (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Filter.Eventually.of_forall (Metric.ball_subset_ball (le_max_left R 1)))
            refine hmono_R.trans ?_
            have hR1_pos : 0 < R1 := lt_of_lt_of_le one_pos hR1_ge1
            have hinner : ∀ s : ℝ, ∫ y in Metric.ball (0 : Space3) R1, gradNormSq (g_seq j) s y =
                (((Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a)) ^ 2 * (Real.sqrt (t (ψ2 j))) ^ (-(3 : ℝ))) *
                  ∫ x in Metric.ball (cfg.centers i) (R1 * Real.sqrt (t (ψ2 j))), gradNormSq (gradW (ψ2 j)) (t (ψ2 j) * s) x := fun s => by
              have hrew : (fun y : Space3 => gradNormSq (g_seq j) s y) =
                  fun y => ((Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a)) ^ 2 *
                    gradNormSq (gradW (ψ2 j)) (t (ψ2 j) * s) (cfg.centers i + Real.sqrt (t (ψ2 j)) • y) := by
                funext y; unfold gradNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                dsimp [g_seq]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hrj.le _), mul_pow]
              rw [hrew, integral_const_mul, Section4PartB.setIntegral_ball_comp_add_smul (cfg.centers i) hrj hR1_pos,
                smul_eq_mul, mul_comm (Real.sqrt (t (ψ2 j))) R1, mul_assoc]
            simp_rw [hinner]
            rw [integral_const_mul]
            have hcomp : ∫ s in Set.Ioo (σ_seq j) 1, ∫ x in Metric.ball (cfg.centers i) (R1 * Real.sqrt (t (ψ2 j))),
                gradNormSq (gradW (ψ2 j)) (t (ψ2 j) * s) x =
                (t (ψ2 j))⁻¹ * ∫ q in Set.Ioo (ε (ψ2 j)) (t (ψ2 j)),
                  ∫ x in Metric.ball (cfg.centers i) (R1 * Real.sqrt (t (ψ2 j))), gradNormSq (gradW (ψ2 j)) q x := by
              let G : ℝ → ℝ := fun q => ∫ x in Metric.ball (cfg.centers i) (R1 * Real.sqrt (t (ψ2 j))), gradNormSq (gradW (ψ2 j)) q x
              have h0 : t (ψ2 j) * ∫ s in (σ_seq j)..1, G (t (ψ2 j) * s) = ∫ q in (t (ψ2 j) * σ_seq j)..(t (ψ2 j) * 1), G q :=
                intervalIntegral.mul_integral_comp_mul_left (t (ψ2 j))
              have hleft : t (ψ2 j) * σ_seq j = ε (ψ2 j) := mul_div_cancel₀ _ htj.ne'
              have hσ_lt1 : σ_seq j < 1 := (div_lt_one htj).mpr (hε_lt_t j)
              rw [hleft, mul_one, intervalIntegral.integral_of_le (hε_lt_t j).le, integral_Ioc_eq_integral_Ioo,
                intervalIntegral.integral_of_le hσ_lt1.le, integral_Ioc_eq_integral_Ioo] at h0
              calc ∫ s in Set.Ioo (σ_seq j) 1, G (t (ψ2 j) * s)
                  = (t (ψ2 j))⁻¹ * (t (ψ2 j) * ∫ s in Set.Ioo (σ_seq j) 1, G (t (ψ2 j) * s)) := by rw [inv_mul_cancel_left₀ htj.ne']
                _ = (t (ψ2 j))⁻¹ * ∫ q in Set.Ioo (ε (ψ2 j)) (t (ψ2 j)), G q := by rw [h0]
            rw [hcomp, ← mul_assoc]
            have hcoeff : ((Real.sqrt (t (ψ2 j))) ^ (2 - 2 * a)) ^ 2 * (Real.sqrt (t (ψ2 j))) ^ (-(3 : ℝ)) * (t (ψ2 j))⁻¹ =
                (t (ψ2 j)) ^ (-(1 : ℝ) / 2 - 2 * a) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hrj.le, Real.sqrt_eq_rpow,
                ← Real.rpow_mul htj.le, ← Real.rpow_mul htj.le, ← Real.rpow_neg_one,
                ← Real.rpow_add htj, ← Real.rpow_add htj]; congr 1; ring
            have hsplit : (R1 * Real.sqrt (t (ψ2 j))) ^ (2 * d) = R1 ^ (2 * d) * (t (ψ2 j)) ^ d := by
              rw [Real.mul_rpow hR1_pos.le hrj.le, Real.sqrt_eq_rpow, ← Real.rpow_mul htj.le]; congr 2; ring
            rw [hcoeff]
            calc (t (ψ2 j)) ^ (-(1 : ℝ) / 2 - 2 * a) * ∫ q in Set.Ioo (ε (ψ2 j)) (t (ψ2 j)),
                    ∫ x in Metric.ball (cfg.centers i) (R1 * Real.sqrt (t (ψ2 j))), gradNormSq (gradW (ψ2 j)) q x
                ≤ (t (ψ2 j)) ^ (-(1 : ℝ) / 2 - 2 * a) * (M ^ 2 * (R1 * Real.sqrt (t (ψ2 j))) ^ (2 * d)) :=
                  mul_le_mul_of_nonneg_left (hres.2 R1 hR1_ge1) (Real.rpow_nonneg htj.le _)
              _ = M ^ 2 * R1 ^ (2 * d) * ((t (ψ2 j)) ^ (-(1 : ℝ) / 2 - 2 * a) * (t (ψ2 j)) ^ d) := by rw [hsplit]; ring
              _ = (M * R1 ^ d) ^ 2 := by
                  rw [← Real.rpow_add htj, show (-(1 : ℝ) / 2 - 2 * a) + d = 0 by dsimp [d]; ring,
                    Real.rpow_zero, mul_one, mul_pow, ← Real.rpow_natCast (R1 ^ d) 2, ← Real.rpow_mul hR1_pos.le]
                  congr 2; ring)
        (fun η hη => by
          rcases Section4PartB.rescaled_equicontinuity c ns ha1 ha2 θ ker cfg i hM η hη with ⟨C_eq, hCeq, hEq⟩
          refine ⟨fun j => ?_, fun ε_eq hε_eq => ?_⟩
          · have hη_mem : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
            have h1 : ContinuousOn (fun s => inner ℝ (zH_seq j s).1 (hη_mem.toLp η)) (Set.Icc (σ_seq j) 1) :=
              (continuous_subtype_val.comp_continuousOn (hzH_cont j)).inner continuousOn_const
            refine h1.congr fun s hs => ?_
            dsimp only
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [hzH_ae j s hs, hη_mem.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2]
          · let ρ_eq : ℝ := min 1 ((ε_eq / (3 * C_eq)) ^ (5 : ℕ))
            refine ⟨ρ_eq, lt_min one_pos (pow_pos (by positivity) 5), fun j s hs t0 ht0 hst => ?_⟩
            have hbd := hEq (b (ψ2 j)) (ε (ψ2 j)) (h (ψ2 j)) (t (ψ2 j)) (w0 (ψ2 j)) (w (ψ2 j))
              (gradW (ψ2 j)) (p (ψ2 j)) (zH_seq j) (z_seq j) (ht_pos (ψ2 j)).1 (hε_lt_t j) (ht_pos (ψ2 j)).2.2.1
              (ht_pos (ψ2 j)).2.2.2.1 (ht_pos (ψ2 j)).2.2.2.2 (hreg (ψ2 j))
              (hboot (ψ2 j) i (t (ψ2 j)) ⟨(ht_pos (ψ2 j)).2.1, le_rfl⟩).1 (hzH_cont j) (hz_asm j)
              (hz_ae j) (hzH_ae j) (hg_mem j) (hwg j) (hF_props j) t0 ht0 s hs
            have hst1 : |s - t0| < 1 := lt_of_lt_of_le hst (min_le_left _ _)
            have hst5 : |s - t0| < (ε_eq / (3 * C_eq)) ^ (5 : ℕ) := lt_of_lt_of_le hst (min_le_right _ _)
            have hr25 : |s - t0| ^ ((2 : ℝ) / 5) < ε_eq / (3 * C_eq) := by
              have h1 := Real.rpow_lt_rpow (abs_nonneg _) hst5 (by norm_num : (0 : ℝ) < (2 : ℝ) / 5)
              rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity : 0 ≤ ε_eq / (3 * C_eq)),
                show ((5 : ℕ) : ℝ) * ((2 : ℝ) / 5) = (2 : ℝ) by norm_num, Real.rpow_two] at h1
              -- Wait: if `ε_eq / (3 C_eq) ≥ 1`, use `|s - t0|^{2/5} < 1 ≤ ε_eq / (3 C_eq)`!
              by_cases hle1 : ε_eq / (3 * C_eq) ≤ 1
              · exact lt_of_lt_of_le h1 (by nlinarith [show 0 ≤ ε_eq / (3 * C_eq) by positivity])
              · push Not at hle1
                have h2 : |s - t0| ^ ((2 : ℝ) / 5) < 1 :=
                  Real.rpow_lt_one (abs_nonneg _) hst1 (by norm_num)
                linarith
            have hle_25 : |s - t0| ≤ |s - t0| ^ ((2 : ℝ) / 5) := by
              by_cases h0 : |s - t0| = 0
              · rw [h0, Real.zero_rpow (by norm_num)]
              · have hpos : 0 < |s - t0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
                simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hst1.le (by norm_num : ((2 : ℝ) / 5) ≤ 1)
            have hsq_25 : Real.sqrt |s - t0| ≤ |s - t0| ^ ((2 : ℝ) / 5) := by
              by_cases h0 : |s - t0| = 0
              · rw [h0, Real.sqrt_zero, Real.zero_rpow (by norm_num)]
              · have hpos : 0 < |s - t0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
                rw [Real.sqrt_eq_rpow]
                exact Real.rpow_le_rpow_of_exponent_ge hpos hst1.le (by norm_num : ((2 : ℝ) / 5) ≤ 1 / 2)
            calc |(∫ y : Space3, inner ℝ (z_seq j s y) (η y)) - (∫ y : Space3, inner ℝ (z_seq j t0 y) (η y))|
                ≤ C_eq * (|s - t0| + Real.sqrt |s - t0| + |s - t0| ^ ((2 : ℝ) / 5)) := hbd
              _ ≤ C_eq * (3 * |s - t0| ^ ((2 : ℝ) / 5)) := by nlinarith [hCeq]
              _ < C_eq * (3 * (ε_eq / (3 * C_eq))) := by nlinarith [hCeq]
              _ = ε_eq := by field_simp [hCeq.ne'])
    let φ : ℕ → ℕ := ψ2 ∘ sub
    have hφ_mono : StrictMono φ := hψ2_mono.comp hsub_mono
    have hderiv : ∀ j, HasDerivWithinAt (fun q => rescaledProjCoord sp (w (φ j)) (cfg.centers i) q)
        (Section4PartB.rescaledProjCoordDeriv sp ker (multiApproxProfile c θ cfg (b (φ j)))
          (multiDefectTensor c θ cfg (b (φ j))) (h (φ j)) (w (φ j)) (cfg.centers i) (t (φ j)))
        (Set.Icc (ε (φ j)) 1) (t (φ j)) := fun j =>
      Section4PartB.rescaledProjCoord_hasDerivWithinAt sp θ ker cfg (b (φ j)) (ε (φ j)) (h (φ j))
        (ht_pos (φ j)).1 (lt_trans (lt_of_le_of_lt (ht_pos (φ j)).2.1 (ht0_lt _)) (by norm_num))
        (ht_pos (φ j)).2.2.2.1 (hreg (φ j)) (cfg.centers i) (t (φ j))
        ⟨(ht_pos (φ j)).2.1, (ht_pos (φ j)).2.2.1⟩
    have hweak_at_1 : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ ((t (φ j)) ^ ((1 : ℝ) / 2 - a) •
            (w (φ j) (t (φ j))).1 (cfg.centers i + Real.sqrt (t (φ j)) • y)) (η y))
          Filter.atTop (nhds (∫ y : Space3, inner ℝ (z 1 y) (η y))) := by
      intro η hη
      have h1 := (hz_weak_cont η hη).2 (fun _ => (1 : ℝ)) 1
        (fun j => ⟨(div_le_one (lt_trans (ht_pos (φ j)).1 (hε_lt_t (sub j)))).mpr (hε_lt_t (sub j)).le, le_rfl⟩)
        tendsto_const_nhds
      refine h1.congr fun j => ?_
      have htj : 0 < t (ψ2 (sub j)) := lt_trans (ht_pos (φ j)).1 (hε_lt_t (sub j))
      refine integral_congr_ae ?_
      filter_upwards [hz_ae (sub j) 1 ⟨(div_le_one htj).mpr (hε_lt_t (sub j)).le, le_rfl⟩] with y hy
      rw [hy, mul_one]; congr 2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htj.le]; congr 1; ring
    have hinit_sub := Section4PartB.rescaled_initial_weak_limit ha1 ha2 sp ker cfg g hg i
      (fun j => ε (φ j)) (fun j => t (φ j)) (fun j => f (φ j)) (fun j => w0 (φ j)) f_lim σ hσ0 hσ1
      (fun j => ⟨(ht_pos (φ j)).1, (ht_pos (φ j)).2.1, (ht_pos (φ j)).2.2.1⟩)
      (ht2_zero.comp hsub_mono.tendsto_atTop) (hσ2_lim.comp hsub_mono.tendsto_atTop)
      (fun k => (hf2_lim k).comp hsub_mono.tendsto_atTop) (fun j => hw0_ae (φ j))
    have hinit_at_σ : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (z σ y) (η y) =
          if σ = 0 then 0 else ∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_lim i)).1 ((Real.sqrt σ)⁻¹ • y)) (η y) := by
      intro η hη
      have h1 := (hz_weak_cont η hη).2 (fun j => σ_seq (sub j)) σ
        (fun j => ⟨le_rfl, (div_le_one (lt_trans (ht_pos (φ j)).1 (hε_lt_t (sub j)))).mpr (hε_lt_t (sub j)).le⟩)
        (hσ2_lim.comp hsub_mono.tendsto_atTop)
      have h2 := hinit_sub η hη
      have heq_fn : (fun j => ∫ y : Space3, inner ℝ (z_seq (sub j) (σ_seq (sub j)) y) (η y)) =
          fun j => ∫ y : Space3, inner ℝ ((Real.sqrt (t (φ j))) ^ (1 - 2 * a) •
            (w0 (φ j)).1 (cfg.centers i + Real.sqrt (t (φ j)) • y)) (η y) := by
        funext j
        have htj : 0 < t (ψ2 (sub j)) := lt_trans (ht_pos (φ j)).1 (hε_lt_t (sub j))
        have hts_eq : t (ψ2 (sub j)) * σ_seq (sub j) = ε (ψ2 (sub j)) := mul_div_cancel₀ _ htj.ne'
        refine integral_congr_ae ?_
        filter_upwards [hz_ae (sub j) (σ_seq (sub j)) ⟨le_rfl, (div_le_one htj).mpr (hε_lt_t (sub j)).le⟩] with y hy
        rw [hy, hts_eq, (hreg (ψ2 (sub j))).init_eq]; rfl
      rw [heq_fn] at h1
      exact tendsto_nhds_unique h1 h2
    -- Identify `∃ v : sp.F, ∀ IsSmoothCompactVec η, ∫ ⟨z 1, η⟩ = ∫ ⟨(sp.embed v).1, η⟩`!
    have hex_v : ∃ v : sp.F, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (z 1 y) (η y) = ∫ y : Space3, inner ℝ ((sp.embed v).1 y) (η y) := by
      by_cases hσ_eq1 : σ = 1
      · refine ⟨f_lim i, fun η hη => ?_⟩
        have h1 := hinit_at_σ η hη
        rw [hσ_eq1] at h1
        simpa [one_ne_zero, Real.one_rpow, Real.sqrt_one, inv_one, one_smul] using h1
      · have hσ_lt1 : σ < 1 := lt_of_le_of_ne hσ1 hσ_eq1
        -- Verify the 3 hypotheses of `lemma_3_1_proof` on `[σ, 1]`!
        -- (1) `HasLinearGrowthBound a σ 1 M z` via `ball_L2_le_of_smooth_compact_pairing`!
        have hgrow : HasLinearGrowthBound a σ 1 M z := by
          intro s hσs hs1 R hRs hR_pos
          refine Section4PartB.ball_L2_le_of_smooth_compact_pairing hR_pos (by positivity)
            (hz_memLp s ⟨hσs, hs1⟩ R hR_pos) fun η hη hη_tsupp => ?_
          -- Pass to the limit along `s_j = max (σ_seq (sub j)) s → s` and `R' > R`!
          suffices hR' : ∀ R' : ℝ, R < R' →
              |∫ y : Space3, inner ℝ (z s y) (η y)| ≤ (M * R' ^ d) * Real.sqrt (∫ y : Space3, ‖η y‖ ^ 2) by
            have hlim_R' : Filter.Tendsto (fun R' : ℝ => (M * R' ^ d) * Real.sqrt (∫ y : Space3, ‖η y‖ ^ 2))
                (nhdsWithin R (Set.Ioi R)) (nhds ((M * R ^ d) * Real.sqrt (∫ y : Space3, ‖η y‖ ^ 2))) :=
              (((Real.continuousAt_rpow_const R d (Or.inl hR_pos.ne')).tendsto.const_mul M).mul_const _).mono_left nhdsWithin_le_nhds
            exact ge_of_tendsto hlim_R' (eventually_nhdsWithin_of_forall fun R' hgt => hR' R' hgt)
          intro R' hR'
          have hR'_pos : 0 < R' := lt_trans hR_pos hR'
          let s_seq : ℕ → ℝ := fun j => max (σ_seq (sub j)) s
          have hs_mem : ∀ j, s_seq j ∈ Set.Icc (σ_seq (sub j)) 1 := fun j =>
            ⟨le_max_left _ _, max_le ((div_le_one (lt_trans (ht_pos (φ j)).1 (hε_lt_t (sub j)))).mpr (hε_lt_t (sub j)).le) hs1⟩
          have hs_lim : Filter.Tendsto s_seq Filter.atTop (nhds s) := by
            have h1 := (hσ2_lim.comp hsub_mono.tendsto_atTop).max (tendsto_const_nhds (x := s))
            simpa [s_seq, max_eq_right hσs] using h1
          have hpair_lim_s := (hz_weak_cont η hη).2 s_seq s hs_mem hs_lim
          have hev_sq : ∀ᶠ j in Filter.atTop, Real.sqrt (s_seq j) ≤ R' := by
            have hsq_lim : Filter.Tendsto (fun j => Real.sqrt (s_seq j)) Filter.atTop (nhds (Real.sqrt s)) :=
              Real.continuous_sqrt.continuousAt.tendsto.comp hs_lim
            exact (hsq_lim.eventually (gt_mem_nhds (lt_of_le_of_lt hRs hR'))).mono fun _ h => h.le
          have hbd_ev : ∀ᶠ j in Filter.atTop,
              |∫ y : Space3, inner ℝ (z_seq (sub j) (s_seq j) y) (η y)| ≤
                (M * R' ^ d) * Real.sqrt (∫ y : Space3, ‖η y‖ ^ 2) := by
            filter_upwards [hev_sq] with j hj_sq
            have hz_s : MemLp (z_seq (sub j) (s_seq j)) 2 volume :=
              (Lp.memLp (zH_seq (sub j) (s_seq j)).1).ae_eq (hzH_ae (sub j) (s_seq j) (hs_mem j))
            have hη_mem : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
            have hzero_out : ∀ y ∉ Metric.ball (0 : Space3) R', inner ℝ (z_seq (sub j) (s_seq j) y) (η y) = 0 := fun y hy => by
              have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (Metric.ball_subset_ball hR'.le (hη_tsupp hm))
              simp [hη0]
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
            have hcs := Section4PartB.setIntegral_ball_mul_le_sqrt (R := R')
              (hz_s.norm.restrict (s := Metric.ball (0 : Space3) R'))
              (hη_mem.norm.restrict (s := Metric.ball (0 : Space3) R'))
            simp_rw [abs_of_nonneg (norm_nonneg _)] at hcs
            have hnz : Real.sqrt (∫ y in Metric.ball (0 : Space3) R', ‖z_seq (sub j) (s_seq j) y‖ ^ 2) ≤ M * R' ^ d := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ M * R' ^ d)]
              exact Real.sqrt_le_sqrt (hz_ball_j (sub j) (s_seq j) (hs_mem j) R' hj_sq hR'_pos)
            have hnη : Real.sqrt (∫ y in Metric.ball (0 : Space3) R', ‖η y‖ ^ 2) ≤ Real.sqrt (∫ y : Space3, ‖η y‖ ^ 2) :=
              Real.sqrt_le_sqrt (setIntegral_le_integral hη_mem.norm.integrable_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _))
            have hint_in : IntegrableOn (fun y : Space3 => inner ℝ (z_seq (sub j) (s_seq j) y) (η y)) (Metric.ball (0 : Space3) R') :=
              ((L2.integrable_inner (hz_s.toLp _) (hη_mem.toLp η)).congr (by
                filter_upwards [hz_s.coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2])).integrableOn
            calc |∫ y in Metric.ball (0 : Space3) R', inner ℝ (z_seq (sub j) (s_seq j) y) (η y)|
                ≤ ∫ y in Metric.ball (0 : Space3) R', |inner ℝ (z_seq (sub j) (s_seq j) y) (η y)| := abs_integral_le_integral_abs
              _ ≤ ∫ y in Metric.ball (0 : Space3) R', ‖z_seq (sub j) (s_seq j) y‖ * ‖η y‖ :=
                  setIntegral_mono_on hint_in.abs ((Section4PartB.integrable_mul_of_memLp_two hz_s.norm hη_mem.norm).integrableOn)
                    measurableSet_ball fun y _ => abs_real_inner_le_norm _ _
              _ ≤ (M * R' ^ d) * Real.sqrt (∫ y : Space3, ‖η y‖ ^ 2) :=
                  hcs.trans (mul_le_mul hnz hnη (Real.sqrt_nonneg _) (by positivity))
          exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hpair_lim_s) hbd_ev
        -- (2) `HasLinearInitialTrace sp σ 1 z (if σ = 0 then none else some (f_lim i))`
        have htrace : HasLinearInitialTrace sp σ 1 z (if σ = 0 then none else some (f_lim i)) := by
          refine ⟨by by_cases h0 : σ = 0 <;> simp [h0], fun η hη => ?_⟩
          refine ⟨(hz_weak_cont η hη.1).1, fun h0 => ?_, fun f0 hf0 hpos => ?_⟩
          · have h1 := hinit_at_σ η hη.1; rw [h0] at h1; simpa using h1
          · have h1 := hinit_at_σ η hη.1
            simp only [hpos.ne', ↓reduceIte] at hf0 h1
            have hfeq : f_lim i = f0 := Option.some.inj hf0
            rw [← hfeq]; exact h1
        -- (3) `SatisfiesLinearizedEq c σ 1 z`
        have hlin : SatisfiesLinearizedEq c σ 1 z := by
          refine ⟨hz_memLp, fun s hs φ_sc hφ_sc => ?_, fun η hη_cd hη_supp hη_sub hη_div => ?_⟩
          · -- Weak div-free at `s ∈ [σ, 1]`
            have hgrad_sc : IsSmoothCompactVec (gradScalar φ_sc) :=
              ⟨by
                have hcomp : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x => gradScalar φ_sc x k) := fun k =>
                  (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hφ_sc.1.fderiv_right (m := ∞) (by simp))
                have hrew : gradScalar φ_sc = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun x k => gradScalar φ_sc x k := by
                  funext x; ext k; rfl
                rw [hrew]; exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp),
               hasCompactSupport_gradScalar hφ_sc⟩
            let s_seq : ℕ → ℝ := fun j => max (σ_seq (sub j)) s
            have hs_mem : ∀ j, s_seq j ∈ Set.Icc (σ_seq (sub j)) 1 := fun j =>
              ⟨le_max_left _ _, max_le ((div_le_one (lt_trans (ht_pos (φ j)).1 (hε_lt_t (sub j)))).mpr (hε_lt_t (sub j)).le) hs.2⟩
            have hs_lim : Filter.Tendsto s_seq Filter.atTop (nhds s) := by
              have h1 := (hσ2_lim.comp hsub_mono.tendsto_atTop).max (tendsto_const_nhds (x := s))
              simpa [s_seq, max_eq_right hs.1] using h1
            have hlim0 := (hz_weak_cont (gradScalar φ_sc) hgrad_sc).2 s_seq s hs_mem hs_lim
            have hzero_seq : ∀ j, ∫ y : Space3, inner ℝ (z_seq (sub j) (s_seq j) y) (gradScalar φ_sc y) = 0 := fun j => by
              have hcongr : ∫ y : Space3, inner ℝ (z_seq (sub j) (s_seq j) y) (gradScalar φ_sc y) =
                  ∫ y : Space3, inner ℝ ((zH_seq (sub j) (s_seq j)).1 y) (gradScalar φ_sc y) :=
                integral_congr_ae (by filter_upwards [hzH_ae (sub j) (s_seq j) (hs_mem j)] with y hy; rw [hy])
              rw [hcongr]; exact (zH_seq (sub j) (s_seq j)).2 φ_sc hφ_sc
            simp_rw [hzero_seq] at hlim0
            exact tendsto_nhds_unique hlim0 tendsto_const_nhds
          · -- Distributional linearized equation on `(σ, 1) × ℝ³`!
            -- Extract `s_min ∈ (σ, 1)` and `R ≥ 1` such that `tsupport η ⊆ [s_min, 1) × B_R(0)`!
            by_cases hsupp_ne : (tsupport η).Nonempty
            · have hK_t : IsCompact (Prod.fst '' tsupport η) := hη_supp.isCompact.image continuous_fst
              obtain ⟨s_min, hs_min_mem, hs_min_le⟩ := hK_t.exists_isMinOn (hsupp_ne.image Prod.fst) continuousOn_id
              rcases hs_min_mem with ⟨⟨t_min, x_min⟩, hmem_min, rfl⟩
              have hs_min_gt : σ < t_min := (hη_sub hmem_min).1.1
              let s_mid : ℝ := (σ + t_min) / 2
              have hs_mid_gt : σ < s_mid := by dsimp [s_mid]; linarith
              have hs_mid_lt : s_mid < t_min := by dsimp [s_mid]; linarith
              have hs_mid_pos : 0 < s_mid := lt_of_le_of_lt hσ0 hs_mid_gt
              have hs_mid_lt1 : s_mid < 1 := lt_trans hs_mid_lt (hη_sub hmem_min).1.2
              have hK_x : IsCompact (Prod.snd '' tsupport η) := hη_supp.isCompact.image continuous_snd
              obtain ⟨R0, hR0⟩ := hK_x.isBounded.subset_closedBall (0 : Space3)
              let Rη : ℝ := max R0 1 + 1
              have hRη_ge1 : 1 ≤ Rη := by dsimp [Rη]; linarith [le_max_right R0 1]
              have hRη_pos : 0 < Rη := lt_of_lt_of_le one_pos hRη_ge1
              have hη_in_box : ∀ p : ℝ × Space3, p ∈ tsupport η → s_mid < p.1 ∧ p.1 < 1 ∧ p.2 ∈ Metric.ball (0 : Space3) Rη := by
                intro p hp
                refine ⟨lt_of_lt_of_le hs_mid_lt (hs_min_le ⟨p, hp, rfl⟩), (hη_sub hp).1.2, ?_⟩
                exact Metric.closedBall_subset_ball (by dsimp [Rη]; linarith)
                  (Metric.closedBall_subset_closedBall (le_max_left R0 1) (hR0 ⟨p, hp, rfl⟩))
              have hev_σ : ∀ᶠ j in Filter.atTop, σ_seq (sub j) < s_mid :=
                (hσ2_lim.comp hsub_mono.tendsto_atTop).eventually (gt_mem_nhds hs_mid_gt)
              have hpart_cd : ∀ r0 k0 : Fin 3, ContDiff ℝ ∞ (fun sy : ℝ × Space3 => partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) := by
                intro r0 k0
                have h1 : ContDiff ℝ ∞ (fun sy : ℝ × Space3 => η sy r0) :=
                  (EuclideanSpace.proj (𝕜 := ℝ) r0).contDiff.comp hη_cd
                have h2 : ContDiff ℝ ∞ (fun sy : ℝ × Space3 => fderiv ℝ (fun sy' : ℝ × Space3 => η sy' r0) sy (0, basis3 k0)) :=
                  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k0)).contDiff.comp (h1.fderiv_right (m := ∞) (by simp))
                have heq : (fun sy : ℝ × Space3 => partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) =
                    fun sy => fderiv ℝ (fun sy' : ℝ × Space3 => η sy' r0) sy (0, basis3 k0) := by
                  funext sy
                  have hcomp := ((h1.differentiable (by simp) sy).hasFDerivAt).comp sy.2
                    ((hasFDerivAt_const (𝕜 := ℝ) sy.1 sy.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) sy.2))
                  unfold partialDerivScalar
                  change (fderiv ℝ ((fun sy' : ℝ × Space3 => η sy' r0) ∘ fun u : Space3 => (sy.1, id u)) sy.2) (basis3 k0) = _
                  rw [hcomp.fderiv]; simp
                rw [heq]; exact h2
              have hdt_cd : ContDiff ℝ ∞ (fun sy : ℝ × Space3 => timeDerivVec η sy.1 sy.2) := by
                have h2 : ContDiff ℝ ∞ (fun sy : ℝ × Space3 => fderiv ℝ η sy ((1 : ℝ), (0 : Space3))) :=
                  (ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).contDiff.comp (hη_cd.fderiv_right (m := ∞) (by simp))
                have heq : (fun sy : ℝ × Space3 => timeDerivVec η sy.1 sy.2) =
                    fun sy => fderiv ℝ η sy ((1 : ℝ), (0 : Space3)) := by
                  funext sy
                  have hcomp := ((hη_cd.differentiable (by simp) sy).hasFDerivAt).comp sy.1
                    ((hasFDerivAt_id (𝕜 := ℝ) sy.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) sy.2 sy.1))
                  unfold timeDerivVec
                  exact (hcomp.hasDerivAt).deriv.trans (by simp)
                rw [heq]; exact h2
              have hlap_cd : ContDiff ℝ ∞ (fun sy : ℝ × Space3 => laplacianVec (fun u => η (sy.1, u)) sy.2) := by
                have hcomp : ∀ r0 : Fin 3, ContDiff ℝ ∞ (fun sy : ℝ × Space3 => laplacianVec (fun u => η (sy.1, u)) sy.2 r0) := fun r0 => by
                  have hfun : (fun sy : ℝ × Space3 => laplacianVec (fun u => η (sy.1, u)) sy.2 r0) =
                      fun sy => ∑ k0 : Fin 3, partialDerivScalar k0 (fun y => partialDerivScalar k0 (fun u => η (sy.1, u) r0) y) sy.2 := rfl
                  rw [hfun]
                  refine ContDiff.sum fun k0 _ => ?_
                  have h1 := hpart_cd r0 k0
                  have h2 : ContDiff ℝ ∞ (fun sy : ℝ × Space3 =>
                      fderiv ℝ (fun sy' : ℝ × Space3 => partialDerivScalar k0 (fun u => η (sy'.1, u) r0) sy'.2) sy ((0 : ℝ), basis3 k0)) :=
                    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k0)).contDiff.comp (h1.fderiv_right (m := ∞) (by simp))
                  have heq : (fun sy : ℝ × Space3 => partialDerivScalar k0 (fun y => partialDerivScalar k0 (fun u => η (sy.1, u) r0) y) sy.2) =
                      fun sy => fderiv ℝ (fun sy' : ℝ × Space3 => partialDerivScalar k0 (fun u => η (sy'.1, u) r0) sy'.2) sy ((0 : ℝ), basis3 k0) := by
                    funext sy
                    have hc := ((h1.differentiable (by simp) sy).hasFDerivAt).comp sy.2
                      ((hasFDerivAt_const (𝕜 := ℝ) sy.1 sy.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) sy.2))
                    change (fderiv ℝ ((fun sy' : ℝ × Space3 => partialDerivScalar k0 (fun u => η (sy'.1, u) r0) sy'.2) ∘
                      fun y : Space3 => (sy.1, id y)) sy.2) (basis3 k0) = _
                    rw [hc.fderiv]; simp
                  rw [heq]; exact h2
                have hrew : (fun sy : ℝ × Space3 => laplacianVec (fun u => η (sy.1, u)) sy.2) =
                    (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun sy r0 => laplacianVec (fun u => η (sy.1, u)) sy.2 r0 := by
                  funext sy; ext r0; rfl
                rw [hrew]; exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)
              have hvanish : ∀ s y, s ∉ Set.Ioo s_mid 1 ∨ y ∉ Metric.ball (0 : Space3) Rη →
                  timeDerivVec η s y = 0 ∧ laplacianVec (fun u => η (s, u)) y = 0 ∧
                  (∀ r0 k0, partialDerivScalar k0 (fun u => η (s, u) r0) y = 0) := by
                intro s y hor
                have hnot : (s, y) ∉ tsupport η := fun hm => by
                  have hb := hη_in_box (s, y) hm
                  rcases hor with hs | hy
                  · exact hs ⟨hb.1, hb.2.1⟩
                  · exact hy hb.2.2
                have hev_p : η =ᶠ[𝓝 (s, y)] fun _ => (0 : Space3) := by
                  filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with q hq
                  exact image_eq_zero_of_notMem_tsupport hq
                have hdt0 : timeDerivVec η s y = 0 := by
                  have h1 : (fun s' : ℝ => η (s', y)) =ᶠ[𝓝 s] fun _ => (0 : Space3) :=
                    (continuous_id.prodMk continuous_const).continuousAt.eventually hev_p
                  unfold timeDerivVec; rw [h1.deriv_eq, deriv_const]
                have hsp0 : (fun u : Space3 => η (s, u)) =ᶠ[𝓝 y] fun _ => (0 : Space3) :=
                  (continuous_const.prodMk continuous_id).continuousAt.eventually hev_p
                have hpart0 : ∀ r0 k0, partialDerivScalar k0 (fun u => η (s, u) r0) y = 0 := fun r0 k0 => by
                  have h1 : (fun u : Space3 => η (s, u) r0) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
                    filter_upwards [hsp0] with u hu; simp [hu]
                  unfold partialDerivScalar; rw [h1.fderiv_eq, fderiv_const_apply]; simp
                have hlap0 : laplacianVec (fun u => η (s, u)) y = 0 := by
                  ext r0; change ∑ k0 : Fin 3, partialDerivScalar k0 (fun w => partialDerivScalar k0 (fun u => η (s, u) r0) w) y = 0
                  refine Finset.sum_eq_zero fun k0 _ => ?_
                  have hpk0 : (fun w : Space3 => partialDerivScalar k0 (fun u => η (s, u) r0) w) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
                    filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage
                      (continuous_const.prodMk continuous_id)).mem_nhds hnot] with w hw
                    have h1 : (fun u : Space3 => η (s, u) r0) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
                      filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage
                        (continuous_const.prodMk continuous_id)).mem_nhds hw] with u hu
                      have hu' : (s, u) ∉ tsupport η := hu
                      rw [image_eq_zero_of_notMem_tsupport hu']; rfl
                    unfold partialDerivScalar; rw [h1.fderiv_eq, fderiv_const_apply]; simp
                  change (fderiv ℝ (fun w : Space3 => partialDerivScalar k0 (fun u => η (s, u) r0) w) y) (basis3 k0) = 0
                  rw [hpk0.fderiv_eq, fderiv_const_apply]; simp
                exact ⟨hdt0, hlap0, hpart0⟩
              let Kbox : Set (ℝ × Space3) := Set.Icc s_mid 1 ×ˢ Metric.closedBall (0 : Space3) Rη
              have hKbox : IsCompact Kbox := isCompact_Icc.prod (isCompact_closedBall 0 Rη)
              obtain ⟨M_lin, hM_lin⟩ := hKbox.exists_bound_of_continuousOn (hdt_cd.continuous.add hlap_cd.continuous).continuousOn
              obtain ⟨M_u, hM_u⟩ := hKbox.exists_bound_of_continuousOn
                ((Section4PartB.continuousOn_uStar c hs_mid_pos).mono (Set.prod_mono_right (Set.subset_univ _)))
              choose M_pt hM_pt using fun r0 k0 : Fin 3 =>
                hKbox.exists_bound_of_continuousOn (hpart_cd r0 k0).continuous.continuousOn
              let M_all : ℝ := max (max M_lin 0) (max (max M_u 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (M_pt r0 k0) 0)) + 1
              have hMall_pos : 0 < M_all := by
                have : 0 ≤ max (max M_lin 0) (max (max M_u 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (M_pt r0 k0) 0)) :=
                  le_trans (le_max_right M_lin 0) (le_max_left _ _)
                dsimp [M_all]; linarith
              have hMlin_le : ∀ sy ∈ Kbox, ‖timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2‖ ≤ M_all := fun sy hsy => by
                have h0 : ‖timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2‖ ≤ M_lin := hM_lin sy hsy
                dsimp [M_all]
                linarith [le_max_left M_lin 0, le_max_left (max M_lin 0) (max (max M_u 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (M_pt r0 k0) 0))]
              have hMu_le : ∀ sy ∈ Kbox, ‖uStar c sy.1 sy.2‖ ≤ M_all := fun sy hsy => by
                have := hM_u sy hsy
                have h1 := le_max_left M_u 0
                have h2 := le_max_left (max M_u 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (M_pt r0 k0) 0)
                have h3 := le_max_right (max M_lin 0) (max (max M_u 0) (∑ r0 : Fin 3, ∑ k0 : Fin 3, max (M_pt r0 k0) 0))
                dsimp [M_all]; linarith
              have hMpt_le : ∀ r0 k0, ∀ sy ∈ Kbox, |partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2| ≤ M_all := fun r0 k0 sy hsy => by
                have h1 : |partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2| ≤ max (M_pt r0 k0) 0 :=
                  (show |partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2| ≤ M_pt r0 k0 from
                    by simpa [Real.norm_eq_abs] using hM_pt r0 k0 sy hsy).trans (le_max_left _ _)
                have h2 : max (M_pt r0 k0) 0 ≤ ∑ r1 : Fin 3, ∑ k1 : Fin 3, max (M_pt r1 k1) 0 :=
                  le_trans (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ k0))
                    (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ r0))
                have h3 := le_max_right (max M_u 0) (∑ r1 : Fin 3, ∑ k1 : Fin 3, max (M_pt r1 k1) 0)
                have h4 := le_max_right (max M_lin 0) (max (max M_u 0) (∑ r1 : Fin 3, ∑ k1 : Fin 3, max (M_pt r1 k1) 0))
                dsimp [M_all]; linarith
              have hz_L2_diff : Filter.Tendsto (fun j =>
                  ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη, ‖z_seq (sub j) s y - z s y‖ ^ 2)
                  Filter.atTop (nhds 0) := by
                have hstr := hz_strong_L2 Rη hRη_pos
                refine squeeze_zero' (Filter.Eventually.of_forall fun _ =>
                  setIntegral_nonneg measurableSet_Ioo fun _ _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
                  ?_ hstr
                filter_upwards [hev_σ] with j hj_σ
                have hsub_t : Set.Ioo s_mid 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_left hs_mid_pos.le
                have hbig_int : Integrable (fun sy : ℝ × Space3 =>
                    ‖(if sy.1 ∈ Set.Icc (σ_seq (sub j)) 1 then z_seq (sub j) sy.1 sy.2 else 0) -
                     (if sy.1 ∈ Set.Icc σ 1 then z sy.1 sy.2 else 0)‖ ^ 2)
                    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                  have h1 : MemLp (fun sy : ℝ × Space3 => if sy.1 ∈ Set.Icc (σ_seq (sub j)) 1 then z_seq (sub j) sy.1 sy.2 else 0) 2
                      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                    have hzm : MemLp (fun sy : ℝ × Space3 => z_seq (sub j) sy.1 sy.2) 2
                        ((volume.restrict (Set.Ioo (σ_seq (sub j)) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                      refine (memLp_two_iff_integrable_sq_norm ((hz_asm (sub j)).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))).mpr ?_
                      refine (integrable_prod_iff (((hz_asm (sub j)).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).norm.pow 2)).mpr ⟨?_, ?_⟩
                      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                        exact (((Lp.memLp (zH_seq (sub j) s).1).ae_eq (hzH_ae (sub j) s ⟨hs.1.le, hs.2.le⟩)).norm.integrable_sq).integrableOn
                      · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (M * Rη ^ d) ^ 2)).mono'
                          ((((hz_asm (sub j)).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).norm.pow 2).norm.integral_prod_right') ?_
                        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
                        change ∫ y in Metric.ball (0 : Space3) Rη, ‖‖z_seq (sub j) s y‖ ^ 2‖ ≤ _
                        have hpt : (fun y : Space3 => ‖‖z_seq (sub j) s y‖ ^ 2‖) = fun y => ‖z_seq (sub j) s y‖ ^ 2 := by
                          funext y; exact Real.norm_of_nonneg (sq_nonneg _)
                        rw [hpt]; exact hz_ball_j (sub j) s ⟨hs.1.le, hs.2.le⟩ Rη (by linarith [Real.sqrt_le_sqrt hs.2.le, Real.sqrt_one]) hRη_pos
                    have hsub_σ : Set.Ioo (σ_seq (sub j)) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
                      Set.Ioo_subset_Ioo_left (div_nonneg (ht_pos (φ j)).1.le (lt_trans (ht_pos (φ j)).1 (hε_lt_t (sub j))).le)
                    have hind : MemLp ((Set.Ioo (σ_seq (sub j)) 1 ×ˢ (Set.univ : Set Space3)).indicator
                        (fun sy : ℝ × Space3 => z_seq (sub j) sy.1 sy.2)) 2
                        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                      have hint_set : (Set.Ioo (σ_seq (sub j)) 1 ×ˢ (Set.univ : Set Space3)) ∩
                          (Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Space3) Rη) =
                          Set.Ioo (σ_seq (sub j)) 1 ×ˢ Metric.ball (0 : Space3) Rη := by
                        ext ⟨s, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
                        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsub_σ h1, h3⟩⟩
                      have hrest_eq : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))).restrict
                          (Set.Ioo (σ_seq (sub j)) 1 ×ˢ (Set.univ : Set Space3)) =
                          (volume.restrict (Set.Ioo (σ_seq (sub j)) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη)) := by
                        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
                          hint_set, ← Measure.prod_restrict]
                      have hmeas : AEStronglyMeasurable ((Set.Ioo (σ_seq (sub j)) 1 ×ˢ (Set.univ : Set Space3)).indicator
                          (fun sy : ℝ × Space3 => z_seq (sub j) sy.1 sy.2))
                          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                        rw [aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ), hrest_eq]
                        exact hzm.aestronglyMeasurable
                      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
                      have hi : Integrable ((Set.Ioo (σ_seq (sub j)) 1 ×ˢ (Set.univ : Set Space3)).indicator
                          (fun sy : ℝ × Space3 => ‖z_seq (sub j) sy.1 sy.2‖ ^ 2))
                          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                        rw [integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
                        show Integrable _ _
                        rw [hrest_eq]; exact hzm.norm.integrable_sq
                      refine hi.congr (Filter.Eventually.of_forall fun sy => ?_)
                      by_cases hmem : sy ∈ Set.Ioo (σ_seq (sub j)) 1 ×ˢ (Set.univ : Set Space3) <;> simp [hmem]
                    refine hind.ae_eq ?_
                    have hne_end : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ_seq (sub j) :=
                      ae_restrict_of_ae (by rw [ae_iff]; simp)
                    have hprod_ne : ∀ᵐ sy ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))),
                        sy.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ sy.1 ≠ σ_seq (sub j) := by
                      rw [Measure.ae_prod_iff_ae_ae]
                      · filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_end] with s hs hne
                        exact Filter.Eventually.of_forall fun _ => ⟨hs, hne⟩
                      · exact (measurableSet_Ioo.diff (measurableSet_singleton _)).preimage measurable_fst
                    filter_upwards [hprod_ne] with sy ⟨hsy1, hne⟩
                    by_cases hgt : σ_seq (sub j) < sy.1
                    · simp [Set.indicator_of_mem, hgt, hsy1.2, hgt.le, hsy1.2.le]
                    · have hlt : sy.1 < σ_seq (sub j) := lt_of_le_of_ne (not_lt.mp hgt) hne
                      simp [Set.indicator_of_notMem, not_lt.mpr hlt.le, not_le.mpr hlt]
                  have h2 : MemLp (fun sy : ℝ × Space3 => if sy.1 ∈ Set.Icc σ 1 then z sy.1 sy.2 else 0) 2
                      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                    have hind : MemLp ((Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3)).indicator
                        (fun sy : ℝ × Space3 => z sy.1 sy.2)) 2
                        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                      have hint_set : (Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3)) ∩
                          (Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Space3) Rη) =
                          Set.Ioo σ 1 ×ˢ Metric.ball (0 : Space3) Rη := by
                        ext ⟨s, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
                        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, Set.Ioo_subset_Ioo_left hσ0 h1, h3⟩⟩
                      have hrest_eq : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))).restrict
                          (Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3)) =
                          (volume.restrict (Set.Ioo σ 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη)) := by
                        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
                          hint_set, ← Measure.prod_restrict]
                      have hmeas : AEStronglyMeasurable ((Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3)).indicator
                          (fun sy : ℝ × Space3 => z sy.1 sy.2))
                          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                        rw [aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ), hrest_eq]
                        exact (hz_prod_mem Rη hRη_pos).aestronglyMeasurable
                      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
                      have hi : Integrable ((Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3)).indicator
                          (fun sy : ℝ × Space3 => ‖z sy.1 sy.2‖ ^ 2))
                          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))) := by
                        rw [integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
                        show Integrable _ _
                        rw [hrest_eq]; exact (hz_prod_mem Rη hRη_pos).norm.integrable_sq
                      refine hi.congr (Filter.Eventually.of_forall fun sy => ?_)
                      by_cases hmem : sy ∈ Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3) <;> simp [hmem]
                    refine hind.ae_eq ?_
                    have hne_end : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ :=
                      ae_restrict_of_ae (by rw [ae_iff]; simp)
                    have hprod_ne : ∀ᵐ sy ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))),
                        sy.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ sy.1 ≠ σ := by
                      rw [Measure.ae_prod_iff_ae_ae]
                      · filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_end] with s hs hne
                        exact Filter.Eventually.of_forall fun _ => ⟨hs, hne⟩
                      · exact (measurableSet_Ioo.diff (measurableSet_singleton _)).preimage measurable_fst
                    filter_upwards [hprod_ne] with sy ⟨hsy1, hne⟩
                    by_cases hgt : σ < sy.1
                    · simp [Set.indicator_of_mem, hgt, hsy1.2, hgt.le, hsy1.2.le]
                    · have hlt : sy.1 < σ := lt_of_le_of_ne (not_lt.mp hgt) hne
                      simp [Set.indicator_of_notMem, not_lt.mpr hlt.le, not_le.mpr hlt]
                  exact (h1.sub h2).norm.integrable_sq
                have hcongr_t : ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη, ‖z_seq (sub j) s y - z s y‖ ^ 2 =
                    ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη,
                      ‖(if s ∈ Set.Icc (σ_seq (sub j)) 1 then z_seq (sub j) s y else 0) -
                       (if s ∈ Set.Icc σ 1 then z s y else 0)‖ ^ 2 := by
                  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
                  have h1 : s ∈ Set.Icc (σ_seq (sub j)) 1 := ⟨(lt_trans hj_σ hs.1).le, hs.2.le⟩
                  have h2 : s ∈ Set.Icc σ 1 := ⟨(lt_trans hs_mid_gt hs.1).le, hs.2.le⟩
                  simp [h1, h2]
                rw [hcongr_t]
                exact setIntegral_mono_set hbig_int.integral_prod_left
                  (Filter.Eventually.of_forall fun _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
                  (Filter.Eventually.of_forall hsub_t)
              let I_lim : ℝ := ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη,
                (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                 - ∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z s y r0 k0 *
                     partialDerivScalar k0 (fun u => η (s, u) r0) y)
              have htarget_eq : ∫ s in Set.Ioo σ 1, ∫ y : Space3,
                  (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                   - ∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z s y r0 k0 *
                       partialDerivScalar k0 (fun u => η (s, u) r0) y) = I_lim := by
                have hinner : ∀ s : ℝ, ∫ y : Space3,
                    (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                     - ∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z s y r0 k0 *
                         partialDerivScalar k0 (fun u => η (s, u) r0) y) =
                    ∫ y in Metric.ball (0 : Space3) Rη,
                      (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                       - ∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z s y r0 k0 *
                           partialDerivScalar k0 (fun u => η (s, u) r0) y) := fun s => by
                  symm; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
                    rcases hvanish s y (Or.inr hy) with ⟨h1, h2, h3⟩; simp [h1, h2, h3]
                simp_rw [hinner]
                dsimp only [I_lim]
                rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
                congr 1; funext s
                by_cases hsm : s ∈ Set.Ioo s_mid 1
                · rw [Set.indicator_of_mem (Set.Ioo_subset_Ioo_left hs_mid_gt.le hsm), Set.indicator_of_mem hsm]
                · by_cases hsσ : s ∈ Set.Ioo σ 1
                  · rw [Set.indicator_of_mem hsσ, Set.indicator_of_notMem hsm]
                    have h0 : ∀ y, (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                      - ∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z s y r0 k0 *
                          partialDerivScalar k0 (fun u => η (s, u) r0) y) = 0 := fun y => by
                      rcases hvanish s y (Or.inl hsm) with ⟨h1, h2, h3⟩; simp [h1, h2, h3]
                    simp_rw [h0]; simp
                  · rw [Set.indicator_of_notMem hsσ, Set.indicator_of_notMem hsm]
              rw [htarget_eq]
              suffices hle_all : ∀ δ : ℝ, 0 < δ → |I_lim| < δ by
                by_contra hne
                exact lt_irrefl |I_lim| (hle_all |I_lim| (abs_pos.mpr hne))
              intro δ hδ
              let μ_box := (volume.restrict (Set.Ioo s_mid 1)).prod (volume.restrict (Metric.ball (0 : Space3) Rη))
              have : IsFiniteMeasure (volume.restrict (Set.Ioo s_mid 1)) :=
                ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
              have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) Rη)) :=
                ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
              have : IsFiniteMeasure μ_box := inferInstance
              let V_box : ℝ := (μ_box Set.univ).toReal
              have hVbox_nn : 0 ≤ V_box := ENNReal.toReal_nonneg
              rcases Section4PartB.multiDefectTensor_uniform_L2_bound c θ cfg with ⟨CD, hCD, hCD_bd⟩
              let C_z : ℝ := M * Rη ^ d
              let C_z1 : ℝ := M * (Rη + 1) ^ d
              let δ_z : ℝ := (δ / (4 * (M_all + 18 * M_all ^ 2) * Real.sqrt (V_box + 1) + 1)) ^ 2
              let δ_V : ℝ := δ / (4 * (18 * M_all * C_z * Real.sqrt (V_box + 1)) + 1)
              rcases Section4PartB.multiApproxProfile_rescaled_tendsto c θ cfg i hs_mid_pos hRη_pos δ_V (by positivity) with
                ⟨r0, hr0, hV_unif⟩
              have hsq_zero : Filter.Tendsto (fun j => Real.sqrt (t (φ j))) Filter.atTop (nhds 0) := by
                have h1 : Filter.Tendsto (fun j => Real.sqrt (t (ψ2 (sub j)))) Filter.atTop (nhds (Real.sqrt 0)) :=
                  Real.continuous_sqrt.continuousAt.tendsto.comp (ht2_zero.comp hsub_mono.tendsto_atTop)
                rw [Real.sqrt_zero] at h1
                exact h1
              have hev_r0 : ∀ᶠ j in Filter.atTop, Real.sqrt (t (φ j)) < r0 :=
                hsq_zero.eventually (gt_mem_nhds hr0)
              have hev_z : ∀ᶠ j in Filter.atTop,
                  ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη, ‖z_seq (sub j) s y - z s y‖ ^ 2 < δ_z :=
                hz_L2_diff.eventually (gt_mem_nhds (by dsimp [δ_z]; positivity))
              have hev_nl : ∀ᶠ j in Filter.atTop,
                  (t (φ j)) ^ a * (9 * M_all * C_z * C_z1) < δ / 4 := by
                have ht_a : Filter.Tendsto (fun j => (t (φ j)) ^ a * (9 * M_all * C_z * C_z1)) Filter.atTop (nhds 0) := by
                  have h1 : Filter.Tendsto (fun j => (t (φ j)) ^ a) Filter.atTop (nhds ((0 : ℝ) ^ a)) :=
                    (Real.continuous_rpow_const ha_pos.le).continuousAt.tendsto.comp (ht2_zero.comp hsub_mono.tendsto_atTop)
                  rw [Real.zero_rpow ha_pos.ne'] at h1; simpa using h1.mul_const (9 * M_all * C_z * C_z1)
                exact ht_a.eventually (gt_mem_nhds (by positivity))
              have hev_def : ∀ᶠ j in Filter.atTop,
                  (t (φ j)) ^ ((1 : ℝ) / 4 - a) * (9 * M_all * Real.sqrt (V_box + 1) * Real.sqrt CD) < δ / 4 := by
                have hpos_e : 0 < (1 : ℝ) / 4 - a := by linarith
                have ht_e : Filter.Tendsto (fun j => (t (φ j)) ^ ((1 : ℝ) / 4 - a) *
                    (9 * M_all * Real.sqrt (V_box + 1) * Real.sqrt CD)) Filter.atTop (nhds 0) := by
                  have h1 : Filter.Tendsto (fun j => (t (φ j)) ^ ((1 : ℝ) / 4 - a)) Filter.atTop
                      (nhds ((0 : ℝ) ^ ((1 : ℝ) / 4 - a))) :=
                    (Real.continuous_rpow_const hpos_e.le).continuousAt.tendsto.comp (ht2_zero.comp hsub_mono.tendsto_atTop)
                  rw [Real.zero_rpow hpos_e.ne'] at h1; simpa using h1.mul_const _
                exact ht_e.eventually (gt_mem_nhds (by positivity))
              obtain ⟨j, hj_σ, hj_r0, hj_z, hj_nl, hj_def⟩ :=
                (hev_σ.and (hev_r0.and (hev_z.and (hev_nl.and hev_def)))).exists
              have hsub_j : tsupport η ⊆ Set.Ioo (σ_seq (sub j)) 1 ×ˢ (Set.univ : Set Space3) := fun q hq =>
                ⟨⟨lt_trans hj_σ (hη_in_box q hq).1, (hη_in_box q hq).2.1⟩, Set.mem_univ _⟩
              have hd_j := (hF_props (sub j)).2.2.1 η hη_cd hη_supp hsub_j
              have htj : 0 < t (φ j) := lt_trans (ht_pos (φ j)).1 (hε_lt_t (sub j))
              have hrj : 0 < Real.sqrt (t (φ j)) := Real.sqrt_pos.mpr htj
              have hhj : 0 < h (φ j) := (ht_pos (φ j)).2.2.2.1
              have hδj_pos : 0 < h (φ j) / Real.sqrt (t (φ j)) := div_pos hhj hrj
              have hδj_le1 : h (φ j) / Real.sqrt (t (φ j)) ≤ 1 := by
                rw [div_le_one hrj]; exact (ht_pos (φ j)).2.2.2.2.trans (Real.sqrt_le_sqrt (hε_lt_t (sub j)).le)
              have hd_box : ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη,
                  (-inner ℝ (z_seq (sub j) s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                   - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                       ((t (φ j)) ^ a * outerProd (z_seq (sub j) s y) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) s) y) r0 k0
                        + outerProd (z_seq (sub j) s y) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * s)
                            (cfg.centers i + Real.sqrt (t (φ j)) • y)) r0 k0
                        + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * s)
                            (cfg.centers i + Real.sqrt (t (φ j)) • y)) (z_seq (sub j) s y) r0 k0
                        + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s)
                            (cfg.centers i + Real.sqrt (t (φ j)) • y) r0 k0) *
                       partialDerivScalar k0 (fun u => η (s, u) r0) y) = 0 := by
                rw [← hd_j]
                have hdrop_p : ∀ s y, ((Real.sqrt (t (ψ2 (sub j)))) ^ (2 - 2 * a) * p (ψ2 (sub j)) (t (ψ2 (sub j)) * s)
                    (cfg.centers i + Real.sqrt (t (ψ2 (sub j))) • y)) * divVec (fun u => η (s, u)) y = 0 := fun s y => by
                  rw [hη_div s y, mul_zero]
                simp_rw [hdrop_p, sub_zero]
                have hinner_j : ∀ s : ℝ, ∫ y : Space3,
                    (-inner ℝ (z_seq (sub j) s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                     - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                         ((t (φ j)) ^ a * outerProd (z_seq (sub j) s y) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) s) y) r0 k0
                          + outerProd (z_seq (sub j) s y) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * s)
                              (cfg.centers i + Real.sqrt (t (φ j)) • y)) r0 k0
                          + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * s)
                              (cfg.centers i + Real.sqrt (t (φ j)) • y)) (z_seq (sub j) s y) r0 k0
                          + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s)
                              (cfg.centers i + Real.sqrt (t (φ j)) • y) r0 k0) *
                         partialDerivScalar k0 (fun u => η (s, u) r0) y) =
                    ∫ y in Metric.ball (0 : Space3) Rη,
                      (-inner ℝ (z_seq (sub j) s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                       - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                           ((t (φ j)) ^ a * outerProd (z_seq (sub j) s y) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) s) y) r0 k0
                            + outerProd (z_seq (sub j) s y) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * s)
                                (cfg.centers i + Real.sqrt (t (φ j)) • y)) r0 k0
                            + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * s)
                                (cfg.centers i + Real.sqrt (t (φ j)) • y)) (z_seq (sub j) s y) r0 k0
                            + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s)
                                (cfg.centers i + Real.sqrt (t (φ j)) • y) r0 k0) *
                           partialDerivScalar k0 (fun u => η (s, u) r0) y) := fun s => by
                  symm; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
                    rcases hvanish s y (Or.inr hy) with ⟨h1, h2, h3⟩; simp [h1, h2, h3]
                dsimp only [φ, Function.comp_apply] at hinner_j
                change ∫ s in Set.Ioo s_mid 1, _ = ∫ s in Set.Ioo (σ_seq (sub j)) 1, _
                simp_rw [hinner_j]
                rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
                congr 1; funext s
                by_cases hsm : s ∈ Set.Ioo s_mid 1
                · rw [Set.indicator_of_mem hsm, Set.indicator_of_mem (Set.Ioo_subset_Ioo_left hj_σ.le hsm)]; rfl
                · by_cases hsj : s ∈ Set.Ioo (σ_seq (sub j)) 1
                  · rw [Set.indicator_of_notMem hsm, Set.indicator_of_mem hsj]
                    have h0 : ∀ y, (-inner ℝ (z_seq (sub j) s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                      - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                          ((t (ψ2 (sub j))) ^ a * outerProd (z_seq (sub j) s y) (mollify ker (h (ψ2 (sub j)) / Real.sqrt (t (ψ2 (sub j)))) (z_seq (sub j) s) y) r0 k0
                           + outerProd (z_seq (sub j) s y) (Real.sqrt (t (ψ2 (sub j))) • multiApproxProfile c θ cfg (b (ψ2 (sub j))) (t (ψ2 (sub j)) * s)
                               (cfg.centers i + Real.sqrt (t (ψ2 (sub j))) • y)) r0 k0
                           + outerProd (Real.sqrt (t (ψ2 (sub j))) • multiApproxProfile c θ cfg (b (ψ2 (sub j))) (t (ψ2 (sub j)) * s)
                               (cfg.centers i + Real.sqrt (t (ψ2 (sub j))) • y)) (z_seq (sub j) s y) r0 k0
                           + (t (ψ2 (sub j))) ^ (1 - a) * multiDefectTensor c θ cfg (b (ψ2 (sub j))) (t (ψ2 (sub j)) * s)
                               (cfg.centers i + Real.sqrt (t (ψ2 (sub j))) • y) r0 k0) *
                          partialDerivScalar k0 (fun u => η (s, u) r0) y) = 0 := fun y => by
                      rcases hvanish s y (Or.inl hsm) with ⟨h1, h2, h3⟩; simp [h1, h2, h3]
                    simp_rw [h0]; simp
                  · rw [Set.indicator_of_notMem hsm, Set.indicator_of_notMem hsj]
              have hsub_s : Set.Ioo s_mid 1 ⊆ Set.Ioo (σ_seq (sub j)) 1 := Set.Ioo_subset_Ioo_left hj_σ.le
              have hsub_σ' : Set.Ioo s_mid 1 ⊆ Set.Ioo σ 1 := Set.Ioo_subset_Ioo_left hs_mid_gt.le
              have hz_box_mem : MemLp (fun sy : ℝ × Space3 => z sy.1 sy.2) 2 μ_box :=
                (hz_prod_mem Rη hRη_pos).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_σ' le_rfl) le_rfl)
              have hzj_box_mem : MemLp (fun sy : ℝ × Space3 => z_seq (sub j) sy.1 sy.2) 2 μ_box := by
                refine (memLp_two_iff_integrable_sq_norm
                  ((hz_asm (sub j)).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_s le_rfl) Measure.restrict_le_self))).mpr ?_
                refine (integrable_prod_iff (((hz_asm (sub j)).mono_measure
                  (Measure.prod_mono (Measure.restrict_mono hsub_s le_rfl) Measure.restrict_le_self)).norm.pow 2)).mpr ⟨?_, ?_⟩
                · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                  exact (((Lp.memLp (zH_seq (sub j) s).1).ae_eq (hzH_ae (sub j) s ⟨(lt_trans hj_σ hs.1).le, hs.2.le⟩)).norm.integrable_sq).integrableOn
                · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_z ^ 2)).mono'
                    ((((hz_asm (sub j)).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_s le_rfl) Measure.restrict_le_self)).norm.pow 2).norm.integral_prod_right') ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
                  change ∫ y in Metric.ball (0 : Space3) Rη, ‖‖z_seq (sub j) s y‖ ^ 2‖ ≤ _
                  have hpt : (fun y : Space3 => ‖‖z_seq (sub j) s y‖ ^ 2‖) = fun y => ‖z_seq (sub j) s y‖ ^ 2 := by
                    funext y; exact Real.norm_of_nonneg (sq_nonneg _)
                  rw [hpt]; exact hz_ball_j (sub j) s ⟨(lt_trans hj_σ hs.1).le, hs.2.le⟩ Rη
                    (by linarith [Real.sqrt_le_sqrt hs.2.le, Real.sqrt_one]) hRη_pos
              have hint_lim_box : Integrable (fun sy : ℝ × Space3 =>
                  -inner ℝ (z sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2)
                  - ∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z sy.1 sy.2 r0 k0 *
                      partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) μ_box := by
                have h1 : Integrable (fun sy : ℝ × Space3 =>
                    inner ℝ (z sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2)) μ_box :=
                  ((hz_box_mem.norm.integrable one_le_two).const_mul M_all).mono'
                    (hz_box_mem.aestronglyMeasurable.inner (hdt_cd.continuous.add hlap_cd.continuous).aestronglyMeasurable)
                    (by dsimp only [μ_box]; rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with sy hsy
                        rw [Real.norm_eq_abs]
                        exact (abs_real_inner_le_norm _ _).trans (by
                          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMlin_le sy ⟨⟨hsy.1.1.le, hsy.1.2.le⟩, Metric.ball_subset_closedBall hsy.2⟩) (norm_nonneg _)))
                have h2 : Integrable (fun sy : ℝ × Space3 => ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                    linearDriftTensor c z sy.1 sy.2 r0 k0 * partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) μ_box := by
                  refine integrable_finsetSum _ fun r0 _ => integrable_finsetSum _ fun k0 _ => ?_
                  have hu_m : AEStronglyMeasurable (fun sy : ℝ × Space3 => uStar c sy.1 sy.2) μ_box := by
                    have hsub_u : Set.Ioo s_mid 1 ×ˢ Metric.ball (0 : Space3) Rη ⊆ Set.Icc s_mid 1 ×ˢ Set.univ :=
                      Set.prod_mono Set.Ioo_subset_Icc_self (Set.subset_univ _)
                    have hm := ((Section4PartB.continuousOn_uStar c hs_mid_pos).mono hsub_u).aestronglyMeasurable
                      (μ := (volume : Measure ℝ).prod (volume : Measure Space3))
                      (measurableSet_Ioo.prod measurableSet_ball)
                    dsimp only [μ_box]; rwa [Measure.prod_restrict]
                  refine ((hz_box_mem.norm.integrable one_le_two).const_mul (2 * M_all * M_all)).mono'
                    ((((((EuclideanSpace.proj (𝕜 := ℝ) r0).continuous.comp_aestronglyMeasurable hu_m).mul
                      ((EuclideanSpace.proj (𝕜 := ℝ) k0).continuous.comp_aestronglyMeasurable hz_box_mem.aestronglyMeasurable)).add
                      (((EuclideanSpace.proj (𝕜 := ℝ) r0).continuous.comp_aestronglyMeasurable hz_box_mem.aestronglyMeasurable).mul
                      ((EuclideanSpace.proj (𝕜 := ℝ) k0).continuous.comp_aestronglyMeasurable hu_m)))).mul
                      (hpart_cd r0 k0).continuous.aestronglyMeasurable) ?_
                  dsimp only [μ_box]; rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with sy hsy
                  have hsy_box : sy ∈ Kbox := ⟨⟨hsy.1.1.le, hsy.1.2.le⟩, Metric.ball_subset_closedBall hsy.2⟩
                  rw [Real.norm_eq_abs, abs_mul]
                  have hd_abs : |linearDriftTensor c z sy.1 sy.2 r0 k0| ≤ 2 * M_all * ‖z sy.1 sy.2‖ := by
                    unfold linearDriftTensor outerProd
                    have ha1 : |uStar c sy.1 sy.2 r0| ≤ M_all :=
                      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (uStar c sy.1 sy.2) r0) (hMu_le sy hsy_box)
                    have ha2 : |uStar c sy.1 sy.2 k0| ≤ M_all :=
                      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (uStar c sy.1 sy.2) k0) (hMu_le sy hsy_box)
                    have hb1 : |z sy.1 sy.2 k0| ≤ ‖z sy.1 sy.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z sy.1 sy.2) k0
                    have hb2 : |z sy.1 sy.2 r0| ≤ ‖z sy.1 sy.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z sy.1 sy.2) r0
                    have hp1 : |uStar c sy.1 sy.2 r0 * z sy.1 sy.2 k0| ≤ M_all * ‖z sy.1 sy.2‖ := by rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) hMall_pos.le
                    have hp2 : |z sy.1 sy.2 r0 * uStar c sy.1 sy.2 k0| ≤ M_all * ‖z sy.1 sy.2‖ := by rw [abs_mul, mul_comm]; exact mul_le_mul ha2 hb2 (abs_nonneg _) hMall_pos.le
                    linarith [abs_add_le (uStar c sy.1 sy.2 r0 * z sy.1 sy.2 k0) (z sy.1 sy.2 r0 * uStar c sy.1 sy.2 k0)]
                  calc |linearDriftTensor c z sy.1 sy.2 r0 k0| * |partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2|
                      ≤ (2 * M_all * ‖z sy.1 sy.2‖) * M_all := mul_le_mul hd_abs (hMpt_le r0 k0 sy hsy_box) (abs_nonneg _) (by positivity)
                    _ = 2 * M_all * M_all * ‖z sy.1 sy.2‖ := by ring
                exact h1.neg.sub h2
              have hint_j_box : Integrable (fun sy : ℝ × Space3 =>
                  -inner ℝ (z_seq (sub j) sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2)
                  - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                      ((t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                       + outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2)) r0 k0
                       + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2)) (z_seq (sub j) sy.1 sy.2) r0 k0
                       + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                      partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) μ_box := by
                have h1 : Integrable (fun sy : ℝ × Space3 =>
                    inner ℝ (z_seq (sub j) sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2)) μ_box :=
                  ((hzj_box_mem.norm.integrable one_le_two).const_mul M_all).mono'
                    (hzj_box_mem.aestronglyMeasurable.inner (hdt_cd.continuous.add hlap_cd.continuous).aestronglyMeasurable)
                    (by dsimp only [μ_box]; rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with sy hsy
                        rw [Real.norm_eq_abs]
                        exact (abs_real_inner_le_norm _ _).trans (by
                          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMlin_le sy ⟨⟨hsy.1.1.le, hsy.1.2.le⟩, Metric.ball_subset_closedBall hsy.2⟩) (norm_nonneg _)))
                have h2 : Integrable (fun sy : ℝ × Space3 => ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                    ((t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                     + outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2)) r0 k0
                     + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2)) (z_seq (sub j) sy.1 sy.2) r0 k0
                     + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                    partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) μ_box := by
                  refine integrable_finsetSum _ fun r0 _ => integrable_finsetSum _ fun k0 _ => ?_
                  have hF_m := ((hF_props (sub j)).1 r0 k0).mono_measure
                    (Measure.prod_mono (Measure.restrict_mono hsub_s le_rfl)
                      (Measure.restrict_le_self (s := Metric.ball (0 : Space3) Rη)))
                  exact ((hF_m.norm.integrable one_le_two).const_mul M_all).mono'
                    (hF_m.aestronglyMeasurable.mul (hpart_cd r0 k0).continuous.aestronglyMeasurable)
                    (by dsimp only [μ_box]; rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with sy hsy
                        rw [Real.norm_eq_abs, abs_mul, mul_comm]
                        exact mul_le_mul_of_nonneg_right (hMpt_le r0 k0 sy ⟨⟨hsy.1.1.le, hsy.1.2.le⟩, Metric.ball_subset_closedBall hsy.2⟩) (abs_nonneg _))
                exact h1.neg.sub h2
              have hI_diff : I_lim = ∫ sy : ℝ × Space3,
                  ((inner ℝ (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2))
                   + ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                       ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                         + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                        + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                            (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                         + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                            (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                        + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                        + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                            (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                       partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) ∂μ_box := by
                have h1 : I_lim = I_lim - 0 := (sub_zero _).symm
                rw [h1, ← hd_box]
                dsimp [I_lim]
                rw [← integral_prod _ hint_lim_box, ← integral_prod _ hint_j_box, ← integral_sub hint_lim_box hint_j_box]
                congr 1; funext sy
                rw [inner_sub_left]
                have hsum_sub : (∑ r0 : Fin 3, ∑ k0 : Fin 3,
                    ((t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                     + outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2)) r0 k0
                     + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2)) (z_seq (sub j) sy.1 sy.2) r0 k0
                     + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                    partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) -
                    (∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z sy.1 sy.2 r0 k0 *
                      partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) =
                    ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                      ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                        + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                       + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                        + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                       + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                       + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                      partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2 := by
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r0 _ => ?_
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k0 _ => ?_
                  unfold linearDriftTensor outerProd; simp only [PiLp.sub_apply]; ring
                linarith
              have hpt_diff : ∀ sy ∈ Set.Ioo s_mid 1 ×ˢ Metric.ball (0 : Space3) Rη,
                  ‖((inner ℝ (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2))
                    + ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                        ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                          + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                         + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                             (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                          + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                             (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                         + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                         + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                             (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                        partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2)‖ ≤
                  (M_all + 18 * M_all ^ 2) * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖
                  + 18 * M_all * δ_V * ‖z_seq (sub j) sy.1 sy.2‖
                  + 9 * M_all * (t (φ j)) ^ a * (‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖)
                  + M_all * (t (φ j)) ^ (1 - a) * ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                      |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| := by
                intro sy hsy
                have hsy_box : sy ∈ Kbox := ⟨⟨hsy.1.1.le, hsy.1.2.le⟩, Metric.ball_subset_closedBall hsy.2⟩
                have hV_sm : ‖Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                    (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2‖ < δ_V := by
                  have h1 := hV_unif (Real.sqrt (t (φ j))) hrj hj_r0 (b (φ j)) sy.1 hsy.1.1.le hsy.1.2.le sy.2 (Metric.ball_subset_closedBall hsy.2)
                  simpa [Real.sq_sqrt htj.le] using h1
                rw [Real.norm_eq_abs]
                have h1 : |inner ℝ (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2)| ≤
                    M_all * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ :=
                  (abs_real_inner_le_norm _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMlin_le sy hsy_box) (norm_nonneg _))
                have h2_rk : ∀ r0 k0 : Fin 3,
                    |((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                       + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                      + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                          (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                       + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                          (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                      + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                      + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                          (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                     partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2| ≤
                    2 * M_all ^ 2 * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖
                    + 2 * M_all * δ_V * ‖z_seq (sub j) sy.1 sy.2‖
                    + M_all * (t (φ j)) ^ a * (‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖)
                    + M_all * (t (φ j)) ^ (1 - a) * |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| := by
                  intro r0 k0
                  rw [abs_mul]
                  have houter_le : ∀ (u v : Space3) (p0 q0 : Fin 3), |outerProd u v p0 q0| ≤ ‖u‖ * ‖v‖ := fun u v p0 q0 => by
                    unfold outerProd; rw [abs_mul]
                    exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u p0)
                      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v q0) (abs_nonneg _) (norm_nonneg _)
                  have ht1_le : |outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0 +
                      outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0| ≤
                      2 * M_all * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ := by
                    have ha : |outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0| ≤
                        M_all * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ :=
                      (houter_le _ _ r0 k0).trans (mul_le_mul_of_nonneg_right (hMu_le sy hsy_box) (norm_nonneg _))
                    have hb : |outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0| ≤
                        M_all * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ :=
                      (houter_le _ _ r0 k0).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMu_le sy hsy_box) (norm_nonneg _))
                    linarith [abs_add_le (outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0)
                      (outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)]
                  have ht2_le : |outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                        (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0 +
                      outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                        (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0| ≤
                      2 * δ_V * ‖z_seq (sub j) sy.1 sy.2‖ := by
                    have ha : |outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                        (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0| ≤
                        δ_V * ‖z_seq (sub j) sy.1 sy.2‖ :=
                      (houter_le _ _ r0 k0).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hV_sm.le (norm_nonneg _))
                    have hb : |outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                        (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0| ≤
                        δ_V * ‖z_seq (sub j) sy.1 sy.2‖ :=
                      (houter_le _ _ r0 k0).trans (mul_le_mul_of_nonneg_right hV_sm.le (norm_nonneg _))
                    linarith [abs_add_le (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                        (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0)
                      (outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                        (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)]
                  have ht3_le : |(t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0| ≤
                      (t (φ j)) ^ a * (‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖) := by
                    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos htj a)]
                    exact mul_le_mul_of_nonneg_left (houter_le _ _ r0 k0) (Real.rpow_nonneg htj.le a)
                  have ht4_le : |(t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| =
                      (t (φ j)) ^ (1 - a) * |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| := by
                    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos htj _)]
                  have hsum4 : |(outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                        + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                       + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                        + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                       + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                       + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| ≤
                      2 * M_all * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖
                      + 2 * δ_V * ‖z_seq (sub j) sy.1 sy.2‖
                      + (t (φ j)) ^ a * (‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖)
                      + (t (φ j)) ^ (1 - a) * |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| := by
                    linarith [abs_add_le ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                        + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                       + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                        + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                       + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0)
                       ((t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0),
                      abs_add_le ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                        + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                       + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                        + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0))
                       ((t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0),
                      abs_add_le (outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                        + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                       (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                        + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)]
                  have hmul := mul_le_mul hsum4 (hMpt_le r0 k0 sy hsy_box) (abs_nonneg _) (by positivity)
                  linarith
                have h2_sum : |∑ r0 : Fin 3, ∑ k0 : Fin 3,
                    ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                      + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                     + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                      + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                     + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                     + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                    partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2| ≤
                    ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                      (2 * M_all ^ 2 * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖
                       + 2 * M_all * δ_V * ‖z_seq (sub j) sy.1 sy.2‖
                       + M_all * (t (φ j)) ^ a * (‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖)
                       + M_all * (t (φ j)) ^ (1 - a) * |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0|) :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r0 _ =>
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k0 _ => h2_rk r0 k0))
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h2_sum
                linarith [abs_add_le (inner ℝ (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2))
                  (∑ r0 : Fin 3, ∑ k0 : Fin 3,
                    ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                      + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                     + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                      + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                     + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                     + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                    partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2)]
              have hCS_box : ∀ {F : ℝ × Space3 → ℝ}, MemLp F 2 μ_box →
                  ∫ sy : ℝ × Space3, |F sy| ∂μ_box ≤ Real.sqrt (∫ sy : ℝ × Space3, (F sy) ^ 2 ∂μ_box) * Real.sqrt V_box := by
                intro F hF
                let f1 : MeasureTheory.Lp ℝ 2 μ_box := hF.norm.toLp (fun sy => ‖F sy‖)
                let f2 : MeasureTheory.Lp ℝ 2 μ_box := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
                have hi : inner ℝ f1 f2 = ∫ sy, |F sy| ∂μ_box := by
                  rw [L2.inner_def]; refine integral_congr_ae ?_
                  filter_upwards [hF.norm.coeFn_toLp, (memLp_const (1 : ℝ)).coeFn_toLp] with sy h1 h2
                  rw [h1, h2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, one_mul]
                have hn1 : ‖f1‖ = Real.sqrt (∫ sy, (F sy) ^ 2 ∂μ_box) := by
                  have hsq : ‖f1‖ ^ 2 = ∫ sy, (F sy) ^ 2 ∂μ_box := by
                    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
                    filter_upwards [hF.norm.coeFn_toLp] with sy h1
                    rw [h1, real_inner_self_eq_norm_sq, norm_norm, Real.norm_eq_abs, sq_abs]
                  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
                have hn2 : ‖f2‖ = Real.sqrt V_box := by
                  have hsq : ‖f2‖ ^ 2 = V_box := by
                    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
                    have hc : (fun sy => inner ℝ (f2 sy) (f2 sy)) =ᵐ[μ_box] fun _ => (1 : ℝ) := by
                      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with sy h2; rw [h2]; simp
                    rw [integral_congr_ae hc, integral_const, smul_eq_mul, mul_one, Measure.real]
                  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
                have hle := abs_real_inner_le_norm f1 f2
                rw [hi, hn1, hn2] at hle; exact (le_abs_self _).trans hle
              have hT1 : (M_all + 18 * M_all ^ 2) * ∫ sy : ℝ × Space3, ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ ∂μ_box < δ / 4 := by
                have h1 := hCS_box (hzj_box_mem.sub hz_box_mem).norm
                simp_rw [abs_of_nonneg (norm_nonneg _)] at h1
                rw [integral_prod _ (hzj_box_mem.sub hz_box_mem).norm.integrable_sq] at h1
                have hsq_lt : Real.sqrt (∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη, ‖z_seq (sub j) s y - z s y‖ ^ 2) <
                    Real.sqrt δ_z :=
                  Real.sqrt_lt_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _) hj_z
                have hsqrt_δz : Real.sqrt δ_z = δ / (4 * (M_all + 18 * M_all ^ 2) * Real.sqrt (V_box + 1) + 1) := by
                  dsimp [δ_z]; exact Real.sqrt_sq (by positivity)
                have hV_le : Real.sqrt V_box ≤ Real.sqrt (V_box + 1) := Real.sqrt_le_sqrt (by linarith)
                have hstep : ∫ sy : ℝ × Space3, ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ ∂μ_box ≤
                    (δ / (4 * (M_all + 18 * M_all ^ 2) * Real.sqrt (V_box + 1) + 1)) * Real.sqrt (V_box + 1) := by
                  rw [← hsqrt_δz]; exact h1.trans (mul_le_mul hsq_lt.le hV_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                calc (M_all + 18 * M_all ^ 2) * ∫ sy : ℝ × Space3, ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ ∂μ_box
                    ≤ (M_all + 18 * M_all ^ 2) * ((δ / (4 * (M_all + 18 * M_all ^ 2) * Real.sqrt (V_box + 1) + 1)) * Real.sqrt (V_box + 1)) :=
                      mul_le_mul_of_nonneg_left hstep (by positivity)
                  _ < δ / 4 := by
                      have hden : 0 < 4 * (M_all + 18 * M_all ^ 2) * Real.sqrt (V_box + 1) + 1 := by positivity
                      rw [show (M_all + 18 * M_all ^ 2) * (δ / (4 * (M_all + 18 * M_all ^ 2) * Real.sqrt (V_box + 1) + 1) * Real.sqrt (V_box + 1)) =
                          (δ * ((M_all + 18 * M_all ^ 2) * Real.sqrt (V_box + 1))) / (4 * (M_all + 18 * M_all ^ 2) * Real.sqrt (V_box + 1) + 1) by ring,
                        div_lt_div_iff₀ hden (by norm_num)]
                      nlinarith
              have hT2 : 18 * M_all * δ_V * ∫ sy : ℝ × Space3, ‖z_seq (sub j) sy.1 sy.2‖ ∂μ_box < δ / 4 := by
                have h1 := hCS_box hzj_box_mem.norm
                simp_rw [abs_of_nonneg (norm_nonneg _)] at h1
                rw [integral_prod _ hzj_box_mem.norm.integrable_sq] at h1
                have hL2_le : ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη, ‖z_seq (sub j) s y‖ ^ 2 ≤ C_z ^ 2 := by
                  have hmono := setIntegral_mono_on hzj_box_mem.norm.integrable_sq.integral_prod_left
                    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_z ^ 2)) measurableSet_Ioo fun s hs =>
                    hz_ball_j (sub j) s ⟨(lt_trans hj_σ hs.1).le, hs.2.le⟩ Rη (by linarith [Real.sqrt_le_sqrt hs.2.le, Real.sqrt_one]) hRη_pos
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_mid_lt1.le)] at hmono
                  have hlen : 1 - s_mid ≤ 1 := by linarith
                  nlinarith [sq_nonneg C_z]
                have hnz : Real.sqrt (∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη, ‖z_seq (sub j) s y‖ ^ 2) ≤ C_z := by
                  rw [← Real.sqrt_sq (by dsimp [C_z]; positivity : 0 ≤ C_z)]; exact Real.sqrt_le_sqrt hL2_le
                have hstep : ∫ sy : ℝ × Space3, ‖z_seq (sub j) sy.1 sy.2‖ ∂μ_box ≤ C_z * Real.sqrt (V_box + 1) :=
                  h1.trans (mul_le_mul hnz (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by dsimp [C_z]; positivity))
                calc 18 * M_all * δ_V * ∫ sy : ℝ × Space3, ‖z_seq (sub j) sy.1 sy.2‖ ∂μ_box
                    ≤ 18 * M_all * δ_V * (C_z * Real.sqrt (V_box + 1)) := mul_le_mul_of_nonneg_left hstep (by dsimp [δ_V, C_z]; positivity)
                  _ < δ / 4 := by
                      dsimp [δ_V]
                      have hden : 0 < 4 * (18 * M_all * C_z * Real.sqrt (V_box + 1)) + 1 := by dsimp [C_z]; positivity
                      rw [show 18 * M_all * (δ / (4 * (18 * M_all * C_z * Real.sqrt (V_box + 1)) + 1)) * (C_z * Real.sqrt (V_box + 1)) =
                          (δ * (18 * M_all * C_z * Real.sqrt (V_box + 1))) / (4 * (18 * M_all * C_z * Real.sqrt (V_box + 1)) + 1) by ring,
                        div_lt_div_iff₀ hden (by norm_num)]
                      nlinarith
              have hmoll_box_mem : MemLp (fun sy : ℝ × Space3 => mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) 2 μ_box := by
                rcases Section4PartB.norm_mollify_le_const_mul_norm ker hδj_pos with ⟨CK, hCK, hCK_bd⟩
                obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn (hzH_cont (sub j))
                have hm_asm : AEStronglyMeasurable (fun sy : ℝ × Space3 =>
                    mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) μ_box := by
                  let K : Space3 → ℝ := fun z0 => (h (φ j) / Real.sqrt (t (φ j))) ^ (-(3 : ℝ)) * ker.j ((h (φ j) / Real.sqrt (t (φ j)))⁻¹ • z0)
                  have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul _))
                  have hK3 : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => K (p.1.2 - p.2)) (μ_box.prod volume) :=
                    (hK_c.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable
                  have hz3 : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => z_seq (sub j) p.1.1 p.2) (μ_box.prod volume) := by
                    have hz_s : AEStronglyMeasurable (fun sy : ℝ × Space3 => z_seq (sub j) sy.1 sy.2)
                        ((volume.restrict (Set.Ioo s_mid 1)).prod (volume : Measure Space3)) :=
                      (hz_asm (sub j)).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_s le_rfl) le_rfl)
                    obtain ⟨f0, hf0_sm, hf0_ae⟩ := hz_s
                    refine ⟨fun p => f0 (p.1.1, p.2),
                      hf0_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd), ?_⟩
                    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hf0_ae
                    have hN_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo s_mid 1)),
                        (volume : Measure Space3) {y : Space3 | (s, y) ∈ N} = 0 := by
                      rw [Measure.prod_apply hN_meas,
                        lintegral_eq_zero_iff (measurable_measure_prodMk_left hN_meas)] at hN_zero
                      filter_upwards [hN_zero] with s hs; exact hs
                    let N3 : Set ((ℝ × Space3) × Space3) := (fun p => (p.1.1, p.2)) ⁻¹' N
                    have hN3_meas : MeasurableSet N3 :=
                      hN_meas.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
                    have hN3_zero : (μ_box.prod (volume : Measure Space3)) N3 = 0 := by
                      rw [Measure.prod_apply hN3_meas,
                        MeasureTheory.lintegral_prod _ (measurable_measure_prodMk_left hN3_meas).aemeasurable]
                      refine (lintegral_congr_ae ?_).trans lintegral_zero
                      filter_upwards [hN_s] with s hs
                      change ∫⁻ _x in Metric.ball (0 : Space3) Rη, (volume : Measure Space3) {y : Space3 | (s, y) ∈ N} = 0
                      simp [hs]
                    exact measure_mono_null (fun p hp => hN_sub hp) hN3_zero
                  exact (hK3.smul hz3).integral_prod_right'
                refine (memLp_const (CK * (max Mz 0 + 1))).mono' hm_asm ?_
                dsimp only [μ_box]; rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with sy hsy
                have hs_cc : sy.1 ∈ Set.Icc (σ_seq (sub j)) 1 := ⟨(lt_trans hj_σ hsy.1.1).le, hsy.1.2.le⟩
                rw [Section4PartB.mollify_congr_ae ker (h (φ j) / Real.sqrt (t (φ j))) (hzH_ae (sub j) sy.1 hs_cc).symm sy.2]
                have hle : ‖(zH_seq (sub j) sy.1).1‖ ≤ max Mz 0 + 1 := by
                  have h : ‖(zH_seq (sub j) sy.1).1‖ ≤ Mz := hMz sy.1 hs_cc; linarith [le_max_left Mz 0]
                exact (hCK_bd (zH_seq (sub j) sy.1).1 sy.2).trans (mul_le_mul_of_nonneg_left hle hCK.le)
              have hzm_int_box : Integrable (fun sy : ℝ × Space3 =>
                  ‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖) μ_box :=
                (hzj_box_mem.norm.integrable_sq.add hmoll_box_mem.norm.integrable_sq).mono'
                  (hzj_box_mem.norm.aestronglyMeasurable.mul hmoll_box_mem.norm.aestronglyMeasurable)
                  (Filter.Eventually.of_forall fun sy => by
                    change ‖‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖‖ ≤
                      ‖z_seq (sub j) sy.1 sy.2‖ ^ 2 + ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖ ^ 2
                    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                    nlinarith [sq_nonneg (‖z_seq (sub j) sy.1 sy.2‖ - ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖)])
              have hT3 : 9 * M_all * (t (φ j)) ^ a * ∫ sy : ℝ × Space3,
                  ‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖ ∂μ_box < δ / 4 := by
                rw [integral_prod _ hzm_int_box]
                have hslice : ∀ s ∈ Set.Ioo s_mid 1,
                    ∫ y in Metric.ball (0 : Space3) Rη, ‖z_seq (sub j) s y‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) s) y‖ ≤
                      C_z * C_z1 := fun s hs => by
                  have hs_cc : s ∈ Set.Icc (σ_seq (sub j)) 1 := ⟨(lt_trans hj_σ hs.1).le, hs.2.le⟩
                  have hz_s : MemLp (z_seq (sub j) s) 2 volume := (Lp.memLp (zH_seq (sub j) s).1).ae_eq (hzH_ae (sub j) s hs_cc)
                  have hm_s : MemLp (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) s)) 2 volume :=
                    (integral_mollify_sq_le ker hδj_pos hz_s).1
                  have hcs := Section4PartB.setIntegral_ball_mul_le_sqrt (R := Rη)
                    (hz_s.norm.restrict (s := Metric.ball (0 : Space3) Rη))
                    (hm_s.norm.restrict (s := Metric.ball (0 : Space3) Rη))
                  simp_rw [abs_of_nonneg (norm_nonneg _)] at hcs
                  have hnz : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖z_seq (sub j) s y‖ ^ 2) ≤ C_z := by
                    rw [← Real.sqrt_sq (by dsimp [C_z]; positivity : 0 ≤ C_z)]
                    exact Real.sqrt_le_sqrt (hz_ball_j (sub j) s hs_cc Rη (by linarith [Real.sqrt_le_sqrt hs.2.le, Real.sqrt_one]) hRη_pos)
                  have hnm : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) s) y‖ ^ 2) ≤ C_z1 := by
                    have h1 := integral_ball_mollify_sq_le ker hδj_pos hRη_pos 0 hz_s
                    have h2 : ∫ y in Metric.ball (0 : Space3) (Rη + h (φ j) / Real.sqrt (t (φ j))), ‖z_seq (sub j) s y‖ ^ 2 ≤
                        ∫ y in Metric.ball (0 : Space3) (Rη + 1), ‖z_seq (sub j) s y‖ ^ 2 :=
                      setIntegral_mono_set (hz_s.norm.integrable_sq).integrableOn
                        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                        (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
                    have h3 := hz_ball_j (sub j) s hs_cc (Rη + 1) (by linarith [Real.sqrt_le_sqrt hs.2.le, Real.sqrt_one]) (by positivity)
                    rw [← Real.sqrt_sq (by dsimp [C_z1]; positivity : 0 ≤ C_z1)]
                    exact Real.sqrt_le_sqrt ((h1.trans h2).trans h3)
                  exact hcs.trans (mul_le_mul hnz hnm (Real.sqrt_nonneg _) (by dsimp [C_z]; positivity))
                have hmono := setIntegral_mono_on hzm_int_box.integral_prod_left
                  (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_z * C_z1)) measurableSet_Ioo hslice
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_mid_lt1.le)] at hmono
                have hle_prod : ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη,
                    ‖z_seq (sub j) s y‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) s) y‖ ≤ C_z * C_z1 := by
                  have hlen : 1 - s_mid ≤ 1 := by linarith
                  have hnn : 0 ≤ C_z * C_z1 := by dsimp [C_z, C_z1]; positivity
                  nlinarith
                calc 9 * M_all * (t (φ j)) ^ a * ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη,
                        ‖z_seq (sub j) s y‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) s) y‖
                    ≤ 9 * M_all * (t (φ j)) ^ a * (C_z * C_z1) := mul_le_mul_of_nonneg_left hle_prod (by positivity)
                  _ = (t (φ j)) ^ a * (9 * M_all * C_z * C_z1) := by ring
                  _ < δ / 4 := hj_nl
              have hD_box_mem : ∀ r0 k0 : Fin 3, MemLp (fun sy : ℝ × Space3 =>
                  multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) 2 μ_box := by
                intro r0 k0
                have hDc : ContinuousOn (fun sy : ℝ × Space3 =>
                    multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) Kbox :=
                  (Section4PartB.continuousOn_multiDefectTensor c θ cfg (b (φ j)) (ht_pos (φ j)).1 r0 k0).comp
                    (f := fun sy : ℝ × Space3 => (t (φ j) * sy.1, cfg.centers i + Real.sqrt (t (φ j)) • sy.2))
                    ((continuous_const.mul continuous_fst).prodMk (continuous_const.add (continuous_const_smul _ |>.comp continuous_snd))).continuousOn
                    fun sy hsy => ⟨⟨by
                      have h1 := mul_le_mul_of_nonneg_left (le_trans hj_σ.le hsy.1.1) htj.le
                      dsimp only [σ_seq, φ, Function.comp_apply] at h1 ⊢
                      have htj' : 0 < t (ψ2 (sub j)) := htj
                      rwa [mul_div_cancel₀ _ htj'.ne'] at h1,
                      by nlinarith [hsy.1.2, (ht_pos (φ j)).2.2.1]⟩, Set.mem_univ _⟩
                obtain ⟨MD, hMD⟩ := hKbox.exists_bound_of_continuousOn hDc
                have hm : AEStronglyMeasurable (fun sy : ℝ × Space3 =>
                    multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) μ_box := by
                  have h1 := (hDc.mono (Set.prod_mono Set.Ioo_subset_Icc_self Metric.ball_subset_closedBall)).aestronglyMeasurable
                    (μ := (volume : Measure ℝ).prod (volume : Measure Space3))
                    (measurableSet_Ioo.prod measurableSet_ball)
                  dsimp only [μ_box]; rwa [Measure.prod_restrict]
                exact (memLp_const (max MD 0)).mono' hm (by
                  dsimp only [μ_box]; rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with sy hsy
                  exact (hMD sy ⟨⟨hsy.1.1.le, hsy.1.2.le⟩, Metric.ball_subset_closedBall hsy.2⟩).trans (le_max_left _ _))
              have hT4 : M_all * (t (φ j)) ^ (1 - a) * ∫ sy : ℝ × Space3, ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                  |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| ∂μ_box < δ / 4 := by
                have hD_rk_le : ∀ r0 k0 : Fin 3, ∫ sy : ℝ × Space3,
                    |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| ∂μ_box ≤
                    (t (φ j)) ^ (-(3 : ℝ) / 4) * Real.sqrt CD * Real.sqrt (V_box + 1) := by
                  intro r0 k0
                  have h1 := hCS_box (hD_box_mem r0 k0)
                  have hsq_int : Integrable (fun sy : ℝ × Space3 =>
                      (multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) ^ 2) μ_box :=
                    ((hD_box_mem r0 k0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun sy => by dsimp only; rw [Real.norm_eq_abs, sq_abs])
                  rw [integral_prod _ hsq_int] at h1
                  have hslice : ∀ s ∈ Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη,
                      (multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s) (cfg.centers i + Real.sqrt (t (φ j)) • y) r0 k0) ^ 2 ≤
                      (t (φ j)) ^ (-(3 : ℝ) / 2) * CD := fun s hs => by
                    have hts_pos : 0 < t (φ j) * s := mul_pos htj (lt_trans hs_mid_pos hs.1)
                    have hts_le1 : t (φ j) * s ≤ 1 := by nlinarith [hs.2, (ht_pos (φ j)).2.2.1]
                    rcases hCD_bd (b (φ j)) (t (φ j) * s) hts_pos hts_le1 with ⟨hD_m, hD_int⟩
                    have h0_int : Integrable (fun x : Space3 =>
                        (multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s) x r0 k0) ^ 2) volume :=
                      ((hD_m r0 k0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun x => by
                        change ‖multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s) x r0 k0‖ ^ 2 = _
                        rw [Real.norm_eq_abs, sq_abs])
                    have hsq0 : Integrable (fun y : Space3 =>
                        (multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s) (cfg.centers i + Real.sqrt (t (φ j)) • y) r0 k0) ^ 2) volume :=
                      (h0_int.comp_add_left (cfg.centers i)).comp_smul hrj.ne'
                    have hle1 := setIntegral_le_integral (s := Metric.ball (0 : Space3) Rη) hsq0 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                    rw [Section4PartB.integral_comp_add_smul_space3 (cfg.centers i) hrj
                      (fun x => (multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s) x r0 k0) ^ 2), smul_eq_mul] at hle1
                    have hcomp_le : ∫ x : Space3, (multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s) x r0 k0) ^ 2 ≤ CD := by
                      refine (integral_mono (((hD_m r0 k0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun x => by
                        dsimp only; rw [Real.norm_eq_abs, sq_abs]))
                        (integrable_finsetSum _ fun p0 _ => integrable_finsetSum _ fun q0 _ =>
                          ((hD_m p0 q0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun x => by
                            dsimp only; rw [Real.norm_eq_abs, sq_abs])) fun x => ?_).trans hD_int
                      dsimp only
                      exact le_trans (Finset.single_le_sum (fun q0 _ => sq_nonneg _) (Finset.mem_univ k0))
                        (Finset.single_le_sum (fun p0 _ => Finset.sum_nonneg fun q0 _ => sq_nonneg _) (Finset.mem_univ r0))
                    have hsq3 : (Real.sqrt (t (φ j))) ^ (-(3 : ℝ)) = (t (φ j)) ^ (-(3 : ℝ) / 2) := by
                      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htj.le]; congr 1; ring
                    rw [hsq3] at hle1
                    exact hle1.trans (mul_le_mul_of_nonneg_left hcomp_le (Real.rpow_nonneg htj.le _))
                  have hmono := setIntegral_mono_on hsq_int.integral_prod_left
                    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (t (φ j)) ^ (-(3 : ℝ) / 2) * CD)) measurableSet_Ioo hslice
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_mid_lt1.le)] at hmono
                  have htot_sq : ∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη,
                      (multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s) (cfg.centers i + Real.sqrt (t (φ j)) • y) r0 k0) ^ 2 ≤
                      (t (φ j)) ^ (-(3 : ℝ) / 2) * CD := by
                    have hlen : 1 - s_mid ≤ 1 := by linarith
                    have hnn : 0 ≤ (t (φ j)) ^ (-(3 : ℝ) / 2) * CD := by positivity
                    nlinarith
                  have hrt : Real.sqrt (∫ s in Set.Ioo s_mid 1, ∫ y in Metric.ball (0 : Space3) Rη,
                      (multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * s) (cfg.centers i + Real.sqrt (t (φ j)) • y) r0 k0) ^ 2) ≤
                      (t (φ j)) ^ (-(3 : ℝ) / 4) * Real.sqrt CD := by
                    have hr1 := Real.sqrt_le_sqrt htot_sq
                    rw [Real.sqrt_mul (Real.rpow_nonneg htj.le _), Real.sqrt_eq_rpow ((t (φ j)) ^ (-(3 : ℝ) / 2)),
                      ← Real.rpow_mul htj.le] at hr1
                    simpa [show (-(3 : ℝ) / 2) * (2 : ℝ)⁻¹ = -(3 : ℝ) / 4 by ring] using hr1
                  exact h1.trans (mul_le_mul hrt (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by positivity))
                have hsum_D : ∫ sy : ℝ × Space3, ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                    |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| ∂μ_box ≤
                    9 * ((t (φ j)) ^ (-(3 : ℝ) / 4) * Real.sqrt CD * Real.sqrt (V_box + 1)) := by
                  have hD_abs_int : ∀ r0 k0 : Fin 3, Integrable (fun sy : ℝ × Space3 =>
                      |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0|) μ_box :=
                    fun r0 k0 => ((hD_box_mem r0 k0).norm.integrable one_le_two).congr (Filter.Eventually.of_forall fun _ => Real.norm_eq_abs _)
                  rw [integral_finsetSum _ fun r0 _ => integrable_finsetSum _ fun k0 _ => hD_abs_int r0 k0]
                  have hinner_d : ∀ r0 : Fin 3, ∫ sy : ℝ × Space3, ∑ k0 : Fin 3,
                      |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| ∂μ_box =
                      ∑ k0 : Fin 3, ∫ sy : ℝ × Space3,
                        |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| ∂μ_box :=
                    fun r0 => integral_finsetSum _ fun k0 _ => hD_abs_int r0 k0
                  simp_rw [hinner_d]
                  calc ∑ r0 : Fin 3, ∑ k0 : Fin 3, ∫ sy : ℝ × Space3,
                          |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| ∂μ_box
                      ≤ ∑ _r0 : Fin 3, ∑ _k0 : Fin 3, ((t (φ j)) ^ (-(3 : ℝ) / 4) * Real.sqrt CD * Real.sqrt (V_box + 1)) :=
                        Finset.sum_le_sum fun r0 _ => Finset.sum_le_sum fun k0 _ => hD_rk_le r0 k0
                    _ = 9 * ((t (φ j)) ^ (-(3 : ℝ) / 4) * Real.sqrt CD * Real.sqrt (V_box + 1)) := by norm_num; ring
                have hexp_t : (t (φ j)) ^ (1 - a) * (t (φ j)) ^ (-(3 : ℝ) / 4) = (t (φ j)) ^ ((1 : ℝ) / 4 - a) := by
                  rw [← Real.rpow_add htj]; congr 1; ring
                calc M_all * (t (φ j)) ^ (1 - a) * ∫ sy : ℝ × Space3, ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                        |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0| ∂μ_box
                    ≤ M_all * (t (φ j)) ^ (1 - a) * (9 * ((t (φ j)) ^ (-(3 : ℝ) / 4) * Real.sqrt CD * Real.sqrt (V_box + 1))) :=
                      mul_le_mul_of_nonneg_left hsum_D (by positivity)
                  _ = ((t (φ j)) ^ (1 - a) * (t (φ j)) ^ (-(3 : ℝ) / 4)) * (9 * M_all * Real.sqrt (V_box + 1) * Real.sqrt CD) := by ring
                  _ = (t (φ j)) ^ ((1 : ℝ) / 4 - a) * (9 * M_all * Real.sqrt (V_box + 1) * Real.sqrt CD) := by rw [hexp_t]
                  _ < δ / 4 := hj_def
              have hdiff_int : Integrable (fun sy : ℝ × Space3 =>
                  (inner ℝ (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2))
                  + ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                      ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                        + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                       + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                        + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                       + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                       + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                      partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) μ_box := by
                refine (hint_lim_box.sub hint_j_box).congr (Filter.Eventually.of_forall fun sy => ?_)
                dsimp only [Pi.sub_apply]
                rw [inner_sub_left]
                have hsum_sub : (∑ r0 : Fin 3, ∑ k0 : Fin 3,
                    ((t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                     + outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2)) r0 k0
                     + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2)) (z_seq (sub j) sy.1 sy.2) r0 k0
                     + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                         (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                    partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) -
                    (∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z sy.1 sy.2 r0 k0 *
                      partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2) =
                    ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                      ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                        + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                       + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                        + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                       + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                       + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                           (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                      partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2 := by
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r0 _ => ?_
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k0 _ => ?_
                  unfold linearDriftTensor outerProd; simp only [PiLp.sub_apply]; ring
                linarith
              have hi1 : Integrable (fun sy : ℝ × Space3 => (M_all + 18 * M_all ^ 2) * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖) μ_box :=
                ((hzj_box_mem.sub hz_box_mem).norm.integrable one_le_two).const_mul _
              have hi2 : Integrable (fun sy : ℝ × Space3 => 18 * M_all * δ_V * ‖z_seq (sub j) sy.1 sy.2‖) μ_box :=
                (hzj_box_mem.norm.integrable one_le_two).const_mul _
              have hi3 : Integrable (fun sy : ℝ × Space3 => 9 * M_all * (t (φ j)) ^ a *
                  (‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖)) μ_box :=
                hzm_int_box.const_mul _
              have hi4 : Integrable (fun sy : ℝ × Space3 => M_all * (t (φ j)) ^ (1 - a) * ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                  |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0|) μ_box :=
                (integrable_finsetSum _ fun r0 _ => integrable_finsetSum _ fun k0 _ =>
                  ((hD_box_mem r0 k0).norm.integrable one_le_two).congr (Filter.Eventually.of_forall fun _ => Real.norm_eq_abs _)).const_mul _
              have hi12 : Integrable (fun sy : ℝ × Space3 => (M_all + 18 * M_all ^ 2) * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ +
                  18 * M_all * δ_V * ‖z_seq (sub j) sy.1 sy.2‖) μ_box := hi1.add hi2
              have hi123 : Integrable (fun sy : ℝ × Space3 => (M_all + 18 * M_all ^ 2) * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖ +
                  18 * M_all * δ_V * ‖z_seq (sub j) sy.1 sy.2‖ +
                  9 * M_all * (t (φ j)) ^ a * (‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖)) μ_box :=
                hi12.add hi3
              have hmono_box : |I_lim| ≤ ∫ sy : ℝ × Space3,
                  ((M_all + 18 * M_all ^ 2) * ‖z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2‖
                   + 18 * M_all * δ_V * ‖z_seq (sub j) sy.1 sy.2‖
                   + 9 * M_all * (t (φ j)) ^ a * (‖z_seq (sub j) sy.1 sy.2‖ * ‖mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2‖)
                   + M_all * (t (φ j)) ^ (1 - a) * ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                       |multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1) (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0|) ∂μ_box := by
                have hI_abs : |I_lim| ≤ ∫ sy : ℝ × Space3,
                    |inner ℝ (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (timeDerivVec η sy.1 sy.2 + laplacianVec (fun u => η (sy.1, u)) sy.2)
                    + ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                        ((outerProd (uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) r0 k0
                          + outerProd (z_seq (sub j) sy.1 sy.2 - z sy.1 sy.2) (uStar c sy.1 sy.2) r0 k0)
                         + (outerProd (z_seq (sub j) sy.1 sy.2) (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                             (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) r0 k0
                          + outerProd (Real.sqrt (t (φ j)) • multiApproxProfile c θ cfg (b (φ j)) (t (φ j) * sy.1)
                             (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) - uStar c sy.1 sy.2) (z_seq (sub j) sy.1 sy.2) r0 k0)
                         + (t (φ j)) ^ a * outerProd (z_seq (sub j) sy.1 sy.2) (mollify ker (h (φ j) / Real.sqrt (t (φ j))) (z_seq (sub j) sy.1) sy.2) r0 k0
                         + (t (φ j)) ^ (1 - a) * multiDefectTensor c θ cfg (b (φ j)) (t (φ j) * sy.1)
                             (cfg.centers i + Real.sqrt (t (φ j)) • sy.2) r0 k0) *
                        partialDerivScalar k0 (fun u => η (sy.1, u) r0) sy.2| ∂μ_box := by
                  rw [hI_diff]; exact abs_integral_le_integral_abs
                refine hI_abs.trans (integral_mono_ae (hdiff_int.norm.congr (Filter.Eventually.of_forall fun _ => Real.norm_eq_abs _)) (hi123.add hi4) ?_)
                dsimp only [μ_box]; rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with sy hsy
                exact hpt_diff sy hsy
              rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
                integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono_box
              linarith
            · -- `tsupport η = ∅` -> `η = 0` identically -> integral is `0`!
              have hη0 : η = 0 := by
                funext q; exact image_eq_zero_of_notMem_tsupport fun hm => hsupp_ne ⟨q, hm⟩
              have hpt0 : ∀ s y, (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
                  - ∑ r0 : Fin 3, ∑ k0 : Fin 3, linearDriftTensor c z s y r0 k0 *
                      partialDerivScalar k0 (fun u => η (s, u) r0) y) = 0 := fun s y => by
                subst hη0
                have hdt0 : timeDerivVec (0 : ℝ × Space3 → Space3) s y = 0 := by unfold timeDerivVec; simp
                have hpart0 : ∀ k0 : Fin 3, partialDerivScalar k0 (fun _ : Space3 => (0 : ℝ)) y = 0 := fun k0 => by
                  unfold partialDerivScalar; simp
                have hlap0 : laplacianVec (fun _ : Space3 => (0 : Space3)) y = 0 := by
                  ext r0; change ∑ k0 : Fin 3, partialDerivScalar k0 (fun w => partialDerivScalar k0 (fun _ => (0 : ℝ)) w) y = 0
                  simp [partialDerivScalar]
                have h1 : (fun u : Space3 => (0 : ℝ × Space3 → Space3) (s, u)) = fun _ => (0 : Space3) := rfl
                have h2 : ∀ r0 : Fin 3, (fun u : Space3 => ((0 : ℝ × Space3 → Space3) (s, u)).ofLp r0) = fun _ => (0 : ℝ) := fun _ => rfl
                simp_rw [hdt0, h1, hlap0, h2, hpart0]; simp
              simp_rw [hpt0]; simp
        -- Apply `lemma_3_1_proof` to `z` on `[σ, 1]`!
        rcases lemma_3_1_proof c hf a ha1 ha2 sp with ⟨C_F, _, h31⟩
        rcases h31 σ 1 M hσ0 hσ_lt1 le_rfl hM.le z (if σ = 0 then none else some (f_lim i)) hlin hgrow htrace with
          ⟨_, ZH, _, _, _, _, hZH_ae, _, _, _, hZH_eq, _, _, _⟩
        refine ⟨sp.P (ZH 1).1, fun η hη => ?_⟩
        rw [hZH_eq 1 ⟨hσ_lt1.le, le_rfl⟩ one_pos]
        refine integral_congr_ae ?_
        filter_upwards [hZH_ae 1 ⟨hσ_lt1.le, le_rfl⟩ one_pos] with y hy
        rw [hy]; simp [Real.one_rpow, Real.sqrt_one]
    rcases hex_v with ⟨v, hv_eq⟩
    have hweak_v : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ ((t (φ j)) ^ ((1 : ℝ) / 2 - a) •
            (w (φ j) (t (φ j))).1 (cfg.centers i + Real.sqrt (t (φ j)) • y)) (η y))
          Filter.atTop (nhds (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (η y))) := fun η hη => by
      rw [← hv_eq η hη]; exact hweak_at_1 η hη
    let d_seq : ℕ → sp.F := fun j =>
      Section4PartB.rescaledProjCoordDeriv sp ker (multiApproxProfile c θ cfg (b (φ j)))
        (multiDefectTensor c θ cfg (b (φ j))) (h (φ j)) (w (φ j)) (cfg.centers i) (t (φ j))
    have htend := Section4PartB.tendsto_rescaledProjCoord_and_logDeriv ha1 ha2 sp θ ker cfg i M hM
      (fun j => b (φ j)) (fun j => ε (φ j)) (fun j => h (φ j)) (fun j => t (φ j))
      (fun j => w (φ j)) (fun j => gradW (φ j)) (fun j => ht_pos (φ j))
      (ht2_zero.comp hsub_mono.tendsto_atTop) (fun j => (hreg (φ j)).continuous_H)
      (fun j => (hreg (φ j)).grad_memLp2)
      (fun j => (hboot (φ j) i (t (φ j)) ⟨(ht_pos (φ j)).2.1, le_rfl⟩).1) v hweak_v
    exact ⟨φ, hφ_mono, v, d_seq, hderiv, htend.1, htend.2⟩

end NavierStokesPrevalence
