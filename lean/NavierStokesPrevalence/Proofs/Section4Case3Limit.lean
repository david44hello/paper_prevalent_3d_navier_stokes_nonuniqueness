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
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Case 3 Limit Passage Helpers: Smooth Ball Density, Weak LSC, Weak Grad Uniqueness, and `G_j → G_∞` -/

/-- Smooth compactly supported vector fields with `tsupport η ⊆ B_R(0)` are dense in `L²(B_R(0))`. -/
lemma smooth_compact_approx_in_ball_L2 {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {u : Space3 → Space3} (hu : MemLp u 2 (volume.restrict (Metric.ball (0 : Space3) R))) :
    ∃ η : Space3 → Space3, IsSmoothCompactVec η ∧ tsupport η ⊆ Metric.ball (0 : Space3) R ∧
      ∫ y in Metric.ball (0 : Space3) R, ‖u y - η y‖ ^ 2 < δ ^ 2 := by
  have hu_sq : IntegrableOn (fun y : Space3 => ‖u y‖ ^ 2) (Metric.ball (0 : Space3) R) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  -- Shrink radius `ρ_n = R * (1 - 1 / (n + 2))` so `∫_{B_R \ B_{ρ_n}} ‖u‖² < (δ / 3)²`.
  have htail : Filter.Tendsto (fun n : ℕ =>
      ∫ y in Metric.ball (0 : Space3) R,
        Set.indicator (Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2))))ᶜ (fun y => ‖u y‖ ^ 2) y)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ =>
        ∫ y in Metric.ball (0 : Space3) R,
          Set.indicator (Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2))))ᶜ (fun y => ‖u y‖ ^ 2) y)
        Filter.atTop (nhds (∫ _ in Metric.ball (0 : Space3) R, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖u y‖ ^ 2) ?_ hu_sq ?_ ?_
      · exact fun n => hu_sq.aestronglyMeasurable.indicator measurableSet_ball.compl
      · exact fun n => Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          by_cases hy : y ∈ (Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2))))ᶜ
          · simp only [Set.indicator, hy, ↓reduceIte]; exact (abs_of_nonneg (sq_nonneg ‖u y‖)).le
          · simp only [Set.indicator, hy, ↓reduceIte, abs_zero, sq_nonneg]
      · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hgap : 0 < R - ‖y‖ := sub_pos.mpr hy_lt
        obtain ⟨N0, hN0⟩ := exists_nat_gt (R / (R - ‖y‖))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N0] with n hn
        have hnot : y ∉ (Metric.ball (0 : Space3) (R * (1 - 1 / ((n : ℝ) + 2))))ᶜ := by
          simp only [Set.mem_compl_iff, not_not, Metric.mem_ball, dist_zero_right]
          have h1 : R / (R - ‖y‖) < (n : ℝ) + 2 := by
            have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
          have h2 : R / ((n : ℝ) + 2) < R - ‖y‖ := by
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ hgap] at h1; linarith
          have h3 : R * (1 - 1 / ((n : ℝ) + 2)) = R - R / ((n : ℝ) + 2) := by ring
          linarith
        simp only [Set.indicator, hnot, ↓reduceIte]
    simpa using h0
  rcases (htail.eventually (gt_mem_nhds (by positivity : 0 < (δ / 3) ^ 2))).exists with ⟨n0, hn0⟩
  let ρ : ℝ := R * (1 - 1 / ((n0 : ℝ) + 2))
  have hρ_pos : 0 < ρ := by
    have h1 : (1 : ℝ) / ((n0 : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    dsimp [ρ]; exact mul_pos hR (by linarith)
  have hρ_lt : ρ < R := by
    have h1 : 0 < (1 : ℝ) / ((n0 : ℝ) + 2) := by positivity
    dsimp [ρ]; nlinarith
  let u_tr : Space3 → Space3 := Set.indicator (Metric.ball (0 : Space3) ρ) u
  have hu_tr_mem : MemLp u_tr 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
    exact hu.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hρ_lt.le) le_rfl)
  rcases hu_tr_mem.exist_eLpNorm_sub_le (by norm_num) one_le_two (by positivity : 0 < δ / 3)
    with ⟨g, hg_supp, hg_sm, hg_err⟩
  let bump : ContDiffBump (0 : Space3) := ⟨ρ, (ρ + R) / 2, hρ_pos, by linarith⟩
  let η : Space3 → Space3 := fun y => bump y • g y
  have hη_sm : ContDiff ℝ ∞ η := bump.contDiff.smul hg_sm
  have hη_tsupp : tsupport η ⊆ Metric.ball (0 : Space3) R := by
    refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport bump))
      (by rw [bump.tsupport_eq]; exact Metric.closedBall_subset_ball (by dsimp [bump]; linarith))
    intro y hy; exact subset_tsupport bump fun h0 => hy (by simp [η, h0])
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) ((ρ + R) / 2))
      (fun y hy => by
        have hm : y ∈ tsupport bump := subset_tsupport bump fun h0 => hy (by simp [η, h0])
        simpa [bump.tsupport_eq, bump] using hm)
  refine ⟨η, ⟨hη_sm, hη_supp⟩, hη_tsupp, ?_⟩
  -- Compare `u_tr - η` pointwise against `u_tr - g`.
  have hpt_tr : ∀ y : Space3, ‖u_tr y - η y‖ ≤ ‖u_tr y - g y‖ := fun y => by
    by_cases hy : y ∈ Metric.ball (0 : Space3) ρ
    · have hb1 : bump y = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [η, hb1]
    · simp only [u_tr, Set.indicator, hy, ↓reduceIte, zero_sub, norm_neg, η, norm_smul,
        Real.norm_of_nonneg bump.nonneg]
      calc bump y * ‖g y‖ ≤ 1 * ‖g y‖ := mul_le_mul_of_nonneg_right bump.le_one (norm_nonneg _)
        _ = ‖g y‖ := one_mul _
  have hg_mem : MemLp g 2 volume := hg_sm.continuous.memLp_of_hasCompactSupport hg_supp
  have hη_mem : MemLp η 2 volume := hη_sm.continuous.memLp_of_hasCompactSupport hη_supp
  have htr_g_sq : ∫ y : Space3, ‖u_tr y - g y‖ ^ 2 ≤ (δ / 3) ^ 2 := by
    have hdiff := hu_tr_mem.sub hg_mem
    have hint : Integrable (fun y : Space3 => ‖u_tr y - g y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
    have hsq : ∫⁻ y : Space3, ‖u_tr y - g y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((δ / 3) ^ 2) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hdiff.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm] at hg_err
      simp only [ENNReal.toReal_ofNat, one_div] at hg_err
      have hp2 := ENNReal.rpow_le_rpow hg_err (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp2
      exact hp2
    have hlhs : ENNReal.ofReal (∫ y : Space3, ‖u_tr y - g y‖ ^ 2) = ∫⁻ y : Space3, ‖u_tr y - g y‖ₑ ^ (2 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← hlhs] at hsq
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq
  have htr_η_sq : ∫ y in Metric.ball (0 : Space3) R, ‖u_tr y - η y‖ ^ 2 ≤ (δ / 3) ^ 2 := by
    have h1 := (memLp_two_iff_integrable_sq_norm (hu_tr_mem.sub hη_mem).aestronglyMeasurable).mp (hu_tr_mem.sub hη_mem)
    have h2 := (memLp_two_iff_integrable_sq_norm (hu_tr_mem.sub hg_mem).aestronglyMeasurable).mp (hu_tr_mem.sub hg_mem)
    calc ∫ y in Metric.ball (0 : Space3) R, ‖u_tr y - η y‖ ^ 2
        ≤ ∫ y : Space3, ‖u_tr y - η y‖ ^ 2 := setIntegral_le_integral h1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ ∫ y : Space3, ‖u_tr y - g y‖ ^ 2 := integral_mono h1 h2 fun y => pow_le_pow_left₀ (norm_nonneg _) (hpt_tr y) 2
      _ ≤ (δ / 3) ^ 2 := htr_g_sq
  have hu_tr_diff : ∫ y in Metric.ball (0 : Space3) R, ‖u y - u_tr y‖ ^ 2 < (δ / 3) ^ 2 := by
    have heq : (fun y : Space3 => ‖u y - u_tr y‖ ^ 2) =
        Set.indicator (Metric.ball (0 : Space3) ρ)ᶜ (fun y => ‖u y‖ ^ 2) := by
      ext y; by_cases hy : y ∈ Metric.ball (0 : Space3) ρ <;> simp [u_tr, Set.indicator, hy]
    rw [heq]; exact hn0
  have hη_r : MemLp η 2 (volume.restrict (Metric.ball (0 : Space3) R)) := MemLp.restrict (Metric.ball (0 : Space3) R) hη_mem
  have hu_tr_r : MemLp u_tr 2 (volume.restrict (Metric.ball (0 : Space3) R)) := MemLp.restrict (Metric.ball (0 : Space3) R) hu_tr_mem
  have h1 : IntegrableOn (fun y : Space3 => ‖u y - η y‖ ^ 2) (Metric.ball (0 : Space3) R) :=
    (memLp_two_iff_integrable_sq_norm (hu.sub hη_r).aestronglyMeasurable).mp (hu.sub hη_r)
  have h2 : IntegrableOn (fun y : Space3 => ‖u y - u_tr y‖ ^ 2) (Metric.ball (0 : Space3) R) :=
    (memLp_two_iff_integrable_sq_norm (hu.sub hu_tr_r).aestronglyMeasurable).mp (hu.sub hu_tr_r)
  have h3 : IntegrableOn (fun y : Space3 => ‖u_tr y - η y‖ ^ 2) (Metric.ball (0 : Space3) R) :=
    (memLp_two_iff_integrable_sq_norm (hu_tr_r.sub hη_r).aestronglyMeasurable).mp (hu_tr_r.sub hη_r)
  calc ∫ y in Metric.ball (0 : Space3) R, ‖u y - η y‖ ^ 2
      ≤ ∫ y in Metric.ball (0 : Space3) R, (2 * ‖u y - u_tr y‖ ^ 2 + 2 * ‖u_tr y - η y‖ ^ 2) :=
        integral_mono h1 ((h2.const_mul 2).add (h3.const_mul 2)) fun y => by
          have htri : ‖u y - η y‖ ≤ ‖u y - u_tr y‖ + ‖u_tr y - η y‖ := by
            calc ‖u y - η y‖ = ‖(u y - u_tr y) + (u_tr y - η y)‖ := by abel_nf
              _ ≤ ‖u y - u_tr y‖ + ‖u_tr y - η y‖ := norm_add_le _ _
          nlinarith [sq_nonneg (‖u y - u_tr y‖ - ‖u_tr y - η y‖), norm_nonneg (u y - η y),
            norm_nonneg (u y - u_tr y), norm_nonneg (u_tr y - η y)]
    _ = 2 * (∫ y in Metric.ball (0 : Space3) R, ‖u y - u_tr y‖ ^ 2) +
        2 * (∫ y in Metric.ball (0 : Space3) R, ‖u_tr y - η y‖ ^ 2) := by
        rw [integral_add (h2.const_mul 2) (h3.const_mul 2), integral_const_mul, integral_const_mul]
    _ < 2 * (δ / 3) ^ 2 + 2 * (δ / 3) ^ 2 := by linarith
    _ < δ ^ 2 := by nlinarith

/-- Weak lower semicontinuity on `B_R(0)` from convergence against smooth compact tests supported in `B_R(0)`. -/
lemma ball_L2_le_of_weak_compact_test_lim {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    {u_seq : ℕ → Space3 → Space3} {u : Space3 → Space3}
    (hu_seq_mem : ∀ j, MemLp (u_seq j) 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hu_seq_bd : ∀ j, ∫ y in Metric.ball (0 : Space3) R, ‖u_seq j y‖ ^ 2 ≤ B ^ 2)
    (hu_mem : MemLp u 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hweak : ∀ η : Space3 → Space3, IsSmoothCompactVec η → tsupport η ⊆ Metric.ball (0 : Space3) R →
      Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ (u_seq j y) (η y)) Filter.atTop
        (nhds (∫ y : Space3, inner ℝ (u y) (η y)))) :
    ∫ y in Metric.ball (0 : Space3) R, ‖u y‖ ^ 2 ≤ B ^ 2 := by
  let μR := volume.restrict (Metric.ball (0 : Space3) R)
  let uLp := hu_mem.toLp u
  have hu_norm_sq : ‖uLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, ‖u y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hu_mem.coeFn_toLp.mono fun y hy => by dsimp only [uLp] at hy ⊢; rw [hy, real_inner_self_eq_norm_sq])
  rw [← hu_norm_sq]
  suffices h : ‖uLp‖ ≤ B by nlinarith [norm_nonneg uLp]
  by_contra hgt; push Not at hgt
  have hpos_u : 0 < ‖uLp‖ := lt_of_le_of_lt hB hgt
  let δ : ℝ := ‖uLp‖ * (‖uLp‖ - B) / (2 * (‖uLp‖ + B + 1))
  have hsub_pos : 0 < ‖uLp‖ - B := sub_pos.mpr hgt
  have hδ : 0 < δ := by positivity
  rcases smooth_compact_approx_in_ball_L2 hR hδ hu_mem with ⟨η, hη, hη_sub, hη_err⟩
  have hη_mem : MemLp η 2 μR := MemLp.restrict (Metric.ball (0 : Space3) R) (hη.1.continuous.memLp_of_hasCompactSupport hη.2)
  let ηLp := hη_mem.toLp η
  have hdiff_lt : ‖uLp - ηLp‖ < δ := by
    have hsq : ‖uLp - ηLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, ‖u y - η y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub uLp ηLp, hu_mem.coeFn_toLp, hη_mem.coeFn_toLp] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (uLp - ηLp)]
  have hpair_eq : ∀ (v : Space3 → Space3), ∫ y : Space3, inner ℝ (v y) (η y) =
      ∫ y in Metric.ball (0 : Space3) R, inner ℝ (v y) (η y) := fun v => by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.ball (0 : Space3) R
    · simp [Set.indicator, hy]
    · simp [Set.indicator, hy, image_eq_zero_of_notMem_tsupport (fun h => hy (hη_sub h))]
  have hpair_bd : ∀ j : ℕ, |∫ y : Space3, inner ℝ (u_seq j y) (η y)| ≤ B * ‖ηLp‖ := fun j => by
    rw [hpair_eq]
    let vj := (hu_seq_mem j).toLp (u_seq j)
    have h1 : ∫ y in Metric.ball (0 : Space3) R, inner ℝ (u_seq j y) (η y) = inner ℝ vj ηLp := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hu_seq_mem j).coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2]
    have hvj_le : ‖vj‖ ≤ B := by
      have hsq : ‖vj‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, ‖u_seq j y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae ((hu_seq_mem j).coeFn_toLp.mono fun y hy => by dsimp only [vj] at hy ⊢; rw [hy, real_inner_self_eq_norm_sq])
      nlinarith [norm_nonneg vj, hu_seq_bd j]
    rw [h1]; exact le_trans (abs_real_inner_le_norm vj ηLp) (mul_le_mul_of_nonneg_right hvj_le (norm_nonneg ηLp))
  have hlim_bd : |inner ℝ uLp ηLp| ≤ B * ‖ηLp‖ := by
    have heq : inner ℝ uLp ηLp = ∫ y : Space3, inner ℝ (u y) (η y) := by
      rw [hpair_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_mem.coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2]
    rw [heq]
    exact le_of_tendsto (hweak η hη hη_sub).abs (Filter.Eventually.of_forall hpair_bd)
  have hη_norm : ‖ηLp‖ ≤ ‖uLp‖ + δ := by
    have h1 : ‖ηLp‖ = ‖uLp - (uLp - ηLp)‖ := by rw [sub_sub_cancel]
    rw [h1]; linarith [norm_sub_le uLp (uLp - ηLp)]
  have hu2_le : ‖uLp‖ ^ 2 ≤ B * (‖uLp‖ + δ) + ‖uLp‖ * δ := by
    have hsplit : ‖uLp‖ ^ 2 = inner ℝ uLp ηLp + inner ℝ uLp (uLp - ηLp) := by
      rw [← inner_add_right, add_sub_cancel, real_inner_self_eq_norm_sq]
    have h1 : inner ℝ uLp ηLp ≤ B * (‖uLp‖ + δ) :=
      le_trans (le_trans (le_abs_self _) hlim_bd) (mul_le_mul_of_nonneg_left hη_norm hB)
    have h2 : inner ℝ uLp (uLp - ηLp) ≤ ‖uLp‖ * δ :=
      le_trans (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _))
        (mul_le_mul_of_nonneg_left hdiff_lt.le (norm_nonneg _))
    linarith
  have hδ_mul : (‖uLp‖ + B) * δ < ‖uLp‖ * (‖uLp‖ - B) / 2 := by
    dsimp [δ]
    have hpos : 0 < ‖uLp‖ + B + 1 := by positivity
    calc (‖uLp‖ + B) * (‖uLp‖ * (‖uLp‖ - B) / (2 * (‖uLp‖ + B + 1)))
        = ((‖uLp‖ + B) / (‖uLp‖ + B + 1)) * (‖uLp‖ * (‖uLp‖ - B) / 2) := by field_simp [hpos.ne']
      _ < 1 * (‖uLp‖ * (‖uLp‖ - B) / 2) :=
          mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr (by linarith)) (by positivity)
      _ = ‖uLp‖ * (‖uLp‖ - B) / 2 := one_mul _
  nlinarith

/-- Uniqueness of weak spatial gradients on `(σ, S) × B_R(0)`: if `g1, g2` are both weak
spatial gradients of the same `z`, then `g1 = g2` a.e. on `(σ, S) × B_R(0)`. -/
lemma weak_grad_ae_eq_on_ball {σ S R : ℝ} (hR : 0 < R)
    {z : ℝ → Space3 → Space3} {g1 g2 : ℝ → Space3 → Fin 3 → Space3}
    (hg1_mem : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g1 tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))))
    (hg2_mem : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g2 tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))))
    (hw1 : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (g1 s y i) (η y) = -(∫ y : Space3, inner ℝ (z s y) (partialDerivVec i η y)))
    (hw2 : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (g2 s y i) (η y) = -(∫ y : Space3, inner ℝ (z s y) (partialDerivVec i η y))) :
    ∀ i : Fin 3,
      (fun tx : ℝ × Space3 => g1 tx.1 tx.2 i) =ᵐ[(volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))]
        (fun tx : ℝ × Space3 => g2 tx.1 tx.2 i) := by
  intro i
  let μR := volume.restrict (Metric.ball (0 : Space3) R)
  have hdiff := (hg1_mem i).sub (hg2_mem i)
  have hsq := (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  have hsq1 := (memLp_two_iff_integrable_sq_norm (hg1_mem i).aestronglyMeasurable).mp (hg1_mem i)
  have hsq2 := (memLp_two_iff_integrable_sq_norm (hg2_mem i).aestronglyMeasurable).mp (hg2_mem i)
  have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      (fun y : Space3 => g1 s y i) =ᵐ[μR] (fun y : Space3 => g2 s y i) := by
    filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
      ae_slice_aestronglyMeasurable (f := fun s y => g1 s y i - g2 s y i) hdiff.aestronglyMeasurable,
      (integrable_prod_iff hsq1.aestronglyMeasurable).mp hsq1 |>.1,
      ae_slice_aestronglyMeasurable (f := fun s y => g1 s y i) (hg1_mem i).aestronglyMeasurable,
      (integrable_prod_iff hsq2.aestronglyMeasurable).mp hsq2 |>.1,
      ae_slice_aestronglyMeasurable (f := fun s y => g2 s y i) (hg2_mem i).aestronglyMeasurable, hw1, hw2]
      with s hs_int hs_m h1_int h1_m h2_int h2_m h1s h2s
    have hu_mem : MemLp (fun y : Space3 => g1 s y i - g2 s y i) 2 μR :=
      (memLp_two_iff_integrable_sq_norm hs_m).mpr hs_int
    have hg1s : MemLp (fun y : Space3 => g1 s y i) 2 μR := (memLp_two_iff_integrable_sq_norm h1_m).mpr h1_int
    have hg2s : MemLp (fun y : Space3 => g2 s y i) 2 μR := (memLp_two_iff_integrable_sq_norm h2_m).mpr h2_int
    have hzero_int : ∫ y in Metric.ball (0 : Space3) R, ‖g1 s y i - g2 s y i‖ ^ 2 ≤ 0 ^ 2 := by
      refine ball_L2_le_of_weak_compact_test_lim hR le_rfl (u_seq := fun _ _ => 0)
        (fun _ => MemLp.zero) (fun _ => by simp) hu_mem (fun η hη hη_sub => ?_)
      have hpair0 : ∫ y : Space3, inner ℝ (g1 s y i - g2 s y i) (η y) = 0 := by
        have h1_i : Integrable (fun y : Space3 => inner ℝ (g1 s y i) (η y)) volume := by
          have heq : (fun y : Space3 => inner ℝ (g1 s y i) (η y)) =
              Set.indicator (Metric.ball (0 : Space3) R) (fun y => inner ℝ (g1 s y i) (η y)) := by
            ext y; by_cases hy : y ∈ Metric.ball (0 : Space3) R
            · simp [Set.indicator, hy]
            · simp [Set.indicator, hy, image_eq_zero_of_notMem_tsupport (fun h => hy (hη_sub h))]
          rw [heq]; exact (integrable_indicator_iff measurableSet_ball).mpr
            (memLp_integrable_inner hg1s (MemLp.restrict (Metric.ball (0 : Space3) R) (hη.1.continuous.memLp_of_hasCompactSupport hη.2)))
        have h2_i : Integrable (fun y : Space3 => inner ℝ (g2 s y i) (η y)) volume := by
          have heq : (fun y : Space3 => inner ℝ (g2 s y i) (η y)) =
              Set.indicator (Metric.ball (0 : Space3) R) (fun y => inner ℝ (g2 s y i) (η y)) := by
            ext y; by_cases hy : y ∈ Metric.ball (0 : Space3) R
            · simp [Set.indicator, hy]
            · simp [Set.indicator, hy, image_eq_zero_of_notMem_tsupport (fun h => hy (hη_sub h))]
          rw [heq]; exact (integrable_indicator_iff measurableSet_ball).mpr
            (memLp_integrable_inner hg2s (MemLp.restrict (Metric.ball (0 : Space3) R) (hη.1.continuous.memLp_of_hasCompactSupport hη.2)))
        have hpt : (fun y : Space3 => inner ℝ (g1 s y i - g2 s y i) (η y)) =
            fun y => inner ℝ (g1 s y i) (η y) - inner ℝ (g2 s y i) (η y) := funext fun y => inner_sub_left _ _ _
        rw [hpt, integral_sub h1_i h2_i, h1s i η hη, h2s i η hη, sub_self]
      simp [hpair0]
    have h0 : ∫ y in Metric.ball (0 : Space3) R, ‖g1 s y i - g2 s y i‖ ^ 2 = 0 :=
      le_antisymm (by simpa using hzero_int) (integral_nonneg fun _ => sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hs_int).mp h0] with y hy
    have hn0 : ‖g1 s y i - g2 s y i‖ = 0 := sq_eq_zero_iff.mp hy
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  exact ae_eq_prod_of_ae_ae (hg1_mem i).aestronglyMeasurable (hg2_mem i).aestronglyMeasurable hae_s

/-- From uniform global `L²` bound on `G_seq` + strong local `L²((0, 1) × B_R)` convergence
of `G_seq → G_lim` for every `R > 0`, deduce BOTH `G_lim ∈ L²((0, 1) × ℝ³)` AND weak `L²((0, 1) × ℝ³)`
convergence `G_seq ⇀ G_lim` (ready for `ns.rieszPressure_weak_L2`). -/
lemma weak_L2_global_of_strong_local_and_unif_bound
    {a b B : ℝ} (hab : a < b) (hB : 0 ≤ B)
    {F_seq : ℕ → ℝ → Space3 → ℝ} {F_lim : ℝ → Space3 → ℝ}
    (hF_seq_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => F_seq j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hF_seq_bd : ∀ j, ∫ s in Set.Ioo a b, ∫ x : Space3, (F_seq j s x) ^ 2 ≤ B ^ 2)
    (hF_lim_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => F_lim tx.1 tx.2)
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLp (fun tx : ℝ × Space3 => F_lim tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
      Filter.Tendsto (fun j => ∫ s in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R,
          (F_seq j s x - F_lim s x) ^ 2) Filter.atTop (nhds 0)) :
    MemLp (fun tx : ℝ × Space3 => F_lim tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
    (∫ s in Set.Ioo a b, ∫ x : Space3, (F_lim s x) ^ 2 ≤ B ^ 2) ∧
    (∀ φ : ℝ × Space3 → ℝ,
      MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      Filter.Tendsto (fun j => ∫ s in Set.Ioo a b, ∫ x : Space3, F_seq j s x * φ (s, x))
        Filter.atTop (nhds (∫ s in Set.Ioo a b, ∫ x : Space3, F_lim s x * φ (s, x)))) := by
  let μab := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  -- First show `∫_{Ioo a b} ∫_{B_R} (F_lim)² ≤ B²` for every `R > 0`, then apply monotone convergence as `R = n + 1 → ∞`!
  have hball_bd : ∀ R : ℝ, 0 < R →
      ∫ s in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, (F_lim s x) ^ 2 ≤ B ^ 2 := by
    intro R hR
    let μR := (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))
    let fL := (hlocal R hR).1.toLp _
    let fS : ℕ → MeasureTheory.Lp ℝ 2 μR := fun j =>
      ((hF_seq_mem j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).toLp _
    have htend : Filter.Tendsto (fun j => ‖fS j - fL‖) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun j => ‖fS j - fL‖ ^ 2) Filter.atTop (nhds 0) := by
        refine (hlocal R hR).2.congr fun j => ?_
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hdiff_m := ((hF_seq_mem j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).sub (hlocal R hR).1
        have hsq_i : Integrable (fun tx : ℝ × Space3 => (F_seq j tx.1 tx.2 - F_lim tx.1 tx.2) ^ 2) μR :=
          (memLp_two_iff_integrable_sq hdiff_m.aestronglyMeasurable).mp hdiff_m
        rw [← integral_prod _ hsq_i]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (fS j) fL,
          ((hF_seq_mem j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).coeFn_toLp,
          (hlocal R hR).1.coeFn_toLp] with tx h1 h2 h3
        dsimp only [fS, fL] at h1 h2 h3 ⊢
        rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hrt
      exact hrt.congr fun j => Real.sqrt_sq (norm_nonneg _)
    have hnorm_lim : Filter.Tendsto (fun j => ‖fS j‖ ^ 2) Filter.atTop (nhds (‖fL‖ ^ 2)) :=
      ((tendsto_iff_norm_sub_tendsto_zero.mpr htend).norm).pow 2
    have hfS_bd : ∀ j, ‖fS j‖ ^ 2 ≤ B ^ 2 := fun j => by
      have hsq_i := (memLp_two_iff_integrable_sq (hF_seq_mem j).aestronglyMeasurable).mp (hF_seq_mem j)
      have hsq_r : Integrable (fun tx : ℝ × Space3 => (F_seq j tx.1 tx.2) ^ 2) μR :=
        hsq_i.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have heq1 : ‖fS j‖ ^ 2 = ∫ s in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, (F_seq j s x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ hsq_r]
        exact integral_congr_ae (((hF_seq_mem j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).coeFn_toLp.mono
          fun tx htx => by dsimp only [fS] at htx ⊢; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      rw [heq1]
      refine le_trans (integral_mono_ae hsq_r.integral_prod_left hsq_i.integral_prod_left ?_) (hF_seq_bd j)
      filter_upwards [(integrable_prod_iff hsq_i.aestronglyMeasurable).mp hsq_i |>.1] with s hs
      exact setIntegral_le_integral hs (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hfL_eq : ‖fL‖ ^ 2 = ∫ s in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, (F_lim s x) ^ 2 := by
      have hsq_r := (memLp_two_iff_integrable_sq (hlocal R hR).1.aestronglyMeasurable).mp (hlocal R hR).1
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ hsq_r]
      exact integral_congr_ae ((hlocal R hR).1.coeFn_toLp.mono fun tx htx => by
        dsimp only [fL] at htx ⊢; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
    rw [← hfL_eq]
    exact le_of_tendsto hnorm_lim (Filter.Eventually.of_forall hfS_bd)
  -- Monotone convergence over `B_{n + 1}` gives `MemLp F_lim 2 μab` and `∫∫ F_lim² ≤ B²`.
  have hF_lim_lin : ∫⁻ tx : ℝ × Space3, ENNReal.ofReal ((F_lim tx.1 tx.2) ^ 2) ∂μab ≤ ENNReal.ofReal (B ^ 2) := by
    let g_seq : ℕ → ℝ × Space3 → ℝ≥0∞ := fun n tx =>
      Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1)) (fun tx => ENNReal.ofReal ((F_lim tx.1 tx.2) ^ 2)) tx
    have hmono : Monotone g_seq := fun m n hmn tx => by
      dsimp [g_seq]
      by_cases hm : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) ((m : ℝ) + 1)
      · have hn : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1) :=
          ⟨trivial, Metric.ball_subset_ball (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith) hm.2⟩
        simp [Set.indicator, hm, hn]
      · simp [Set.indicator, hm]
    have hsup : (fun tx : ℝ × Space3 => ENNReal.ofReal ((F_lim tx.1 tx.2) ^ 2)) = fun tx => ⨆ n : ℕ, g_seq n tx := by
      ext tx
      refine le_antisymm ?_ (iSup_le fun n => by dsimp [g_seq]; by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1) <;> simp [Set.indicator, h])
      obtain ⟨n, hn⟩ := exists_nat_gt ‖tx.2‖
      have hmem : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1) :=
        ⟨trivial, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)⟩
      exact le_iSup_of_le n (by simp only [g_seq, Set.indicator, hmem, ↓reduceIte, le_rfl])
    have hm_g : ∀ n : ℕ, AEMeasurable (g_seq n) μab := fun n =>
      (hF_lim_meas.pow 2).aemeasurable.ennreal_ofReal.indicator (MeasurableSet.univ.prod measurableSet_ball)
    rw [hsup, lintegral_iSup' hm_g (Filter.Eventually.of_forall fun tx m n hmn => hmono hmn tx)]
    refine iSup_le fun n => ?_
    have hrest : μab.restrict (Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1)) =
        (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1))) := by
      dsimp [μab]
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_ball),
        Set.prod_inter_prod, Set.univ_inter, Set.inter_univ, Measure.prod_restrict]
    have hsq_n := (memLp_two_iff_integrable_sq (hlocal ((n : ℝ) + 1) (by positivity)).1.aestronglyMeasurable).mp
      (hlocal ((n : ℝ) + 1) (by positivity)).1
    calc ∫⁻ tx : ℝ × Space3, g_seq n tx ∂μab
        = ∫⁻ tx in (Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1)), ENNReal.ofReal ((F_lim tx.1 tx.2) ^ 2) ∂μab :=
          lintegral_indicator (MeasurableSet.univ.prod measurableSet_ball) _
      _ = ENNReal.ofReal (∫ s in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) ((n : ℝ) + 1), (F_lim s x) ^ 2) := by
          rw [hrest, ← ofReal_integral_eq_lintegral_ofReal hsq_n (Filter.Eventually.of_forall fun _ => sq_nonneg _), integral_prod _ hsq_n]
      _ ≤ ENNReal.ofReal (B ^ 2) := ENNReal.ofReal_le_ofReal (hball_bd ((n : ℝ) + 1) (by positivity))
  have hF_lim_sq : Integrable (fun tx : ℝ × Space3 => (F_lim tx.1 tx.2) ^ 2) μab := by
    refine ⟨(hF_lim_meas.pow 2), ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun tx : ℝ × Space3 => ‖(F_lim tx.1 tx.2) ^ 2‖ₑ) = fun tx => ENNReal.ofReal ((F_lim tx.1 tx.2) ^ 2) :=
      funext fun tx => Real.enorm_eq_ofReal (sq_nonneg _)
    rw [heq]; exact lt_of_le_of_lt hF_lim_lin ENNReal.ofReal_lt_top
  have hF_lim_mem : MemLp (fun tx : ℝ × Space3 => F_lim tx.1 tx.2) 2 μab :=
    (memLp_two_iff_integrable_sq hF_lim_meas).mpr hF_lim_sq
  have hF_lim_bd : ∫ s in Set.Ioo a b, ∫ x : Space3, (F_lim s x) ^ 2 ≤ B ^ 2 := by
    rw [← integral_prod _ hF_lim_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal hF_lim_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hF_lim_lin
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp hF_lim_lin
  refine ⟨hF_lim_mem, hF_lim_bd, fun φ hφ => ?_⟩
  -- Weak `L²` convergence: truncate `φ` to `B_R` (tail arbitrarily small in `L²`), use strong `L²` on `B_R`!
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hφ_sq : Integrable (fun tx : ℝ × Space3 => (φ tx) ^ 2) μab :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).mp hφ
  have htail : Filter.Tendsto (fun n : ℕ =>
      ∫ tx : ℝ × Space3, Set.indicator (Set.univ ×ˢ (Metric.ball (0 : Space3) ((n : ℝ) + 1))ᶜ) (fun tx => (φ tx) ^ 2) tx ∂μab)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ =>
        ∫ tx : ℝ × Space3, Set.indicator (Set.univ ×ˢ (Metric.ball (0 : Space3) ((n : ℝ) + 1))ᶜ) (fun tx => (φ tx) ^ 2) tx ∂μab)
        Filter.atTop (nhds (∫ _ : ℝ × Space3, (0 : ℝ) ∂μab)) := by
      refine tendsto_integral_of_dominated_convergence (fun tx => (φ tx) ^ 2) ?_ hφ_sq ?_ ?_
      · exact fun n => hφ_sq.aestronglyMeasurable.indicator (MeasurableSet.univ.prod measurableSet_ball.compl)
      · exact fun n => Filter.Eventually.of_forall fun tx => by
          rw [Real.norm_eq_abs]; by_cases h : tx ∈ Set.univ ×ˢ (Metric.ball (0 : Space3) ((n : ℝ) + 1))ᶜ <;> simp [Set.indicator, h, sq_nonneg]
      · filter_upwards with tx
        obtain ⟨N0, hN0⟩ := exists_nat_gt ‖tx.2‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N0] with n hn
        have hnot : tx ∉ Set.univ ×ˢ (Metric.ball (0 : Space3) ((n : ℝ) + 1))ᶜ := by
          simp only [Set.mem_prod, Set.mem_univ, Set.mem_compl_iff, true_and, not_not, Metric.mem_ball, dist_zero_right]
          have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
        simp [Set.indicator, hnot]
    simpa using h0
  let δ : ℝ := ε / (4 * (B + 1))
  have hδ : 0 < δ := by positivity
  rcases (htail.eventually (gt_mem_nhds (sq_pos_of_pos hδ))).exists with ⟨N0, hN0⟩
  let R : ℝ := (N0 : ℝ) + 1
  have hR : 0 < R := by positivity
  let φ_in : ℝ × Space3 → ℝ := Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) R) φ
  let φ_out : ℝ × Space3 → ℝ := Set.indicator (Set.univ ×ˢ (Metric.ball (0 : Space3) R)ᶜ) φ
  have hφ_in_mem : MemLp φ_in 2 μab := by
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_ball).nullMeasurableSet]
    exact hφ.mono_measure Measure.restrict_le_self
  have hφ_out_mem : MemLp φ_out 2 μab := by
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_ball.compl).nullMeasurableSet]
    exact hφ.mono_measure Measure.restrict_le_self
  have hφ_out_norm : ‖hφ_out_mem.toLp φ_out‖ < δ := by
    have hsq : ‖hφ_out_mem.toLp φ_out‖ ^ 2 = ∫ tx : ℝ × Space3, Set.indicator (Set.univ ×ˢ (Metric.ball (0 : Space3) R)ᶜ) (fun tx => (φ tx) ^ 2) tx ∂μab := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hφ_out_mem.coeFn_toLp.mono fun tx htx => ?_)
      dsimp only at htx ⊢
      rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      by_cases h : tx ∈ Set.univ ×ˢ (Metric.ball (0 : Space3) R)ᶜ <;> simp only [φ_out, Set.indicator, h, ↓reduceIte, zero_pow two_ne_zero]
    nlinarith [norm_nonneg (hφ_out_mem.toLp φ_out)]
  let φ_in_norm : ℝ := ‖hφ_in_mem.toLp φ_in‖
  have hφ_in_nn : 0 ≤ φ_in_norm := norm_nonneg _
  have hev_loc := (hlocal R hR).2.eventually (gt_mem_nhds (sq_pos_of_pos (by positivity : 0 < ε / (2 * (φ_in_norm + 1)))))
  filter_upwards [hev_loc] with j hj
  rw [Real.dist_eq]
  have hsplit : (∫ s in Set.Ioo a b, ∫ x : Space3, F_seq j s x * φ (s, x)) -
      (∫ s in Set.Ioo a b, ∫ x : Space3, F_lim s x * φ (s, x)) =
      inner ℝ (((hF_seq_mem j).sub hF_lim_mem).toLp _) (hφ_in_mem.toLp φ_in) +
      inner ℝ (((hF_seq_mem j).sub hF_lim_mem).toLp _) (hφ_out_mem.toLp φ_out) := by
    rw [← inner_add_right, L2.inner_def]
    have h1 : Integrable (fun tx : ℝ × Space3 => F_seq j tx.1 tx.2 * φ tx) μab := (hF_seq_mem j).integrable_mul hφ
    have h2 : Integrable (fun tx : ℝ × Space3 => F_lim tx.1 tx.2 * φ tx) μab := hF_lim_mem.integrable_mul hφ
    rw [← integral_prod _ h1, ← integral_prod _ h2, ← integral_sub h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [((hF_seq_mem j).sub hF_lim_mem).coeFn_toLp, Lp.coeFn_add (hφ_in_mem.toLp φ_in) (hφ_out_mem.toLp φ_out),
      hφ_in_mem.coeFn_toLp, hφ_out_mem.coeFn_toLp] with tx htx1 htx2 htx3 htx4
    rw [htx1, htx2, Pi.add_apply, htx3, htx4, real_inner_eq_re_inner]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real, Pi.sub_apply]
    have hφ_eq : φ_in tx + φ_out tx = φ tx := by
      by_cases h : tx.2 ∈ Metric.ball (0 : Space3) R <;> simp [φ_in, φ_out, h]
    rw [hφ_eq]; ring
  have hterm_out : |inner ℝ (((hF_seq_mem j).sub hF_lim_mem).toLp _) (hφ_out_mem.toLp φ_out)| < ε / 2 := by
    have hnorm_d : ‖((hF_seq_mem j).sub hF_lim_mem).toLp _‖ ≤ 2 * B := by
      have h1 : ‖(hF_seq_mem j).toLp _‖ ≤ B := by
        have hsq : ‖(hF_seq_mem j).toLp _‖ ^ 2 = ∫ s in Set.Ioo a b, ∫ x : Space3, (F_seq j s x) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def,
            ← integral_prod _ ((memLp_two_iff_integrable_sq (hF_seq_mem j).aestronglyMeasurable).mp (hF_seq_mem j))]
          exact integral_congr_ae ((hF_seq_mem j).coeFn_toLp.mono fun tx htx => by dsimp only at htx ⊢; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
        nlinarith [norm_nonneg ((hF_seq_mem j).toLp _), hF_seq_bd j]
      have h2 : ‖hF_lim_mem.toLp _‖ ≤ B := by
        have hsq : ‖hF_lim_mem.toLp _‖ ^ 2 = ∫ s in Set.Ioo a b, ∫ x : Space3, (F_lim s x) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ hF_lim_sq]
          exact integral_congr_ae (hF_lim_mem.coeFn_toLp.mono fun tx htx => by dsimp only at htx ⊢; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
        nlinarith [norm_nonneg (hF_lim_mem.toLp _), hF_lim_bd]
      have heq_sub : ((hF_seq_mem j).sub hF_lim_mem).toLp _ = (hF_seq_mem j).toLp _ - hF_lim_mem.toLp _ :=
        Lp.ext (by filter_upwards [((hF_seq_mem j).sub hF_lim_mem).coeFn_toLp, Lp.coeFn_sub ((hF_seq_mem j).toLp _) (hF_lim_mem.toLp _),
          (hF_seq_mem j).coeFn_toLp, hF_lim_mem.coeFn_toLp] with tx h1 h2 h3 h4; rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4])
      rw [heq_sub]; linarith [norm_sub_le ((hF_seq_mem j).toLp _) (hF_lim_mem.toLp _)]
    calc _ ≤ ‖((hF_seq_mem j).sub hF_lim_mem).toLp _‖ * ‖hφ_out_mem.toLp φ_out‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * B) * ‖hφ_out_mem.toLp φ_out‖ := mul_le_mul_of_nonneg_right hnorm_d (norm_nonneg _)
      _ ≤ (2 * B) * δ := mul_le_mul_of_nonneg_left hφ_out_norm.le (by positivity)
      _ < ε / 2 := by
          dsimp [δ]
          have hpos : 0 < B + 1 := by linarith
          calc 2 * B * (ε / (4 * (B + 1))) = (B / (B + 1)) * (ε / 2) := by field_simp [hpos.ne']; ring
            _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr (by linarith)) (by positivity)
            _ = ε / 2 := one_mul _
  have hterm_in : |inner ℝ (((hF_seq_mem j).sub hF_lim_mem).toLp _) (hφ_in_mem.toLp φ_in)| < ε / 2 := by
    let ind_d : ℝ × Space3 → ℝ := Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) R) (fun tx => F_seq j tx.1 tx.2 - F_lim tx.1 tx.2)
    have hind_d_mem : MemLp ind_d 2 μab := by
      rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_ball).nullMeasurableSet]
      exact ((hF_seq_mem j).sub hF_lim_mem).mono_measure Measure.restrict_le_self
    have heq_in : inner ℝ (((hF_seq_mem j).sub hF_lim_mem).toLp _) (hφ_in_mem.toLp φ_in) =
        inner ℝ (hind_d_mem.toLp ind_d) (hφ_in_mem.toLp φ_in) := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((hF_seq_mem j).sub hF_lim_mem).coeFn_toLp, hind_d_mem.coeFn_toLp, hφ_in_mem.coeFn_toLp] with tx h1 h2 h3
      rw [h1, h2, h3]; by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) R <;> simp [ind_d, φ_in, h]
    have hnorm_in_lt : ‖hind_d_mem.toLp ind_d‖ < ε / (2 * (φ_in_norm + 1)) := by
      have hsq : ‖hind_d_mem.toLp ind_d‖ ^ 2 = ∫ s in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, (F_seq j s x - F_lim s x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hsq_ind : Integrable (fun tx : ℝ × Space3 => Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) R) (fun tx => (F_seq j tx.1 tx.2 - F_lim tx.1 tx.2) ^ 2) tx) μab :=
          (memLp_two_iff_integrable_sq hind_d_mem.aestronglyMeasurable).mp hind_d_mem |>.congr (Filter.Eventually.of_forall fun tx => by
            by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) R <;> simp only [ind_d, Set.indicator, h, ↓reduceIte, zero_pow two_ne_zero])
        calc ∫ tx : ℝ × Space3, inner ℝ ((hind_d_mem.toLp ind_d) tx) ((hind_d_mem.toLp ind_d) tx) ∂μab
            = ∫ tx : ℝ × Space3, Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) R) (fun tx => (F_seq j tx.1 tx.2 - F_lim tx.1 tx.2) ^ 2) tx ∂μab := by
              refine integral_congr_ae (hind_d_mem.coeFn_toLp.mono fun tx htx => ?_)
              dsimp only at htx ⊢
              rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
              by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) R <;> simp only [ind_d, Set.indicator, h, ↓reduceIte, zero_pow two_ne_zero]
          _ = ∫ s in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, (F_seq j s x - F_lim s x) ^ 2 := by
              rw [integral_prod _ hsq_ind]
              refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
              rw [← integral_indicator measurableSet_ball]
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              by_cases hx : x ∈ Metric.ball (0 : Space3) R <;> simp [Set.indicator, hx]
      have hpos_e : 0 < ε / (2 * (φ_in_norm + 1)) := by positivity
      nlinarith [norm_nonneg (hind_d_mem.toLp ind_d)]
    rw [heq_in]
    calc _ ≤ ‖hind_d_mem.toLp ind_d‖ * φ_in_norm := abs_real_inner_le_norm _ _
      _ ≤ (ε / (2 * (φ_in_norm + 1))) * φ_in_norm := mul_le_mul_of_nonneg_right hnorm_in_lt.le hφ_in_nn
      _ < ε / 2 := by
          have hpos : 0 < φ_in_norm + 1 := by linarith
          calc (ε / (2 * (φ_in_norm + 1))) * φ_in_norm = (φ_in_norm / (φ_in_norm + 1)) * (ε / 2) := by field_simp [hpos.ne']
            _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr (by linarith)) (by positivity)
            _ = ε / 2 := one_mul _
  rw [hsplit]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

end NavierStokesPrevalence
