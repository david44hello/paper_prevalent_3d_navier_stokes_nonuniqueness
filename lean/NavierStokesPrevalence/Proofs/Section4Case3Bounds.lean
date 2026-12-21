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

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Case 3 Rescaled Bounds: Ball `L^{10/3}`, Nonlinear Pressure Decay, and Equicontinuity -/

open Classical in
/-- Rescaled nonlinear pressure far-field bound via `ns.rieszPressure_far` and dyadic shells
`2^k ≤ ‖x‖ < 2^{k+1}` (`k ≥ 2`), using `2d - 3 = 4a - 2 < -1 < 0`. -/
lemma rieszPressure_B_far_bound
    (ns : GeneralMollifiedNSInputs) (ker : MollifierKernel)
    {a : ℝ} (ha1 : (23 / 100 : ℝ) < a) (ha2 : a < (1 : ℝ) / 4) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ {R M r h_sc : ℝ} {z : Space3 → Space3},
        2 ≤ R → 0 < M → 0 < r → 0 < h_sc → h_sc ≤ 1 →
        MemLp z 2 volume →
        (∀ ρ : ℝ, 1 ≤ ρ → ∫ y in Metric.ball (0 : Space3) ρ, ‖z y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) →
        let B : Space3 → Fin 3 → Fin 3 → ℝ := fun y p q =>
          r ^ (2 * a) * outerProd (z y) (mollify ker h_sc z y) p q
        let Bout : Space3 → Fin 3 → Fin 3 → ℝ := fun y p q =>
          if y ∈ Metric.ball (0 : Space3) (2 * R) then 0 else B y p q
        (∀ p q : Fin 3, MemLp (fun y : Space3 => Bout y p q) 2 volume) ∧
        (∀ p q : Fin 3, MemLp (fun y : Space3 => Bout y p q) ((5 : ℝ≥0∞) / 3) volume) ∧
        (∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Space3) R)),
          |ns.rieszPressure Bout y| ≤ C_far * M ^ 2 * R ^ (2 * ((1 : ℝ) / 2 + 2 * a) - 3) * r ^ (2 * a)) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have h2d_sub3 : 2 * d - 3 < 0 := by dsimp [d]; linarith
  have hq_lt : (2 : ℝ) ^ (2 * d - 3) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h2d_sub3
  have hq_nn : 0 ≤ (2 : ℝ) ^ (2 * d - 3) := (Real.rpow_pos_of_pos two_pos _).le
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (2 * d - 3) := by linarith
  let C_geom : ℝ := (2 : ℝ) ^ (5 * d - 3) / (1 - (2 : ℝ) ^ (2 * d - 3))
  have hC_geom_pos : 0 < C_geom := by positivity
  refine ⟨ns.C_CZ_far * C_geom, mul_pos ns.C_CZ_far_pos hC_geom_pos, ?_⟩
  intro R M r h_sc z hR hM hr hh_pos hh_le1 hz_mem hball
  dsimp only
  have hR_pos : 0 < R := by linarith
  let B : Space3 → Fin 3 → Fin 3 → ℝ := fun y p q =>
    r ^ (2 * a) * outerProd (z y) (mollify ker h_sc z y) p q
  let Bout : Space3 → Fin 3 → Fin 3 → ℝ := fun y p q =>
    if y ∈ Metric.ball (0 : Space3) (2 * R) then 0 else B y p q
  -- First show `‖mollify ker h_sc z y‖ ≤ C_K * ‖z‖_2` uniformly so `Bout ∈ L²(ℝ³)`.
  have hmoll_bd : ∃ M_mol : ℝ, 0 ≤ M_mol ∧ ∀ y : Space3, ‖mollify ker h_sc z y‖ ≤ M_mol := by
    let K : Space3 → ℝ := fun u => h_sc ^ (-(3 : ℝ)) * ker.j (h_sc⁻¹ • u)
    have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h_sc⁻¹))
    have hK_s : HasCompactSupport K :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h_sc)
        (Set.Subset.trans (mollifier_kernel_support_subset ker hh_pos) Metric.ball_subset_closedBall)
    have hK2 : MemLp K 2 volume := hK_c.memLp_of_hasCompactSupport hK_s
    let KLp := hK2.toLp K
    let zLp := hz_mem.toLp z
    refine ⟨‖KLp‖ * ‖zLp‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun y => ?_⟩
    have hrew : mollify ker h_sc z y = ∫ u : Space3, K (y - u) • z u := rfl
    have hnorm_le : ‖mollify ker h_sc z y‖ ≤ ∫ u : Space3, |K (y - u)| * ‖z u‖ := by
      rw [hrew]
      refine le_trans (norm_integral_le_integral_norm _) (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)))
      dsimp only; rw [norm_smul, Real.norm_eq_abs]
    have hKu : MemLp (fun u : Space3 => |K (y - u)|) 2 volume :=
      (hK2.comp_measurePreserving (Measure.measurePreserving_sub_left volume y)).norm
    let f1 := hKu.toLp _
    let f2 := hz_mem.norm.toLp _
    have h12 : ∫ u : Space3, |K (y - u)| * ‖z u‖ = inner ℝ f1 f2 := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hKu.coeFn_toLp, hz_mem.norm.coeFn_toLp] with u hu1 hu2
      rw [hu1, hu2, real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
    have hn1 : ‖f1‖ = ‖KLp‖ := by
      have hsq : ‖f1‖ ^ 2 = ‖KLp‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        calc ∫ u : Space3, inner ℝ (f1 u) (f1 u) = ∫ u : Space3, (K (y - u)) ^ 2 := by
              refine integral_congr_ae ?_
              filter_upwards [hKu.coeFn_toLp] with u hu
              rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq_abs]
          _ = ∫ u : Space3, (K u) ^ 2 := integral_sub_left_eq_self (fun u => (K u) ^ 2) volume y
          _ = ∫ u : Space3, inner ℝ (KLp u) (KLp u) := by
              refine integral_congr_ae ?_
              filter_upwards [hK2.coeFn_toLp] with u hu
              rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg f1, norm_nonneg KLp]
    have hn2 : ‖f2‖ = ‖zLp‖ := by
      have hsq : ‖f2‖ ^ 2 = ‖zLp‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hz_mem.norm.coeFn_toLp, hz_mem.coeFn_toLp] with u hu1 hu2
        rw [hu1, hu2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg f2, norm_nonneg zLp]
    calc ‖mollify ker h_sc z y‖ ≤ inner ℝ f1 f2 := h12 ▸ hnorm_le
      _ ≤ |inner ℝ f1 f2| := le_abs_self _
      _ ≤ ‖f1‖ * ‖f2‖ := abs_real_inner_le_norm f1 f2
      _ = ‖KLp‖ * ‖zLp‖ := by rw [hn1, hn2]
  rcases hmoll_bd with ⟨M_mol, hM_mol_nn, hM_mol⟩
  have hmoll_mem := (integral_mollify_sq_le ker hh_pos hz_mem).1
  have hBout_mem : ∀ p q : Fin 3, MemLp (fun y : Space3 => Bout y p q) 2 volume := by
    intro p q
    have hB_meas : AEStronglyMeasurable (fun y : Space3 => B y p q) volume :=
      aestronglyMeasurable_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp_aestronglyMeasurable hz_mem.aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp_aestronglyMeasurable hmoll_mem.aestronglyMeasurable))
    have hBout_meas : AEStronglyMeasurable (fun y : Space3 => Bout y p q) volume := by
      have heq : (fun y : Space3 => Bout y p q) = Set.indicator (Metric.ball (0 : Space3) (2 * R))ᶜ (fun y => B y p q) := by
        ext y; by_cases hy : y ∈ Metric.ball (0 : Space3) (2 * R) <;> simp only [Bout, Set.indicator, Set.mem_compl_iff, hy, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      rw [heq]; exact hB_meas.indicator measurableSet_ball.compl
    have hz_sq : Integrable (fun y : Space3 => ‖z y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hz_mem.aestronglyMeasurable).mp hz_mem
    refine (memLp_two_iff_integrable_sq hBout_meas).mpr ?_
    refine (hz_sq.const_mul ((r ^ (2 * a) * M_mol) ^ 2)).mono' (hBout_meas.pow 2) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ Metric.ball (0 : Space3) (2 * R)
    · simp only [Bout, hy, ↓reduceIte]; rw [zero_pow two_ne_zero]; positivity
    · simp only [Bout, hy, ↓reduceIte, B, outerProd]
      have h1 : |z y p| ≤ ‖z y‖ := PiLp.norm_apply_le (z y) p
      have h2 : |mollify ker h_sc z y q| ≤ M_mol := le_trans (PiLp.norm_apply_le (mollify ker h_sc z y) q) (hM_mol y)
      have habs : |r ^ (2 * a) * (z y p * mollify ker h_sc z y q)| ≤ (r ^ (2 * a) * M_mol) * ‖z y‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
        calc r ^ (2 * a) * (|z y p| * |mollify ker h_sc z y q|)
            ≤ r ^ (2 * a) * (‖z y‖ * M_mol) := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg hr.le _)
          _ = (r ^ (2 * a) * M_mol) * ‖z y‖ := by ring
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  -- Show `Bout ∈ L^{5/3}(ℝ³)` as well using `‖mollify z‖ ≤ M_mol` and Young (`5/6 + 1/6 = 1`).
  have hBout_mem53 : ∀ p q : Fin 3, MemLp (fun y : Space3 => Bout y p q) ((5 : ℝ≥0∞) / 3) volume := by
    intro p q
    have hmeas := (hBout_mem p q).aestronglyMeasurable
    have hz_sq : Integrable (fun y : Space3 => ‖z y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hz_mem.aestronglyMeasurable).mp hz_mem
    have hm_sq : Integrable (fun y : Space3 => ‖mollify ker h_sc z y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hmoll_mem.aestronglyMeasurable).mp hmoll_mem
    have hdom : Integrable (fun y : Space3 =>
        (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * M_mol ^ ((4 : ℝ) / 3) * ((5 : ℝ) / 6 * ‖z y‖ ^ 2 + (1 : ℝ) / 6 * ‖mollify ker h_sc z y‖ ^ 2)) volume :=
      ((hz_sq.const_mul _).add (hm_sq.const_mul _)).const_mul _
    have hp_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
    have hp_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by
      exact ENNReal.div_ne_top (by norm_num) (by norm_num)
    have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by
      rw [ENNReal.toReal_div]; norm_num
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp_ne0 hp_neT hmeas, htoReal]
    have hfin : ∫⁻ y : Space3, ‖Bout y p q‖ₑ ^ ((5 : ℝ) / 3) < ⊤ := by
      have hpt53 : ∀ y : Space3, ‖Bout y p q‖ₑ ^ ((5 : ℝ) / 3) ≤
          ENNReal.ofReal ((r ^ (2 * a)) ^ ((5 : ℝ) / 3) * M_mol ^ ((4 : ℝ) / 3) *
            ((5 : ℝ) / 6 * ‖z y‖ ^ 2 + (1 : ℝ) / 6 * ‖mollify ker h_sc z y‖ ^ 2)) := by
        intro y
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 3)]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hy : y ∈ Metric.ball (0 : Space3) (2 * R)
        · simp only [Bout, hy, ↓reduceIte, abs_zero, Real.zero_rpow (by norm_num : ((5 : ℝ) / 3) ≠ 0)]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _) (Real.rpow_nonneg hM_mol_nn _))
            (by positivity)
        · simp only [Bout, hy, ↓reduceIte, B, outerProd]
          have h1 : |z y p| ≤ ‖z y‖ := PiLp.norm_apply_le (z y) p
          have h2 : |mollify ker h_sc z y q| ≤ ‖mollify ker h_sc z y‖ := PiLp.norm_apply_le (mollify ker h_sc z y) q
          have habs : |r ^ (2 * a) * (z y p * mollify ker h_sc z y q)| ≤
              r ^ (2 * a) * (‖z y‖ * ‖mollify ker h_sc z y‖) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg hr.le _)
          have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 5 / 6)
            (by norm_num : (0 : ℝ) ≤ 1 / 6) (sq_nonneg ‖z y‖) (sq_nonneg ‖mollify ker h_sc z y‖) (by norm_num)
          have hgm_lhs : (‖z y‖ ^ 2) ^ ((5 : ℝ) / 6) * (‖mollify ker h_sc z y‖ ^ 2) ^ ((1 : ℝ) / 6) =
              ‖z y‖ ^ ((5 : ℝ) / 3) * ‖mollify ker h_sc z y‖ ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast ‖z y‖ 2, ← Real.rpow_mul (norm_nonneg _),
              ← Real.rpow_natCast ‖mollify ker h_sc z y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
            norm_num
          rw [hgm_lhs] at hgm
          have hsplit_m : ‖mollify ker h_sc z y‖ ^ ((5 : ℝ) / 3) =
              ‖mollify ker h_sc z y‖ ^ ((4 : ℝ) / 3) * ‖mollify ker h_sc z y‖ ^ ((1 : ℝ) / 3) := by
            by_cases hm0 : ‖mollify ker h_sc z y‖ = 0
            · simp [hm0, Real.zero_rpow (by norm_num : ((5 : ℝ) / 3) ≠ 0), Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0)]
            · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm0))]; norm_num
          calc |r ^ (2 * a) * (z y p * mollify ker h_sc z y q)| ^ ((5 : ℝ) / 3)
              ≤ (r ^ (2 * a) * (‖z y‖ * ‖mollify ker h_sc z y‖)) ^ ((5 : ℝ) / 3) :=
                Real.rpow_le_rpow (abs_nonneg _) habs (by norm_num)
            _ = (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * (‖z y‖ ^ ((5 : ℝ) / 3) * ‖mollify ker h_sc z y‖ ^ ((5 : ℝ) / 3)) := by
                rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) (by positivity),
                  Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
            _ = (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ‖mollify ker h_sc z y‖ ^ ((4 : ℝ) / 3) *
                (‖z y‖ ^ ((5 : ℝ) / 3) * ‖mollify ker h_sc z y‖ ^ ((1 : ℝ) / 3)) := by
                rw [hsplit_m]; ring
            _ ≤ (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * M_mol ^ ((4 : ℝ) / 3) *
                ((5 : ℝ) / 6 * ‖z y‖ ^ 2 + (1 : ℝ) / 6 * ‖mollify ker h_sc z y‖ ^ 2) := by
                have hM43 : ‖mollify ker h_sc z y‖ ^ ((4 : ℝ) / 3) ≤ M_mol ^ ((4 : ℝ) / 3) :=
                  Real.rpow_le_rpow (norm_nonneg _) (hM_mol y) (by norm_num)
                have ha : (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ‖mollify ker h_sc z y‖ ^ ((4 : ℝ) / 3) ≤
                    (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * M_mol ^ ((4 : ℝ) / 3) :=
                  mul_le_mul_of_nonneg_left hM43 (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _)
                exact mul_le_mul ha hgm (by positivity) (by positivity)
      calc ∫⁻ y : Space3, ‖Bout y p q‖ₑ ^ ((5 : ℝ) / 3)
          ≤ ∫⁻ y : Space3, ENNReal.ofReal ((r ^ (2 * a)) ^ ((5 : ℝ) / 3) * M_mol ^ ((4 : ℝ) / 3) *
              ((5 : ℝ) / 6 * ‖z y‖ ^ 2 + (1 : ℝ) / 6 * ‖mollify ker h_sc z y‖ ^ 2)) := lintegral_mono hpt53
        _ < ⊤ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom (Filter.Eventually.of_forall fun _ => by positivity)]
            exact ENNReal.ofReal_lt_top
    exact hfin
  refine ⟨hBout_mem, hBout_mem53, ?_⟩
  -- Dyadic shell estimate for `∫_{‖x‖ ≥ 2R} √(tensorNormSq (Bout x)) / ‖x‖³ dx`.
  -- Bound `∫_{‖x‖ ≥ 2R} √(tensorNormSq (Bout x)) / ‖x‖³ dx` by summing over `2^{k+1} R ≤ ‖x‖ < 2^{k+2} R` (`k : ℕ`).
  let A_sh : ℕ → Set Space3 := fun k =>
    { x : Space3 | (2 : ℝ) ^ (k + 1) * R ≤ ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ (k + 2) * R }
  have hcov : (Metric.ball (0 : Space3) (2 * R))ᶜ ⊆ ⋃ k : ℕ, A_sh k := by
    intro x hx
    have hx_ge : 2 * R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hex : ∃ k : ℕ, ‖x‖ < (2 : ℝ) ^ (k + 2) * R := by
      have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 2) * R) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hR_pos ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 2))
      exact (hlim.eventually (Filter.eventually_gt_atTop ‖x‖)).exists
    classical
    cases hk : Nat.find hex with
    | zero =>
      have hlt : ‖x‖ < (2 : ℝ) ^ (0 + 2) * R := by simpa [hk] using Nat.find_spec hex
      exact Set.mem_iUnion.mpr ⟨0, by simpa [pow_one] using hx_ge, hlt⟩
    | succ m0 =>
      have hlt : ‖x‖ < (2 : ℝ) ^ (m0 + 1 + 2) * R := by simpa [hk] using Nat.find_spec hex
      have hge : (2 : ℝ) ^ (m0 + 2) * R ≤ ‖x‖ :=
        not_lt.mp (Nat.find_min hex (show m0 < Nat.find hex by rw [hk]; exact Nat.lt_succ_self m0))
      exact Set.mem_iUnion.mpr ⟨m0 + 1, by simpa [Nat.succ_eq_add_one, add_assoc] using hge, hlt⟩
  have hpt_tens : ∀ x : Space3, Real.sqrt (tensorNormSq (B x)) = r ^ (2 * a) * (‖z x‖ * ‖mollify ker h_sc z x‖) := by
    intro x
    have hsq : tensorNormSq (B x) = (r ^ (2 * a) * (‖z x‖ * ‖mollify ker h_sc z x‖)) ^ 2 := by
      unfold tensorNormSq B outerProd
      have hz2 : ∑ p : Fin 3, (z x p) ^ 2 = ‖z x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      have hm2 : ∑ q : Fin 3, (mollify ker h_sc z x q) ^ 2 = ‖mollify ker h_sc z x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      calc ∑ p : Fin 3, ∑ q : Fin 3, (r ^ (2 * a) * (z x p * mollify ker h_sc z x q)) ^ 2
          = (r ^ (2 * a)) ^ 2 * ((∑ p : Fin 3, (z x p) ^ 2) * (∑ q : Fin 3, (mollify ker h_sc z x q) ^ 2)) := by
            simp [Fin.sum_univ_three]; ring
        _ = (r ^ (2 * a)) ^ 2 * (‖z x‖ ^ 2 * ‖mollify ker h_sc z x‖ ^ 2) := by rw [hz2, hm2]
        _ = _ := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  -- On each annulus `A_sh k`, `∫_{A_sh k} √(tensorNormSq B) / ‖x‖³ ≤ r^{2a} M² * (2^{k+1} R)^{-3} * (2^{k+2} R)^d * (2^{k+2} R + 1)^d`!
  have hsh_le : ∀ k : ℕ,
      ∫⁻ x in A_sh k, ENNReal.ofReal (Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (5 * d - 3) * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * ((2 : ℝ) ^ (2 * d - 3)) ^ k) := by
    intro k
    let Rk : ℝ := (2 : ℝ) ^ (k + 1) * R
    have hRk_pos : 0 < Rk := by positivity
    have h2Rk_ge1 : 1 ≤ 2 * Rk := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
      dsimp [Rk]; nlinarith
    have h2Rk1_le : 2 * Rk + h_sc ≤ 3 * Rk := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k)]
      have : 4 ≤ Rk := by dsimp [Rk]; nlinarith
      linarith
    have hsub_k : A_sh k ⊆ Metric.ball (0 : Space3) (2 * Rk) := fun x hx => by
      rw [Metric.mem_ball, dist_zero_right]
      have : (2 : ℝ) ^ (k + 2) * R = 2 * Rk := by dsimp [Rk]; rw [pow_succ]; ring
      linarith [hx.2]
    have hzm_int : IntegrableOn (fun x : Space3 => ‖z x‖ * ‖mollify ker h_sc z x‖) (Metric.ball (0 : Space3) (2 * Rk)) :=
      (hz_mem.norm.integrable_mul hmoll_mem.norm).integrableOn
    have hcs_k : ∫ x in Metric.ball (0 : Space3) (2 * Rk), ‖z x‖ * ‖mollify ker h_sc z x‖ ≤
        M ^ 2 * (2 * Rk) ^ d * (3 * Rk) ^ d := by
      let μk := volume.restrict (Metric.ball (0 : Space3) (2 * Rk))
      let f1 := (hz_mem.restrict (s := Metric.ball (0 : Space3) (2 * Rk))).norm.toLp _
      let f2 := (hmoll_mem.restrict (s := Metric.ball (0 : Space3) (2 * Rk))).norm.toLp _
      have h12 : ∫ x in Metric.ball (0 : Space3) (2 * Rk), ‖z x‖ * ‖mollify ker h_sc z x‖ = inner ℝ f1 f2 := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hz_mem.restrict (s := Metric.ball (0 : Space3) (2 * Rk))).norm.coeFn_toLp,
          (hmoll_mem.restrict (s := Metric.ball (0 : Space3) (2 * Rk))).norm.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
      have hn1 : ‖f1‖ ≤ M * (2 * Rk) ^ d := by
        have hsq : ‖f1‖ ^ 2 ≤ (M * (2 * Rk) ^ d) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← Real.rpow_natCast ((2 * Rk) ^ d) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm d 2]
          calc ∫ x in Metric.ball (0 : Space3) (2 * Rk), inner ℝ (f1 x) (f1 x)
              = ∫ x in Metric.ball (0 : Space3) (2 * Rk), ‖z x‖ ^ 2 := by
                refine integral_congr_ae ?_
                filter_upwards [(hz_mem.restrict (s := Metric.ball (0 : Space3) (2 * Rk))).norm.coeFn_toLp] with x hx
                rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            _ ≤ M ^ 2 * (2 * Rk) ^ (2 * d) := hball (2 * Rk) h2Rk_ge1
        have hnn : 0 ≤ M * (2 * Rk) ^ d := mul_nonneg hM.le (Real.rpow_nonneg (by positivity : 0 ≤ 2 * Rk) d)
        nlinarith [norm_nonneg f1]
      have hn2 : ‖f2‖ ≤ M * (3 * Rk) ^ d := by
        have hsq : ‖f2‖ ^ 2 ≤ (M * (3 * Rk) ^ d) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← Real.rpow_natCast ((3 * Rk) ^ d) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm d 2]
          have hball_m := integral_ball_mollify_sq_le ker hh_pos (by positivity : 0 < 2 * Rk) (0 : Space3) hz_mem
          have hsub3 : Metric.ball (0 : Space3) (2 * Rk + h_sc) ⊆ Metric.ball (0 : Space3) (3 * Rk) :=
            Metric.ball_subset_ball h2Rk1_le
          have hmono := setIntegral_mono_set
            ((memLp_two_iff_integrable_sq_norm hz_mem.aestronglyMeasurable).mp hz_mem).integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub3)
          have h3ge1 : 1 ≤ 3 * Rk := by linarith
          calc ∫ x in Metric.ball (0 : Space3) (2 * Rk), inner ℝ (f2 x) (f2 x)
              = ∫ x in Metric.ball (0 : Space3) (2 * Rk), ‖mollify ker h_sc z x‖ ^ 2 := by
                refine integral_congr_ae ?_
                filter_upwards [(hmoll_mem.restrict (s := Metric.ball (0 : Space3) (2 * Rk))).norm.coeFn_toLp] with x hx
                rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            _ ≤ ∫ y in Metric.ball (0 : Space3) (2 * Rk + h_sc), ‖z y‖ ^ 2 := hball_m
            _ ≤ ∫ y in Metric.ball (0 : Space3) (3 * Rk), ‖z y‖ ^ 2 := hmono
            _ ≤ M ^ 2 * (3 * Rk) ^ (2 * d) := hball (3 * Rk) h3ge1
        have hnn : 0 ≤ M * (3 * Rk) ^ d := mul_nonneg hM.le (Real.rpow_nonneg (by positivity : 0 ≤ 3 * Rk) d)
        nlinarith [norm_nonneg f2]
      rw [h12]
      calc inner ℝ f1 f2 ≤ |inner ℝ f1 f2| := le_abs_self _
        _ ≤ ‖f1‖ * ‖f2‖ := abs_real_inner_le_norm f1 f2
        _ ≤ (M * (2 * Rk) ^ d) * (M * (3 * Rk) ^ d) := mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
        _ = M ^ 2 * (2 * Rk) ^ d * (3 * Rk) ^ d := by ring
    have hcoeff_le : (r ^ (2 * a) / Rk ^ 3) * (M ^ 2 * (2 * Rk) ^ d * (3 * Rk) ^ d) ≤
        (2 : ℝ) ^ (5 * d - 3) * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * ((2 : ℝ) ^ (2 * d - 3)) ^ k := by
      have h6_le_8 : (6 : ℝ) ^ d ≤ (2 : ℝ) ^ (3 * d) := by
        have h8 : (2 : ℝ) ^ (3 * d) = (8 : ℝ) ^ d := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        rw [h8]; exact Real.rpow_le_rpow (by norm_num) (by norm_num) hd_pos.le
      have hRk_pow : Rk ^ (2 * d) / Rk ^ 3 = (2 : ℝ) ^ (2 * d - 3) * R ^ (2 * d - 3) * ((2 : ℝ) ^ (2 * d - 3)) ^ k := by
        rw [← Real.rpow_natCast Rk 3, ← Real.rpow_sub hRk_pos]
        dsimp [Rk]
        rw [Real.mul_rpow (pow_nonneg zero_le_two _) hR_pos.le, pow_succ, Real.mul_rpow (pow_nonneg zero_le_two k) zero_le_two,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) _, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        norm_num; ring
      have hprod_d : (2 * Rk) ^ d * (3 * Rk) ^ d = (6 : ℝ) ^ d * Rk ^ (2 * d) := by
        rw [Real.mul_rpow zero_le_two hRk_pos.le, Real.mul_rpow (by norm_num) hRk_pos.le]
        have h23 : (2 : ℝ) ^ d * (3 : ℝ) ^ d = (6 : ℝ) ^ d := by rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
        have hrr : Rk ^ d * Rk ^ d = Rk ^ (2 * d) := by rw [← Real.rpow_add hRk_pos]; congr 1; ring
        calc (2 : ℝ) ^ d * Rk ^ d * ((3 : ℝ) ^ d * Rk ^ d)
            = ((2 : ℝ) ^ d * (3 : ℝ) ^ d) * (Rk ^ d * Rk ^ d) := by ring
          _ = (6 : ℝ) ^ d * Rk ^ (2 * d) := by rw [h23, hrr]
      have hpow5 : (2 : ℝ) ^ (3 * d) * (2 : ℝ) ^ (2 * d - 3) = (2 : ℝ) ^ (5 * d - 3) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      calc (r ^ (2 * a) / Rk ^ 3) * (M ^ 2 * (2 * Rk) ^ d * (3 * Rk) ^ d)
          = (6 : ℝ) ^ d * (Rk ^ (2 * d) / Rk ^ 3) * M ^ 2 * r ^ (2 * a) := by
            rw [mul_assoc (M ^ 2), hprod_d]; ring
        _ ≤ (2 : ℝ) ^ (3 * d) * (Rk ^ (2 * d) / Rk ^ 3) * M ^ 2 * r ^ (2 * a) := by gcongr
        _ = (2 : ℝ) ^ (5 * d - 3) * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * ((2 : ℝ) ^ (2 * d - 3)) ^ k := by
            rw [hRk_pow, ← hpow5]; ring
    have hA_meas : MeasurableSet (A_sh k) :=
      (measurableSet_Ici.preimage continuous_norm.measurable).inter (measurableSet_Iio.preimage continuous_norm.measurable)
    have hpt_k : ∀ x ∈ A_sh k,
        ENNReal.ofReal (Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3) ≤
          ENNReal.ofReal (r ^ (2 * a) / Rk ^ 3) * ENNReal.ofReal (‖z x‖ * ‖mollify ker h_sc z x‖) := by
      intro x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_not : x ∉ Metric.ball (0 : Space3) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k)]
        have : 2 * R ≤ Rk := by dsimp [Rk]; nlinarith
        linarith [hx.1]
      have hBout_eq : Bout x = B x := by ext p q; simp only [Bout, hx_not, ↓reduceIte]
      rw [hBout_eq, hpt_tens x]
      have hden : Rk ^ 3 ≤ ‖x‖ ^ 3 := pow_le_pow_left₀ hRk_pos.le hx.1 3
      calc r ^ (2 * a) * (‖z x‖ * ‖mollify ker h_sc z x‖) / ‖x‖ ^ 3
          ≤ r ^ (2 * a) * (‖z x‖ * ‖mollify ker h_sc z x‖) / Rk ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (r ^ (2 * a) / Rk ^ 3) * (‖z x‖ * ‖mollify ker h_sc z x‖) := by ring
    calc ∫⁻ x in A_sh k, ENNReal.ofReal (Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3)
        ≤ ∫⁻ x in A_sh k, ENNReal.ofReal (r ^ (2 * a) / Rk ^ 3) * ENNReal.ofReal (‖z x‖ * ‖mollify ker h_sc z x‖) :=
          setLIntegral_mono_ae' hA_meas (Filter.Eventually.of_forall hpt_k)
      _ = ENNReal.ofReal (r ^ (2 * a) / Rk ^ 3) * ∫⁻ x in A_sh k, ENNReal.ofReal (‖z x‖ * ‖mollify ker h_sc z x‖) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (r ^ (2 * a) / Rk ^ 3) * ∫⁻ x in Metric.ball (0 : Space3) (2 * Rk),
            ENNReal.ofReal (‖z x‖ * ‖mollify ker h_sc z x‖) := by gcongr
      _ = ENNReal.ofReal (r ^ (2 * a) / Rk ^ 3) * ENNReal.ofReal (∫ x in Metric.ball (0 : Space3) (2 * Rk), ‖z x‖ * ‖mollify ker h_sc z x‖) := by
          rw [ofReal_integral_eq_lintegral_ofReal hzm_int (Filter.Eventually.of_forall fun _ => by positivity)]
      _ ≤ ENNReal.ofReal (r ^ (2 * a) / Rk ^ 3) * ENNReal.ofReal (M ^ 2 * (2 * Rk) ^ d * (3 * Rk) ^ d) := by
          gcongr
      _ = ENNReal.ofReal ((r ^ (2 * a) / Rk ^ 3) * (M ^ 2 * (2 * Rk) ^ d * (3 * Rk) ^ d)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (5 * d - 3) * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * ((2 : ℝ) ^ (2 * d - 3)) ^ k) :=
          ENNReal.ofReal_le_ofReal hcoeff_le
  -- Sum the geometric series over `k : ℕ` (`2^{2d - 3} < 1`) and multiply by `ns.C_CZ_far`!
  have htot_lin : ∫⁻ x in (Metric.ball (0 : Space3) (2 * R))ᶜ, ENNReal.ofReal (Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3) ≤
      ENNReal.ofReal (C_geom * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a)) := by
    have hsumm : Summable (fun k : ℕ => (2 : ℝ) ^ (5 * d - 3) * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * ((2 : ℝ) ^ (2 * d - 3)) ^ k) :=
      (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
    calc _ ≤ ∫⁻ x in (⋃ k : ℕ, A_sh k), ENNReal.ofReal (Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3) :=
            lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ x in A_sh k, ENNReal.ofReal (Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3) :=
            lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (5 * d - 3) * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * ((2 : ℝ) ^ (2 * d - 3)) ^ k) :=
            ENNReal.tsum_le_tsum hsh_le
      _ = ENNReal.ofReal (∑' k : ℕ, (2 : ℝ) ^ (5 * d - 3) * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * ((2 : ℝ) ^ (2 * d - 3)) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm).symm
      _ = ENNReal.ofReal (C_geom * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a)) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]; congr 1; dsimp [C_geom]; ring
  have hint_far : IntegrableOn (fun x : Space3 => Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3) (Metric.ball (0 : Space3) (2 * R))ᶜ := by
    have hmeas : AEStronglyMeasurable (fun x : Space3 => Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3)
        (volume.restrict (Metric.ball (0 : Space3) (2 * R))ᶜ) := by
      have h1 : AEStronglyMeasurable (fun x : Space3 => Real.sqrt (tensorNormSq (Bout x)) * (‖x‖ ^ 3)⁻¹) volume :=
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum _ fun p _ => Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
            (hBout_mem p q).aestronglyMeasurable.pow 2)).mul ((continuous_norm.pow 3).measurable.inv.aestronglyMeasurable)
      simpa only [div_eq_mul_inv] using h1.restrict
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ x in (Metric.ball (0 : Space3) (2 * R))ᶜ, ‖Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3‖ₑ =
        ∫⁻ x in (Metric.ball (0 : Space3) (2 * R))ᶜ, ENNReal.ofReal (Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3) :=
      lintegral_congr fun x => Real.enorm_eq_ofReal (by positivity)
    rw [h1]
    exact lt_of_le_of_lt htot_lin ENNReal.ofReal_lt_top
  have hreal_bd : ∫ x in (Metric.ball (0 : Space3) (2 * R))ᶜ, Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3 ≤
      C_geom * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_far (Filter.Eventually.of_forall fun _ => by positivity)] at htot_lin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot_lin
  have heq_far_fn : (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (Bout y))) =
      fun y => Real.sqrt (tensorNormSq (Bout y)) / ‖y‖ ^ 3 := by
    ext y
    rw [Real.rpow_neg (norm_nonneg y), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_inv_mul]
  have hint_far' : IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (Bout y)))
      (Metric.ball (0 : Space3) (2 * R))ᶜ := by
    rwa [heq_far_fn]
  have hfar_raw := ns.rieszPressure_far R Bout hR_pos hBout_mem53
    (fun x hx p q => by simp only [Bout, hx, ↓reduceIte]) hint_far'
  filter_upwards [hfar_raw] with y hy
  rw [heq_far_fn] at hy
  calc |ns.rieszPressure Bout y|
      ≤ ns.C_CZ_far * ∫ x in (Metric.ball (0 : Space3) (2 * R))ᶜ, Real.sqrt (tensorNormSq (Bout x)) / ‖x‖ ^ 3 := hy
    _ ≤ ns.C_CZ_far * (C_geom * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a)) :=
        mul_le_mul_of_nonneg_left hreal_bd ns.C_CZ_far_pos.le
    _ = ns.C_CZ_far * C_geom * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) := by ring

end NavierStokesPrevalence
