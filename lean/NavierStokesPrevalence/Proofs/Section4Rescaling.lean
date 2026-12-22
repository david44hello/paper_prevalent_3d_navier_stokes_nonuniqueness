-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section2Cutoff
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31Full
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalBound
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Rescaling Infrastructure: `L^{10/3}` Mollifier Bound, Scaling Identities, and Compactness -/

/-- Local ball `L^{10/3}` bound for spatial mollification `J_h`:
`∫_{B_R(0)} ‖(J_h w)(y)‖^{10/3} dy ≤ ∫_{B_{R + h}(0)} ‖w(y)‖^{10/3} dy`.
Follows directly from `norm_mollify_sq_le` + Young's inequality (`p = 5/3, q = 5/2`) + Fubini. -/
lemma integral_ball_mollify_rpow_10_3_le
    (ker : MollifierKernel) {h R : ℝ} (hh : 0 < h) (_hR : 0 < R)
    {w : Space3 → Space3} (hw2 : MemLp w 2 volume)
    (hw10 : IntegrableOn (fun y : Space3 => ‖w y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) (R + h))) :
    IntegrableOn (fun y : Space3 => ‖mollify ker h w y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) R) ∧
    ∫ y in Metric.ball (0 : Space3) R, ‖mollify ker h w y‖ ^ ((10 : ℝ) / 3) ≤
      ∫ y in Metric.ball (0 : Space3) (R + h), ‖w y‖ ^ ((10 : ℝ) / 3) := by
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hK_one : ∫ z : Space3, K z = 1 := mollifier_kernel_integral_one ker hh
  have hmoll_meas : AEStronglyMeasurable (mollify ker h w) volume := by
    have h1 : AEStronglyMeasurable (fun p : Space3 × Space3 => K (p.1 - p.2) • w p.2) (volume.prod volume) :=
      (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
        hw2.aestronglyMeasurable.comp_snd
    exact h1.integral_prod_right'
  -- Truncate `w` to `B_{R + h}` so Fubini runs on a globally integrable function `w_tr`.
  let w_tr : Space3 → Space3 := Set.indicator (Metric.ball (0 : Space3) (R + h)) w
  have hw_tr_10 : Integrable (fun y : Space3 => ‖w_tr y‖ ^ ((10 : ℝ) / 3)) volume := by
    have heq : (fun y : Space3 => ‖w_tr y‖ ^ ((10 : ℝ) / 3)) =
        Set.indicator (Metric.ball (0 : Space3) (R + h)) (fun y => ‖w y‖ ^ ((10 : ℝ) / 3)) := by
      ext y; by_cases hy : y ∈ Metric.ball (0 : Space3) (R + h)
      · simp [w_tr, Set.indicator, hy]
      · simp [w_tr, Set.indicator, hy, Real.zero_rpow (by norm_num : ((10 : ℝ) / 3) ≠ 0)]
    rw [heq]; exact (integrable_indicator_iff measurableSet_ball).mpr hw10
  have hw_tr_2 : MemLp w_tr 2 volume := by
    have hbm : MeasurableSet (Metric.ball (0 : Space3) (R + h)) := measurableSet_ball
    exact hw2.indicator hbm.nullMeasurableSet
  have hmoll_eq_tr : ∀ y ∈ Metric.ball (0 : Space3) R, mollify ker h w y = mollify ker h w_tr y := by
    intro y hy
    have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
    unfold mollify
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hKz : h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (y - z)) = 0
    · dsimp only; rw [hKz, zero_smul, zero_smul]
    · have hmem : y - z ∈ Metric.ball (0 : Space3) h := mollifier_kernel_support_subset ker hh hKz
      have hsub_lt : ‖y - z‖ < h := by simpa [Metric.mem_ball, dist_zero_right] using hmem
      have hz_mem : z ∈ Metric.ball (0 : Space3) (R + h) := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖z‖ = ‖y - (y - z)‖ := by abel_nf
          _ ≤ ‖y‖ + ‖y - z‖ := norm_sub_le _ _
          _ < R + h := add_lt_add hy_lt hsub_lt
      simp [w_tr, hz_mem]
  -- Pointwise Jensen via Young (`p = 5/3, q = 5/2`): `‖J_h w_tr y‖^{10/3} ≤ ∫ K(z) ‖w_tr (y - z)‖^{10/3} dz`.
  have hpt : ∀ y : Space3,
      ‖mollify ker h w_tr y‖ ^ ((10 : ℝ) / 3) ≤
        ∫ z : Space3, K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3) := by
    intro y
    have hsq_le := norm_mollify_sq_le ker hh hw_tr_2 y
    have hrpow_eq : ‖mollify ker h w_tr y‖ ^ ((10 : ℝ) / 3) = (‖mollify ker h w_tr y‖ ^ 2) ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ‖mollify ker h w_tr y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; norm_num
    rw [hrpow_eq]
    have hmono : (‖mollify ker h w_tr y‖ ^ 2) ^ ((5 : ℝ) / 3) ≤
        (∫ z : Space3, K z * ‖w_tr (y - z)‖ ^ 2) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num)
    refine le_trans hmono ?_
    let I : ℝ := ∫ z : Space3, K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3)
    have hI_nn : 0 ≤ I := integral_nonneg fun z => mul_nonneg (hK_nn z) (Real.rpow_nonneg (norm_nonneg _) _)
    have hI_int : Integrable (fun z : Space3 => K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3)) volume := by
      rcases hK_supp.isCompact.exists_bound_of_continuousOn hK_cont.continuousOn with ⟨MK, hMK⟩
      refine ((hw_tr_10.comp_sub_left y).const_mul (max MK 0)).mono'
        (hK_cont.aestronglyMeasurable.mul (hw_tr_10.comp_sub_left y).aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (Real.rpow_nonneg (norm_nonneg _) _))]
      have hKz : K z ≤ max MK 0 := by
        by_cases hz : z ∈ tsupport K
        · exact le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMK z hz)) (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hz]; exact le_max_right _ _
      exact mul_le_mul_of_nonneg_right hKz (Real.rpow_nonneg (norm_nonneg _) _)
    have hw2_int : Integrable (fun z : Space3 => K z * ‖w_tr (y - z)‖ ^ 2) volume := by
      rcases hK_supp.isCompact.exists_bound_of_continuousOn hK_cont.continuousOn with ⟨MK, hMK⟩
      have hsq : Integrable (fun z : Space3 => ‖w_tr (y - z)‖ ^ 2) volume :=
        ((memLp_two_iff_integrable_sq_norm hw_tr_2.aestronglyMeasurable).mp hw_tr_2).comp_sub_left y
      refine (hsq.const_mul (max MK 0)).mono' (hK_cont.aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))]
      have hKz : K z ≤ max MK 0 := by
        by_cases hz : z ∈ tsupport K
        · exact le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMK z hz)) (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hz]; exact le_max_right _ _
      exact mul_le_mul_of_nonneg_right hKz (sq_nonneg _)
    rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
    · have hae0 : ∀ᵐ z : Space3, K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (hK_nn z) (Real.rpow_nonneg (norm_nonneg _) _)) hI_int).mp hI0.symm
      have hae2 : (fun z : Space3 => K z * ‖w_tr (y - z)‖ ^ 2) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [hae0] with z hz
        rcases mul_eq_zero.mp hz with hKz | hwn
        · simp [hKz]
        · have hnw0 : ‖w_tr (y - z)‖ = 0 := by
            by_contra hne
            exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) _).ne' hwn
          simp [hnw0]
      rw [integral_congr_ae hae2, integral_zero, Real.zero_rpow (by norm_num)]
      exact hI_nn
    · let A : ℝ := I ^ ((3 : ℝ) / 5)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hIpos _
      have hA_pow : A ^ ((5 : ℝ) / 3) = I := by
        dsimp [A]; rw [← Real.rpow_mul hIpos.le]; norm_num
      have hyoung : ∀ z : Space3, K z * ‖w_tr (y - z)‖ ^ 2 ≤
          ((3 : ℝ) / 5) * A * I⁻¹ * (K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3)) + ((2 : ℝ) / 5) * A * K z := by
        intro z
        have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 3 / 5)
          (by norm_num : (0 : ℝ) ≤ 2 / 5)
          (div_nonneg (Real.rpow_nonneg (norm_nonneg (w_tr (y - z))) ((10 : ℝ) / 3)) hIpos.le)
          zero_le_one (by norm_num)
        have hlhs : (‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3) / I) ^ ((3 : ℝ) / 5) * (1 : ℝ) ^ ((2 : ℝ) / 5) =
            ‖w_tr (y - z)‖ ^ 2 / A := by
          rw [Real.one_rpow, mul_one, Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) hIpos.le,
            ← Real.rpow_mul (norm_nonneg _), show ((10 : ℝ) / 3) * (3 / 5) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        rw [hlhs, mul_one] at hgm
        have hmul := mul_le_mul_of_nonneg_left hgm (mul_nonneg (hK_nn z) hA_pos.le)
        calc K z * ‖w_tr (y - z)‖ ^ 2 = K z * A * (‖w_tr (y - z)‖ ^ 2 / A) := by field_simp [hA_pos.ne']
          _ ≤ K z * A * ((3 : ℝ) / 5 * (‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3) / I) + (2 : ℝ) / 5) := hmul
          _ = ((3 : ℝ) / 5) * A * I⁻¹ * (K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3)) + ((2 : ℝ) / 5) * A * K z := by
              rw [div_eq_mul_inv]; ring
      have hint_le : ∫ z : Space3, K z * ‖w_tr (y - z)‖ ^ 2 ≤ A := by
        calc ∫ z : Space3, K z * ‖w_tr (y - z)‖ ^ 2
            ≤ ∫ z : Space3, (((3 : ℝ) / 5) * A * I⁻¹ * (K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3)) + ((2 : ℝ) / 5) * A * K z) :=
              integral_mono hw2_int ((hI_int.const_mul _).add (hK_int.const_mul _)) hyoung
          _ = ((3 : ℝ) / 5) * A * I⁻¹ * I + ((2 : ℝ) / 5) * A * 1 := by
              rw [integral_add (hI_int.const_mul _) (hK_int.const_mul _), integral_const_mul, integral_const_mul, hK_one]
          _ = A := by field_simp [hIpos.ne']; ring
      calc (∫ z : Space3, K z * ‖w_tr (y - z)‖ ^ 2) ^ ((5 : ℝ) / 3)
          ≤ A ^ ((5 : ℝ) / 3) := Real.rpow_le_rpow (integral_nonneg fun z => mul_nonneg (hK_nn z) (sq_nonneg _)) hint_le (by norm_num)
        _ = I := hA_pow
  -- Fubini on `ℝ³ × ℝ³` for `K p.2 * ‖w_tr (p.1 - p.2)‖^{10/3}`.
  have hprod_int : Integrable (fun p : Space3 × Space3 => K p.2 * ‖w_tr (p.1 - p.2)‖ ^ ((10 : ℝ) / 3))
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
    have hmeas : AEStronglyMeasurable (fun p : Space3 × Space3 => K p.2 * ‖w_tr (p.1 - p.2)‖ ^ ((10 : ℝ) / 3))
        (volume.prod volume) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul
        (hw_tr_10.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z => (hw_tr_10.comp_sub_right z).const_mul (K z), ?_⟩
    have hfn : (fun z : Space3 => ∫ y : Space3, ‖K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3)‖) =
        fun z => (∫ y : Space3, ‖w_tr y‖ ^ ((10 : ℝ) / 3)) * K z := by
      ext z
      have hptz : (fun y : Space3 => ‖K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3)‖) =
          fun y => K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3) := by
        ext y; exact Real.norm_of_nonneg (mul_nonneg (hK_nn z) (Real.rpow_nonneg (norm_nonneg _) _))
      rw [hptz, integral_const_mul, integral_sub_right_eq_self (fun y => ‖w_tr y‖ ^ ((10 : ℝ) / 3)) z, mul_comm]
    rw [hfn]; exact hK_int.const_mul _
  have hprod_rest : Integrable (fun p : Space3 × Space3 => K p.2 * ‖w_tr (p.1 - p.2)‖ ^ ((10 : ℝ) / 3))
      ((volume.restrict (Metric.ball (0 : Space3) R)).prod (volume : Measure Space3)) :=
    hprod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmoll_int : IntegrableOn (fun y : Space3 => ‖mollify ker h w y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) R) := by
    refine hprod_rest.integral_prod_left.mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (10 : ℝ) / 3)).comp_aestronglyMeasurable hmoll_meas.norm).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hmoll_eq_tr y hy]
    exact hpt y
  refine ⟨hmoll_int, ?_⟩
  have htr_val : ∫ y : Space3, ‖w_tr y‖ ^ ((10 : ℝ) / 3) = ∫ y in Metric.ball (0 : Space3) (R + h), ‖w y‖ ^ ((10 : ℝ) / 3) := by
    have heq : (fun y : Space3 => ‖w_tr y‖ ^ ((10 : ℝ) / 3)) =
        Set.indicator (Metric.ball (0 : Space3) (R + h)) (fun y => ‖w y‖ ^ ((10 : ℝ) / 3)) := by
      ext y; by_cases hy : y ∈ Metric.ball (0 : Space3) (R + h)
      · simp [w_tr, Set.indicator, hy]
      · simp [w_tr, Set.indicator, hy, Real.zero_rpow (by norm_num : ((10 : ℝ) / 3) ≠ 0)]
    rw [heq, integral_indicator measurableSet_ball]
  calc ∫ y in Metric.ball (0 : Space3) R, ‖mollify ker h w y‖ ^ ((10 : ℝ) / 3)
      ≤ ∫ y in Metric.ball (0 : Space3) R, ∫ z : Space3, K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3) :=
        setIntegral_mono_on hmoll_int hprod_rest.integral_prod_left measurableSet_ball
          (fun y hy => by rw [hmoll_eq_tr y hy]; exact hpt y)
    _ = ∫ z : Space3, ∫ y in Metric.ball (0 : Space3) R, K z * ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3) :=
        integral_integral_swap hprod_rest
    _ ≤ ∫ z : Space3, K z * ∫ y : Space3, ‖w_tr y‖ ^ ((10 : ℝ) / 3) := by
        refine integral_mono hprod_rest.integral_prod_right (hK_int.mul_const _) fun z => ?_
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hK_nn z)
        calc ∫ y in Metric.ball (0 : Space3) R, ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3)
            ≤ ∫ y : Space3, ‖w_tr (y - z)‖ ^ ((10 : ℝ) / 3) :=
              setIntegral_le_integral (hw_tr_10.comp_sub_right z)
                (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          _ = ∫ y : Space3, ‖w_tr y‖ ^ ((10 : ℝ) / 3) := integral_sub_right_eq_self (fun y => ‖w_tr y‖ ^ ((10 : ℝ) / 3)) z
    _ = ∫ y in Metric.ball (0 : Space3) (R + h), ‖w y‖ ^ ((10 : ℝ) / 3) := by
        rw [integral_mul_const, hK_one, one_mul, htr_val]

/-- Rescaling identity for spatial mollification:
`J_{h/r}[ r^{1-2a} w(x0 + r ·) ](y) = r^{1-2a} (J_h w)(x0 + r y)`. -/
lemma mollify_rescale_eq (ker : MollifierKernel) {h r c_sc : ℝ} (hh : 0 < h) (hr : 0 < r)
    (x0 : Space3) (w : Space3 → Space3) (y : Space3) :
    mollify ker (h / r) (fun z : Space3 => c_sc • w (x0 + r • z)) y =
      c_sc • mollify ker h w (x0 + r • y) := by
  unfold mollify
  have h1 : ∀ z : Space3,
      ((h / r) ^ (-(3 : ℝ)) * ker.j ((h / r)⁻¹ • (y - z))) • (c_sc • w (x0 + r • z)) =
      c_sc • ((r ^ (3 : ℝ) * (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • ((x0 + r • y) - (x0 + r • z))))) • w (x0 + r • z)) := by
    intro z
    have hpow : (h / r) ^ (-(3 : ℝ)) = r ^ (3 : ℝ) * h ^ (-(3 : ℝ)) := by
      rw [Real.div_rpow hh.le hr.le, Real.rpow_neg hr.le, div_inv_eq_mul, mul_comm]
    have harg : (h / r)⁻¹ • (y - z) = h⁻¹ • ((x0 + r • y) - (x0 + r • z)) := by
      rw [inv_div, div_eq_mul_inv, mul_comm, mul_smul]
      congr 1
      rw [show (x0 + r • y) - (x0 + r • z) = r • (y - z) by rw [smul_sub]; abel]
    rw [hpow, harg, smul_smul, smul_smul]; congr 1; ring
  simp_rw [h1, integral_smul]
  congr 1
  have h2 : ∀ z : Space3,
      (r ^ (3 : ℝ) * (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • ((x0 + r • y) - (x0 + r • z))))) • w (x0 + r • z) =
      r ^ (3 : ℝ) • ((h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • ((x0 + r • y) - (x0 + r • z)))) • w (x0 + r • z)) :=
    fun z => by rw [smul_smul]
  simp_rw [h2, integral_smul]
  have hchg := space3_smul_integral r hr (fun u : Space3 =>
    (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • ((x0 + r • y) - (x0 + u)))) • w (x0 + u))
  rw [hchg, smul_smul, Real.rpow_neg hr.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr 3).ne', one_smul]
  exact integral_add_left_eq_self (fun u : Space3 =>
    (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • ((x0 + r • y) - u))) • w u) x0

/-- Space-time rescaling change of variable on `(σ, S) × B_R(0)`:
`∫_{σ}^{S} ∫_{B_R(0)} f(r² s, x0 + r y) dy ds = r⁻⁵ ∫_{r² σ}^{r² S} ∫_{B_{r R}(x0)} f(q, x) dx dq`. -/
lemma integral_ball_rescale_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r R : ℝ} (hr : 0 < r) (x0 : Space3) (f : Space3 → E) :
    ∫ y in Metric.ball (0 : Space3) R, f (x0 + r • y) =
      r ^ (-(3 : ℝ)) • ∫ x in Metric.ball x0 (r * R), f x := by
  have h1 : ∫ y in Metric.ball (0 : Space3) R, f (x0 + r • y) =
      ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R) (fun z => f (x0 + r • z)) y :=
    (integral_indicator measurableSet_ball).symm
  rw [h1]
  have hind : (fun z : Space3 => Set.indicator (Metric.ball (0 : Space3) R) (fun u => f (x0 + r • u)) z) =
      fun z => Set.indicator (Metric.ball (0 : Space3) (r * R)) (fun u => f (x0 + u)) (r • z) := by
    ext z
    by_cases hz : z ∈ Metric.ball (0 : Space3) R
    · have hz' : r • z ∈ Metric.ball (0 : Space3) (r * R) := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball, dist_zero_right] using hz) hr
      simp [Set.indicator, hz, hz']
    · have hz' : r • z ∉ Metric.ball (0 : Space3) (r * R) := by
        intro hmem; apply hz
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le] at hmem
        exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact lt_of_mul_lt_mul_left hmem hr.le)
      simp [Set.indicator, hz, hz']
  rw [hind, space3_smul_integral r hr (Set.indicator (Metric.ball (0 : Space3) (r * R)) (fun u => f (x0 + u)))]
  congr 1
  rw [integral_indicator measurableSet_ball]
  have hmp := measurePreserving_add_left (volume : Measure Space3) x0
  have hpre : (fun u : Space3 => x0 + u) ⁻¹' Metric.ball x0 (r * R) = Metric.ball (0 : Space3) (r * R) := by
    ext u; simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x0) f _]

lemma integral_Ioo_rescale_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r σ S : ℝ} (hr : 0 < r) (f : ℝ → E) :
    ∫ s in Set.Ioo σ S, f (r ^ 2 * s) = (r ^ 2)⁻¹ • ∫ q in Set.Ioo (r ^ 2 * σ) (r ^ 2 * S), f q := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
    (Set.indicator (Set.Ioo (r ^ 2 * σ) (r ^ 2 * S)) f) (r ^ 2) (hR := hr2.le)
  simp only [Module.finrank_self, pow_one, smul_eq_mul] at h1
  have hind : (fun s : ℝ => Set.indicator (Set.Ioo (r ^ 2 * σ) (r ^ 2 * S)) f (r ^ 2 * s)) =
      Set.indicator (Set.Ioo σ S) (fun s => f (r ^ 2 * s)) := by
    ext s
    have hiff : r ^ 2 * s ∈ Set.Ioo (r ^ 2 * σ) (r ^ 2 * S) ↔ s ∈ Set.Ioo σ S := by
      simp only [Set.mem_Ioo, mul_lt_mul_iff_right₀ hr2]
    by_cases hs : s ∈ Set.Ioo σ S
    · simp [Set.indicator, hs, hiff.mpr hs]
    · simp [Set.indicator, hs, mt hiff.mp hs]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo, ← hind]
  exact h1

/-- Pointwise convergence `r_j • V(r_j² s, x0 + r_j y) → u_*(s, y)` uniformly on `[δ, 1] × B_R(0)`
as `r_j → 0`, plus uniform bound `C_loc / (√s + ‖y‖)` on `(0, 1] × B_R(0)` for small `r_j`. -/
lemma rescaled_V_uniform_conv
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (i0 : Fin m) :
    ∃ r_cut : ℝ, 0 < r_cut ∧
      (∃ C_V0 : ℝ, 0 < C_V0 ∧
        ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (r s : ℝ) (y : Space3),
          0 < r → 0 < s → s ≤ 1 → r * ‖y‖ ≤ r_cut → r ≤ r_cut →
            ‖r • multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)‖ ≤
              C_V0 / (Real.sqrt s + ‖y‖)) ∧
      (∀ (δ R : ℝ), 0 < δ → 0 < R →
        ∃ C_err : ℝ, 0 < C_err ∧
          ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (r s : ℝ) (y : Space3),
            0 < r → r * R ≤ r_cut → r ≤ r_cut → δ ≤ s → s ≤ 1 → y ∈ Metric.ball (0 : Space3) R →
              ‖r • multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y) - uStar c s y‖ ≤
                C_err * (r ^ (2 * c.lam) + r)) := by
  -- Choose `r_cut` strictly below `ρ_{i0} / 2` and half the separation to every other center `k ≠ i0`.
  have hsep_k : ∀ k : Fin m, ∃ d_k : ℝ, 0 < d_k ∧ (k ≠ i0 → 2 * d_k ≤ ‖cfg.centers i0 - cfg.centers k‖) := by
    intro k
    by_cases hk : k = i0
    · exact ⟨1, zero_lt_one, fun h => absurd hk h⟩
    · have hne : cfg.centers i0 ≠ cfg.centers k := fun heq =>
        Set.disjoint_left.mp (cfg.disjoint_balls i0 k (Ne.symm hk))
          (Metric.mem_closedBall_self (cfg.radii_pos i0).le)
          (by rw [heq]; exact Metric.mem_closedBall_self (cfg.radii_pos k).le)
      exact ⟨‖cfg.centers i0 - cfg.centers k‖ / 2, by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hne)],
        fun _ => by linarith⟩
  choose dk hdk_pos hdk_le using hsep_k
  let r_cut : ℝ := min (cfg.radii i0 / 4) (min ((Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ dk) / 2) (1 / 2))
  have hr_cut : 0 < r_cut := by
    have hinf : 0 < Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ dk :=
      (Finset.lt_inf'_iff _).mpr fun k _ => hdk_pos k
    exact lt_min (by positivity [cfg.radii_pos i0]) (lt_min (by positivity) (by norm_num))
  have hr_cut_ρ : r_cut ≤ cfg.radii i0 / 4 := min_le_left _ _
  have hr_cut_dk : ∀ k : Fin m, r_cut ≤ dk k / 2 := fun k =>
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (Finset.inf'_le dk (Finset.mem_univ k)) zero_le_two))
  have hr_cut_half : r_cut ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hVi : ∀ k : Fin m, ∃ CV : ℝ, 0 < CV ∧
      ∀ b0 : ℝ, |b0| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : Space3,
        ‖approxProfile c (θ.dilate (cfg.radii k)) b0 t z‖ ≤ CV / (Real.sqrt t + ‖z‖) :=
    fun k => approxProfile_pointwise_bound c θ (cfg.radii_pos k)
  choose CVi hCVi_pos hCVi using hVi
  refine ⟨r_cut, hr_cut, ?_, ?_⟩
  · -- Part 1: uniform scale-invariant bound on `r * ‖y‖ ≤ r_cut`, `r ≤ r_cut`.
    let C_V0 : ℝ := CVi i0 + (∑ k : Fin m, CVi k / dk k) * (1 + r_cut) + 1
    have hsum_nn : 0 ≤ ∑ k : Fin m, CVi k / dk k := Finset.sum_nonneg fun k _ => div_nonneg (hCVi_pos k).le (hdk_pos k).le
    refine ⟨C_V0, by positivity [hCVi_pos i0],
      fun b r s y hr hs hs1 hry hr1 => ?_⟩
    have hr2s_pos : 0 < r ^ 2 * s := by positivity
    have hr2s_le1 : r ^ 2 * s ≤ 1 := by
      have hr_le1 : r ≤ 1 := by linarith
      nlinarith [sq_nonneg r]
    have hsqrt_eq : Real.sqrt (r ^ 2 * s) = r * Real.sqrt s := by
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have hden_pos : 0 < Real.sqrt s + ‖y‖ := by positivity [Real.sqrt_pos.mpr hs]
    unfold multiApproxProfile
    rw [Finset.smul_sum]
    have hterm_le : ∀ k : Fin m,
        ‖r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers k)‖ ≤
          (if k = i0 then CVi i0 else (CVi k / dk k) * (1 + r_cut)) / (Real.sqrt s + ‖y‖) := by
      intro k
      have hbk : |(b k).1| ≤ 1 := abs_le.mpr ⟨(b k).2.1, (b k).2.2⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      by_cases hk : k = i0
      · subst hk
        simp only [↓reduceIte, add_sub_cancel_left]
        have h1 := hCVi k (b k).1 hbk (r ^ 2 * s) hr2s_pos hr2s_le1 (r • y)
        rw [hsqrt_eq, norm_smul, Real.norm_of_nonneg hr.le, ← mul_add] at h1
        calc r * ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (r • y)‖
            ≤ r * (CVi k / (r * (Real.sqrt s + ‖y‖))) := mul_le_mul_of_nonneg_left h1 hr.le
          _ = CVi k / (Real.sqrt s + ‖y‖) := by field_simp [hr.ne', hden_pos.ne']
      · simp only [hk, ↓reduceIte]
        have hdist_ge : dk k ≤ ‖cfg.centers i0 + r • y - cfg.centers k‖ := by
          have h2dk := hdk_le k hk
          have htri : ‖cfg.centers i0 - cfg.centers k‖ ≤ ‖cfg.centers i0 + r • y - cfg.centers k‖ + ‖r • y‖ := by
            calc ‖cfg.centers i0 - cfg.centers k‖ = ‖(cfg.centers i0 + r • y - cfg.centers k) - r • y‖ := by abel_nf
              _ ≤ ‖cfg.centers i0 + r • y - cfg.centers k‖ + ‖r • y‖ := norm_sub_le _ _
          rw [norm_smul, Real.norm_of_nonneg hr.le] at htri
          have := hr_cut_dk k
          linarith
        have h1 := le_trans (hCVi k (b k).1 hbk (r ^ 2 * s) hr2s_pos hr2s_le1 _)
          (div_le_div_of_nonneg_left (hCVi_pos k).le (hdk_pos k) (by linarith [Real.sqrt_nonneg (r ^ 2 * s)]))
        have hnum : r * (Real.sqrt s + ‖y‖) ≤ 1 + r_cut := by
          have hs_le1' : Real.sqrt s ≤ 1 := le_trans (Real.sqrt_le_sqrt hs1) (by rw [Real.sqrt_one])
          have hr_le1 : r ≤ 1 := by linarith
          nlinarith
        calc r * ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers k)‖
            ≤ r * (CVi k / dk k) := mul_le_mul_of_nonneg_left h1 hr.le
          _ = (CVi k / dk k) * (r * (Real.sqrt s + ‖y‖)) / (Real.sqrt s + ‖y‖) := by field_simp [hden_pos.ne']
          _ ≤ (CVi k / dk k) * (1 + r_cut) / (Real.sqrt s + ‖y‖) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity [hCVi_pos k, hdk_pos k])) hden_pos.le
    calc ‖∑ k : Fin m, r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers k)‖
        ≤ ∑ k : Fin m, ‖r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin m, (if k = i0 then CVi i0 else (CVi k / dk k) * (1 + r_cut)) / (Real.sqrt s + ‖y‖) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = (∑ k : Fin m, if k = i0 then CVi i0 else (CVi k / dk k) * (1 + r_cut)) / (Real.sqrt s + ‖y‖) := by rw [Finset.sum_div]
      _ ≤ C_V0 / (Real.sqrt s + ‖y‖) := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          have hsum_le : ∑ k : Fin m, (if k = i0 then CVi i0 else (CVi k / dk k) * (1 + r_cut)) ≤
              CVi i0 + ∑ k : Fin m, (CVi k / dk k) * (1 + r_cut) := by
            have hpt : ∀ k : Fin m, (if k = i0 then CVi i0 else (CVi k / dk k) * (1 + r_cut)) ≤
                (if k = i0 then CVi i0 else 0) + (CVi k / dk k) * (1 + r_cut) := fun k => by
              have hnn : 0 ≤ (CVi k / dk k) * (1 + r_cut) := mul_nonneg (div_nonneg (hCVi_pos k).le (hdk_pos k).le) (by linarith)
              split_ifs <;> linarith
            calc _ ≤ ∑ k : Fin m, ((if k = i0 then CVi i0 else 0) + (CVi k / dk k) * (1 + r_cut)) :=
                  Finset.sum_le_sum fun k _ => hpt k
              _ = (∑ k : Fin m, if k = i0 then CVi i0 else 0) + ∑ k : Fin m, (CVi k / dk k) * (1 + r_cut) :=
                  Finset.sum_add_distrib
              _ = CVi i0 + ∑ k : Fin m, (CVi k / dk k) * (1 + r_cut) := by simp
          rw [← Finset.sum_mul] at hsum_le
          dsimp [C_V0]; linarith
  · -- Part 2: uniform convergence to `uStar c s y` on `[δ, 1] × B_R(0)`.
    intro δ R hδ hR
    rcases (isCompact_closedBall (0 : Space3) (R / Real.sqrt δ)).exists_bound_of_continuousOn
      c.Phi_smooth.continuous.continuousOn with ⟨MPhi, hMPhi⟩
    let C_err : ℝ := max MPhi 0 * (Real.sqrt δ)⁻¹ + ∑ k : Fin m, CVi k / dk k + 1
    have hsum_nn2 : 0 ≤ ∑ k : Fin m, CVi k / dk k := Finset.sum_nonneg fun k _ => div_nonneg (hCVi_pos k).le (hdk_pos k).le
    refine ⟨C_err, by positivity [Real.sqrt_pos.mpr hδ],
      fun b r s y hr hrR hr1 hδs hs1 hy => ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le hδ hδs
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hr2s_pos : 0 < r ^ 2 * s := by positivity
    have hr2s_le1 : r ^ 2 * s ≤ 1 := by
      have : r ≤ 1 := by linarith
      nlinarith [sq_nonneg r]
    have hsqrt_eq : Real.sqrt (r ^ 2 * s) = r * Real.sqrt s := by
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
    -- For `k = i0`, `cutoffTail` vanishes since `‖r • y‖ < r * R ≤ r_cut ≤ ρ_{i0} / 4 < ρ_{i0} / 2`!
    have hW0 : cutoffTail c.U0 (θ.dilate (cfg.radii i0)) (r • y) = 0 := by
      apply cutoffTail_eq_zero_inner c θ (cfg.radii_pos i0)
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      have : r * ‖y‖ < r * R := mul_lt_mul_of_pos_left hy_lt hr
      linarith [cfg.radii_pos i0]
    have hu_scale : r • uStar c (r ^ 2 * s) (r • y) = uStar c s y := by
      unfold uStar
      rw [hsqrt_eq, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      congr 1; rw [smul_smul]; congr 1; field_simp [hr.ne']
    have hX_bd : ‖r • XMode c (b i0).1 (r ^ 2 * s) (r • y)‖ ≤ (max MPhi 0 * (Real.sqrt δ)⁻¹) * r ^ (2 * c.lam) := by
      unfold XMode
      have hbi : |(b i0).1| ≤ 1 := abs_le.mpr ⟨(b i0).2.1, (b i0).2.2⟩
      have harg : (Real.sqrt (r ^ 2 * s))⁻¹ • (r • y) = (Real.sqrt s)⁻¹ • y := by
        rw [hsqrt_eq, mul_inv, smul_smul]; congr 1; field_simp [hr.ne']
      rw [harg, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hr2s_pos _)]
      have hpow_eq : r * (r ^ 2 * s) ^ (c.lam - (1 : ℝ) / 2) = r ^ (2 * c.lam) * (s ^ c.lam * (Real.sqrt s)⁻¹) := by
        rw [Real.mul_rpow (sq_nonneg r) hs_pos.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
          Real.rpow_sub hs_pos, Real.sqrt_eq_rpow, div_eq_mul_inv]
        have h1 : r * r ^ ((2 : ℕ) * (c.lam - (1 : ℝ) / 2)) = r ^ (2 * c.lam) := by
          conv_lhs => arg 1; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr]; congr 1; norm_num; ring
        have hhalf : (1 : ℝ) * 2⁻¹ = (1 : ℝ) / 2 := by norm_num
        rw [hhalf]
        calc r * (r ^ ((2 : ℕ) * (c.lam - (1 : ℝ) / 2)) * (s ^ c.lam * (s ^ ((1 : ℝ) / 2))⁻¹))
            = (r * r ^ ((2 : ℕ) * (c.lam - (1 : ℝ) / 2))) * (s ^ c.lam * (s ^ ((1 : ℝ) / 2))⁻¹) := by ring
          _ = _ := by rw [h1]
      have hPhi_le : ‖c.Phi ((Real.sqrt s)⁻¹ • y)‖ ≤ max MPhi 0 := by
        have hmem : (Real.sqrt s)⁻¹ • y ∈ Metric.closedBall (0 : Space3) (R / Real.sqrt δ) := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hss.le),
            div_eq_inv_mul]
          exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hδs)) hy_lt.le (norm_nonneg y) (inv_nonneg.mpr (Real.sqrt_pos.mpr hδ).le)
        exact le_trans (hMPhi _ hmem) (le_max_left _ _)
      have hsl : s ^ c.lam ≤ 1 := Real.rpow_le_one hs_pos.le hs1 (by linarith [c.lam_bounds.1])
      have hsr_le : (Real.sqrt s)⁻¹ ≤ (Real.sqrt δ)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hδs)
      have hcoeff : |(b i0).1| * (s ^ c.lam * (Real.sqrt s)⁻¹) ≤ (Real.sqrt δ)⁻¹ := by
        have h1 : |(b i0).1| * s ^ c.lam ≤ 1 := by
          have := mul_le_mul hbi hsl (Real.rpow_nonneg hs_pos.le _) zero_le_one; linarith
        calc |(b i0).1| * (s ^ c.lam * (Real.sqrt s)⁻¹) = (|(b i0).1| * s ^ c.lam) * (Real.sqrt s)⁻¹ := by ring
          _ ≤ 1 * (Real.sqrt δ)⁻¹ := mul_le_mul h1 hsr_le (inv_nonneg.mpr hss.le) zero_le_one
          _ = (Real.sqrt δ)⁻¹ := one_mul _
      calc r * (|(b i0).1| * (r ^ 2 * s) ^ (c.lam - (1 : ℝ) / 2)) * ‖c.Phi ((Real.sqrt s)⁻¹ • y)‖
          = r ^ (2 * c.lam) * (|(b i0).1| * (s ^ c.lam * (Real.sqrt s)⁻¹)) * ‖c.Phi ((Real.sqrt s)⁻¹ • y)‖ := by
            have : r * (|(b i0).1| * (r ^ 2 * s) ^ (c.lam - (1 : ℝ) / 2)) =
                |(b i0).1| * (r * (r ^ 2 * s) ^ (c.lam - (1 : ℝ) / 2)) := by ring
            rw [this, hpow_eq]; ring
        _ ≤ r ^ (2 * c.lam) * (Real.sqrt δ)⁻¹ * max MPhi 0 := by
            gcongr
        _ = (max MPhi 0 * (Real.sqrt δ)⁻¹) * r ^ (2 * c.lam) := by ring
    -- Split `multiApproxProfile` into `i0` and `k ≠ i0`.
    have hsplit : r • multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y) - uStar c s y =
        r • XMode c (b i0).1 (r ^ 2 * s) (r • y) +
        ∑ k ∈ Finset.univ.erase i0,
          r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers k) := by
      unfold multiApproxProfile
      rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hi0_eq : r • approxProfile c (θ.dilate (cfg.radii i0)) (b i0).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers i0) =
          uStar c s y + r • XMode c (b i0).1 (r ^ 2 * s) (r • y) := by
        rw [add_sub_cancel_left]; unfold approxProfile; rw [hW0, sub_zero, smul_add, hu_scale]
      rw [hi0_eq]; abel
    rw [hsplit]
    have hother_le : ‖∑ k ∈ Finset.univ.erase i0,
        r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers k)‖ ≤
        (∑ k : Fin m, CVi k / dk k) * r := by
      calc _ ≤ ∑ k ∈ Finset.univ.erase i0,
              ‖r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.univ.erase i0, (CVi k / dk k) * r := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hne : k ≠ i0 := Finset.ne_of_mem_erase hk
            have hbk : |(b k).1| ≤ 1 := abs_le.mpr ⟨(b k).2.1, (b k).2.2⟩
            have hdist_ge : dk k ≤ ‖cfg.centers i0 + r • y - cfg.centers k‖ := by
              have htri : ‖cfg.centers i0 - cfg.centers k‖ ≤ ‖cfg.centers i0 + r • y - cfg.centers k‖ + ‖r • y‖ := by
                calc ‖cfg.centers i0 - cfg.centers k‖ = ‖(cfg.centers i0 + r • y - cfg.centers k) - r • y‖ := by abel_nf
                  _ ≤ ‖cfg.centers i0 + r • y - cfg.centers k‖ + ‖r • y‖ := norm_sub_le _ _
              rw [norm_smul, Real.norm_of_nonneg hr.le] at htri
              have hlt : r * ‖y‖ < r * R := mul_lt_mul_of_pos_left hy_lt hr
              linarith [hdk_le k hne, hr_cut_dk k]
            rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
            exact mul_le_mul_of_nonneg_right (le_trans (hCVi k (b k).1 hbk (r ^ 2 * s) hr2s_pos hr2s_le1 _)
              (div_le_div_of_nonneg_left (hCVi_pos k).le (hdk_pos k) (by linarith [Real.sqrt_nonneg (r ^ 2 * s)]))) hr.le
        _ ≤ ∑ k : Fin m, (CVi k / dk k) * r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i0 Finset.univ) (fun k _ _ => by positivity [hCVi_pos k, hdk_pos k])
        _ = (∑ k : Fin m, CVi k / dk k) * r := by rw [← Finset.sum_mul]
    calc _ ≤ ‖r • XMode c (b i0).1 (r ^ 2 * s) (r • y)‖ +
            ‖∑ k ∈ Finset.univ.erase i0,
              r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i0 + r • y - cfg.centers k)‖ :=
          norm_add_le _ _
      _ ≤ (max MPhi 0 * (Real.sqrt δ)⁻¹) * r ^ (2 * c.lam) + (∑ k : Fin m, CVi k / dk k) * r :=
          add_le_add hX_bd hother_le
      _ ≤ C_err * (r ^ (2 * c.lam) + r) := by
          have h1 : max MPhi 0 * (Real.sqrt δ)⁻¹ ≤ C_err := by
            dsimp [C_err]; linarith
          have h2 : ∑ k : Fin m, CVi k / dk k ≤ C_err := by
            dsimp [C_err]; linarith [mul_nonneg (le_max_right MPhi 0) (inv_nonneg.mpr (Real.sqrt_nonneg δ))]
          have hp1 : 0 ≤ r ^ (2 * c.lam) := Real.rpow_nonneg hr.le _
          nlinarith

lemma integrableOn_const_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (c : ℝ) (hs : μ s < ⊤) :
    IntegrableOn (fun _ : α => c) s μ := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  rw [HasFiniteIntegral, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hs

lemma memLp_integrable_inner {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ :=
  (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2])

end NavierStokesPrevalence
