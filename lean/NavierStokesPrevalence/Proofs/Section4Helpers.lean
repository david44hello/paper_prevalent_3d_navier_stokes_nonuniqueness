-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section2Cutoff
public import NavierStokesPrevalence.Proofs.Section3Lemma31Full
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Helpers: Mollifier Bounds, Multi-Profile Bounds, Global Energy Eq. (9), and `P Y` Derivative -/

lemma space3_smul_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 < a) (f : Space3 → E) :
    ∫ x : Space3, f (a • x) = a ^ (-(3 : ℝ)) • ∫ y : Space3, f y := by
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space3)) f a (hR := ha.le)
  rw [finrank_euclideanSpace_fin] at h1
  have habs : (a ^ 3)⁻¹ = a ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_neg ha.le]; norm_num
  rw [habs] at h1
  exact h1

/-- Normalized kernel integral `∫ h⁻³ j(z / h) dz = 1` for `h > 0`. -/
lemma mollifier_kernel_integral_one (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    ∫ z : Space3, h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z) = 1 := by
  rw [integral_const_mul, space3_smul_integral h⁻¹ (inv_pos.mpr hh) ker.j,
    smul_eq_mul, Real.inv_rpow hh.le, Real.rpow_neg hh.le, inv_inv, ker.integral_one, mul_one,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hh 3).ne']

lemma mollifier_kernel_support_subset (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    Function.support (fun z : Space3 => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)) ⊆ Metric.ball (0 : Space3) h := by
  intro z hz
  have hj0 : ker.j (h⁻¹ • z) ≠ 0 := fun h0 => hz (by simp [h0])
  have hmem := ker.supp_ball (subset_tsupport ker.j hj0)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
    inv_mul_lt_iff₀ hh, mul_one] at hmem
  simpa [Metric.mem_ball, dist_zero_right] using hmem

/-- Pointwise Jensen / Cauchy--Schwarz bound on spatial mollification:
`‖(J_h w)(x)‖² ≤ ∫ h⁻³ j(z / h) ‖w(x - z)‖² dz`. -/
lemma norm_mollify_sq_le (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    {w : Space3 → Space3} (hw : MemLp w 2 volume) (x : Space3) :
    ‖mollify ker h w x‖ ^ 2 ≤
      ∫ z : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)) * ‖w (x - z)‖ ^ 2 := by
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hK_one : ∫ z : Space3, K z = 1 := mollifier_kernel_integral_one ker hh
  have hrew : mollify ker h w x = ∫ z : Space3, K z • w (x - z) := by
    unfold mollify
    have h1 := integral_sub_left_eq_self (μ := (volume : Measure Space3)) (fun y => K (x - y) • w y) x
    simpa [K, sub_sub_cancel] using h1.symm
  rw [hrew]
  have hw_shift : MemLp (fun z : Space3 => w (x - z)) 2 volume :=
    hw.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hsqrtK_mem : MemLp (fun z : Space3 => Real.sqrt (K z)) 2 volume := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp hK_cont).aestronglyMeasurable).mpr ?_
    have hsq : (fun z : Space3 => (Real.sqrt (K z)) ^ 2) = K := by ext z; exact Real.sq_sqrt (hK_nn z)
    change Integrable (fun z : Space3 => (Real.sqrt (K z)) ^ 2) volume
    rw [hsq]; exact hK_int
  have hKw_mem : MemLp (fun z : Space3 => Real.sqrt (K z) * ‖w (x - z)‖) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun z : Space3 => Real.sqrt (K z) * ‖w (x - z)‖) volume :=
      (Real.continuous_sqrt.comp hK_cont).aestronglyMeasurable.mul hw_shift.aestronglyMeasurable.norm
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    rcases hK_supp.isCompact.exists_bound_of_continuousOn hK_cont.continuousOn with ⟨MK, hMK⟩
    have hw_sq : Integrable (fun z : Space3 => ‖w (x - z)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hw_shift.aestronglyMeasurable).mp hw_shift
    refine (hw_sq.const_mul (max MK 0)).mono' (hmeas.pow 2) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (hK_nn z)]
    have hKz : K z ≤ max MK 0 := by
      by_cases hz : z ∈ tsupport K
      · exact le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMK z hz)) (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz]; exact le_max_right _ _
    exact mul_le_mul_of_nonneg_right hKz (sq_nonneg _)
  have hnorm_le : ‖∫ z : Space3, K z • w (x - z)‖ ≤ ∫ z : Space3, K z * ‖w (x - z)‖ := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
    change ‖K z • w (x - z)‖ = K z * ‖w (x - z)‖
    rw [norm_smul, Real.norm_of_nonneg (hK_nn z)]
  have hcs : (∫ z : Space3, K z * ‖w (x - z)‖) ^ 2 ≤
      (∫ z : Space3, K z) * (∫ z : Space3, K z * ‖w (x - z)‖ ^ 2) := by
    let f1 : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := hsqrtK_mem.toLp _
    let f2 : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := hKw_mem.toLp _
    have hinner := abs_real_inner_le_norm f1 f2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hinner 2
    rw [sq_abs, mul_pow] at hsq
    have h12 : inner ℝ f1 f2 = ∫ z : Space3, K z * ‖w (x - z)‖ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsqrtK_mem.coeFn_toLp, hKw_mem.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, real_inner_eq_re_inner]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      calc Real.sqrt (K z) * ‖w (x - z)‖ * Real.sqrt (K z)
          = (Real.sqrt (K z) * Real.sqrt (K z)) * ‖w (x - z)‖ := by ring
        _ = K z * ‖w (x - z)‖ := by rw [Real.mul_self_sqrt (hK_nn z)]
    have hn1 : ‖f1‖ ^ 2 = ∫ z : Space3, K z := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsqrtK_mem.coeFn_toLp] with z hz1
      rw [hz1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hK_nn z)]
    have hn2 : ‖f2‖ ^ 2 = ∫ z : Space3, K z * ‖w (x - z)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hKw_mem.coeFn_toLp] with z hz2
      rw [hz2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hK_nn z)]
    rw [h12, hn1, hn2] at hsq
    exact hsq
  rw [hK_one, one_mul] at hcs
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hcs

/-- Local ball `L²` bound for spatial mollification:
`∫_{B_r(x0)} ‖(J_h w)(x)‖² dx ≤ ∫_{B_{r + h}(x0)} ‖w(y)‖² dy`. -/
lemma integral_ball_mollify_sq_le (ker : MollifierKernel) {h r : ℝ} (hh : 0 < h) (_hr : 0 < r)
    (x0 : Space3) {w : Space3 → Space3} (hw : MemLp w 2 volume) :
    ∫ x in Metric.ball x0 r, ‖mollify ker h w x‖ ^ 2 ≤
      ∫ y in Metric.ball x0 (r + h), ‖w y‖ ^ 2 := by
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hK_one : ∫ z : Space3, K z = 1 := mollifier_kernel_integral_one ker hh
  have hw_sq : Integrable (fun y : Space3 => ‖w y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  -- Joint integrability of `(x, z) ↦ K z * ‖w (x - z)‖²` on `ℝ³ × ℝ³` via `integral_prod`.
  have hprod_int : Integrable (fun p : Space3 × Space3 => K p.2 * ‖w (p.1 - p.2)‖ ^ 2)
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    have hmeas_w : AEStronglyMeasurable (fun p : Space3 × Space3 => ‖w (p.1 - p.2)‖ ^ 2)
        ((volume : Measure Space3).prod (volume : Measure Space3)) := by
      have hqmp : QuasiMeasurePreserving (fun p : Space3 × Space3 => p.1 - p.2)
          (volume.prod volume) volume := by
        have hsub_meas : Measurable (fun p : Space3 × Space3 => p.1 - p.2) :=
          continuous_fst.measurable.sub continuous_snd.measurable
        refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
        rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
        have hsec : ∀ x : Space3, volume {y : Space3 | x - y ∈ s} = 0 := by
          intro x
          have h1 := (Measure.measurePreserving_sub_left (volume : Measure Space3) x).measure_preimage hs.nullMeasurableSet
          simpa [Set.preimage, h0] using h1
        change ∫⁻ x : Space3, volume {y : Space3 | x - y ∈ s} = 0
        simp [hsec]
      exact (hw_sq.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    have hmeas : AEStronglyMeasurable (fun p : Space3 × Space3 => K p.2 * ‖w (p.1 - p.2)‖ ^ 2)
        (volume.prod volume) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul hmeas_w
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · exact (hw_sq.comp_sub_right z).const_mul (K z)
    · have hfn : (fun z : Space3 => ∫ x : Space3, ‖K z * ‖w (x - z)‖ ^ 2‖) =
          fun z => (∫ y : Space3, ‖w y‖ ^ 2) * K z := by
        ext z
        have hpt : (fun x : Space3 => ‖K z * ‖w (x - z)‖ ^ 2‖) = fun x => K z * ‖w (x - z)‖ ^ 2 := by
          ext x; exact Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))
        rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun y => ‖w y‖ ^ 2) z, mul_comm]
      rw [hfn]; exact hK_int.const_mul _
  have hprod_rest : Integrable (fun p : Space3 × Space3 => K p.2 * ‖w (p.1 - p.2)‖ ^ 2)
      ((volume.restrict (Metric.ball x0 r)).prod (volume : Measure Space3)) :=
    hprod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  -- Measurability of `mollify ker h w` on `ℝ³`.
  have hmoll_meas : AEStronglyMeasurable (mollify ker h w) volume := by
    have h1 : AEStronglyMeasurable (fun p : Space3 × Space3 => K (p.1 - p.2) • w p.2)
        (volume.prod volume) := by
      have hK_m : AEStronglyMeasurable (fun p : Space3 × Space3 => K (p.1 - p.2)) (volume.prod volume) :=
        (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      exact hK_m.smul (hw.aestronglyMeasurable.comp_snd)
    exact h1.integral_prod_right'
  have hmoll_int : IntegrableOn (fun x : Space3 => ‖mollify ker h w x‖ ^ 2) (Metric.ball x0 r) := by
    refine hprod_rest.integral_prod_left.mono' (hmoll_meas.norm.pow 2).restrict ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_mollify_sq_le ker hh hw x
  calc ∫ x in Metric.ball x0 r, ‖mollify ker h w x‖ ^ 2
      ≤ ∫ x in Metric.ball x0 r, ∫ z : Space3, K z * ‖w (x - z)‖ ^ 2 :=
        setIntegral_mono_on hmoll_int hprod_rest.integral_prod_left measurableSet_ball
          (fun x _ => norm_mollify_sq_le ker hh hw x)
    _ = ∫ z : Space3, ∫ x in Metric.ball x0 r, K z * ‖w (x - z)‖ ^ 2 :=
        integral_integral_swap hprod_rest
    _ ≤ ∫ z : Space3, K z * ∫ y in Metric.ball x0 (r + h), ‖w y‖ ^ 2 := by
        refine integral_mono hprod_rest.integral_prod_right (hK_int.mul_const _) fun z => ?_
        rw [integral_const_mul]
        by_cases hz : K z = 0
        · simp [hz]
        · have hz_ball : z ∈ Metric.ball (0 : Space3) h :=
            mollifier_kernel_support_subset ker hh hz
          have hz_lt : ‖z‖ < h := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
          refine mul_le_mul_of_nonneg_left ?_ (hK_nn z)
          have hsub : (fun x : Space3 => x - z) ⁻¹' Metric.ball x0 (r + h) ⊇ Metric.ball x0 r := by
            intro x hx
            rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
            have hx_lt : ‖x - x0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
            calc ‖x - z - x0‖ = ‖(x - x0) - z‖ := by abel_nf
              _ ≤ ‖x - x0‖ + ‖z‖ := norm_sub_le _ _
              _ < r + h := add_lt_add hx_lt hz_lt
          have hshift_eq : ∫ x in Metric.ball x0 r, ‖w (x - z)‖ ^ 2 =
              ∫ y in (fun x : Space3 => x - z) '' Metric.ball x0 r, ‖w y‖ ^ 2 := by
            have hmp := measurePreserving_sub_right (volume : Measure Space3) z
            have himg : (fun x : Space3 => x - z) ⁻¹' ((fun x => x - z) '' Metric.ball x0 r) = Metric.ball x0 r :=
              Set.preimage_image_eq _ (sub_left_injective)
            rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_subRight z) (fun y => ‖w y‖ ^ 2) _, himg]
          rw [hshift_eq]
          have himg_sub : (fun x : Space3 => x - z) '' Metric.ball x0 r ⊆ Metric.ball x0 (r + h) := by
            rintro _ ⟨x, hx, rfl⟩; exact hsub hx
          exact setIntegral_mono_set hw_sq.integrableOn
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall himg_sub)
    _ = ∫ y in Metric.ball x0 (r + h), ‖w y‖ ^ 2 := by
        rw [integral_mul_const, hK_one, one_mul]

/-- Global `L²` contraction of spatial mollification: `∫ ‖J_h w‖² ≤ ∫ ‖w‖²`. -/
lemma integral_mollify_sq_le (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    {w : Space3 → Space3} (hw : MemLp w 2 volume) :
    MemLp (mollify ker h w) 2 volume ∧
    ∫ x : Space3, ‖mollify ker h w x‖ ^ 2 ≤ ∫ y : Space3, ‖w y‖ ^ 2 := by
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hK_one : ∫ z : Space3, K z = 1 := mollifier_kernel_integral_one ker hh
  have hw_sq : Integrable (fun y : Space3 => ‖w y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have hprod_int : Integrable (fun p : Space3 × Space3 => K p.2 * ‖w (p.1 - p.2)‖ ^ 2)
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    have hqmp : QuasiMeasurePreserving (fun p : Space3 × Space3 => p.1 - p.2)
        (volume.prod volume) volume := by
      have hsub_meas : Measurable (fun p : Space3 × Space3 => p.1 - p.2) :=
        continuous_fst.measurable.sub continuous_snd.measurable
      refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
      have hsec : ∀ x : Space3, volume {y : Space3 | x - y ∈ s} = 0 := by
        intro x
        have h1 := (Measure.measurePreserving_sub_left (volume : Measure Space3) x).measure_preimage hs.nullMeasurableSet
        simpa [Set.preimage, h0] using h1
      change ∫⁻ x : Space3, volume {y : Space3 | x - y ∈ s} = 0
      simp [hsec]
    have hmeas : AEStronglyMeasurable (fun p : Space3 × Space3 => K p.2 * ‖w (p.1 - p.2)‖ ^ 2)
        (volume.prod volume) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul
        (hw_sq.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z => (hw_sq.comp_sub_right z).const_mul (K z), ?_⟩
    have hfn : (fun z : Space3 => ∫ x : Space3, ‖K z * ‖w (x - z)‖ ^ 2‖) =
        fun z => (∫ y : Space3, ‖w y‖ ^ 2) * K z := by
      ext z
      have hpt : (fun x : Space3 => ‖K z * ‖w (x - z)‖ ^ 2‖) = fun x => K z * ‖w (x - z)‖ ^ 2 := by
        ext x; exact Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))
      rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun y => ‖w y‖ ^ 2) z, mul_comm]
    rw [hfn]; exact hK_int.const_mul _
  have hmoll_meas : AEStronglyMeasurable (mollify ker h w) volume := by
    have h1 : AEStronglyMeasurable (fun p : Space3 × Space3 => K (p.1 - p.2) • w p.2)
        (volume.prod volume) :=
      (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
        (hw.aestronglyMeasurable.comp_snd)
    exact h1.integral_prod_right'
  have hmoll_int : Integrable (fun x : Space3 => ‖mollify ker h w x‖ ^ 2) volume := by
    refine hprod_int.integral_prod_left.mono' (hmoll_meas.norm.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_mollify_sq_le ker hh hw x
  refine ⟨(memLp_two_iff_integrable_sq_norm hmoll_meas).mpr hmoll_int, ?_⟩
  calc ∫ x : Space3, ‖mollify ker h w x‖ ^ 2
      ≤ ∫ x : Space3, ∫ z : Space3, K z * ‖w (x - z)‖ ^ 2 :=
        integral_mono hmoll_int hprod_int.integral_prod_left (norm_mollify_sq_le ker hh hw)
    _ = ∫ z : Space3, ∫ x : Space3, K z * ‖w (x - z)‖ ^ 2 := integral_integral_swap hprod_int
    _ = ∫ z : Space3, K z * ∫ y : Space3, ‖w y‖ ^ 2 := by
        congr 1; ext z; rw [integral_const_mul, integral_sub_right_eq_self (fun y => ‖w y‖ ^ 2) z]
    _ = ∫ y : Space3, ‖w y‖ ^ 2 := by rw [integral_mul_const, hK_one, one_mul]

lemma cutoffTail_contDiff' (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate ρ)) := by
  have hpot : ContDiff ℝ ∞ (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x‖ < ρ / 2
    · have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 x] (fun _ => (0 : Space3)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx))] with y hy
        have hy_le : ‖ρ⁻¹ • y‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ]
          have : ‖y‖ < ρ / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy
          linarith
        simp [SmoothRadialCutoff.dilate, θ.zero_inner _ hy_le]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; exact hx (by positivity)
      have hθ : ContDiffAt ℝ ∞ (θ.dilate ρ) x :=
        (θ.smooth.comp ((ρ⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff)).contDiffAt
      have hcr : ContDiffOn ℝ ∞ (fun y => cross3 (c.U0 y) y) ({(0 : Space3)}ᶜ) := by
        have hfi : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun y => c.U0 y k) ({(0 : Space3)}ᶜ) :=
          fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn c.U0_smooth_off_zero
        have hgi : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun y : Space3 => y k) ({(0 : Space3)}ᶜ) :=
          fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
        have hcomp : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y => cross3 (c.U0 y) y i) ({(0 : Space3)}ᶜ) := by
          intro i; fin_cases i
          · exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
          · exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
          · exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcomp)
      exact hθ.smul (hcr.contDiffAt (isOpen_compl_singleton.mem_nhds hx0))
  have hpart : ∀ (k i : Fin 3), ContDiff ℝ ∞ (fun x => partialDerivScalar k (fun y => (θ.dilate ρ y • cross3 (c.U0 y) y) i) x) :=
    fun k i => (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hpot).fderiv_right (m := ∞) (by simp))
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => cutoffTail c.U0 (θ.dilate ρ) x i) := by
    intro i; fin_cases i
    · exact (hpart 1 2).sub (hpart 2 1)
    · exact (hpart 2 0).sub (hpart 0 2)
    · exact (hpart 0 1).sub (hpart 1 0)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)

/-- Global uniform scale-invariant bound on a single approximate profile `V_b(t, z)`:
`‖approxProfile c (θ.dilate ρ) b t z‖ ≤ C_V / (√t + ‖z‖)` for all `|b| ≤ 1`, `0 < t ≤ 1`, `z ∈ ℝ³`. -/
lemma approxProfile_pointwise_bound (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_V : ℝ, 0 < C_V ∧ ∀ b : ℝ, |b| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : Space3,
      ‖approxProfile c (θ.dilate ρ) b t z‖ ≤ C_V / (Real.sqrt t + ‖z‖) := by
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  rcases c.Phi_decay with ⟨CPhi, hCPhi, hPhi_dec⟩
  rcases c.U0_bound with ⟨C0, hC0, hU0_bd⟩
  rcases (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn
    c.Phi_smooth.continuous.continuousOn with ⟨MPhi, hMPhi⟩
  let W := cutoffTail c.U0 (θ.dilate ρ)
  have hW_smooth : ContDiff ℝ ∞ W := cutoffTail_contDiff' c θ hρ
  rcases (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn
    hW_smooth.continuous.continuousOn with ⟨MW0, hMW0⟩
  let CW : ℝ := max (2 * ρ * (max MW0 0)) C0
  have hW_bd : ∀ z : Space3, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖W z‖ ≤ (CW * (1 + 2 / ρ)) / (Real.sqrt t + ‖z‖) := by
    intro z t ht ht1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hst1 : Real.sqrt t ≤ 1 := by
      calc Real.sqrt t ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ht1
        _ = 1 := Real.sqrt_one
    by_cases hlt : ‖z‖ < ρ / 2
    · have hWz0 : W z = 0 := by
        have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 z] (fun _ => (0 : Space3)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt))] with y hy
          have hy_le : ‖ρ⁻¹ • y‖ ≤ 1 / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ]
            have : ‖y‖ < ρ / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy
            linarith
          simp [SmoothRadialCutoff.dilate, θ.zero_inner _ hy_le]
        have hpart0 : ∀ (k j : Fin 3), partialDerivScalar k (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) z = 0 := by
          intro k j
          have heqj : (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
            filter_upwards [heq] with y hy
            simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : Space3 => v j) hy
          unfold partialDerivScalar; rw [heqj.fderiv_eq, fderiv_const_apply]; simp
        ext i; fin_cases i <;> simp [W, cutoffTail, curlVec, hpart0]
      rw [hWz0, norm_zero]; positivity
    · push Not at hlt
      have hnz : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hlt
      have hW_inv : ‖W z‖ ≤ CW * ‖z‖⁻¹ := by
        by_cases h2 : ‖z‖ ≤ 2 * ρ
        · have h1 : ‖W z‖ ≤ max MW0 0 := le_trans (hMW0 z (by simpa [Metric.mem_closedBall, dist_zero_right] using h2)) (le_max_left _ _)
          have hMW_nn : 0 ≤ max MW0 0 := le_max_right _ _
          calc ‖W z‖ ≤ max MW0 0 := h1
            _ = (max MW0 0 * ‖z‖) * ‖z‖⁻¹ := by field_simp [hnz.ne']
            _ ≤ (2 * ρ * max MW0 0) * ‖z‖⁻¹ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
            _ ≤ CW * ‖z‖⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · push Not at h2
          have hgt : ρ < ‖z‖ := by linarith
          have hz0 : z ≠ 0 := norm_pos_iff.mp hnz
          have hWz : W z = c.U0 z := by
            have hopen : IsOpen {y : Space3 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
            have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 z] (fun y => cross3 (c.U0 y) y) := by
              filter_upwards [hopen.mem_nhds hgt] with y hy
              have hy_ge : 1 ≤ ‖ρ⁻¹ • y‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), le_inv_mul_iff₀ hρ]; linarith
              simp [SmoothRadialCutoff.dilate, θ.one_outer _ hy_ge]
            have hpart : ∀ (k j : Fin 3), partialDerivScalar k (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) z =
                partialDerivScalar k (fun y => cross3 (c.U0 y) y j) z := by
              intro k j
              have heqj : (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) =ᶠ[𝓝 z] (fun y => cross3 (c.U0 y) y j) := by
                filter_upwards [heq] with y hy
                simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : Space3 => v j) hy
              unfold partialDerivScalar; rw [heqj.fderiv_eq]
            have hcurl : W z = curlVec (fun y => cross3 (c.U0 y) y) z := by
              ext i; fin_cases i <;> simp [W, cutoffTail, curlVec, hpart]
            rw [hcurl]; exact sec2_curl_cross_eq_self_proof c.U0 c.U0_smooth_off_zero c.U0_div_free_off_zero c.U0_homog_neg_one z hz0
          rw [hWz]; exact le_trans (hU0_bd z hz0) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hden : Real.sqrt t + ‖z‖ ≤ (1 + 2 / ρ) * ‖z‖ := by
        have h1 : 1 ≤ (2 / ρ) * ‖z‖ := by rw [div_mul_eq_mul_div, one_le_div hρ]; linarith
        linarith
      calc ‖W z‖ ≤ CW * ‖z‖⁻¹ := hW_inv
        _ = (CW * (1 + 2 / ρ)) / ((1 + 2 / ρ) * ‖z‖) := by
            have h1 : (1 : ℝ) + 2 / ρ ≠ 0 := by positivity
            field_simp [hnz.ne', h1]
        _ ≤ (CW * (1 + 2 / ρ)) / (Real.sqrt t + ‖z‖) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  let C_V : ℝ := CU + 2 * max (max MPhi 0) CPhi + CW * (1 + 2 / ρ) + 1
  refine ⟨C_V, by positivity, fun b hb t ht ht1 z => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hden_pos : 0 < Real.sqrt t + ‖z‖ := by positivity
  have hu_le : ‖uStar c t z‖ ≤ CU / (Real.sqrt t + ‖z‖) := by
    unfold uStar; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
    have h1 := hU_bd ((Real.sqrt t)⁻¹ • z)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)] at h1
    have hmul : (Real.sqrt t)⁻¹ * (CU / (1 + (Real.sqrt t)⁻¹ * ‖z‖)) = CU / (Real.sqrt t + ‖z‖) := by
      have h2 : Real.sqrt t * (1 + (Real.sqrt t)⁻¹ * ‖z‖) = Real.sqrt t + ‖z‖ := by
        rw [mul_add, mul_one, mul_inv_cancel_left₀ hst.ne']
      rw [← h2]; field_simp [hst.ne', (show (1 : ℝ) + (Real.sqrt t)⁻¹ * ‖z‖ ≠ 0 by positivity)]
    calc (Real.sqrt t)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • z)‖
        ≤ (Real.sqrt t)⁻¹ * (CU / (1 + (Real.sqrt t)⁻¹ * ‖z‖)) := by gcongr
      _ = CU / (Real.sqrt t + ‖z‖) := hmul
  have hX_le : ‖XMode c b t z‖ ≤ (2 * max (max MPhi 0) CPhi) / (Real.sqrt t + ‖z‖) := by
    unfold XMode
    have htp : 0 < t ^ (c.lam - (1 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
    have htl : t ^ c.lam ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith [c.lam_bounds.1])
    have htl_eq : t ^ (c.lam - (1 : ℝ) / 2) = t ^ c.lam * (Real.sqrt t)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht, sub_eq_add_neg]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos htp, htl_eq]
    have hcoeff : |b| * (t ^ c.lam * (Real.sqrt t)⁻¹) ≤ (Real.sqrt t)⁻¹ := by
      have h1 : |b| * t ^ c.lam ≤ 1 * 1 := mul_le_mul hb htl (Real.rpow_nonneg ht.le _) zero_le_one
      nlinarith [inv_pos.mpr hst]
    by_cases hle : ‖z‖ ≤ Real.sqrt t
    · have hy_le : ‖(Real.sqrt t)⁻¹ • z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le), inv_mul_le_iff₀ hst, mul_one]; exact hle
      have hPhi_le : ‖c.Phi ((Real.sqrt t)⁻¹ • z)‖ ≤ max (max MPhi 0) CPhi :=
        le_trans (le_trans (hMPhi _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hy_le))
          (le_max_left _ _)) (le_max_left _ _)
      have hden : Real.sqrt t + ‖z‖ ≤ 2 * Real.sqrt t := by linarith
      calc |b| * (t ^ c.lam * (Real.sqrt t)⁻¹) * ‖c.Phi ((Real.sqrt t)⁻¹ • z)‖
          ≤ (Real.sqrt t)⁻¹ * max (max MPhi 0) CPhi :=
            mul_le_mul hcoeff hPhi_le (norm_nonneg _) (by positivity)
        _ = (2 * max (max MPhi 0) CPhi) / (2 * Real.sqrt t) := by field_simp [hst.ne']
        _ ≤ (2 * max (max MPhi 0) CPhi) / (Real.sqrt t + ‖z‖) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden
    · push Not at hle
      have hnz : 0 < ‖z‖ := lt_trans hst hle
      have hy_ge : 1 ≤ ‖(Real.sqrt t)⁻¹ • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le), le_inv_mul_iff₀ hst, mul_one]; exact hle.le
      have hPhi_dec' := hPhi_dec ((Real.sqrt t)⁻¹ • z) hy_ge
      have hpow_le : ‖(Real.sqrt t)⁻¹ • z‖ ^ (-(4 : ℝ)) ≤ ‖(Real.sqrt t)⁻¹ • z‖ ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hy_ge (by norm_num)
      have hinv_eq : ‖(Real.sqrt t)⁻¹ • z‖ ^ (-(1 : ℝ)) = Real.sqrt t * ‖z‖⁻¹ := by
        rw [Real.rpow_neg_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le), mul_inv, inv_inv]
      have hPhi_le : ‖c.Phi ((Real.sqrt t)⁻¹ • z)‖ ≤ max (max MPhi 0) CPhi * (Real.sqrt t * ‖z‖⁻¹) := by
        calc ‖c.Phi ((Real.sqrt t)⁻¹ • z)‖
            ≤ CPhi * ‖(Real.sqrt t)⁻¹ • z‖ ^ (-(4 : ℝ)) := hPhi_dec'
          _ ≤ CPhi * (Real.sqrt t * ‖z‖⁻¹) := by rw [← hinv_eq]; gcongr
          _ ≤ max (max MPhi 0) CPhi * (Real.sqrt t * ‖z‖⁻¹) := by gcongr; exact le_max_right _ _
      have hden : Real.sqrt t + ‖z‖ ≤ 2 * ‖z‖ := by linarith
      calc |b| * (t ^ c.lam * (Real.sqrt t)⁻¹) * ‖c.Phi ((Real.sqrt t)⁻¹ • z)‖
          ≤ (Real.sqrt t)⁻¹ * (max (max MPhi 0) CPhi * (Real.sqrt t * ‖z‖⁻¹)) :=
            mul_le_mul hcoeff hPhi_le (norm_nonneg _) (by positivity)
        _ = (2 * max (max MPhi 0) CPhi) / (2 * ‖z‖) := by field_simp [hst.ne', hnz.ne']
        _ ≤ (2 * max (max MPhi 0) CPhi) / (Real.sqrt t + ‖z‖) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden
  have hW_le := hW_bd z t ht ht1
  have htri : ‖approxProfile c (θ.dilate ρ) b t z‖ ≤ ‖uStar c t z‖ + ‖XMode c b t z‖ + ‖W z‖ := by
    unfold approxProfile
    calc ‖uStar c t z + XMode c b t z - W z‖
        ≤ ‖uStar c t z + XMode c b t z‖ + ‖W z‖ := norm_sub_le _ _
      _ ≤ ‖uStar c t z‖ + ‖XMode c b t z‖ + ‖W z‖ := add_le_add_left (norm_add_le _ _) _
  calc ‖approxProfile c (θ.dilate ρ) b t z‖
      ≤ CU / (Real.sqrt t + ‖z‖) + (2 * max (max MPhi 0) CPhi) / (Real.sqrt t + ‖z‖) +
        (CW * (1 + 2 / ρ)) / (Real.sqrt t + ‖z‖) := by linarith
    _ = (CU + 2 * max (max MPhi 0) CPhi + CW * (1 + 2 / ρ)) / (Real.sqrt t + ‖z‖) := by ring
    _ ≤ C_V / (Real.sqrt t + ‖z‖) := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        dsimp [C_V]; linarith

end NavierStokesPrevalence
