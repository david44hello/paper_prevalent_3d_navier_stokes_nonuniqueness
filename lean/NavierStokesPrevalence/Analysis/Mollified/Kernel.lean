-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The spatial mollifier on `L²(ℝ³)` -/

/-- The norm of a field in `L²(ℝ³)` as an integral. -/
lemma l2_norm_sq (u : L2Field) : ‖u‖ ^ 2 = ∫ y : Space3, ‖u y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma energy_norm_sq (u : EnergySpace) : ‖u‖ ^ 2 = ∫ y : Space3, ‖u.1 y‖ ^ 2 := l2_norm_sq u.1

lemma memLp_integrable_inner {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  refine (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with x
  exact norm_inner_le_norm _ _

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

/-- Product of scalar `L²` and vector `L²` functions on `Space3` is integrable. -/
private lemma integrable_smul_of_memLp_two {f : Space3 → ℝ} {g : Space3 → Space3}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun y : Space3 => f y • g y) volume := by
  have hnorm : Integrable (fun y : Space3 => ‖f y‖ ^ 2 + ‖g y‖ ^ 2) volume :=
    hf.norm.integrable_sq.add hg.norm.integrable_sq
  refine hnorm.mono' (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  nlinarith [sq_nonneg (‖f y‖ - ‖g y‖)]

/-- Linearity of `mollify ker h` on `L²(ℝ³; ℝ³)`. -/
lemma mollify_sub (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    {u v : Space3 → Space3} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (x : Space3) :
    mollify ker h (fun y => u y - v y) x = mollify ker h u x - mollify ker h v x := by
  unfold mollify
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_mem : MemLp (fun y : Space3 => K (x - y)) 2 volume := by
    have hcont_x : Continuous (fun y : Space3 => K (x - y)) := hK_cont.comp (continuous_const.sub continuous_id)
    have hsupp_x : HasCompactSupport (fun y : Space3 => K (x - y)) := by
      let e : Space3 ≃ₜ Space3 := (Homeomorph.neg Space3).trans (Homeomorph.addLeft x)
      have heq : (fun y : Space3 => K (x - y)) = K ∘ e := by
        funext y; simp [e, sub_eq_add_neg]
      rw [heq]; exact hK_supp.comp_homeomorph e
    exact hcont_x.memLp_of_hasCompactSupport hsupp_x
  have hrew : (fun y : Space3 => K (x - y) • (u y - v y)) =
      fun y => K (x - y) • u y - K (x - y) • v y := by
    funext y; exact smul_sub _ _ _
  rw [hrew]
  exact integral_sub (integrable_smul_of_memLp_two hK_mem hu) (integrable_smul_of_memLp_two hK_mem hv)

/-- Mollification agrees pointwise for `=ᵐ`-equal `L²` functions. -/
lemma mollify_congr_ae (ker : MollifierKernel) (h : ℝ)
    {u v : Space3 → Space3} (huv : u =ᵐ[volume] v) (x : Space3) :
    mollify ker h u x = mollify ker h v x := by
  unfold mollify
  refine integral_congr_ae ?_
  filter_upwards [huv] with y hy
  rw [hy]

/-- Scalar homogeneity of `mollify ker h`. -/
lemma mollify_const_smul (ker : MollifierKernel) (h c0 : ℝ) (w : Space3 → Space3) (x : Space3) :
    mollify ker h (fun y => c0 • w y) x = c0 • mollify ker h w x := by
  unfold mollify
  rw [← integral_smul]
  congr 1; funext y
  rw [smul_comm]

/-- Uniform pointwise bound `‖mollify ker h w x‖ ≤ C_K * ‖w‖_{L²}` for fixed `h > 0`. -/
lemma norm_mollify_le_const_mul_norm (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (u : L2Field) (x : Space3), ‖mollify ker h u x‖ ≤ C_K * ‖u‖ := by
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  obtain ⟨MK, hMK⟩ := hK_supp.isCompact.exists_bound_of_continuousOn hK_cont.continuousOn
  let MK' : ℝ := max MK 0 + 1
  refine ⟨Real.sqrt MK', Real.sqrt_pos.mpr (by positivity), fun u x => ?_⟩
  have h1 := norm_mollify_sq_le ker hh (Lp.memLp u) x
  have hK_le : ∀ z : Space3, K z ≤ MK' := fun z => by
    by_cases hz : z ∈ tsupport K
    · have := hMK z hz; rw [Real.norm_eq_abs] at this
      dsimp [MK']; linarith [le_abs_self (K z), le_max_left MK 0]
    · rw [image_eq_zero_of_notMem_tsupport hz]; dsimp [MK']; positivity
  have hu_sq : Integrable (fun z : Space3 => ‖(u : Space3 → Space3) (x - z)‖ ^ 2) volume :=
    ((Lp.memLp u).norm.integrable_sq).comp_sub_left x
  have hK_prod_int : Integrable (fun z : Space3 => K z * ‖(u : Space3 → Space3) (x - z)‖ ^ 2) volume :=
    (hu_sq.const_mul MK').mono' (hK_cont.aestronglyMeasurable.mul hu_sq.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hK_le z) (sq_nonneg _))
  have h2 : ∫ z : Space3, K z * ‖(u : Space3 → Space3) (x - z)‖ ^ 2 ≤ MK' * ‖u‖ ^ 2 := by
    calc ∫ z : Space3, K z * ‖(u : Space3 → Space3) (x - z)‖ ^ 2
        ≤ ∫ z : Space3, MK' * ‖(u : Space3 → Space3) (x - z)‖ ^ 2 :=
          integral_mono hK_prod_int (hu_sq.const_mul MK') fun z =>
            mul_le_mul_of_nonneg_right (hK_le z) (sq_nonneg _)
      _ = MK' * ∫ z : Space3, ‖(u : Space3 → Space3) (x - z)‖ ^ 2 := integral_const_mul _ _
      _ = MK' * ∫ y : Space3, ‖(u : Space3 → Space3) y‖ ^ 2 := by
          rw [integral_sub_left_eq_self (μ := (volume : Measure Space3))
            (fun y => ‖(u : Space3 → Space3) y‖ ^ 2) x]
      _ = MK' * ‖u‖ ^ 2 := by rw [← l2_norm_sq]
  have hsq : ‖mollify ker h u x‖ ^ 2 ≤ (Real.sqrt MK' * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h1.trans h2
  have hnn1 : 0 ≤ ‖mollify ker h u x‖ := norm_nonneg _
  have hnn2 : 0 ≤ Real.sqrt MK' * ‖u‖ := by positivity
  nlinarith [sq_nonneg (‖mollify ker h u x‖ - Real.sqrt MK' * ‖u‖)]

/-- Continuity of `x ↦ mollify ker h u x` for any `u ∈ L²(ℝ³; ℝ³)` and `h > 0`. -/
lemma continuous_mollify (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u : L2Field) :
    Continuous (fun x : Space3 => mollify ker h u x) := by
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_s : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_uc : UniformContinuous K := hK_s.uniformContinuous_of_continuous hK_c
  rw [Metric.continuous_iff]
  intro x0' δ hδ
  let Vh : ℝ := (volume (Metric.closedBall (0 : Space3) (h + 1))).toReal
  have hVh_nn : 0 ≤ Vh := ENNReal.toReal_nonneg
  let Mw0 : ℝ := ‖u‖ + 1
  obtain ⟨δx, hδx_pos, hδx⟩ := Metric.uniformContinuous_iff.mp hK_uc
    (δ / (Mw0 * Real.sqrt (Vh + 1))) (by positivity)
  refine ⟨min δx 1, lt_min hδx_pos one_pos, fun x hdx => ?_⟩
  rw [dist_eq_norm]
  have hint_z : ∀ z0 : Space3, Integrable (fun y : Space3 => K (z0 - y) • u y) volume := fun z0 => by
    have hc : Continuous (fun y => K (z0 - y)) := hK_c.comp (continuous_const.sub continuous_id)
    have hs : HasCompactSupport (fun y => K (z0 - y)) := by
      let e : Space3 ≃ₜ Space3 := (Homeomorph.neg Space3).trans (Homeomorph.addLeft z0)
      have heq : (fun y => K (z0 - y)) = K ∘ e := by funext y; simp [e, sub_eq_add_neg]
      rw [heq]; exact hK_s.comp_homeomorph e
    exact integrable_smul_of_memLp_two (hc.memLp_of_hasCompactSupport hs) (Lp.memLp u)
  change ‖(∫ y : Space3, K (x - y) • u y) - ∫ y : Space3, K (x0' - y) • u y‖ < δ
  rw [← integral_sub (hint_z x) (hint_z x0')]
  have hrew : (fun y : Space3 => K (x - y) • u y - K (x0' - y) • u y) =
      fun y => (K (x - y) - K (x0' - y)) • u y := by funext y; exact (sub_smul _ _ _).symm
  rw [hrew]
  let diffK : Space3 → ℝ := fun y => K (x - y) - K (x0' - y)
  have hdiff_zero : ∀ y ∉ Metric.closedBall x0' (h + 1), diffK y = 0 := by
    intro y hy
    have hy_gt : h + 1 < dist y x0' := by simpa [Metric.mem_closedBall] using hy
    have hdx1 : dist x x0' < 1 := hdx.trans_le (min_le_right _ _)
    have h1_out : K (x - y) = 0 := by
      by_contra hne
      have hmem := mollifier_kernel_support_subset ker hh hne
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hmem
      linarith [dist_triangle y x x0']
    have h2_out : K (x0' - y) = 0 := by
      by_contra hne
      have hmem := mollifier_kernel_support_subset ker hh hne
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hmem
      linarith
    simp [diffK, h1_out, h2_out]
  have hdiff_c : Continuous diffK :=
    (hK_c.comp (continuous_const.sub continuous_id)).sub (hK_c.comp (continuous_const.sub continuous_id))
  have hdiff_mem : MemLp diffK 2 volume :=
    hdiff_c.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0' (h + 1)) fun y hy => by
        by_contra hnot; exact hy (hdiff_zero y hnot))
  have hnorm_diffK : ‖hdiff_mem.toLp diffK‖ ≤ (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1) := by
    have hsq : ‖hdiff_mem.toLp diffK‖ ^ 2 ≤ ((δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (fun y : Space3 => inner ℝ ((hdiff_mem.toLp diffK) y) ((hdiff_mem.toLp diffK) y)) =ᵐ[volume]
          fun y => ‖diffK y‖ ^ 2 := by
        filter_upwards [hdiff_mem.coeFn_toLp] with y hy; rw [hy, real_inner_self_eq_norm_sq]
      rw [integral_congr_ae hcongr,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [hdiff_zero y hy, norm_zero, zero_pow (by norm_num)]]
      have hle : ∫ y in Metric.closedBall x0' (h + 1), ‖diffK y‖ ^ 2 ≤
          ∫ _y in Metric.closedBall x0' (h + 1), (δ / (Mw0 * Real.sqrt (Vh + 1))) ^ 2 :=
        setIntegral_mono_on (hdiff_mem.norm.integrable_sq).integrableOn
          (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall fun y _ => by
            have hdp_y : dist (x - y) (x0' - y) < δx := by
              simpa [dist_eq_norm] using hdx.trans_le (min_le_left _ _)
            have hlt := hδx hdp_y
            rw [Real.dist_eq] at hlt; rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      have hvol_eq : (volume (Metric.closedBall x0' (h + 1))).toReal = Vh := by
        dsimp [Vh]; rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
      rw [hvol_eq] at hle
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hpos_sq : 0 ≤ (δ / (Mw0 * Real.sqrt (Vh + 1))) ^ 2 := sq_nonneg _
      nlinarith
    have hnn1 : 0 ≤ ‖hdiff_mem.toLp diffK‖ := norm_nonneg _
    have hnn2 : 0 ≤ (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1) := by positivity
    nlinarith [sq_nonneg (‖hdiff_mem.toLp diffK‖ - (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1))]
  have hcs : ∫ y : Space3, |diffK y| * ‖u y‖ ≤ ‖hdiff_mem.toLp diffK‖ * ‖u‖ := by
    let f1 : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := hdiff_mem.norm.toLp (fun y => ‖diffK y‖)
    let f2 : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := (Lp.memLp u).norm.toLp (fun y => ‖u y‖)
    have hinner : inner ℝ f1 f2 = ∫ y : Space3, |diffK y| * ‖u y‖ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hdiff_mem.norm.coeFn_toLp, (Lp.memLp u).norm.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, mul_comm]
    have hn1 : ‖f1‖ = ‖hdiff_mem.toLp diffK‖ := by
      have hsq : ‖f1‖ ^ 2 = ‖hdiff_mem.toLp diffK‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hdiff_mem.norm.coeFn_toLp, hdiff_mem.coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_norm]
      nlinarith [norm_nonneg f1, norm_nonneg (hdiff_mem.toLp diffK)]
    have hn2 : ‖f2‖ = ‖u‖ := by
      have hsq : ‖f2‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp u).norm.coeFn_toLp] with y hy2
        rw [hy2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_norm]
      nlinarith [norm_nonneg f2, norm_nonneg u]
    have hle := abs_real_inner_le_norm f1 f2
    rw [hinner, hn1, hn2] at hle; exact (le_abs_self _).trans hle
  have hnorm_int : ‖∫ y : Space3, diffK y • u y‖ ≤ ∫ y : Space3, |diffK y| * ‖u y‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)))
    dsimp only; rw [norm_smul, Real.norm_eq_abs]
  have hs_pos : 0 < Real.sqrt (Vh + 1) := Real.sqrt_pos.mpr (by positivity)
  have hMw0_pos : 0 < Mw0 := by dsimp [Mw0]; positivity
  have hsimp : (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1) = δ / Mw0 := by
    field_simp [hs_pos.ne', hMw0_pos.ne']
  have hprod_lt : (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1) * ‖u‖ < δ := by
    rw [hsimp]
    have hlt_w : ‖u‖ < Mw0 := by dsimp [Mw0]; linarith
    calc (δ / Mw0) * ‖u‖ < (δ / Mw0) * Mw0 := mul_lt_mul_of_pos_left hlt_w (by positivity)
      _ = δ := by field_simp [hMw0_pos.ne']
  exact lt_of_le_of_lt (hnorm_int.trans (hcs.trans (mul_le_mul_of_nonneg_right hnorm_diffK (norm_nonneg _)))) hprod_lt

/-- Auxiliary `L^2` weak-solenoidality preservation under spatial mollification `J_h`. -/
lemma isWeaklyDivFree_mollify (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    (u : EnergySpace) :
    ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ x : Space3, inner ℝ (mollify ker h u.1 x) (gradScalar φ x) = 0 := by
  intro φ hφ
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hgrad_mem : MemLp (gradScalar φ) 2 volume :=
    (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
  -- Express `mollify ker h u.1 x = ∫ z, K z • u.1 (x - z)` and swap integrals by Fubini!
  have hrew : ∀ x : Space3, inner ℝ (mollify ker h u.1 x) (gradScalar φ x) =
      ∫ z : Space3, K z * inner ℝ (u.1 (x - z)) (gradScalar φ x) := by
    intro x
    have h1 : mollify ker h u.1 x = ∫ z : Space3, K z • u.1 (x - z) := by
      unfold mollify
      have := integral_sub_left_eq_self (μ := (volume : Measure Space3)) (fun y => K (x - y) • u.1 y) x
      simpa [K, sub_sub_cancel] using this.symm
    have hint : Integrable (fun z : Space3 => K z • u.1 (x - z)) volume := by
      have hK2 : MemLp K 2 volume := hK_cont.memLp_of_hasCompactSupport hK_supp
      have hu_s : MemLp (fun z : Space3 => u.1 (x - z)) 2 volume :=
        (Lp.memLp u.1).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      refine (hK2.integrable_mul hu_s.norm).mono' (hK_cont.aestronglyMeasurable.smul hu_s.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_smul, Real.norm_of_nonneg (hK_nn z)]; rfl
    rw [h1, real_inner_comm]
    change (innerSL ℝ (gradScalar φ x)) (∫ z : Space3, K z • u.1 (x - z)) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change inner ℝ (gradScalar φ x) (K z • u.1 (x - z)) = K z * inner ℝ (u.1 (x - z)) (gradScalar φ x)
    rw [real_inner_comm, real_inner_smul_left]
  have hprod_int : Integrable (fun p : Space3 × Space3 => K p.2 * inner ℝ (u.1 (p.1 - p.2)) (gradScalar φ p.1))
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
    have hmeas : AEStronglyMeasurable (fun p : Space3 × Space3 => K p.2 * inner ℝ (u.1 (p.1 - p.2)) (gradScalar φ p.1))
        (volume.prod volume) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul
        (((Lp.memLp u.1).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).inner
          ((continuous_gradScalar_of_smooth hφ.1).comp continuous_fst).aestronglyMeasurable)
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · have hu_s : MemLp (fun x : Space3 => u.1 (x - z)) 2 volume :=
        (Lp.memLp u.1).comp_measurePreserving (measurePreserving_sub_right volume z)
      exact (memLp_integrable_inner hu_s hgrad_mem).const_mul (K z)
    · have hmeas_z : AEStronglyMeasurable (fun z : Space3 => ∫ x : Space3, ‖K z * inner ℝ (u.1 (x - z)) (gradScalar φ x)‖) volume :=
        (hmeas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      refine (hK_int.const_mul (‖u.1‖ * ‖hgrad_mem.toLp (gradScalar φ)‖)).mono' hmeas_z ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hu_s : MemLp (fun x : Space3 => u.1 (x - z)) 2 volume :=
        (Lp.memLp u.1).comp_measurePreserving (measurePreserving_sub_right volume z)
      have hpt : (fun x : Space3 => ‖K z * inner ℝ (u.1 (x - z)) (gradScalar φ x)‖) =
          fun x => K z * |inner ℝ (u.1 (x - z)) (gradScalar φ x)| := by
        ext x; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z)]
      rw [hpt, integral_const_mul, mul_comm (‖u.1‖ * _)]
      refine mul_le_mul_of_nonneg_left ?_ (hK_nn z)
      have hcs : ∫ x : Space3, |inner ℝ (u.1 (x - z)) (gradScalar φ x)| ≤
          ‖u.1‖ * ‖hgrad_mem.toLp (gradScalar φ)‖ := by
        let f1 := hu_s.norm.toLp _
        let f2 := hgrad_mem.norm.toLp _
        have h12 : ∫ x : Space3, ‖u.1 (x - z)‖ * ‖gradScalar φ x‖ = inner ℝ f1 f2 := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hu_s.norm.coeFn_toLp, hgrad_mem.norm.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
        have hn1 : ‖f1‖ = ‖u.1‖ := by
          have hsq : ‖f1‖ ^ 2 = ‖u.1‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def, show ‖u.1‖ ^ 2 = ‖u‖ ^ 2 from rfl, energy_norm_sq u]
            calc ∫ x : Space3, inner ℝ (f1 x) (f1 x) = ∫ x : Space3, ‖u.1 (x - z)‖ ^ 2 := by
                  refine integral_congr_ae ?_
                  filter_upwards [hu_s.norm.coeFn_toLp] with x hx
                  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
              _ = ∫ y : Space3, ‖u.1 y‖ ^ 2 := integral_sub_right_eq_self (fun y => ‖u.1 y‖ ^ 2) z
          nlinarith [norm_nonneg f1, norm_nonneg u.1]
        have hn2 : ‖f2‖ = ‖hgrad_mem.toLp (gradScalar φ)‖ := by
          have hsq : ‖f2‖ ^ 2 = ‖hgrad_mem.toLp (gradScalar φ)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hgrad_mem.norm.coeFn_toLp, hgrad_mem.coeFn_toLp] with x hx1 hx2
            rw [hx1, hx2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg f2, norm_nonneg (hgrad_mem.toLp (gradScalar φ))]
        calc ∫ x : Space3, |inner ℝ (u.1 (x - z)) (gradScalar φ x)|
            ≤ ∫ x : Space3, ‖u.1 (x - z)‖ * ‖gradScalar φ x‖ :=
              integral_mono (memLp_integrable_inner hu_s hgrad_mem).abs (hu_s.norm.integrable_mul hgrad_mem.norm)
                (fun x => abs_real_inner_le_norm _ _)
          _ = inner ℝ f1 f2 := h12
          _ ≤ |inner ℝ f1 f2| := le_abs_self _
          _ ≤ ‖f1‖ * ‖f2‖ := abs_real_inner_le_norm f1 f2
          _ = ‖u.1‖ * ‖hgrad_mem.toLp (gradScalar φ)‖ := by rw [hn1, hn2]
      exact hcs
  simp_rw [hrew]
  rw [integral_integral_swap hprod_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only; rw [integral_const_mul]
  have htau0 : ∫ x : Space3, inner ℝ (u.1 (x - z)) (gradScalar φ x) = 0 := by
    have h1 := (tauH z u).2 φ hφ
    have hae : (fun x : Space3 => inner ℝ ((tauH z u).1 x) (gradScalar φ x)) =ᵐ[volume]
        fun x => inner ℝ (u.1 (x - z)) (gradScalar φ x) :=
      (tauL2_ae z u.1).mono fun x hx => by change inner ℝ ((tauL2 z u.1) x) (gradScalar φ x) = _; rw [hx]
    rw [← integral_congr_ae hae]; exact h1
  rw [htau0, mul_zero]; rfl

/-- Differences of mollified fields. -/
lemma mollify_energy_sub (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u v : EnergySpace) (x : Space3) :
    mollify ker h (u - v).1 x = mollify ker h u.1 x - mollify ker h v.1 x := by
  rw [← mollify_sub ker hh (Lp.memLp u.1) (Lp.memLp v.1)]
  refine mollify_congr_ae ker h ?_ x
  filter_upwards [Lp.coeFn_sub u.1 v.1] with y hy
  exact hy

/-- Multiples of mollified fields. -/
lemma mollify_energy_smul (ker : MollifierKernel) (h c : ℝ) (u : EnergySpace) (x : Space3) :
    mollify ker h (c • u).1 x = c • mollify ker h u.1 x := by
  rw [← mollify_const_smul]
  refine mollify_congr_ae ker h ?_ x
  filter_upwards [Lp.coeFn_smul c u.1] with y hy
  exact hy

/-- The mollified curve is continuous in time and space. -/
lemma continuousOn_mollify (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) {s : Set ℝ} {w : ℝ → EnergySpace}
    (hw : ContinuousOn w s) :
    ContinuousOn (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2) (s ×ˢ (Set.univ : Set Space3)) := by
  obtain ⟨C, hC, hbd⟩ := norm_mollify_le_const_mul_norm ker hh
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  have h1 : Tendsto (fun tx : ℝ × Space3 =>
      C * ‖w tx.1 - w t₀‖ + ‖mollify ker h (w t₀).1 tx.2 - mollify ker h (w t₀).1 x₀‖)
      (𝓝[s ×ˢ (Set.univ : Set Space3)] (t₀, x₀)) (𝓝 0) := by
    have ha : Tendsto (fun tx : ℝ × Space3 => w tx.1) (𝓝[s ×ˢ (Set.univ : Set Space3)] (t₀, x₀)) (𝓝 (w t₀)) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (t₀, x₀)) (hw t₀ ht₀) continuous_fst.continuousWithinAt
        (fun tx htx => htx.1)
    have hb : Tendsto (fun tx : ℝ × Space3 => mollify ker h (w t₀).1 tx.2)
        (𝓝[s ×ˢ (Set.univ : Set Space3)] (t₀, x₀)) (𝓝 (mollify ker h (w t₀).1 x₀)) :=
      ((continuous_mollify ker hh (w t₀).1).comp continuous_snd).continuousAt.continuousWithinAt
    have hc := ((tendsto_iff_norm_sub_tendsto_zero.1 ha).const_mul C).add (tendsto_iff_norm_sub_tendsto_zero.1 hb)
    simpa using hc
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun tx => ?_) h1)
  have h2 : mollify ker h (w tx.1).1 tx.2 - mollify ker h (w t₀).1 x₀ =
      mollify ker h (w tx.1 - w t₀).1 tx.2 + (mollify ker h (w t₀).1 tx.2 - mollify ker h (w t₀).1 x₀) := by
    rw [mollify_energy_sub ker hh]; abel
  change ‖mollify ker h (w tx.1).1 tx.2 - mollify ker h (w t₀).1 x₀‖ ≤ _
  rw [h2]
  exact (norm_add_le _ _).trans (add_le_add (hbd _ _) le_rfl)

end NavierStokesPrevalence.Mollified
