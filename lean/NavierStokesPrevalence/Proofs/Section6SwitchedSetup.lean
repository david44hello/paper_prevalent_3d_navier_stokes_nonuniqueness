-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.DyadicShells
public import NavierStokesPrevalence.Proofs.Section2Curl
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section6StrongTrace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace NavierStokesPrevalence.Section6SwitchedHelpers

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! ## Section 1: Explicit Mollifier Kernel and Spatial Mollifier Inequalities -/

/-- Explicit smooth spatial mollifier kernel `ker : MollifierKernel` built from
`ContDiffBump (0 : Space3)` with `rIn = 1/4`, `rOut = 1/2`, normalized to unit integral. -/
noncomputable def explicitMollifierKernel : MollifierKernel := by
  let b : ContDiffBump (0 : Space3) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hb_int : Integrable (b : Space3 → ℝ) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hb_pos : 0 < ∫ x : Space3, b x := by
    have hball_pos : 0 < (volume (Metric.ball (0 : Space3) (1 / 4))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
        (measure_ball_lt_top.ne)
    have hle : ∫ x in Metric.ball (0 : Space3) (1 / 4), (1 : ℝ) ≤ ∫ x : Space3, b x := by
      have h1 : ∫ x in Metric.ball (0 : Space3) (1 / 4), (1 : ℝ) =
          ∫ x in Metric.ball (0 : Space3) (1 / 4), b x := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have hmem : x ∈ Metric.closedBall (0 : Space3) b.rIn :=
          Metric.ball_subset_closedBall (by simpa [b] using hx)
        exact (b.one_of_mem_closedBall hmem).symm
      rw [h1]
      exact setIntegral_le_integral hb_int (Filter.Eventually.of_forall b.nonneg')
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hle
    linarith
  let I : ℝ := ∫ x : Space3, b x
  refine
    { j := fun x => I⁻¹ * b x
      smooth := contDiff_const.mul b.contDiff
      nonneg := fun x => mul_nonneg (inv_nonneg.mpr hb_pos.le) (b.nonneg' x)
      supp_ball := ?_
      integral_one := ?_ }
  · intro x hx
    have hsub : tsupport (fun y : Space3 => I⁻¹ * b y) ⊆ tsupport (b : Space3 → ℝ) :=
      tsupport_mul_subset_right
    have hb_supp : tsupport (b : Space3 → ℝ) ⊆ Metric.closedBall (0 : Space3) (1 / 2) := by
      simpa [b] using b.tsupport_eq.subset
    have hmem : x ∈ Metric.closedBall (0 : Space3) (1 / 2) := hb_supp (hsub hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hb_pos.ne'

private lemma ker_hasCompactSupport (ker : MollifierKernel) : HasCompactSupport ker.j :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 1)
    (Set.Subset.trans (subset_tsupport ker.j)
      (Set.Subset.trans ker.supp_ball Metric.ball_subset_closedBall))

private lemma ker_integrable (ker : MollifierKernel) : Integrable ker.j :=
  ker.smooth.continuous.integrable_of_hasCompactSupport (ker_hasCompactSupport ker)

lemma l2_norm_sq_eq (w : L2Field) :
    ∫ x : Space3, ‖w x‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (real_inner_self_eq_norm_sq (w x)).symm

private lemma l2_norm_rpow2_eq (w : L2Field) :
    (∫ x : Space3, ‖w x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = ‖w‖ := by
  have h1 : (fun x : Space3 => ‖w x‖ ^ (2 : ℝ)) = fun x => ‖w x‖ ^ 2 := by
    ext x; exact Real.rpow_two _
  rw [h1, l2_norm_sq_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]

private lemma memLp2_integrable_smul {f : Space3 → ℝ} {g : Space3 → Space3}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x : Space3 => f x • g x) :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by simp [norm_smul])

lemma space3_smul_integral_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 < a) (f : Space3 → E) :
    ∫ x : Space3, f (a • x) = (a ^ (-(3 : ℝ))) • ∫ y : Space3, f y := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure Space3)) f a
  rw [finrank_euclideanSpace_fin] at h
  rw [h, abs_of_pos (inv_pos.mpr (pow_pos ha 3)), Real.rpow_neg ha.le,
    show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

private lemma aestronglyMeasurable_comp_smul_space3 {E : Type*} [TopologicalSpace E]
    {f : Space3 → E} {h : ℝ} (hh : h ≠ 0) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun z : Space3 => f (h • z)) volume := by
  rcases hf with ⟨g, hg, hfg⟩
  refine ⟨fun z => g (h • z), hg.comp_measurable (measurable_const_smul h), ?_⟩
  rw [Filter.EventuallyEq, ae_iff] at hfg ⊢
  have hsub : {z : Space3 | ¬f (h • z) = g (h • z)} = (fun z : Space3 => h • z) ⁻¹' {u : Space3 | ¬f u = g u} := rfl
  rw [hsub, Measure.addHaar_preimage_smul volume hh, hfg, mul_zero]

private lemma measurePreserving_sub_left' (x : Space3) :
    MeasurePreserving (Homeomorph.subLeft x)
      (volume : Measure Space3) (volume : Measure Space3) := by
  have heq : (Homeomorph.subLeft x : Space3 → Space3) = (fun u => x + u) ∘ (fun u => -u) := by
    ext u; simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left (volume : Measure Space3) x).comp
    (Measure.measurePreserving_neg (volume : Measure Space3))

private def shearHomeomorph (h : ℝ) : Space3 × Space3 ≃ₜ Space3 × Space3 where
  toFun := fun xz => (xz.1 - h • xz.2, xz.2)
  invFun := fun yz => (yz.1 + h • yz.2, yz.2)
  left_inv := fun ⟨x, z⟩ => by simp
  right_inv := fun ⟨y, z⟩ => by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_shear (h : ℝ) :
    MeasurePreserving (shearHomeomorph h)
      ((volume : Measure Space3).prod (volume : Measure Space3))
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
  refine ⟨(shearHomeomorph h).continuous.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (shearHomeomorph h).continuous.measurable (hs.prod ht)]
  have hmeas_pre : MeasurableSet ((shearHomeomorph h) ⁻¹' (s ×ˢ t)) :=
    (shearHomeomorph h).continuous.measurable (hs.prod ht)
  calc ((volume : Measure Space3).prod volume) ((shearHomeomorph h) ⁻¹' (s ×ˢ t))
      = ∫⁻ xz : Space3 × Space3,
          Set.indicator ((shearHomeomorph h) ⁻¹' (s ×ˢ t)) (fun _ : Space3 × Space3 => (1 : ℝ≥0∞)) xz
          ∂((volume : Measure Space3).prod volume) := by
        rw [lintegral_indicator hmeas_pre]; simp
    _ = ∫⁻ z : Space3, ∫⁻ x : Space3,
          Set.indicator ((shearHomeomorph h) ⁻¹' (s ×ˢ t)) (fun _ : Space3 × Space3 => (1 : ℝ≥0∞)) (x, z) :=
        lintegral_prod_symm _ (((measurable_const : Measurable fun _ : Space3 × Space3 => (1 : ℝ≥0∞)).indicator hmeas_pre).aemeasurable)
    _ = ∫⁻ z : Space3, Set.indicator t (fun _ => volume s) z := by
        congr 1; ext z
        by_cases hz : z ∈ t
        · simp only [Set.indicator_of_mem hz]
          have hslice : (fun x : Space3 =>
              Set.indicator ((shearHomeomorph h) ⁻¹' (s ×ˢ t)) (fun _ : Space3 × Space3 => (1 : ℝ≥0∞)) (x, z)) =
              Set.indicator ((fun x => x - h • z) ⁻¹' s) (fun _ : Space3 => (1 : ℝ≥0∞)) := by
            ext x; by_cases hx : x - h • z ∈ s <;> simp [shearHomeomorph, hx, hz]
          have hmeas_sh : Measurable (fun x : Space3 => x - h • z) := by fun_prop
          rw [hslice, lintegral_indicator (hmeas_sh hs), setLIntegral_one]
          exact (measurePreserving_sub_right (volume : Measure Space3) (h • z)).measure_preimage hs.nullMeasurableSet
        · simp only [Set.indicator_of_notMem hz]
          have hslice : (fun x : Space3 =>
              Set.indicator ((shearHomeomorph h) ⁻¹' (s ×ˢ t)) (fun _ : Space3 × Space3 => (1 : ℝ≥0∞)) (x, z)) =
              fun _ => (0 : ℝ≥0∞) := by
            ext x; simp [shearHomeomorph, hz]
          rw [hslice, lintegral_zero]
    _ = volume s * volume t := by rw [lintegral_indicator ht, setLIntegral_const]

/-- Change-of-variables representation of spatial mollification:
`(J_h w)(x) = ∫ z, ker.j z • w (x - h • z)` for `h > 0`. -/
private lemma mollify_eq_sub_integral (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    (w : Space3 → Space3) (x : Space3) :
    mollify ker h w x = ∫ z : Space3, ker.j z • w (x - h • z) := by
  unfold mollify
  have h1 : ∫ y : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x - y))) • w y =
      ∫ u : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) • w (x - u) := by
    simpa [Homeomorph.subLeft, sub_sub_cancel] using
      ((measurePreserving_sub_left' x).integral_comp (Homeomorph.subLeft x).measurableEmbedding
        (fun u => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) • w (x - u)))
  rw [h1]
  have h2 := space3_smul_integral_eq' h hh
    (fun u => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) • w (x - u))
  have hsimp : (fun z : Space3 => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (h • z))) • w (x - h • z)) =
      fun z : Space3 => h ^ (-(3 : ℝ)) • (ker.j z • w (x - h • z)) := by
    ext z
    rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul, mul_smul]
  rw [hsimp, integral_smul] at h2
  have hmul : h ^ (3 : ℝ) * h ^ (-(3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hh]; simp
  calc ∫ u : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) • w (x - u)
      = h ^ (3 : ℝ) • (h ^ (-(3 : ℝ)) • ∫ u : Space3,
          (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) • w (x - u)) := by
        rw [smul_smul, hmul, one_smul]
    _ = h ^ (3 : ℝ) • (h ^ (-(3 : ℝ)) • ∫ z : Space3, ker.j z • w (x - h • z)) := by
        rw [← h2]
    _ = ∫ z : Space3, ker.j z • w (x - h • z) := by
        rw [smul_smul, hmul, one_smul]

private lemma ker_shifted_continuous (ker : MollifierKernel) (h : ℝ) (x : Space3) :
    Continuous (fun y : Space3 => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x - y))) := by
  have hc1 : Continuous (fun y : Space3 => h⁻¹ • (x - y)) := by fun_prop
  exact continuous_const.mul (ker.smooth.continuous.comp hc1)

private lemma ker_shifted_hasCompactSupport (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    (x : Space3) :
    HasCompactSupport (fun y : Space3 => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x - y))) := by
  have hcomp : HasCompactSupport (fun y : Space3 => ker.j (h⁻¹ • (x - y))) := by
    have heq : (fun y : Space3 => ker.j (h⁻¹ • (x - y))) =
        ker.j ∘ ((Homeomorph.subLeft x).trans (Homeomorph.smulOfNeZero h⁻¹ (inv_ne_zero hh.ne'))) := rfl
    rw [heq]
    exact (ker_hasCompactSupport ker).comp_homeomorph _
  exact hcomp.mul_left

/-- Pointwise bound `‖J_h w(x)‖ ≤ C_ker * h^{-3/2} * ‖w‖_2` for any `w ∈ L²(ℝ³; ℝ³)`. -/
lemma mollify_norm_le_L2 (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (w : L2Field)
    (x : Space3) :
    ‖mollify ker h w x‖ ≤
      (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2) * ‖w‖ := by
  let k_x : Space3 → ℝ := fun y => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x - y))
  have hk_memLp : MemLp k_x 2 volume :=
    (ker_shifted_continuous ker h x).memLp_of_hasCompactSupport (ker_shifted_hasCompactSupport ker hh x)
  have hcs : ∫ y : Space3, |k_x y| * ‖w y‖ ≤
      (∫ y : Space3, (k_x y) ^ 2) ^ ((1 : ℝ) / 2) * (∫ y : Space3, ‖w y‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    have h1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun y => abs_nonneg (k_x y))
      (Filter.Eventually.of_forall fun y => norm_nonneg (w y))
      (by simpa using hk_memLp.norm) (by simpa using (Lp.memLp w).norm)
    simpa [Real.rpow_two, sq_abs] using h1
  have hk_sq : ∫ y : Space3, (k_x y) ^ 2 = h ^ (-(3 : ℝ)) * ∫ z : Space3, (ker.j z) ^ 2 := by
    have hshift : ∫ y : Space3, (k_x y) ^ 2 =
        ∫ u : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) ^ 2 := by
      simpa [k_x, Homeomorph.subLeft, sub_sub_cancel] using
        ((measurePreserving_sub_left' x).integral_comp (Homeomorph.subLeft x).measurableEmbedding
          (fun u => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) ^ 2))
    rw [hshift]
    have hsc := space3_smul_integral_eq' h hh (fun u => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) ^ 2)
    have hsimp : (fun z : Space3 => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (h • z))) ^ 2) =
        fun z : Space3 => (h ^ (-(3 : ℝ))) ^ 2 * (ker.j z) ^ 2 := by
      ext z; rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul, mul_pow]
    rw [hsimp, integral_const_mul, smul_eq_mul] at hsc
    have hpow : h ^ (3 : ℝ) * h ^ (-(3 : ℝ)) = 1 := by rw [← Real.rpow_add hh]; simp
    have hpow2 : h ^ (3 : ℝ) * (h ^ (-(3 : ℝ))) ^ 2 = h ^ (-(3 : ℝ)) := by
      rw [sq, ← mul_assoc, hpow, one_mul]
    calc ∫ u : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) ^ 2
        = h ^ (3 : ℝ) * (h ^ (-(3 : ℝ)) * ∫ u : Space3, (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • u)) ^ 2) := by
          rw [← mul_assoc, hpow, one_mul]
      _ = h ^ (3 : ℝ) * ((h ^ (-(3 : ℝ))) ^ 2 * ∫ z : Space3, (ker.j z) ^ 2) := by rw [← hsc]
      _ = h ^ (-(3 : ℝ)) * ∫ z : Space3, (ker.j z) ^ 2 := by rw [← mul_assoc, hpow2]
  have hw_norm : (∫ y : Space3, ‖w y‖ ^ 2) ^ ((1 : ℝ) / 2) = ‖w‖ := by
    rw [l2_norm_sq_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]
  have hnorm_le : ‖mollify ker h w x‖ ≤ ∫ y : Space3, |k_x y| * ‖w y‖ := by
    unfold mollify
    calc ‖∫ y : Space3, k_x y • w y‖
        ≤ ∫ y : Space3, ‖k_x y • w y‖ := norm_integral_le_integral_norm _
      _ = ∫ y : Space3, |k_x y| * ‖w y‖ := by
          congr 1; ext y; rw [norm_smul, Real.norm_eq_abs]
  calc ‖mollify ker h w x‖
      ≤ ∫ y : Space3, |k_x y| * ‖w y‖ := hnorm_le
    _ ≤ (∫ y : Space3, (k_x y) ^ 2) ^ ((1 : ℝ) / 2) * (∫ y : Space3, ‖w y‖ ^ 2) ^ ((1 : ℝ) / 2) := hcs
    _ = (h ^ (-(3 : ℝ)) * ∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * ‖w‖ := by
        rw [hk_sq, hw_norm]
    _ = (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2) * ‖w‖ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hh.le _) (integral_nonneg fun _ => sq_nonneg _),
          ← Real.rpow_mul hh.le]
        ring_nf

/-- Joint continuity of `(t, x) ↦ J_h (w t) x` when `w` is continuous on `[a, b]` in `H`. -/
lemma mollify_continuousOn_spacetime (ker : MollifierKernel) {h a b : ℝ} (hh : 0 < h)
    {w : ℝ → EnergySpace} (hw : ContinuousOn w (Set.Icc a b)) :
    ContinuousOn (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2)
      (Set.Icc a b ×ˢ (Set.univ : Set Space3)) := by
  intro ⟨t0, x0⟩ ⟨ht0, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hbdd : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc a b, ‖w t‖ ≤ M := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hw with ⟨M0, hM0⟩
    exact ⟨max M0 0 + 1, by positivity, fun t ht => le_trans (hM0 t ht) (by linarith [le_max_left M0 0])⟩
  rcases hbdd with ⟨M, hM, hM_le⟩
  let Ck : ℝ := (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2) + 1
  have hCk : 0 < Ck := by
    have : 0 ≤ (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (Real.rpow_nonneg hh.le _)
    dsimp [Ck]; linarith
  have ht_cont := (Metric.continuousWithinAt_iff.mp (hw t0 ht0)) (ε / (2 * Ck)) (by positivity)
  rcases ht_cont with ⟨δt, hδt, hdt⟩
  have hker_uc : UniformContinuous ker.j :=
    (ker_hasCompactSupport ker).uniformContinuous_of_continuous ker.smooth.continuous
  have hvol : 0 < (volume (Metric.ball x0 (h + 1))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x0 (by positivity)).ne' measure_ball_lt_top.ne
  let η : ℝ := ε / (2 * M * (h ^ (-(3 : ℝ)) * (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2) + 1))
  have hη : 0 < η := by positivity
  rcases Metric.uniformContinuous_iff.mp hker_uc η hη with ⟨δj, hδj, hdj⟩
  refine ⟨min (min δt 1) (h * δj), by positivity, ?_⟩
  rintro ⟨t, x⟩ ⟨ht_mem, _⟩ hdist
  have hdt_lt : dist t t0 < δt := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hdx_lt1 : dist x x0 < 1 := lt_of_le_of_lt (le_max_right _ _)
    (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hdx_lt2 : dist x x0 < h * δj := lt_of_le_of_lt (le_max_right _ _)
    (lt_of_lt_of_le hdist (min_le_right _ _))
  have hlin : mollify ker h (w t).1 x - mollify ker h (w t0).1 x =
      mollify ker h (w t - w t0).1 x := by
    unfold mollify
    have hker_int_fn : ∀ v : L2Field,
        Integrable (fun y : Space3 => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x - y))) • v y) := fun v =>
      memLp2_integrable_smul
        ((ker_shifted_continuous ker h x).memLp_of_hasCompactSupport
          (ker_shifted_hasCompactSupport ker hh x))
        (Lp.memLp v)
    rw [← integral_sub (hker_int_fn (w t).1) (hker_int_fn (w t0).1)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (w t).1 (w t0).1] with y hy
    change _ - _ = _ • ((w t).1 - (w t0).1) y
    rw [hy, Pi.sub_apply, ← smul_sub]
  have hterm1 : ‖mollify ker h (w t).1 x - mollify ker h (w t0).1 x‖ < ε / 2 := by
    rw [hlin]
    have hle := mollify_norm_le_L2 ker hh (w t - w t0).1 x
    have hdw : ‖(w t - w t0).1‖ < ε / (2 * Ck) := by
      simpa [dist_eq_norm] using hdt ht_mem hdt_lt
    have hcoeff : (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2) < Ck := by
      dsimp [Ck]; linarith
    calc ‖mollify ker h (w t - w t0).1 x‖
        ≤ ((∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2)) * ‖(w t - w t0).1‖ := hle
      _ ≤ Ck * ‖(w t - w t0).1‖ := mul_le_mul_of_nonneg_right hcoeff.le (norm_nonneg _)
      _ < Ck * (ε / (2 * Ck)) := mul_lt_mul_of_pos_left hdw hCk
      _ = ε / 2 := by field_simp [hCk.ne']
  have hterm2 : ‖mollify ker h (w t0).1 x - mollify ker h (w t0).1 x0‖ < ε / 2 := by
    unfold mollify
    have hint_fn : ∀ x' : Space3,
        Integrable (fun y : Space3 => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x' - y))) • (w t0).1 y) := fun x' =>
      memLp2_integrable_smul
        ((ker_shifted_continuous ker h x').memLp_of_hasCompactSupport
          (ker_shifted_hasCompactSupport ker hh x'))
        (Lp.memLp (w t0).1)
    rw [← integral_sub (hint_fn x) (hint_fn x0)]
    let df : Space3 → ℝ := fun y => h ^ (-(3 : ℝ)) * (ker.j (h⁻¹ • (x - y)) - ker.j (h⁻¹ • (x0 - y)))
    have hdf_eq : ∀ y : Space3,
        (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x - y))) • (w t0).1 y -
        (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • (x0 - y))) • (w t0).1 y = df y • (w t0).1 y := by
      intro y; dsimp [df]; rw [← sub_smul, ← mul_sub]
    simp_rw [hdf_eq]
    have hdf_supp : ∀ y : Space3, y ∉ Metric.ball x0 (h + 1) → df y = 0 := by
      intro y hy
      rw [Metric.mem_ball, not_lt] at hy
      have h0 : ker.j (h⁻¹ • (x0 - y)) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hlt : ‖h⁻¹ • (x0 - y)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ker.supp_ball hmem
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul,
          div_lt_one hh, ← dist_eq_norm, dist_comm] at hlt
        linarith
      have h1 : ker.j (h⁻¹ • (x - y)) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hlt : ‖h⁻¹ • (x - y)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ker.supp_ball hmem
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul,
          div_lt_one hh, ← dist_eq_norm, dist_comm] at hlt
        have htri : dist y x0 ≤ dist y x + dist x x0 := dist_triangle y x x0
        linarith
      simp [df, h0, h1]
    have hdf_pt : ∀ y : Space3, |df y| ≤ h ^ (-(3 : ℝ)) * η := by
      intro y
      dsimp [df]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh _)]
      have harg : dist (h⁻¹ • (x - y)) (h⁻¹ • (x0 - y)) < δj := by
        rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul, div_lt_iff₀ hh,
          ← dist_eq_norm]
        linarith
      have hj_le := hdj harg
      rw [Real.dist_eq] at hj_le
      exact mul_le_mul_of_nonneg_left hj_le.le (Real.rpow_nonneg hh.le _)
    have hdf_cont : Continuous df := by
      have hc1 : Continuous (fun y : Space3 => ker.j (h⁻¹ • (x - y))) :=
        ker.smooth.continuous.comp (by fun_prop)
      have hc2 : Continuous (fun y : Space3 => ker.j (h⁻¹ • (x0 - y))) :=
        ker.smooth.continuous.comp (by fun_prop)
      exact continuous_const.mul (hc1.sub hc2)
    have hdf_memLp : MemLp df 2 volume :=
      hdf_cont.memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0 (h + 1)) fun y hy => by
          by_contra hnot
          exact hy (hdf_supp y fun hb => hnot (Metric.ball_subset_closedBall hb)))
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun y => abs_nonneg (df y))
      (Filter.Eventually.of_forall fun y => norm_nonneg ((w t0).1 y))
      (by simpa using hdf_memLp.norm) (by simpa using (Lp.memLp (w t0).1).norm)
    have hnorm_w0 : (∫ y : Space3, ‖(w t0).1 y‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = ‖w t0‖ :=
      l2_norm_rpow2_eq (w t0).1
    have hdf_L2 : (∫ y : Space3, |df y| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
        h ^ (-(3 : ℝ)) * η * (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2) := by
      have hsq_eq : ∫ y : Space3, |df y| ^ (2 : ℝ) = ∫ y in Metric.ball x0 (h + 1), (df y) ^ 2 := by
        rw [← integral_indicator measurableSet_ball]
        congr 1; ext y
        by_cases hy : y ∈ Metric.ball x0 (h + 1)
        · simp [hy, sq_abs]
        · simp [hy, hdf_supp y hy]
      rw [hsq_eq]
      have hint_df2 : IntegrableOn (fun y : Space3 => (df y) ^ 2) (Metric.ball x0 (h + 1)) :=
        ((hdf_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x0 (h + 1))).mono_set
          Metric.ball_subset_closedBall
      have hle_ball : ∫ y in Metric.ball x0 (h + 1), (df y) ^ 2 ≤
          (h ^ (-(3 : ℝ)) * η) ^ 2 * (volume (Metric.ball x0 (h + 1))).toReal := by
        calc ∫ y in Metric.ball x0 (h + 1), (df y) ^ 2
            ≤ ∫ _ in Metric.ball x0 (h + 1), (h ^ (-(3 : ℝ)) * η) ^ 2 := by
              refine setIntegral_mono_on hint_df2 (integrableOn_const (hs := measure_ball_lt_top.ne))
                measurableSet_ball fun y _ => ?_
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdf_pt y) 2
          _ = (volume (Metric.ball x0 (h + 1))).toReal * (h ^ (-(3 : ℝ)) * η) ^ 2 := by
              rw [setIntegral_const, Measure.real, smul_eq_mul]
          _ = (h ^ (-(3 : ℝ)) * η) ^ 2 * (volume (Metric.ball x0 (h + 1))).toReal := by ring
      calc (∫ y in Metric.ball x0 (h + 1), (df y) ^ 2) ^ ((1 : ℝ) / 2)
          ≤ ((h ^ (-(3 : ℝ)) * η) ^ 2 * (volume (Metric.ball x0 (h + 1))).toReal) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hle_ball (by norm_num)
        _ = ((h ^ (-(3 : ℝ)) * η) ^ 2) ^ ((1 : ℝ) / 2) *
              (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2) :=
            Real.mul_rpow (sq_nonneg _) ENNReal.toReal_nonneg
        _ = h ^ (-(3 : ℝ)) * η * (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num
    have hnorm_le : ‖∫ y : Space3, df y • (w t0).1 y‖ ≤ ∫ y : Space3, |df y| * ‖(w t0).1 y‖ := by
      calc ‖∫ y : Space3, df y • (w t0).1 y‖
          ≤ ∫ y : Space3, ‖df y • (w t0).1 y‖ := norm_integral_le_integral_norm _
        _ = ∫ y : Space3, |df y| * ‖(w t0).1 y‖ := by
            congr 1; ext y; rw [norm_smul, Real.norm_eq_abs]
    have hvol_nn : 0 ≤ (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hD_pos : 0 < h ^ (-(3 : ℝ)) * (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2) + 1 := by
      positivity
    calc ‖∫ y : Space3, df y • (w t0).1 y‖
        ≤ (∫ y : Space3, |df y| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * ‖w t0‖ := by
          have hcs' := le_trans hnorm_le hcs
          rwa [hnorm_w0] at hcs'
      _ ≤ (h ^ (-(3 : ℝ)) * η * (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2)) * M :=
          mul_le_mul hdf_L2 (hM_le t0 ht0) (norm_nonneg _) (by positivity)
      _ = M * η * (h ^ (-(3 : ℝ)) * (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2)) := by ring
      _ < M * η * (h ^ (-(3 : ℝ)) * (volume (Metric.ball x0 (h + 1))).toReal ^ ((1 : ℝ) / 2) + 1) := by
          gcongr; linarith
      _ = ε / 2 := by
          dsimp [η]
          field_simp [hM.ne', hD_pos.ne']
  rw [dist_eq_norm]
  calc ‖mollify ker h (w t).1 x - mollify ker h (w t0).1 x0‖
      = ‖(mollify ker h (w t).1 x - mollify ker h (w t0).1 x) +
          (mollify ker h (w t0).1 x - mollify ker h (w t0).1 x0)‖ := by abel_nf
    _ ≤ ‖mollify ker h (w t).1 x - mollify ker h (w t0).1 x‖ +
        ‖mollify ker h (w t0).1 x - mollify ker h (w t0).1 x0‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- `L^p` contraction for spatial mollification (`1 ≤ p < ∞`, real exponent `p ≥ 1`). -/
lemma mollify_Lp_norm_le (ker : MollifierKernel) {h p : ℝ} (hh : 0 < h) (hp : 1 ≤ p)
    (w : Space3 → Space3) (hw : MemLp w (ENNReal.ofReal p) volume) :
    MemLp (mollify ker h w) (ENNReal.ofReal p) volume ∧
      ∫ x : Space3, ‖mollify ker h w x‖ ^ p ≤ ∫ x : Space3, ‖w x‖ ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hmap_mp := measurePreserving_shear h
  have hmeas_F : AEStronglyMeasurable (fun xz : Space3 × Space3 => ker.j xz.2 • w (xz.1 - h • xz.2))
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    have hw_prod : AEStronglyMeasurable (fun yz : Space3 × Space3 => w yz.1)
        ((volume : Measure Space3).prod (volume : Measure Space3)) :=
      hw.aestronglyMeasurable.comp_fst
    have hw_comp : AEStronglyMeasurable (fun xz : Space3 × Space3 => w (xz.1 - h • xz.2))
        ((volume : Measure Space3).prod (volume : Measure Space3)) :=
      hw_prod.comp_measurePreserving hmap_mp
    exact (ker.smooth.continuous.comp continuous_snd).aestronglyMeasurable.smul hw_comp
  have hmeas_moll : AEStronglyMeasurable (mollify ker h w) volume := by
    have heq : mollify ker h w = fun x => ∫ z : Space3, ker.j z • w (x - h • z) :=
      funext fun x => mollify_eq_sub_integral ker hh w x
    rw [heq]
    exact hmeas_F.integral_prod_right'
  have hw_p_int : Integrable (fun y : Space3 => ‖w y‖ ^ p) := by
    have h1 := (integrable_norm_rpow_iff hw.aestronglyMeasurable hp_ne0 ENNReal.ofReal_ne_top).mpr hw
    simpa [ENNReal.toReal_ofReal hp_pos.le] using h1
  have hF_p_int : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖w (xz.1 - h • xz.2)‖ ^ p)
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    have hprod : Integrable (fun yz : Space3 × Space3 => ‖w yz.1‖ ^ p * ker.j yz.2)
        ((volume : Measure Space3).prod (volume : Measure Space3)) :=
      hw_p_int.mul_prod (ker_integrable ker)
    have hcomp := (hmap_mp.integrable_comp_emb (shearHomeomorph h).measurableEmbedding).mpr hprod
    exact hcomp.congr (Filter.Eventually.of_forall fun xz => by simp [shearHomeomorph, mul_comm])
  have hpt_ae : ∀ᵐ x : Space3,
      ‖mollify ker h w x‖ ^ p ≤ ∫ z : Space3, ker.j z * ‖w (x - h • z)‖ ^ p := by
    filter_upwards [hF_p_int.prod_right_ae] with x hx_int
    have hmeq : mollify ker h w x = ∫ z : Space3, ker.j z • w (x - h • z) :=
      mollify_eq_sub_integral ker hh w x
    rw [hmeq]
    have hnorm_le : ‖∫ z : Space3, ker.j z • w (x - h • z)‖ ≤
        ∫ z : Space3, ker.j z * ‖w (x - h • z)‖ := by
      calc ‖∫ z : Space3, ker.j z • w (x - h • z)‖
          ≤ ∫ z : Space3, ‖ker.j z • w (x - h • z)‖ := norm_integral_le_integral_norm _
        _ = ∫ z : Space3, ker.j z * ‖w (x - h • z)‖ := by
            congr 1; ext z; rw [norm_smul, Real.norm_of_nonneg (ker.nonneg z)]
    by_cases hp1 : p = 1
    · subst hp1
      simpa using hnorm_le
    · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      let q : ℝ := p / (p - 1)
      have hconj : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
        dsimp [q]; field_simp [(sub_pos.mpr hp_gt1).ne']; ring⟩
      have hq_pos : 0 < q := hconj.symm.pos
      have h1_memLp : MemLp (fun z : Space3 => (ker.j z) ^ (1 / q)) (ENNReal.ofReal q) volume := by
        have hmeas1 : AEStronglyMeasurable (fun z : Space3 => (ker.j z) ^ (1 / q)) volume :=
          (ker.smooth.continuous.rpow_const (fun _ => Or.inr (by positivity))).aestronglyMeasurable
        rw [← integrable_norm_rpow_iff hmeas1 (ENNReal.ofReal_ne_zero_iff.mpr hq_pos) ENNReal.ofReal_ne_top]
        rw [ENNReal.toReal_ofReal hq_pos.le]
        refine (ker_integrable ker).congr (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (ker.nonneg z) _),
          ← Real.rpow_mul (ker.nonneg z), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have h2_memLp : MemLp (fun z : Space3 => (ker.j z) ^ (1 / p) * ‖w (x - h • z)‖)
          (ENNReal.ofReal p) volume := by
        have hw_z : AEStronglyMeasurable (fun z : Space3 => w (x - h • z)) volume :=
          aestronglyMeasurable_comp_smul_space3 hh.ne'
            (hw.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_left' x))
        have hmeas2 : AEStronglyMeasurable (fun z : Space3 => (ker.j z) ^ (1 / p) * ‖w (x - h • z)‖) volume :=
          (ker.smooth.continuous.rpow_const (fun _ => Or.inr (by positivity))).aestronglyMeasurable.mul hw_z.norm
        rw [← integrable_norm_rpow_iff hmeas2 hp_ne0 ENNReal.ofReal_ne_top]
        rw [ENNReal.toReal_ofReal hp_pos.le]
        refine hx_int.congr (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (ker.nonneg z) _) (norm_nonneg _)),
          Real.mul_rpow (Real.rpow_nonneg (ker.nonneg z) _) (norm_nonneg _),
          ← Real.rpow_mul (ker.nonneg z), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm
        (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (ker.nonneg z) _)
        (Filter.Eventually.of_forall fun z => mul_nonneg (Real.rpow_nonneg (ker.nonneg z) _) (norm_nonneg _))
        h1_memLp h2_memLp
      have hprod_eq : ∀ z : Space3,
          (ker.j z) ^ (1 / q) * ((ker.j z) ^ (1 / p) * ‖w (x - h • z)‖) =
            ker.j z * ‖w (x - h • z)‖ := by
        intro z
        rw [← mul_assoc]
        by_cases hz : ker.j z = 0
        · rw [hz, Real.zero_rpow (one_div_ne_zero hq_pos.ne'), zero_mul, zero_mul]
        · have hjpos : 0 < ker.j z := lt_of_le_of_ne (ker.nonneg z) (Ne.symm hz)
          rw [← Real.rpow_add hjpos, one_div, one_div, add_comm q⁻¹, hconj.inv_add_inv_eq_one, Real.rpow_one]
      simp_rw [hprod_eq] at hhold
      have h1_int : (∫ z : Space3, ((ker.j z) ^ (1 / q)) ^ q) ^ (1 / q) = 1 := by
        have hfn : ∀ z : Space3, ((ker.j z) ^ (1 / q)) ^ q = ker.j z := fun z => by
          rw [← Real.rpow_mul (ker.nonneg z), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        simp_rw [hfn, ker.integral_one, Real.one_rpow]
      have h2_int : ∀ z : Space3, ((ker.j z) ^ (1 / p) * ‖w (x - h • z)‖) ^ p =
          ker.j z * ‖w (x - h • z)‖ ^ p := fun z => by
        rw [Real.mul_rpow (Real.rpow_nonneg (ker.nonneg z) _) (norm_nonneg _),
          ← Real.rpow_mul (ker.nonneg z), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [h1_int, one_mul] at hhold
      simp_rw [h2_int] at hhold
      have hle_p : ‖∫ z : Space3, ker.j z • w (x - h • z)‖ ≤
          (∫ z : Space3, ker.j z * ‖w (x - h • z)‖ ^ p) ^ (1 / p) :=
        le_trans hnorm_le hhold
      have hpow := Real.rpow_le_rpow (norm_nonneg _) hle_p hp_pos.le
      rw [← Real.rpow_mul (integral_nonneg fun z => mul_nonneg (ker.nonneg z) (Real.rpow_nonneg (norm_nonneg _) _)),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
      exact hpow
  have hRHS_int : Integrable (fun x : Space3 => ∫ z : Space3, ker.j z * ‖w (x - h • z)‖ ^ p) :=
    hF_p_int.integral_prod_left
  have hmeas_norm_p : AEStronglyMeasurable (fun x : Space3 => ‖mollify ker h w x‖ ^ p) volume :=
    (continuous_id.rpow_const fun _ => Or.inr hp_pos.le).comp_aestronglyMeasurable hmeas_moll.norm
  have hLHS_int : Integrable (fun x : Space3 => ‖mollify ker h w x‖ ^ p) := by
    refine hRHS_int.mono' hmeas_norm_p ?_
    filter_upwards [hpt_ae] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hx
  have hmemLp : MemLp (mollify ker h w) (ENNReal.ofReal p) volume := by
    rw [← integrable_norm_rpow_iff hmeas_moll hp_ne0 ENNReal.ofReal_ne_top]
    rwa [ENNReal.toReal_ofReal hp_pos.le]
  refine ⟨hmemLp, ?_⟩
  calc ∫ x : Space3, ‖mollify ker h w x‖ ^ p
      ≤ ∫ x : Space3, ∫ z : Space3, ker.j z * ‖w (x - h • z)‖ ^ p :=
        integral_mono_ae hLHS_int hRHS_int hpt_ae
    _ = ∫ z : Space3, ∫ x : Space3, ker.j z * ‖w (x - h • z)‖ ^ p :=
        integral_integral_swap hF_p_int
    _ = ∫ z : Space3, ker.j z * ∫ x : Space3, ‖w x‖ ^ p := by
        congr 1; ext z
        rw [integral_const_mul, integral_sub_right_eq_self (f := fun y => ‖w y‖ ^ p) (h • z)]
    _ = (∫ z : Space3, ker.j z) * ∫ x : Space3, ‖w x‖ ^ p := integral_mul_const _ _
    _ = ∫ x : Space3, ‖w x‖ ^ p := by rw [ker.integral_one, one_mul]

/-- Weak divergence-free property is preserved by spatial mollification. -/
lemma mollify_weakDivFree (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    (w : EnergySpace) (φ : Space3 → ℝ) (hφ : IsSmoothCompactScalar φ) :
    ∫ x : Space3, inner ℝ (mollify ker h w.1 x) (gradScalar φ x) = 0 := by
  have hg_cont : Continuous (gradScalar φ) := continuous_gradScalar_of_smooth hφ.1
  have hg_supp : HasCompactSupport (gradScalar φ) := hasCompactSupport_gradScalar hφ
  have hg_memLp : MemLp (gradScalar φ) 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hmap_mp := measurePreserving_shear h
  have hw_c : AEStronglyMeasurable (fun xz : Space3 × Space3 => w.1 (xz.1 - h • xz.2))
      ((volume : Measure Space3).prod volume) :=
    ((Lp.memLp w.1).aestronglyMeasurable.comp_fst).comp_measurePreserving hmap_mp
  have hmeas_norm : AEStronglyMeasurable (fun xz : Space3 × Space3 =>
      ker.j xz.2 * (‖w.1 (xz.1 - h • xz.2)‖ * ‖gradScalar φ xz.1‖))
      ((volume : Measure Space3).prod (volume : Measure Space3)) :=
    (ker.smooth.continuous.comp continuous_snd).aestronglyMeasurable.mul
      (hw_c.norm.mul (hg_cont.norm.comp continuous_fst).aestronglyMeasurable)
  have hnorm_prod : Integrable (fun xz : Space3 × Space3 =>
      ker.j xz.2 * (‖w.1 (xz.1 - h • xz.2)‖ * ‖gradScalar φ xz.1‖))
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    rw [integrable_prod_iff' hmeas_norm]
    refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · have hw_sh : MemLp (fun x => w.1 (x - h • z)) 2 volume :=
        (Lp.memLp w.1).comp_measurePreserving (measurePreserving_sub_right volume (h • z))
      exact (hw_sh.norm.integrable_mul hg_memLp.norm).const_mul (ker.j z)
    · have hbound : ∀ z : Space3,
          ‖∫ x : Space3, ‖ker.j z * (‖w.1 (x - h • z)‖ * ‖gradScalar φ x‖)‖‖ ≤
            ker.j z * (‖w‖ * (∫ x : Space3, ‖gradScalar φ x‖ ^ 2) ^ ((1 : ℝ) / 2)) := by
        intro z
        have hnn : ∀ x : Space3,
            ‖ker.j z * (‖w.1 (x - h • z)‖ * ‖gradScalar φ x‖)‖ =
              ker.j z * (‖w.1 (x - h • z)‖ * ‖gradScalar φ x‖) := fun x =>
          Real.norm_of_nonneg (mul_nonneg (ker.nonneg z) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        simp_rw [hnn, integral_const_mul]
        rw [Real.norm_of_nonneg (mul_nonneg (ker.nonneg z)
          (integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        refine mul_le_mul_of_nonneg_left ?_ (ker.nonneg z)
        have hw_sh : MemLp (fun x => w.1 (x - h • z)) 2 volume :=
          (Lp.memLp w.1).comp_measurePreserving (measurePreserving_sub_right volume (h • z))
        have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun x => norm_nonneg (w.1 (x - h • z)))
          (Filter.Eventually.of_forall fun x => norm_nonneg (gradScalar φ x))
          (by simpa using hw_sh.norm) (by simpa using hg_memLp.norm)
        have h1 : (∫ x : Space3, ‖w.1 (x - h • z)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = ‖w‖ := by
          rw [integral_sub_right_eq_self (f := fun y => ‖w.1 y‖ ^ (2 : ℝ)) (h • z)]
          exact l2_norm_rpow2_eq w.1
        have h2 : (∫ x : Space3, ‖gradScalar φ x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
            (∫ x : Space3, ‖gradScalar φ x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          congr 1; congr 1; ext x; exact Real.rpow_two _
        rw [h1, h2] at hcs
        exact hcs
      have hmeas_int : AEStronglyMeasurable (fun z : Space3 =>
          ∫ x : Space3, ‖ker.j z * (‖w.1 (x - h • z)‖ * ‖gradScalar φ x‖)‖) volume :=
        (hmeas_norm.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      refine ((ker_integrable ker).mul_const
        (‖w‖ * (∫ x : Space3, ‖gradScalar φ x‖ ^ 2) ^ ((1 : ℝ) / 2))).mono' hmeas_int
        (Filter.Eventually.of_forall hbound)
  have hmeas_in : AEStronglyMeasurable (fun xz : Space3 × Space3 =>
      ker.j xz.2 * inner ℝ (w.1 (xz.1 - h • xz.2)) (gradScalar φ xz.1))
      ((volume : Measure Space3).prod volume) :=
    (ker.smooth.continuous.comp continuous_snd).aestronglyMeasurable.mul
      (hw_c.inner (hg_cont.comp continuous_fst).aestronglyMeasurable)
  have hF_int : Integrable (fun xz : Space3 × Space3 =>
      ker.j xz.2 * inner ℝ (w.1 (xz.1 - h • xz.2)) (gradScalar φ xz.1))
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    refine hnorm_prod.mono' hmeas_in (Filter.Eventually.of_forall fun xz => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker.nonneg xz.2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (ker.nonneg xz.2)
  have hinner_eq : ∀ᵐ x : Space3,
      inner ℝ (mollify ker h w.1 x) (gradScalar φ x) =
        ∫ z : Space3, ker.j z * inner ℝ (w.1 (x - h • z)) (gradScalar φ x) := by
    have hw_int : ∀ x : Space3, Integrable (fun z : Space3 => ker.j z • w.1 (x - h • z)) := by
      intro x
      have hk_memLp : MemLp ker.j 2 volume :=
        ker.smooth.continuous.memLp_of_hasCompactSupport (ker_hasCompactSupport ker)
      have hw_sc : MemLp (fun z : Space3 => w.1 (x - h • z)) 2 volume := by
        have h1 : MemLp (fun u : Space3 => w.1 (x - u)) 2 volume :=
          (Lp.memLp w.1).comp_measurePreserving (measurePreserving_sub_left' x)
        have hmeas_z : AEStronglyMeasurable (fun z : Space3 => w.1 (x - h • z)) volume :=
          aestronglyMeasurable_comp_smul_space3 hh.ne' h1.aestronglyMeasurable
        refine (memLp_two_iff_integrable_sq_norm hmeas_z).mpr ?_
        have h2 : Integrable (fun u : Space3 => ‖w.1 (x - u)‖ ^ 2) :=
          (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1
        exact h2.comp_smul hh.ne'
      exact memLp2_integrable_smul hk_memLp hw_sc
    refine Filter.Eventually.of_forall fun x => ?_
    rw [mollify_eq_sub_integral ker hh w.1 x, real_inner_comm, ← integral_inner (hw_int x)]
    congr 1; ext z; rw [real_inner_comm, real_inner_smul_left]
  rw [integral_congr_ae hinner_eq, integral_integral_swap hF_int]
  have hzero : ∀ z : Space3,
      ∫ x : Space3, ker.j z * inner ℝ (w.1 (x - h • z)) (gradScalar φ x) = 0 := by
    intro z
    rw [integral_const_mul]
    have htau := isWeaklyDivFree_tauL2 (h • z) w.2 φ hφ
    have hae : (fun x : Space3 => inner ℝ (w.1 (x - h • z)) (gradScalar φ x)) =ᵐ[volume]
        fun x => inner ℝ ((tauL2 (h • z) w.1) x) (gradScalar φ x) := by
      filter_upwards [tauL2_ae (h • z) w.1] with x hx
      rw [hx]
    rw [integral_congr_ae hae, htau, mul_zero]
  simp_rw [hzero, integral_zero]

/-- Shared `L²` bound on `J_h w - w` in terms of averaged translation differences:
`∫ ‖J_h w(x) - w(x)‖² dx ≤ ∫ ker.j z * (∫ ‖w(x - h • z) - w(x)‖² dx) dz`. -/
private lemma mollify_sub_L2_le_avg_shift (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    (w : L2Field) :
    ∫ x : Space3, ‖mollify ker h w x - w x‖ ^ 2 ≤
      ∫ z : Space3, ker.j z * ∫ x : Space3, ‖w (x - h • z) - w x‖ ^ 2 := by
  have hdiff_eq : ∀ x : Space3,
      mollify ker h w x - w x = ∫ z : Space3, ker.j z • (w (x - h • z) - w x) := by
    intro x
    rw [mollify_eq_sub_integral ker hh w x]
    have h1 : Integrable (fun z : Space3 => ker.j z • w (x - h • z)) := by
      have hk_memLp : MemLp ker.j 2 volume :=
        ker.smooth.continuous.memLp_of_hasCompactSupport (ker_hasCompactSupport ker)
      have hw_sc : MemLp (fun z : Space3 => w (x - h • z)) 2 volume := by
        have h1' : MemLp (fun u : Space3 => w (x - u)) 2 volume :=
          (Lp.memLp w).comp_measurePreserving (measurePreserving_sub_left' x)
        refine (memLp_two_iff_integrable_sq_norm
          (aestronglyMeasurable_comp_smul_space3 hh.ne' h1'.aestronglyMeasurable)).mpr ?_
        exact ((memLp_two_iff_integrable_sq_norm h1'.aestronglyMeasurable).mp h1').comp_smul hh.ne'
      exact memLp2_integrable_smul hk_memLp hw_sc
    have h2 : Integrable (fun z : Space3 => ker.j z • w x) := (ker_integrable ker).smul_const (w x)
    have hsub : ∫ z : Space3, ker.j z • (w (x - h • z) - w x) =
        (∫ z : Space3, ker.j z • w (x - h • z)) - ∫ z : Space3, ker.j z • w x := by
      simpa [smul_sub] using integral_sub h1 h2
    rw [hsub, integral_smul_const, ker.integral_one, one_smul]
  have hmap_mp := measurePreserving_shear h
  have hw1 : AEStronglyMeasurable (fun xz : Space3 × Space3 => w (xz.1 - h • xz.2))
      ((volume : Measure Space3).prod volume) :=
    ((Lp.memLp w).aestronglyMeasurable.comp_fst).comp_measurePreserving hmap_mp
  have hw2 : AEStronglyMeasurable (fun xz : Space3 × Space3 => w xz.1)
      ((volume : Measure Space3).prod volume) := (Lp.memLp w).aestronglyMeasurable.comp_fst
  have hF_int : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖w (xz.1 - h • xz.2) - w xz.1‖ ^ 2)
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    have hw_sq : Integrable (fun y : Space3 => ‖w y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)
    have h1 : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖w (xz.1 - h • xz.2)‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      ((hmap_mp.integrable_comp_emb (shearHomeomorph h).measurableEmbedding).mpr
        (hw_sq.mul_prod (ker_integrable ker))).congr
        (Filter.Eventually.of_forall fun xz => by simp [shearHomeomorph, mul_comm])
    have h2 : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖w xz.1‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      (hw_sq.mul_prod (ker_integrable ker)).congr (Filter.Eventually.of_forall fun xz => by simp [mul_comm])
    have hmeas : AEStronglyMeasurable (fun xz : Space3 × Space3 =>
        ker.j xz.2 * ‖w (xz.1 - h • xz.2) - w xz.1‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      (ker.smooth.continuous.comp continuous_snd).aestronglyMeasurable.mul ((hw1.sub hw2).norm.pow 2)
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hmeas (Filter.Eventually.of_forall fun xz => ?_)
    change ‖ker.j xz.2 * ‖w (xz.1 - h • xz.2) - w xz.1‖ ^ 2‖ ≤
      2 * (ker.j xz.2 * ‖w (xz.1 - h • xz.2)‖ ^ 2) + 2 * (ker.j xz.2 * ‖w xz.1‖ ^ 2)
    rw [Real.norm_of_nonneg (mul_nonneg (ker.nonneg xz.2) (sq_nonneg _))]
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (w (xz.1 - h • xz.2)) (w xz.1)) 2
    have hsq : ‖w (xz.1 - h • xz.2) - w xz.1‖ ^ 2 ≤ 2 * ‖w (xz.1 - h • xz.2)‖ ^ 2 + 2 * ‖w xz.1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w (xz.1 - h • xz.2)‖ - ‖w xz.1‖)]
    have := mul_le_mul_of_nonneg_left hsq (ker.nonneg xz.2)
    linarith
  have hpt_ae : ∀ᵐ x : Space3,
      ‖mollify ker h w x - w x‖ ^ 2 ≤ ∫ z : Space3, ker.j z * ‖w (x - h • z) - w x‖ ^ 2 := by
    filter_upwards [hF_int.prod_right_ae] with x hx_int
    rw [hdiff_eq x]
    have hnorm_le : ‖∫ z : Space3, ker.j z • (w (x - h • z) - w x)‖ ≤
        ∫ z : Space3, ker.j z * ‖w (x - h • z) - w x‖ := by
      calc ‖∫ z : Space3, ker.j z • (w (x - h • z) - w x)‖
          ≤ ∫ z : Space3, ‖ker.j z • (w (x - h • z) - w x)‖ := norm_integral_le_integral_norm _
        _ = ∫ z : Space3, ker.j z * ‖w (x - h • z) - w x‖ := by
            congr 1; ext z; rw [norm_smul, Real.norm_of_nonneg (ker.nonneg z)]
    have h1 : MemLp (fun z : Space3 => Real.sqrt (ker.j z)) 2 volume := by
      refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp ker.smooth.continuous).aestronglyMeasurable).mpr ?_
      exact (ker_integrable ker).congr (Filter.Eventually.of_forall fun z => (Real.sq_sqrt (ker.nonneg z)).symm)
    have h2 : MemLp (fun z : Space3 => Real.sqrt (ker.j z) * ‖w (x - h • z) - w x‖) 2 volume := by
      have hw_z : AEStronglyMeasurable (fun z : Space3 => w (x - h • z)) volume :=
        aestronglyMeasurable_comp_smul_space3 hh.ne'
          ((Lp.memLp w).aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_left' x))
      have hmeas : AEStronglyMeasurable (fun z : Space3 => Real.sqrt (ker.j z) * ‖w (x - h • z) - w x‖) volume :=
        (Real.continuous_sqrt.comp ker.smooth.continuous).aestronglyMeasurable.mul
          (hw_z.sub aestronglyMeasurable_const).norm
      refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
      exact hx_int.congr (Filter.Eventually.of_forall fun z => by
        dsimp only; rw [mul_pow, Real.sq_sqrt (ker.nonneg z)])
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg (ker.j z))
      (Filter.Eventually.of_forall fun z => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by simpa using h1) (by simpa using h2)
    have hprod_eq : ∀ z : Space3,
        Real.sqrt (ker.j z) * (Real.sqrt (ker.j z) * ‖w (x - h • z) - w x‖) =
          ker.j z * ‖w (x - h • z) - w x‖ := fun z => by
      rw [← mul_assoc, Real.mul_self_sqrt (ker.nonneg z)]
    simp_rw [hprod_eq] at hcs
    have h1_val : (∫ z : Space3, Real.sqrt (ker.j z) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
      have : ∀ z : Space3, Real.sqrt (ker.j z) ^ (2 : ℝ) = ker.j z := fun z => by
        rw [Real.rpow_two, Real.sq_sqrt (ker.nonneg z)]
      simp_rw [this, ker.integral_one, Real.one_rpow]
    have h2_val : ∀ z : Space3, (Real.sqrt (ker.j z) * ‖w (x - h • z) - w x‖) ^ (2 : ℝ) =
        ker.j z * ‖w (x - h • z) - w x‖ ^ 2 := fun z => by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (ker.nonneg z)]
    rw [h1_val, one_mul] at hcs
    simp_rw [h2_val] at hcs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (le_trans hnorm_le hcs) 2
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt
      (integral_nonneg fun z => mul_nonneg (ker.nonneg z) (sq_nonneg _))] at hsq
    exact hsq
  have hmoll_mem := (mollify_Lp_norm_le ker hh (by norm_num : (1 : ℝ) ≤ 2) w (by
    simpa using Lp.memLp w)).1
  have hLHS_int : Integrable (fun x : Space3 => ‖mollify ker h w x - w x‖ ^ 2) := by
    have hm : MemLp (fun x => mollify ker h w x - w x) 2 volume :=
      (by simpa using hmoll_mem : MemLp (mollify ker h w) 2 volume).sub (Lp.memLp w)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hRHS_int : Integrable (fun x : Space3 => ∫ z : Space3, ker.j z * ‖w (x - h • z) - w x‖ ^ 2) :=
    hF_int.integral_prod_left
  calc ∫ x : Space3, ‖mollify ker h w x - w x‖ ^ 2
      ≤ ∫ x : Space3, ∫ z : Space3, ker.j z * ‖w (x - h • z) - w x‖ ^ 2 :=
        integral_mono_ae hLHS_int hRHS_int hpt_ae
    _ = ∫ z : Space3, ∫ x : Space3, ker.j z * ‖w (x - h • z) - w x‖ ^ 2 :=
        integral_integral_swap hF_int
    _ = ∫ z : Space3, ker.j z * ∫ x : Space3, ‖w (x - h • z) - w x‖ ^ 2 := by
        congr 1; ext z; exact integral_const_mul _ _

/-- Strong `L²` convergence `J_ε g → g` as `ε ↓ 0`. -/
lemma mollify_tendsto_L2 (ker : MollifierKernel) (g : L2Field) :
    Filter.Tendsto (fun ε : ℝ => ∫ x : Space3, ‖mollify ker ε g x - g x‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (E := Space3) (F := Space3) (μ := (volume : Measure Space3)) (p := 2) ENNReal.ofNat_ne_top
  rcases (Metric.mem_closure_iff.mp (hdense g)) (Real.sqrt (δ / 12))
    (Real.sqrt_pos.mpr (by positivity)) with ⟨fLp, ⟨f, hf_ae, hf_supp, hf_smooth⟩, hf_dist⟩
  have hf_cont : Continuous f := hf_smooth.continuous
  have hf_memLp : MemLp f 2 volume := hf_cont.memLp_of_hasCompactSupport hf_supp
  have hfg_sq : ∫ x : Space3, ‖g x - f x‖ ^ 2 ≤ δ / 12 := by
    have heq : ∫ x : Space3, ‖g x - f x‖ ^ 2 = ‖g - fLp‖ ^ 2 := by
      rw [← l2_norm_sq_eq (g - fLp)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g fLp, hf_ae] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [heq]
    have hlt : ‖g - fLp‖ < Real.sqrt (δ / 12) := by simpa [dist_eq_norm] using hf_dist
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hf_uc : UniformContinuous f := hf_supp.uniformContinuous_of_continuous hf_cont
  rcases hf_supp.isCompact.isBounded.subset_ball (0 : Space3) with ⟨R, hR⟩
  let R' : ℝ := max R 0 + 2
  have hvol_pos : 0 < (volume (Metric.ball (0 : Space3) R')).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
  let η : ℝ := Real.sqrt (δ / (12 * (volume (Metric.ball (0 : Space3) R')).toReal))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  rcases Metric.uniformContinuous_iff.mp hf_uc η hη with ⟨r0, hr0, hr0_spec⟩
  refine ⟨min r0 1, lt_min hr0 zero_lt_one, fun ε hε_mem hε_dist => ?_⟩
  have hε_pos : 0 < ε := hε_mem
  have hε_lt_r0 : ε < r0 := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_dist) (min_le_left _ _)
  have hε_lt_1 : ε < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_dist) (min_le_right _ _)
  have hshift_bd : ∀ z : Space3, ‖z‖ < 1 →
      ∫ x : Space3, ‖g (x - ε • z) - g x‖ ^ 2 ≤ 9 * (δ / 12) := by
    intro z hz
    have htri : ∀ x : Space3, ‖g (x - ε • z) - g x‖ ^ 2 ≤
        3 * ‖g (x - ε • z) - f (x - ε • z)‖ ^ 2 + 3 * ‖f (x - ε • z) - f x‖ ^ 2 +
        3 * ‖g x - f x‖ ^ 2 := by
      intro x
      have h1 : ‖g (x - ε • z) - g x‖ ≤
          ‖g (x - ε • z) - f (x - ε • z)‖ + ‖f (x - ε • z) - f x‖ + ‖g x - f x‖ := by
        calc ‖g (x - ε • z) - g x‖
            = ‖(g (x - ε • z) - f (x - ε • z)) + (f (x - ε • z) - f x) - (g x - f x)‖ := by abel_nf
          _ ≤ ‖(g (x - ε • z) - f (x - ε • z)) + (f (x - ε • z) - f x)‖ + ‖g x - f x‖ := norm_sub_le _ _
          _ ≤ ‖g (x - ε • z) - f (x - ε • z)‖ + ‖f (x - ε • z) - f x‖ + ‖g x - f x‖ := by
              gcongr; exact norm_add_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖g (x - ε • z) - f (x - ε • z)‖ - ‖f (x - ε • z) - f x‖),
        sq_nonneg (‖g (x - ε • z) - f (x - ε • z)‖ - ‖g x - f x‖),
        sq_nonneg (‖f (x - ε • z) - f x‖ - ‖g x - f x‖)]
    have h_fdiff_supp : ∀ x : Space3, x ∉ Metric.ball (0 : Space3) R' → f (x - ε • z) - f x = 0 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
      have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hm
        dsimp [R'] at hx; linarith [le_max_left R 0]
      have h2 : f (x - ε • z) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have hlt : ‖x - ε • z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hm
        have hnorm_ez : ‖ε • z‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg hε_pos.le]; nlinarith [norm_nonneg z]
        have htri2 : ‖x‖ ≤ ‖x - ε • z‖ + ‖ε • z‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - ε • z) (ε • z)
        dsimp [R'] at hx; linarith [le_max_left R 0]
      simp [h1, h2]
    have h_fdiff_pt : ∀ x : Space3, ‖f (x - ε • z) - f x‖ ≤ η := by
      intro x
      have hd : dist (x - ε • z) x < r0 := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
        nlinarith [norm_nonneg z]
      exact (hr0_spec hd).le
    have hf_sh_int : Integrable (fun x : Space3 => ‖f (x - ε • z) - f x‖ ^ 2) := by
      have hcont : Continuous (fun x : Space3 => ‖f (x - ε • z) - f x‖ ^ 2) :=
        ((hf_cont.comp (continuous_id.sub continuous_const)).sub hf_cont).norm.pow 2
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) R') fun x hx => by
          by_contra hnot
          exact hx (by simp [h_fdiff_supp x fun hb => hnot (Metric.ball_subset_closedBall hb)]))
    have hf_sh_le : ∫ x : Space3, ‖f (x - ε • z) - f x‖ ^ 2 ≤ δ / 12 := by
      have heq : ∫ x : Space3, ‖f (x - ε • z) - f x‖ ^ 2 =
          ∫ x in Metric.ball (0 : Space3) R', ‖f (x - ε • z) - f x‖ ^ 2 := by
        rw [← integral_indicator measurableSet_ball]
        congr 1; ext x
        by_cases hx : x ∈ Metric.ball (0 : Space3) R'
        · simp [hx]
        · simp [hx, h_fdiff_supp x hx]
      rw [heq]
      calc ∫ x in Metric.ball (0 : Space3) R', ‖f (x - ε • z) - f x‖ ^ 2
          ≤ ∫ _ in Metric.ball (0 : Space3) R', η ^ 2 :=
            setIntegral_mono_on hf_sh_int.integrableOn (integrableOn_const (hs := measure_ball_lt_top.ne))
              measurableSet_ball fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h_fdiff_pt x) 2
        _ = (volume (Metric.ball (0 : Space3) R')).toReal * η ^ 2 := by
            rw [setIntegral_const, Measure.real, smul_eq_mul]
        _ = δ / 12 := by
            dsimp [η]; rw [Real.sq_sqrt (by positivity)]; field_simp [hvol_pos.ne']
    have hg_sh_int : Integrable (fun x : Space3 => ‖g (x - ε • z) - g x‖ ^ 2) := by
      have hm : MemLp (fun x => g (x - ε • z) - g x) 2 volume :=
        ((Lp.memLp g).comp_measurePreserving (measurePreserving_sub_right volume (ε • z))).sub (Lp.memLp g)
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    have hgf_int : Integrable (fun x : Space3 => ‖g x - f x‖ ^ 2) := by
      have hm : MemLp (fun x => g x - f x) 2 volume := (Lp.memLp g).sub hf_memLp
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    have hgf_sh_int : Integrable (fun x : Space3 => ‖g (x - ε • z) - f (x - ε • z)‖ ^ 2) :=
      hgf_int.comp_sub_right (ε • z)
    calc ∫ x : Space3, ‖g (x - ε • z) - g x‖ ^ 2
        ≤ ∫ x : Space3, (3 * ‖g (x - ε • z) - f (x - ε • z)‖ ^ 2 +
            3 * ‖f (x - ε • z) - f x‖ ^ 2 + 3 * ‖g x - f x‖ ^ 2) :=
          integral_mono hg_sh_int
            (((hgf_sh_int.const_mul 3).add (hf_sh_int.const_mul 3)).add (hgf_int.const_mul 3)) htri
      _ = 3 * (∫ x, ‖g (x - ε • z) - f (x - ε • z)‖ ^ 2) +
          3 * (∫ x, ‖f (x - ε • z) - f x‖ ^ 2) + 3 * (∫ x, ‖g x - f x‖ ^ 2) := by
          have hA : Integrable (fun x : Space3 => 3 * ‖g (x - ε • z) - f (x - ε • z)‖ ^ 2) :=
            hgf_sh_int.const_mul 3
          have hB : Integrable (fun x : Space3 => 3 * ‖f (x - ε • z) - f x‖ ^ 2) :=
            hf_sh_int.const_mul 3
          have hC : Integrable (fun x : Space3 => 3 * ‖g x - f x‖ ^ 2) :=
            hgf_int.const_mul 3
          have hAB : Integrable (fun x : Space3 =>
              3 * ‖g (x - ε • z) - f (x - ε • z)‖ ^ 2 + 3 * ‖f (x - ε • z) - f x‖ ^ 2) := hA.add hB
          rw [integral_add hAB hC, integral_add hA hB,
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ = 3 * (∫ x, ‖g x - f x‖ ^ 2) + 3 * (∫ x, ‖f (x - ε • z) - f x‖ ^ 2) +
          3 * (∫ x, ‖g x - f x‖ ^ 2) := by
          rw [integral_sub_right_eq_self (f := fun x => ‖g x - f x‖ ^ 2) (ε • z)]
      _ ≤ 9 * (δ / 12) := by linarith
  have havg := mollify_sub_L2_le_avg_shift ker hε_pos g
  have havg_int : Integrable (fun z : Space3 => ker.j z * ∫ x : Space3, ‖g (x - ε • z) - g x‖ ^ 2) := by
    have hmap_mp := measurePreserving_shear ε
    have hg_sq : Integrable (fun y : Space3 => ‖g y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
    have h1 : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖g (xz.1 - ε • xz.2)‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      ((hmap_mp.integrable_comp_emb (shearHomeomorph ε).measurableEmbedding).mpr
        (hg_sq.mul_prod (ker_integrable ker))).congr
        (Filter.Eventually.of_forall fun xz => by simp [shearHomeomorph, mul_comm])
    have h2 : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖g xz.1‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      (hg_sq.mul_prod (ker_integrable ker)).congr (Filter.Eventually.of_forall fun xz => by simp [mul_comm])
    have hmeas : AEStronglyMeasurable (fun xz : Space3 × Space3 =>
        ker.j xz.2 * ‖g (xz.1 - ε • xz.2) - g xz.1‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      (ker.smooth.continuous.comp continuous_snd).aestronglyMeasurable.mul
        (((((Lp.memLp g).aestronglyMeasurable.comp_fst).comp_measurePreserving hmap_mp).sub
          ((Lp.memLp g).aestronglyMeasurable.comp_fst)).norm.pow 2)
    have hF : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖g (xz.1 - ε • xz.2) - g xz.1‖ ^ 2)
        ((volume : Measure Space3).prod volume) := by
      refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hmeas (Filter.Eventually.of_forall fun xz => ?_)
      change ‖ker.j xz.2 * ‖g (xz.1 - ε • xz.2) - g xz.1‖ ^ 2‖ ≤
        2 * (ker.j xz.2 * ‖g (xz.1 - ε • xz.2)‖ ^ 2) + 2 * (ker.j xz.2 * ‖g xz.1‖ ^ 2)
      rw [Real.norm_of_nonneg (mul_nonneg (ker.nonneg xz.2) (sq_nonneg _))]
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g (xz.1 - ε • xz.2)) (g xz.1)) 2
      have hsq : ‖g (xz.1 - ε • xz.2) - g xz.1‖ ^ 2 ≤ 2 * ‖g (xz.1 - ε • xz.2)‖ ^ 2 + 2 * ‖g xz.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g (xz.1 - ε • xz.2)‖ - ‖g xz.1‖)]
      have := mul_le_mul_of_nonneg_left hsq (ker.nonneg xz.2)
      linarith
    exact hF.integral_prod_right.congr (Filter.Eventually.of_forall fun z => by dsimp only; exact integral_const_mul _ _)
  have hle_tot : ∫ x : Space3, ‖mollify ker ε g x - g x‖ ^ 2 ≤ 9 * (δ / 12) := by
    calc ∫ x : Space3, ‖mollify ker ε g x - g x‖ ^ 2
        ≤ ∫ z : Space3, ker.j z * ∫ x : Space3, ‖g (x - ε • z) - g x‖ ^ 2 := havg
      _ ≤ ∫ z : Space3, ker.j z * (9 * (δ / 12)) := by
          refine integral_mono havg_int ((ker_integrable ker).mul_const _) fun z => ?_
          by_cases hz : z ∈ tsupport ker.j
          · have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ker.supp_ball hz
            exact mul_le_mul_of_nonneg_left (hshift_bd z hlt) (ker.nonneg z)
          · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
      _ = 9 * (δ / 12) := by rw [integral_mul_const, ker.integral_one, one_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith

/-- Translation difference bound in `L²` from weak spatial gradient:
`∫ ‖w(x - v) - w(x)‖² dx ≤ ‖v‖² * ∫ ∑_i ‖gradW x i‖² dx`. -/
private lemma shift_sub_L2_le_grad (w : L2Field) (gradW : Space3 → Fin 3 → Space3)
    (hgrad_mem : ∀ i : Fin 3, MemLp (fun x : Space3 => gradW x i) 2 volume)
    (hweak : ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (gradW x i) (η x) =
        -(∫ x : Space3, inner ℝ (w x) (partialDerivVec i η x)))
    (v : Space3) :
    ∫ x : Space3, ‖w (x - v) - w x‖ ^ 2 ≤
      ‖v‖ ^ 2 * ∫ x : Space3, ∑ i : Fin 3, ‖gradW x i‖ ^ 2 := by
  let G : ℝ := (∫ x : Space3, ∑ i : Fin 3, ‖gradW x i‖ ^ 2) ^ ((1 : ℝ) / 2)
  have hG_nn : 0 ≤ G := Real.rpow_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hgrad_sq_int : ∀ i : Fin 3, Integrable (fun x : Space3 => ‖gradW x i‖ ^ 2) := fun i =>
    (memLp_two_iff_integrable_sq_norm (hgrad_mem i).aestronglyMeasurable).mp (hgrad_mem i)
  have hdual : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      |∫ x : Space3, inner ℝ (w (x - v) - w x) (η x)| ≤
        ‖v‖ * G * (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    intro η hη
    have hη_memLp : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
    have hpd_cont : ∀ i : Fin 3, Continuous (partialDerivVec i η) := fun i =>
      (ContinuousLinearMap.apply ℝ Space3 (basis3 i)).continuous.comp (hη.1.continuous_fderiv (by simp))
    have hη_shift_diff : ∀ y : Space3,
        η (y + v) - η y = ∫ s in (0 : ℝ)..1, ∑ i : Fin 3, v i • partialDerivVec i η (y + s • v) := by
      intro y
      have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => η (y + r • v))
          (∑ i : Fin 3, v i • partialDerivVec i η (y + s • v)) s := by
        intro s
        have hf : HasFDerivAt η (fderiv ℝ η (y + s • v)) (y + s • v) :=
          (hη.1.differentiable (by simp) _).hasFDerivAt
        have hg : HasDerivAt (fun r : ℝ => y + r • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add y
        have hcomp := hf.comp_hasDerivAt s hg
        have hv_eq : v = ∑ i : Fin 3, v i • basis3 i := by
          ext j
          simp [basis3, Pi.single_apply]
        have hlin : fderiv ℝ η (y + s • v) v = ∑ i : Fin 3, v i • partialDerivVec i η (y + s • v) := by
          conv_lhs => arg 2; rw [hv_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]; rfl
        rwa [hlin] at hcomp
      have hcont_d : Continuous (fun s : ℝ => ∑ i : Fin 3, v i • partialDerivVec i η (y + s • v)) :=
        continuous_finsetSum _ fun i _ =>
          ((hpd_cont i).comp (continuous_const.add (continuous_id.smul continuous_const))).const_smul (v i)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (hcont_d.intervalIntegrable 0 1)
      simpa using hftc.symm
    have hlhs : ∫ x : Space3, inner ℝ (w (x - v) - w x) (η x) =
        ∫ y : Space3, inner ℝ (w y) (η (y + v) - η y) := by
      have h1 : Integrable (fun x : Space3 => inner ℝ (w (x - v)) (η x)) := by
        have hw_sh : MemLp (fun x => w (x - v)) 2 volume :=
          (Lp.memLp w).comp_measurePreserving (measurePreserving_sub_right volume v)
        exact L2.integrable_inner (hw_sh.toLp _) (hη_memLp.toLp _) |>.congr (by
          filter_upwards [hw_sh.coeFn_toLp, hη_memLp.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2])
      have h2 : Integrable (fun x : Space3 => inner ℝ (w x) (η x)) := by
        exact L2.integrable_inner w (hη_memLp.toLp _) |>.congr (by
          filter_upwards [hη_memLp.coeFn_toLp] with x hx; rw [hx])
      have h3 : Integrable (fun y : Space3 => inner ℝ (w y) (η (y + v))) := by
        have hη_sh : MemLp (fun y => η (y + v)) 2 volume :=
          hη_memLp.comp_measurePreserving (measurePreserving_add_right volume v)
        exact L2.integrable_inner w (hη_sh.toLp _) |>.congr (by
          filter_upwards [hη_sh.coeFn_toLp] with y hy; rw [hy])
      have hsub_in : ∀ x : Space3, inner ℝ (w (x - v) - w x) (η x) =
          inner ℝ (w (x - v)) (η x) - inner ℝ (w x) (η x) := fun x => inner_sub_left _ _ _
      simp_rw [hsub_in, inner_sub_right]
      rw [integral_sub h1 h2, integral_sub h3 h2]
      congr 1
      simpa [sub_eq_add_neg, add_assoc] using
        (integral_sub_right_eq_self (f := fun x : Space3 => inner ℝ (w (x - v)) (η x)) (-v)).symm
    have hpd_supp : ∀ i : Fin 3, HasCompactSupport (partialDerivVec i η) := fun i => by
      refine HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => ?_
      by_contra hnot
      have heq : η =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply hx; simp [partialDerivVec, heq.fderiv_eq]
    have hswap_int : ∀ i : Fin 3, Integrable (fun sy : ℝ × Space3 =>
        inner ℝ (w sy.2) (partialDerivVec i η (sy.2 + sy.1 • v)))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
      intro i
      have hmeas : AEStronglyMeasurable (fun sy : ℝ × Space3 =>
          inner ℝ (w sy.2) (partialDerivVec i η (sy.2 + sy.1 • v)))
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
        ((Lp.memLp w).aestronglyMeasurable.comp_snd).inner
          ((hpd_cont i).comp (by fun_prop)).aestronglyMeasurable
      rw [integrable_prod_iff hmeas]
      have hpd_L2 : MemLp (partialDerivVec i η) 2 volume :=
        (hpd_cont i).memLp_of_hasCompactSupport (hpd_supp i)
      refine ⟨Filter.Eventually.of_forall fun s => ?_, ?_⟩
      · have hsh : MemLp (fun y => partialDerivVec i η (y + s • v)) 2 volume :=
          hpd_L2.comp_measurePreserving (measurePreserving_add_right volume (s • v))
        exact L2.integrable_inner w (hsh.toLp _) |>.congr (by
          filter_upwards [hsh.coeFn_toLp] with y hy; rw [hy])
      · refine (integrableOn_const (C := ‖w‖ * ‖hpd_L2.toLp (partialDerivVec i η)‖)
          (hs := measure_Ioc_lt_top.ne)).mono' hmeas.norm.integral_prod_right' ?_
        refine Filter.Eventually.of_forall fun s => ?_
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hsh : MemLp (fun y => partialDerivVec i η (y + s • v)) 2 volume :=
          hpd_L2.comp_measurePreserving (measurePreserving_add_right volume (s • v))
        have hle : ∫ y : Space3, ‖inner ℝ (w y) (partialDerivVec i η (y + s • v))‖ ≤
            ∫ y : Space3, ‖w y‖ * ‖partialDerivVec i η (y + s • v)‖ := by
          refine integral_mono ?_ ((Lp.memLp w).norm.integrable_mul hsh.norm) fun y => abs_real_inner_le_norm _ _
          exact ((L2.integrable_inner w (hsh.toLp _)).congr (by
            filter_upwards [hsh.coeFn_toLp] with y hy; rw [hy])).norm
        have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun y => norm_nonneg (w y))
          (Filter.Eventually.of_forall fun y => norm_nonneg (partialDerivVec i η (y + s • v)))
          (by simpa using (Lp.memLp w).norm) (by simpa using hsh.norm)
        have h1 : (∫ y : Space3, ‖w y‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = ‖w‖ := l2_norm_rpow2_eq w
        have h2 : (∫ y : Space3, ‖partialDerivVec i η (y + s • v)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
            ‖hpd_L2.toLp (partialDerivVec i η)‖ := by
          rw [integral_add_right_eq_self (f := fun y => ‖partialDerivVec i η y‖ ^ (2 : ℝ)) (s • v),
            ← l2_norm_rpow2_eq (hpd_L2.toLp (partialDerivVec i η))]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hpd_L2.coeFn_toLp] with y hy; rw [hy]
        rw [h1, h2] at hcs
        exact le_trans hle hcs
    have hmain_eq : ∫ y : Space3, inner ℝ (w y) (η (y + v) - η y) =
        - ∫ s in Set.Ioc (0 : ℝ) 1,
            ∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v)) := by
      have h1 : ∀ y : Space3, inner ℝ (w y) (η (y + v) - η y) =
          ∫ s in Set.Ioc (0 : ℝ) 1, ∑ i : Fin 3, v i * inner ℝ (w y) (partialDerivVec i η (y + s • v)) := by
        intro y
        rw [hη_shift_diff y, intervalIntegral.integral_of_le zero_le_one]
        have hint_s : IntegrableOn (fun s : ℝ => ∑ i : Fin 3, v i • partialDerivVec i η (y + s • v))
            (Set.Ioc 0 1) := by
          have hc : Continuous (fun s : ℝ => ∑ i : Fin 3, v i • partialDerivVec i η (y + s • v)) :=
            continuous_finsetSum _ fun i _ =>
              ((hpd_cont i).comp (continuous_const.add (continuous_id.smul continuous_const))).const_smul (v i)
          exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        rw [← integral_inner hint_s]
        congr 1; ext s
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_right]
      simp_rw [h1]
      have htot_int : Integrable (fun sy : ℝ × Space3 =>
          ∑ i : Fin 3, v i * inner ℝ (w sy.2) (partialDerivVec i η (sy.2 + sy.1 • v)))
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
        integrable_finsetSum _ fun i _ => (hswap_int i).const_mul (v i)
      rw [← integral_integral_swap htot_int]
      have hslice : ∀ s : ℝ,
          ∫ y : Space3, ∑ i : Fin 3, v i * inner ℝ (w y) (partialDerivVec i η (y + s • v)) =
            -(∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))) := by
        intro s
        have hint_y : ∀ i : Fin 3, Integrable (fun y : Space3 =>
            v i * inner ℝ (w y) (partialDerivVec i η (y + s • v))) := fun i => by
          have hsh : MemLp (fun y => partialDerivVec i η (y + s • v)) 2 volume :=
            ((hpd_cont i).memLp_of_hasCompactSupport (hpd_supp i)).comp_measurePreserving
              (measurePreserving_add_right volume (s • v))
          exact ((L2.integrable_inner w (hsh.toLp _)).congr (by
            filter_upwards [hsh.coeFn_toLp] with y hy; rw [hy])).const_mul (v i)
        rw [integral_finsetSum _ fun i _ => hint_y i, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, ← mul_neg]
        congr 1
        let ηs : Space3 → Space3 := fun y => η (y + s • v)
        have hηs : IsSmoothCompactVec ηs :=
          ⟨hη.1.comp (contDiff_id.add contDiff_const),
            hη.2.comp_homeomorph (Homeomorph.addRight (s • v))⟩
        have hpd_eq : ∀ y : Space3, partialDerivVec i η (y + s • v) = partialDerivVec i ηs y := by
          intro y
          change fderiv ℝ η (y + s • v) (basis3 i) = fderiv ℝ (fun z => η (z + s • v)) y (basis3 i)
          rw [fderiv_comp_add_right]
        simp_rw [hpd_eq]
        have hw_i := hweak i ηs hηs
        linarith
      simp_rw [hslice, integral_neg]
    rw [hlhs, hmain_eq, abs_neg]
    have hs_bd : ∀ s : ℝ,
        |∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))| ≤
          ‖v‖ * G * (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      intro s
      have hterm_bd : ∀ i : Fin 3,
          |∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))| ≤
            (∫ y : Space3, ‖gradW y i‖ ^ 2) ^ ((1 : ℝ) / 2) * (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        intro i
        have hηs : MemLp (fun y => η (y + s • v)) 2 volume :=
          hη_memLp.comp_measurePreserving (measurePreserving_add_right volume (s • v))
        have hle1 : |∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))| ≤
            ∫ y : Space3, ‖gradW y i‖ * ‖η (y + s • v)‖ := by
          calc |∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))|
              = ‖∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ y : Space3, ‖inner ℝ (gradW y i) (η (y + s • v))‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ y : Space3, ‖gradW y i‖ * ‖η (y + s • v)‖ := by
                refine integral_mono ?_ ((hgrad_mem i).norm.integrable_mul hηs.norm) fun y =>
                  abs_real_inner_le_norm _ _
                exact ((L2.integrable_inner ((hgrad_mem i).toLp _) (hηs.toLp _)).congr (by
                  filter_upwards [(hgrad_mem i).coeFn_toLp, hηs.coeFn_toLp] with y h1 h2; rw [h1, h2])).norm
        have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun y => norm_nonneg (gradW y i))
          (Filter.Eventually.of_forall fun y => norm_nonneg (η (y + s • v)))
          (by simpa using (hgrad_mem i).norm) (by simpa using hηs.norm)
        rw [integral_add_right_eq_self (f := fun y => ‖η y‖ ^ (2 : ℝ)) (s • v)] at hcs
        simpa [Real.rpow_two] using le_trans hle1 hcs
      have hcs_fin : ∑ i : Fin 3, |v i| * (∫ y : Space3, ‖gradW y i‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          ‖v‖ * G := by
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
          (fun i => |v i|) (fun i => (∫ y : Space3, ‖gradW y i‖ ^ 2) ^ ((1 : ℝ) / 2))
        have hv_sq : Real.sqrt (∑ i : Fin 3, |v i| ^ 2) = ‖v‖ := by
          simp [EuclideanSpace.norm_eq, Real.norm_eq_abs]
        have hg_sq : Real.sqrt (∑ i : Fin 3, ((∫ y : Space3, ‖gradW y i‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2) = G := by
          rw [Real.sqrt_eq_rpow]
          congr 1
          have hterm : ∀ i : Fin 3, ((∫ y : Space3, ‖gradW y i‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
              ∫ y : Space3, ‖gradW y i‖ ^ 2 := fun i => by
            rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
          simp_rw [hterm]
          rw [← integral_finsetSum _ fun i _ => hgrad_sq_int i]
        rwa [hv_sq, hg_sq] at h1
      calc |∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))|
          ≤ ∑ i : Fin 3, |v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 3, |v i| * |∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i : Fin 3, |v i| * ((∫ y : Space3, ‖gradW y i‖ ^ 2) ^ ((1 : ℝ) / 2) *
              (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm_bd i) (abs_nonneg _)
        _ = (∑ i : Fin 3, |v i| * (∫ y : Space3, ‖gradW y i‖ ^ 2) ^ ((1 : ℝ) / 2)) *
              (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ‖v‖ * G * (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hcs_fin
              (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
    have hint_s_bd : IntegrableOn (fun s : ℝ =>
        ∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))) (Set.Ioc 0 1) := by
      have hmeas_s : ∀ i : Fin 3, AEStronglyMeasurable
          (fun s : ℝ => ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v)))
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun i => by
        have hm : AEStronglyMeasurable (fun sy : ℝ × Space3 =>
            inner ℝ (gradW sy.2 i) (η (sy.2 + sy.1 • v)))
            ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
          ((hgrad_mem i).aestronglyMeasurable.comp_snd).inner
            (hη.1.continuous.comp (by fun_prop)).aestronglyMeasurable
        exact hm.integral_prod_right'
      have hmeas_sum : AEStronglyMeasurable (fun s : ℝ =>
          ∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v)))
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (hmeas_s i).const_mul (v i)
      refine (integrableOn_const (C := ‖v‖ * G * (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2))
        (hs := measure_Ioc_lt_top.ne)).mono' hmeas_sum
        (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hs_bd s)
    calc |∫ s in Set.Ioc (0 : ℝ) 1, ∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))|
        = ‖∫ s in Set.Ioc (0 : ℝ) 1, ∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, ‖∑ i : Fin 3, v i * ∫ y : Space3, inner ℝ (gradW y i) (η (y + s • v))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, ‖v‖ * G * (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2) :=
          setIntegral_mono_on hint_s_bd.norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun s _ => by rw [Real.norm_eq_abs]; exact hs_bd s
      _ = ‖v‖ * G * (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc]; norm_num
  let f : L2Field := tauL2 v w - w
  have hf_ae : (f : Space3 → Space3) =ᵐ[volume] fun x => w (x - v) - w x := by
    filter_upwards [Lp.coeFn_sub (tauL2 v w) w, tauL2_ae v w] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hf_norm_le : ‖f‖ ≤ ‖v‖ * G := by
    by_contra hgt
    push Not at hgt
    have hf_pos : 0 < ‖f‖ := lt_of_le_of_lt (mul_nonneg (norm_nonneg v) hG_nn) hgt
    have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
      (E := Space3) (F := Space3) (μ := (volume : Measure Space3)) (p := 2) ENNReal.ofNat_ne_top
    let ε : ℝ := ‖f‖ * (‖f‖ - ‖v‖ * G) / (‖f‖ + ‖v‖ * G + 1)
    have hε : 0 < ε := div_pos (mul_pos hf_pos (sub_pos.mpr hgt)) (by positivity)
    rcases (Metric.mem_closure_iff.mp (hdense f)) ε hε with ⟨gLp, ⟨η, hη_ae, hη_supp, hη_smooth⟩, hdist⟩
    have hgLp_norm : (∫ x : Space3, ‖η x‖ ^ 2) ^ ((1 : ℝ) / 2) = ‖gLp‖ := by
      have heq : ∫ x : Space3, ‖η x‖ ^ 2 = ‖gLp‖ ^ 2 := by
        rw [← l2_norm_sq_eq gLp]
        refine integral_congr_ae ?_
        filter_upwards [hη_ae] with x hx; rw [hx]
      rw [heq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg gLp)]
    have hinner_eq : inner ℝ f gLp = ∫ x : Space3, inner ℝ (w (x - v) - w x) (η x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_ae, hη_ae] with x h1 h2
      rw [h1, h2, real_inner_comm]
    have h1 : ‖f‖ ^ 2 ≤ |inner ℝ f gLp| + ‖f‖ * ‖f - gLp‖ := by
      have hsplit : inner ℝ f f = inner ℝ f gLp + inner ℝ f (f - gLp) := by
        rw [← inner_add_right, add_sub_cancel]
      have h2 : ‖f‖ ^ 2 = inner ℝ f gLp + inner ℝ f (f - gLp) := by
        rw [← real_inner_self_eq_norm_sq, hsplit]
      have h3 : inner ℝ f gLp ≤ |inner ℝ f gLp| := le_abs_self _
      have h4 : inner ℝ f (f - gLp) ≤ ‖f‖ * ‖f - gLp‖ := real_inner_le_norm _ _
      linarith
    have h2 : |inner ℝ f gLp| ≤ ‖v‖ * G * ‖gLp‖ := by
      rw [hinner_eq, ← hgLp_norm]
      exact hdual η ⟨hη_smooth, hη_supp⟩
    have hd_lt : ‖f - gLp‖ < ε := by simpa [dist_eq_norm] using hdist
    have hg_le : ‖gLp‖ ≤ ‖f‖ + ε := by
      have htri : ‖gLp‖ ≤ ‖f‖ + ‖f - gLp‖ := by
        calc ‖gLp‖ = ‖f - (f - gLp)‖ := by abel_nf
          _ ≤ ‖f‖ + ‖f - gLp‖ := norm_sub_le _ _
      linarith
    have hcomb : ‖f‖ ^ 2 ≤ ‖v‖ * G * (‖f‖ + ε) + ‖f‖ * ε := by
      have hmul1 : ‖v‖ * G * ‖gLp‖ ≤ ‖v‖ * G * (‖f‖ + ε) :=
        mul_le_mul_of_nonneg_left hg_le (mul_nonneg (norm_nonneg v) hG_nn)
      have hmul2 : ‖f‖ * ‖f - gLp‖ ≤ ‖f‖ * ε :=
        mul_le_mul_of_nonneg_left hd_lt.le (norm_nonneg f)
      linarith
    have hε_bound : (‖v‖ * G + ‖f‖) * ε < ‖f‖ * (‖f‖ - ‖v‖ * G) := by
      dsimp [ε]
      have hden : 0 < ‖f‖ + ‖v‖ * G + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [mul_pos hf_pos (sub_pos.mpr hgt)]
    nlinarith
  have hf_sq : ∫ x : Space3, ‖w (x - v) - w x‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← l2_norm_sq_eq f]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with x hx; rw [hx]
  rw [hf_sq]
  have hsq := pow_le_pow_left₀ (norm_nonneg f) hf_norm_le 2
  rw [mul_pow] at hsq
  have hG2 : G ^ 2 = ∫ x : Space3, ∑ i : Fin 3, ‖gradW x i‖ ^ 2 := by
    dsimp [G]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rwa [hG2] at hsq

/-- Spatial mollifier commutator bound in `L²`:
`∫ ‖J_h w(x) - w(x)‖² dx ≤ h² * ∫ ∑_i ‖gradW x i‖² dx`. -/
lemma mollify_sub_L2_le_grad (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    (w : L2Field) (gradW : Space3 → Fin 3 → Space3)
    (hgrad_mem : ∀ i : Fin 3, MemLp (fun x : Space3 => gradW x i) 2 volume)
    (hweak : ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (gradW x i) (η x) =
        -(∫ x : Space3, inner ℝ (w x) (partialDerivVec i η x))) :
    ∫ x : Space3, ‖mollify ker h w x - w x‖ ^ 2 ≤
      h ^ 2 * ∫ x : Space3, ∑ i : Fin 3, ‖gradW x i‖ ^ 2 := by
  have havg := mollify_sub_L2_le_avg_shift ker hh w
  have havg_int : Integrable (fun z : Space3 => ker.j z * ∫ x : Space3, ‖w (x - h • z) - w x‖ ^ 2) := by
    have hmap_mp := measurePreserving_shear h
    have hw_sq : Integrable (fun y : Space3 => ‖w y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)
    have h1 : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖w (xz.1 - h • xz.2)‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      ((hmap_mp.integrable_comp_emb (shearHomeomorph h).measurableEmbedding).mpr
        (hw_sq.mul_prod (ker_integrable ker))).congr
        (Filter.Eventually.of_forall fun xz => by simp [shearHomeomorph, mul_comm])
    have h2 : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖w xz.1‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      (hw_sq.mul_prod (ker_integrable ker)).congr (Filter.Eventually.of_forall fun xz => by simp [mul_comm])
    have hmeas : AEStronglyMeasurable (fun xz : Space3 × Space3 =>
        ker.j xz.2 * ‖w (xz.1 - h • xz.2) - w xz.1‖ ^ 2)
        ((volume : Measure Space3).prod volume) :=
      (ker.smooth.continuous.comp continuous_snd).aestronglyMeasurable.mul
        (((((Lp.memLp w).aestronglyMeasurable.comp_fst).comp_measurePreserving hmap_mp).sub
          ((Lp.memLp w).aestronglyMeasurable.comp_fst)).norm.pow 2)
    have hF : Integrable (fun xz : Space3 × Space3 => ker.j xz.2 * ‖w (xz.1 - h • xz.2) - w xz.1‖ ^ 2)
        ((volume : Measure Space3).prod volume) := by
      refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hmeas (Filter.Eventually.of_forall fun xz => ?_)
      change ‖ker.j xz.2 * ‖w (xz.1 - h • xz.2) - w xz.1‖ ^ 2‖ ≤
        2 * (ker.j xz.2 * ‖w (xz.1 - h • xz.2)‖ ^ 2) + 2 * (ker.j xz.2 * ‖w xz.1‖ ^ 2)
      rw [Real.norm_of_nonneg (mul_nonneg (ker.nonneg xz.2) (sq_nonneg _))]
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (w (xz.1 - h • xz.2)) (w xz.1)) 2
      have hsq : ‖w (xz.1 - h • xz.2) - w xz.1‖ ^ 2 ≤ 2 * ‖w (xz.1 - h • xz.2)‖ ^ 2 + 2 * ‖w xz.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖w (xz.1 - h • xz.2)‖ - ‖w xz.1‖)]
      have := mul_le_mul_of_nonneg_left hsq (ker.nonneg xz.2)
      linarith
    exact hF.integral_prod_right.congr (Filter.Eventually.of_forall fun z => by dsimp only; exact integral_const_mul _ _)
  calc ∫ x : Space3, ‖mollify ker h w x - w x‖ ^ 2
      ≤ ∫ z : Space3, ker.j z * ∫ x : Space3, ‖w (x - h • z) - w x‖ ^ 2 := havg
    _ ≤ ∫ z : Space3, ker.j z * (h ^ 2 * ∫ x : Space3, ∑ i : Fin 3, ‖gradW x i‖ ^ 2) := by
        refine integral_mono havg_int ((ker_integrable ker).mul_const _) fun z => ?_
        by_cases hz : z ∈ tsupport ker.j
        · have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ker.supp_ball hz
          have hsh := shift_sub_L2_le_grad w gradW hgrad_mem hweak (h • z)
          have hnorm_hz : ‖h • z‖ ^ 2 ≤ h ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg hh.le, mul_pow]
            have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
            nlinarith [sq_nonneg h]
          have hG_nn : 0 ≤ ∫ x : Space3, ∑ i : Fin 3, ‖gradW x i‖ ^ 2 :=
            integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_mul_of_nonneg_left (le_trans hsh (mul_le_mul_of_nonneg_right hnorm_hz hG_nn))
            (ker.nonneg z)
        · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
    _ = h ^ 2 * ∫ x : Space3, ∑ i : Fin 3, ‖gradW x i‖ ^ 2 := by
        rw [integral_mul_const, ker.integral_one, one_mul]

/-! ## Section 2: Curl-Free Smooth Potential, Integration by Parts, and Approximate Profile `V` -/

/-- Integration by parts for a single partial derivative on `ℝ³` for any `C¹` function `f`
and smooth compactly supported `g`. -/
private lemma integral_partialDerivScalar_mul_eq_neg_C1 {f g : Space3 → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_cont : Continuous (fderiv ℝ f))
    (hg : IsSmoothCompactScalar g) (k : Fin 3) :
    ∫ x : Space3, partialDerivScalar k f x * g x =
      -(∫ x : Space3, f x * partialDerivScalar k g x) := by
  let v : Space3 := basis3 k
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v, basis3]
    rw [PiLp.norm_eq_of_L2]
    simp [EuclideanSpace.single]
  rcases hg.2.isCompact.isBounded.subset_ball (0 : Space3) with ⟨R0, hR0⟩
  let R : ℝ := max R0 1 + 2
  have hsupp_sub : tsupport g ⊆ Metric.ball (0 : Space3) (R - 2) :=
    Set.Subset.trans hR0 (Metric.ball_subset_ball (by dsimp [R]; linarith [le_max_left R0 1]))
  let K : Set Space3 := Metric.closedBall (0 : Space3) R
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hg_fderiv_cont : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  rcases hK_comp.exists_bound_of_continuousOn hf_cont.continuousOn with ⟨Mf', hMf'⟩
  rcases hK_comp.exists_bound_of_continuousOn hg_fderiv_cont.continuousOn with ⟨Mg', hMg'⟩
  rcases hK_comp.exists_bound_of_continuousOn hf_diff.continuous.continuousOn with ⟨Mf, hMf⟩
  rcases hK_comp.exists_bound_of_continuousOn hg.1.continuous.continuousOn with ⟨Mg, hMg⟩
  have hshift : ∀ t : ℝ, 0 < t →
      ∫ x : Space3, (t⁻¹ * (f (x + t • v) - f x)) * g x =
        ∫ x : Space3, f x * (t⁻¹ * (g (x - t • v) - g x)) := by
    intro t _
    have h1 : Integrable (fun x : Space3 => f (x + t • v) * g x) :=
      ((hf_diff.continuous.comp (continuous_id.add continuous_const)).mul hg.1.continuous).integrable_of_hasCompactSupport
        hg.2.mul_left
    have h2 : Integrable (fun x : Space3 => f x * g x) :=
      (hf_diff.continuous.mul hg.1.continuous).integrable_of_hasCompactSupport hg.2.mul_left
    have h3 : Integrable (fun x : Space3 => f x * g (x - t • v)) :=
      (hf_diff.continuous.mul (hg.1.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        ((hg.2.comp_homeomorph (Homeomorph.subRight (t • v))).mul_left)
    have htrans : ∫ x : Space3, f (x + t • v) * g x = ∫ x : Space3, f x * g (x - t • v) := by
      have h := integral_add_right_eq_self (μ := (volume : Measure Space3))
        (fun x : Space3 => f x * g (x - t • v)) (t • v)
      simpa [add_sub_cancel_right] using h
    have hL : ∫ x : Space3, (t⁻¹ * (f (x + t • v) - f x)) * g x =
        t⁻¹ * ((∫ x : Space3, f (x + t • v) * g x) - ∫ x : Space3, f x * g x) := by
      have hfn : (fun x : Space3 => (t⁻¹ * (f (x + t • v) - f x)) * g x) =
          fun x => t⁻¹ * (f (x + t • v) * g x - f x * g x) := by ext x; ring
      rw [hfn, integral_const_mul, integral_sub h1 h2]
    have hR : ∫ x : Space3, f x * (t⁻¹ * (g (x - t • v) - g x)) =
        t⁻¹ * ((∫ x : Space3, f x * g (x - t • v)) - ∫ x : Space3, f x * g x) := by
      have hfn : (fun x : Space3 => f x * (t⁻¹ * (g (x - t • v) - g x))) =
          fun x => t⁻¹ * (f x * g (x - t • v) - f x * g x) := by ext x; ring
      rw [hfn, integral_const_mul, integral_sub h3 h2]
    rw [hL, hR, htrans]
  have hLHS : Filter.Tendsto
      (fun n : ℕ => ∫ x : Space3, (((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) * g x)
      Filter.atTop (nhds (∫ x : Space3, partialDerivScalar k f x * g x)) := by
    let B : ℝ := (max Mf' 0) * (max Mg 0)
    refine tendsto_integral_of_dominated_convergence (fun x => K.indicator (fun _ => B) x) ?_ ?_ ?_ ?_
    · intro n
      exact ((((hf_diff.continuous.comp (continuous_id.add continuous_const)).sub hf_diff.continuous).const_mul _).mul
        hg.1.continuous).aestronglyMeasurable
    · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    · intro n
      filter_upwards with x
      have htn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have htle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      by_cases hx : x ∈ tsupport g
      · have hxB : ‖x‖ < R - 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsupp_sub hx
        have hxK : x ∈ K := by simp only [K, Metric.mem_closedBall, dist_zero_right]; linarith
        rw [Set.indicator_of_mem hxK]
        let φ : ℝ → ℝ := fun s => f (x + s • v)
        have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1)⁻¹,
            HasDerivAt φ (fderiv ℝ f (x + s • v) v) s := fun s _ =>
          (hf_diff _).hasFDerivAt.comp_hasDerivAt s (by simpa using ((hasDerivAt_id s).smul_const v).const_add x)
        have hmv := exists_hasDerivAt_eq_slope φ (fun s => fderiv ℝ f (x + s • v) v) htn
          (fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs => hφ_deriv s (Set.Ioo_subset_Icc_self hs))
        rcases hmv with ⟨c0, hc0, hc0_eq⟩
        have hsub : ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x) = fderiv ℝ f (x + c0 • v) v := by
          have h1 : fderiv ℝ f (x + c0 • v) v = (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x) / (((n : ℝ) + 1)⁻¹ - 0) := by
            simpa [φ] using hc0_eq
          rw [h1, sub_zero, div_inv_eq_mul, mul_comm]
        rw [hsub, Real.norm_eq_abs, abs_mul]
        have hxcK : x + c0 • v ∈ K := by
          simp only [K, Metric.mem_closedBall, dist_zero_right]
          have htri := norm_add_le x (c0 • v)
          rw [norm_smul, Real.norm_of_nonneg hc0.1.le, hv_norm, mul_one] at htri
          linarith [hc0.2]
        have hf1 : |fderiv ℝ f (x + c0 • v) v| ≤ max Mf' 0 := by
          calc |fderiv ℝ f (x + c0 • v) v| = ‖fderiv ℝ f (x + c0 • v) v‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ f (x + c0 • v)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ Mf' * 1 := by rw [hv_norm]; exact mul_le_mul_of_nonneg_right (hMf' _ hxcK) zero_le_one
            _ ≤ max Mf' 0 := by linarith [le_max_left Mf' 0]
        have hg1 : |g x| ≤ max Mg 0 := le_trans (hMg x hxK) (le_max_left _ _)
        exact mul_le_mul hf1 hg1 (abs_nonneg _) (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)) x
    · filter_upwards with x
      have hderiv : HasDerivAt (fun s : ℝ => f (x + s • v)) (partialDerivScalar k f x) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => x + s • v) v (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have h2 : HasFDerivAt f (fderiv ℝ f (x + (0 : ℝ) • v)) (x + (0 : ℝ) • v) := (hf_diff _).hasFDerivAt
        have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
        simpa [Function.comp_def, partialDerivScalar, v] using h3
      have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
      have hseq : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 ({0}ᶜ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
          Filter.Eventually.of_forall fun n => ?_⟩
        exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))
      have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x))
          Filter.atTop (nhds (partialDerivScalar k f x)) := by
        have heq : (fun n : ℕ => ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) =
            slope (fun s : ℝ => f (x + s • v)) 0 ∘ fun n : ℕ => ((n : ℝ) + 1)⁻¹ := by
          ext n; simp [slope_def_field, div_inv_eq_mul, mul_comm]
        rw [heq]; exact hslope.comp hseq
      exact hlim.mul_const (g x)
  have hRHS : Filter.Tendsto
      (fun n : ℕ => ∫ x : Space3, f x * (((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x)))
      Filter.atTop (nhds (-(∫ x : Space3, f x * partialDerivScalar k g x))) := by
    let B : ℝ := (max Mf 0) * (max Mg' 0)
    have hlim : Filter.Tendsto
        (fun n : ℕ => ∫ x : Space3, f x * (((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x)))
        Filter.atTop (nhds (∫ x : Space3, f x * (-partialDerivScalar k g x))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => K.indicator (fun _ => B) x) ?_ ?_ ?_ ?_
      · intro n
        exact (hf_diff.continuous.mul (((hg.1.continuous.comp (continuous_id.sub continuous_const)).sub
          hg.1.continuous).const_mul _)).aestronglyMeasurable
      · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
          Metric.isClosed_closedBall.measurableSet
      · intro n
        filter_upwards with x
        have htn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        have htle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        by_cases hxK : x ∈ K
        · rw [Set.indicator_of_mem hxK]
          let ψ : ℝ → ℝ := fun s => g (x - s • v)
          have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1)⁻¹,
              HasDerivAt ψ (fderiv ℝ g (x - s • v) (-v)) s := fun s _ =>
            (hg.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
              (by simpa [sub_eq_add_neg] using (((hasDerivAt_id s).smul_const v).neg).const_add x)
          have hmv := exists_hasDerivAt_eq_slope ψ (fun s => fderiv ℝ g (x - s • v) (-v)) htn
            (fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt)
            (fun s hs => hψ_deriv s (Set.Ioo_subset_Icc_self hs))
          rcases hmv with ⟨c0, hc0, hc0_eq⟩
          have hsub : ((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x) = fderiv ℝ g (x - c0 • v) (-v) := by
            have h1 : fderiv ℝ g (x - c0 • v) (-v) = (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x) / (((n : ℝ) + 1)⁻¹ - 0) := by
              simpa [ψ] using hc0_eq
            rw [h1, sub_zero, div_inv_eq_mul, mul_comm]
          rw [hsub, Real.norm_eq_abs, abs_mul]
          have hf1 : |f x| ≤ max Mf 0 := le_trans (hMf x hxK) (le_max_left _ _)
          have hg1 : |fderiv ℝ g (x - c0 • v) (-v)| ≤ max Mg' 0 := by
            by_cases hmem : x - c0 • v ∈ K
            · calc |fderiv ℝ g (x - c0 • v) (-v)| = ‖fderiv ℝ g (x - c0 • v) (-v)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖fderiv ℝ g (x - c0 • v)‖ * ‖-v‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ Mg' * 1 := by rw [norm_neg, hv_norm]; exact mul_le_mul_of_nonneg_right (hMg' _ hmem) zero_le_one
                _ ≤ max Mg' 0 := by linarith [le_max_left Mg' 0]
            · have hnot : x - c0 • v ∉ tsupport g := fun hm => by
                have hlt : ‖x - c0 • v‖ < R - 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsupp_sub hm
                exact hmem (by simp only [K, Metric.mem_closedBall, dist_zero_right]; linarith)
              have heq : g =ᶠ[𝓝 (x - c0 • v)] 0 := by
                filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
                exact image_eq_zero_of_notMem_tsupport hy
              rw [heq.fderiv_eq]; simp
          exact mul_le_mul hf1 hg1 (abs_nonneg _) (le_max_right _ _)
        · have hx_gt : R < ‖x‖ := by
            simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
          have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
            have := hsupp_sub hm; rw [Metric.mem_ball, dist_zero_right] at this; linarith
          have hg1 : g (x - ((n : ℝ) + 1)⁻¹ • v) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
            have hlt : ‖x - ((n : ℝ) + 1)⁻¹ • v‖ < R - 2 := by
              simpa [Metric.mem_ball, dist_zero_right] using hsupp_sub hm
            have htri : ‖x‖ ≤ ‖x - ((n : ℝ) + 1)⁻¹ • v‖ + ‖((n : ℝ) + 1)⁻¹ • v‖ := by
              simpa [sub_add_cancel] using norm_add_le (x - ((n : ℝ) + 1)⁻¹ • v) (((n : ℝ) + 1)⁻¹ • v)
            rw [norm_smul, Real.norm_of_nonneg htn.le, hv_norm, mul_one] at htri
            linarith
          rw [hg0, hg1, sub_self, mul_zero, mul_zero, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)) x
      · filter_upwards with x
        have hderiv : HasDerivAt (fun s : ℝ => g (x - s • v)) (-partialDerivScalar k g x) 0 := by
          have h1 : HasDerivAt (fun s : ℝ => x - s • v) (-v) (0 : ℝ) := by
            have h0 := (hasDerivAt_const (0 : ℝ) x).sub ((hasDerivAt_id (0 : ℝ)).smul_const v)
            simpa [Pi.sub_def] using h0
          have h2 : HasFDerivAt g (fderiv ℝ g (x - (0 : ℝ) • v)) (x - (0 : ℝ) • v) :=
            (hg.1.differentiable (by simp) _).hasFDerivAt
          have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
          simpa [Function.comp_def, partialDerivScalar, v, map_neg] using h3
        have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
        have hseq : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 ({0}ᶜ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
            Filter.Eventually.of_forall fun n => ?_⟩
          exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))
        have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x))
            Filter.atTop (nhds (-partialDerivScalar k g x)) := by
          have heq : (fun n : ℕ => ((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x)) =
              slope (fun s : ℝ => g (x - s • v)) 0 ∘ fun n : ℕ => ((n : ℝ) + 1)⁻¹ := by
            ext n; simp [slope_def_field, div_inv_eq_mul, mul_comm]
          rw [heq]; exact hslope.comp hseq
        exact hlim.const_mul (f x)
    have heq_neg : ∫ x : Space3, f x * (-partialDerivScalar k g x) =
        -(∫ x : Space3, f x * partialDerivScalar k g x) := by
      simp_rw [mul_neg, integral_neg]
    rwa [heq_neg] at hlim
  have heq_seq : (fun n : ℕ => ∫ x : Space3, (((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) * g x) =
      fun n : ℕ => ∫ x : Space3, f x * (((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x)) := by
    ext n
    simpa [inv_inv] using hshift (((n : ℝ) + 1)⁻¹) (by positivity)
  rw [heq_seq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Smooth vector field that is pointwise `gradScalar f` for ANY (not necessarily smooth!) scalar
function `f : Space3 → ℝ` admits a `C¹` scalar potential `q : Space3 → ℝ` with `gradScalar q = G`
everywhere, hence is orthogonal to every smooth compactly supported solenoidal vector field. -/
private lemma curl_free_smooth_potential {G : Space3 → Space3} (hG : ContDiff ℝ ∞ G)
    (hf : ∃ f : Space3 → ℝ, ∀ x : Space3, gradScalar f x = G x) :
    ∃ q : Space3 → ℝ, Differentiable ℝ q ∧ Continuous (fderiv ℝ q) ∧
      ∀ x : Space3, gradScalar q x = G x := by
  rcases hf with ⟨f, hfg⟩
  -- Step 1: Symmetry of `fderiv ℝ G x` on `Space3` (`⟨fderiv G x v, w⟩ = ⟨fderiv G x w, v⟩`).
  have hsymm : ∀ (x v w : Space3), inner ℝ (fderiv ℝ G x v) w = inner ℝ (fderiv ℝ G x w) v := by
    intro x v w
    let Ω : Set Space3 := { y : Space3 | G y ≠ 0 }
    have hΩ_open : IsOpen Ω := isOpen_ne.preimage hG.continuous
    have hsymm_on_Ω : ∀ y ∈ Ω, inner ℝ (fderiv ℝ G y v) w = inner ℝ (fderiv ℝ G y w) v := by
      intro y hy
      have hfd_f : ∀ z ∈ Ω, HasFDerivAt f (innerSL ℝ (G z)) z := by
        intro z hz
        have hnz : gradScalar f z ≠ 0 := by rw [hfg z]; exact hz
        have hfd_nz : fderiv ℝ f z ≠ 0 := by
          intro h0; apply hnz; ext i
          change fderiv ℝ f z (basis3 i) = 0; simp [h0]
        have hdiff : DifferentiableAt ℝ f z := by
          by_contra hnd; exact hfd_nz (fderiv_zero_of_not_differentiableAt hnd)
        have hfd_eq : fderiv ℝ f z = innerSL ℝ (G z) := by
          ext u
          have hu : u = ∑ i : Fin 3, u i • basis3 i := by
            ext j; simp [basis3, Pi.single_apply]
          conv_lhs => rw [hu]
          conv_rhs => rw [hu]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, innerSL_apply_apply]
          have h1 : fderiv ℝ f z (basis3 i) = G z i := by
            have := congrArg (fun a : Space3 => a i) (hfg z)
            simpa [gradScalar, partialDerivScalar] using this
          have h2 : inner ℝ (G z) (basis3 i) = G z i := by
            simp [basis3, EuclideanSpace.inner_single_right]
          rw [h1, h2]
        rw [← hfd_eq]
        exact hdiff.hasFDerivAt
      have hf'_deriv : HasFDerivAt (fun z : Space3 => innerSL ℝ (G z))
          ((innerSL ℝ).comp (fderiv ℝ G y)) y :=
        (innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ).hasFDerivAt.comp y
          (hG.differentiable (by simp) y).hasFDerivAt
      have hev : ∀ᶠ z in 𝓝 y, HasFDerivAt f (innerSL ℝ (G z)) z :=
        Filter.eventually_of_mem (hΩ_open.mem_nhds hy) hfd_f
      have hs := second_derivative_symmetric_of_eventually_of_real hev hf'_deriv v w
      simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hs
    have hsymm_on_compl : ∀ y ∈ (closure Ω)ᶜ,
        inner ℝ (fderiv ℝ G y v) w = inner ℝ (fderiv ℝ G y w) v := by
      intro y hy
      have hopen : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
      have hzero : G =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        have hnot : z ∉ Ω := fun hm => hz (subset_closure hm)
        simpa [Ω] using hnot
      rw [hzero.fderiv_eq]; simp
    -- Continuous function `y ↦ ⟨fderiv G y v, w⟩ - ⟨fderiv G y w, v⟩` vanishes on dense `Ω ∪ (closure Ω)ᶜ`.
    let D : Space3 → ℝ := fun y => inner ℝ (fderiv ℝ G y v) w - inner ℝ (fderiv ℝ G y w) v
    have hD_cont : Continuous D := by
      have hfdG : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
      exact (((ContinuousLinearMap.apply ℝ Space3 v).continuous.comp hfdG).inner continuous_const).sub
        (((ContinuousLinearMap.apply ℝ Space3 w).continuous.comp hfdG).inner continuous_const)
    have hD_zero : D x = 0 := by
      by_cases hx : x ∈ closure Ω
      · rcases mem_closure_iff_seq_limit.mp hx with ⟨u, hu_mem, hu_lim⟩
        have hlim : Filter.Tendsto (fun n => D (u n)) Filter.atTop (nhds (D x)) :=
          (hD_cont.tendsto x).comp hu_lim
        have hzero_seq : (fun n => D (u n)) = fun _ => (0 : ℝ) := by
          ext n; dsimp [D]; rw [hsymm_on_Ω (u n) (hu_mem n), sub_self]
        rw [hzero_seq] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · dsimp [D]; rw [hsymm_on_compl x hx, sub_self]
    linarith
  -- Step 2: Explicit Poincaré line integral `q(x) = ∫ s in (0 : ℝ)..1, inner ℝ (G (s • x)) x`.
  let q : Space3 → ℝ := fun x => ∫ s in (0 : ℝ)..1, inner ℝ (G (s • x)) x
  have hq_fderiv : ∀ x : Space3, HasFDerivAt q (innerSL ℝ (G x)) x := by
    intro x
    let F : Space3 → ℝ → ℝ := fun y s => inner ℝ (G (s • y)) y
    let F' : Space3 → ℝ → Space3 →L[ℝ] ℝ := fun y s =>
      (innerSL ℝ (G (s • y))) +
        ((innerSL ℝ y).comp ((fderiv ℝ G (s • y)).comp (s • ContinuousLinearMap.id ℝ Space3)))
    have hF_deriv : ∀ (y : Space3) (s : ℝ), HasFDerivAt (fun z => F z s) (F' y s) y := by
      intro y s
      have h1 : HasFDerivAt (fun z : Space3 => G (s • z))
          ((fderiv ℝ G (s • y)).comp (s • ContinuousLinearMap.id ℝ Space3)) y :=
        (hG.differentiable (by simp) (s • y)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_smul s)
      have h2 : HasFDerivAt (fun z : Space3 => z) (ContinuousLinearMap.id ℝ Space3) y :=
        hasFDerivAt_id y
      have hprod := h1.inner ℝ h2
      convert hprod using 1
      ext v
      simp [F', ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm, real_inner_smul_right]
    -- Uniform bound on `‖F' y s‖` for `y ∈ closedBall x 1`, `s ∈ [0, 1]`.
    have hF'_cont : Continuous (fun ys : Space3 × ℝ => F' ys.1 ys.2) := by
      have h1 : Continuous (fun ys : Space3 × ℝ => innerSL ℝ (G (ys.2 • ys.1))) :=
        (innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ).continuous.comp
          (hG.continuous.comp (continuous_snd.smul continuous_fst))
      have hfdG : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
      have h2 : Continuous (fun ys : Space3 × ℝ =>
          (innerSL ℝ ys.1).comp ((fderiv ℝ G (ys.2 • ys.1)).comp (ys.2 • ContinuousLinearMap.id ℝ Space3))) := by
        have ha : Continuous (fun ys : Space3 × ℝ => innerSL ℝ ys.1) :=
          (innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ).continuous.comp continuous_fst
        have hb : Continuous (fun ys : Space3 × ℝ => fderiv ℝ G (ys.2 • ys.1)) :=
          hfdG.comp (continuous_snd.smul continuous_fst)
        have hc : Continuous (fun ys : Space3 × ℝ => ys.2 • ContinuousLinearMap.id ℝ Space3) :=
          continuous_snd.smul continuous_const
        exact (ContinuousLinearMap.compL ℝ Space3 Space3 ℝ).continuous₂.comp₂ ha
          ((ContinuousLinearMap.compL ℝ Space3 Space3 Space3).continuous₂.comp₂ hb hc)
      exact h1.add h2
    rcases ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hF'_cont.continuousOn with ⟨M, hM⟩
    have hball_mem : Metric.closedBall x 1 ∈ 𝓝 x := Metric.closedBall_mem_nhds x zero_lt_one
    have hpar := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := F') (x₀ := x) (s := Metric.closedBall x 1) (a := 0) (b := 1)
      (bound := fun _ => max M 0) hball_mem
      (Filter.Eventually.of_forall fun y =>
        ((hG.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const).aestronglyMeasurable)
      (((hG.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const).intervalIntegrable 0 1)
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s hs y hy => by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact le_trans (hM (y, s) ⟨hy, Set.Ioc_subset_Icc_self hs⟩) (le_max_left M 0))
      (continuous_const.intervalIntegrable (μ := volume) 0 1)
      (Filter.Eventually.of_forall fun s _ y _ => hF_deriv y s)
    -- Compute `(∫ s in 0..1, F' x s) v = inner ℝ (G x) v` via symmetry + FTC!
    have hint_eq : ∫ s in (0 : ℝ)..1, F' x s = innerSL ℝ (G x) := by
      ext v
      have hev_clm : (∫ s in (0 : ℝ)..1, F' x s) v = ∫ s in (0 : ℝ)..1, (F' x s) v := by
        have hint : IntervalIntegrable (F' x) volume 0 1 :=
          (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
        simpa using (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hint |>.symm
      rw [hev_clm, innerSL_apply_apply]
      have hderiv_s : ∀ s : ℝ, HasDerivAt (fun r : ℝ => inner ℝ (r • G (r • x)) v) ((F' x s) v) s := by
        intro s
        have hd1 : HasDerivAt (fun r : ℝ => r • G (r • x))
            (s • (fderiv ℝ G (s • x) x) + (1 : ℝ) • G (s • x)) s := by
          have hg1 : HasDerivAt (fun r : ℝ => G (r • x)) (fderiv ℝ G (s • x) x) s :=
            (hG.differentiable (by simp) (s • x)).hasFDerivAt.comp_hasDerivAt s
              (by simpa using (hasDerivAt_id s).smul_const x)
          have h0 := (hasDerivAt_id s).smul hg1
          exact h0
        have hd2 := HasDerivAt.inner ℝ hd1 (hasDerivAt_const s v)
        have hval : inner ℝ (s • G (s • x)) 0 +
            inner ℝ (s • fderiv ℝ G (s • x) x + (1 : ℝ) • G (s • x)) v = (F' x s) v := by
          simp only [F', add_apply, ContinuousLinearMap.comp_apply,
            smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
            inner_zero_right, zero_add, one_smul, inner_add_left, real_inner_smul_left]
          rw [map_smul, real_inner_smul_right, hsymm (s • x) x v, real_inner_comm ((fderiv ℝ G (s • x)) v) x, add_comm]
        rwa [hval] at hd2
      have hcont_s : Continuous (fun s : ℝ => (F' x s) v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (hF'_cont.comp (continuous_const.prodMk continuous_id))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv_s s)
        (hcont_s.intervalIntegrable 0 1)
      simpa using hftc
    rwa [hint_eq] at hpar
  refine ⟨q, fun x => (hq_fderiv x).differentiableAt, ?_, ?_⟩
  · have hfd : fderiv ℝ q = fun x => innerSL ℝ (G x) := funext fun x => (hq_fderiv x).fderiv
    rw [hfd]
    exact (innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ).continuous.comp hG.continuous
  · intro x
    ext i
    change fderiv ℝ q x (basis3 i) = G x i
    rw [(hq_fderiv x).fderiv, innerSL_apply_apply]
    simp [basis3, EuclideanSpace.inner_single_right]

/-- Any smooth vector field that is pointwise `gradScalar f` integrates to `0` against every
smooth compactly supported solenoidal vector field `η`. -/
private lemma integral_inner_gradScalar_solenoidal_eq_zero {G : Space3 → Space3}
    (hG : ContDiff ℝ ∞ G) (hf : ∃ f : Space3 → ℝ, ∀ x : Space3, gradScalar f x = G x)
    {η : Space3 → Space3} (hη : IsSmoothCompactSolenoidal η) :
    ∫ x : Space3, inner ℝ (G x) (η x) = 0 := by
  rcases curl_free_smooth_potential hG hf with ⟨q, hq_diff, hq_fcont, hq_grad⟩
  have hinner : ∀ x : Space3, inner ℝ (G x) (η x) =
      ∑ i : Fin 3, partialDerivScalar i q x * η x i := by
    intro x
    rw [← hq_grad x, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, gradScalar, mul_comm]
  simp_rw [hinner]
  have hint_i : ∀ i : Fin 3, Integrable (fun x : Space3 => partialDerivScalar i q x * η x i) := fun i => by
    have hc : Continuous (fun x : Space3 => partialDerivScalar i q x) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).continuous.comp hq_fcont
    have hηi : Continuous (fun x : Space3 => η x i) := (EuclideanSpace.proj i).continuous.comp hη.1.1.continuous
    have hsupp : HasCompactSupport (fun x : Space3 => η x i) :=
      HasCompactSupport.of_support_subset_isCompact hη.1.2.isCompact fun x hx =>
        subset_tsupport η fun h0 => hx (by dsimp only; rw [h0]; rfl)
    exact (hc.mul hηi).integrable_of_hasCompactSupport hsupp.mul_left
  rw [integral_finsetSum _ fun i _ => hint_i i]
  have hibp : ∀ i : Fin 3, ∫ x : Space3, partialDerivScalar i q x * η x i =
      -(∫ x : Space3, q x * partialDerivScalar i (fun y => η y i) x) := fun i => by
    have hηi : IsSmoothCompactScalar (fun y : Space3 => η y i) :=
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1,
        HasCompactSupport.of_support_subset_isCompact hη.1.2.isCompact fun x hx =>
          subset_tsupport η fun h0 => hx (by dsimp only; rw [h0]; rfl)⟩
    exact integral_partialDerivScalar_mul_eq_neg_C1 hq_diff hq_fcont hηi i
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib]
  have hint2 : ∀ i : Fin 3, Integrable (fun x : Space3 => q x * partialDerivScalar i (fun y => η y i) x) := fun i => by
    have hηi_sm : ContDiff ℝ ∞ (fun y : Space3 => η y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1
    have hpd_c : Continuous (fun x : Space3 => partialDerivScalar i (fun y => η y i) x) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).continuous.comp (hηi_sm.continuous_fderiv (by simp))
    have hpd_s : HasCompactSupport (fun x : Space3 => partialDerivScalar i (fun y => η y i) x) := by
      refine HasCompactSupport.of_support_subset_isCompact hη.1.2.isCompact fun x hx => ?_
      by_contra hnot
      have heq : (fun y : Space3 => η y i) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy]; rfl
      apply hx; simp [partialDerivScalar, heq.fderiv_eq]
    exact (hq_diff.continuous.mul hpd_c).integrable_of_hasCompactSupport hpd_s.mul_left
  rw [← integral_finsetSum _ fun i _ => hint2 i]
  have hzero : ∀ x : Space3, ∑ i : Fin 3, q x * partialDerivScalar i (fun y => η y i) x = 0 := by
    intro x
    rw [← Finset.mul_sum]
    have hdiv : ∑ i : Fin 3, partialDerivScalar i (fun y => η y i) x = 0 := hη.2 x
    rw [hdiv, mul_zero]
  simp_rw [hzero, integral_zero, neg_zero]

/-- Integration by parts for `divTensor B` against `η ∈ C_c^∞(ℝ³; ℝ³)`. -/
private lemma integral_inner_divTensor_eq_neg {B : Space3 → Fin 3 → Fin 3 → ℝ}
    (hB : ∀ i k : Fin 3, ContDiff ℝ ∞ (fun x => B x i k))
    {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    ∫ x : Space3, inner ℝ (divTensor B x) (η x) =
      -(∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
          B x i k * partialDerivScalar k (fun y => η y i) x) := by
  have hinner : ∀ x : Space3, inner ℝ (divTensor B x) (η x) =
      ∑ i : Fin 3, ∑ k : Fin 3, partialDerivScalar k (fun y => B y i k) x * η x i := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, divTensor, WithLp.equiv_symm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp_rw [hinner]
  have hηi_sc : ∀ i : Fin 3, IsSmoothCompactScalar (fun y : Space3 => η y i) := fun i =>
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1,
      HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx =>
        subset_tsupport η fun h0 => hx (by dsimp only; rw [h0]; rfl)⟩
  have hint1 : ∀ i k : Fin 3, Integrable (fun x : Space3 =>
      partialDerivScalar k (fun y => B y i k) x * η x i) := fun i k =>
    (((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
      ((hB i k).continuous_fderiv (by simp))).mul (hηi_sc i).1.continuous).integrable_of_hasCompactSupport
      (hηi_sc i).2.mul_left
  have hint2 : ∀ i k : Fin 3, Integrable (fun x : Space3 =>
      B x i k * partialDerivScalar k (fun y => η y i) x) := fun i k => by
    have hpd_c : Continuous (fun x : Space3 => partialDerivScalar k (fun y => η y i) x) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp ((hηi_sc i).1.continuous_fderiv (by simp))
    have hpd_s : HasCompactSupport (fun x : Space3 => partialDerivScalar k (fun y => η y i) x) := by
      refine HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => ?_
      by_contra hnot
      have heq : (fun y : Space3 => η y i) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy]; rfl
      apply hx; simp [partialDerivScalar, heq.fderiv_eq]
    exact ((hB i k).continuous.mul hpd_c).integrable_of_hasCompactSupport hpd_s.mul_left
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint1 i k,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint2 i k,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => hint1 i k, integral_finsetSum _ fun k _ => hint2 i k,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact integral_partialDerivScalar_mul_eq_neg_C1 ((hB i k).differentiable (by simp))
    ((hB i k).continuous_fderiv (by simp)) (hηi_sc i) k

/-- Integration by parts for `laplacianVec v` against `η ∈ C_c^∞(ℝ³; ℝ³)`. -/
private lemma integral_inner_laplacianVec_eq {v η : Space3 → Space3}
    (hv : ContDiff ℝ ∞ v) (hη : IsSmoothCompactVec η) :
    ∫ x : Space3, inner ℝ (laplacianVec v x) (η x) =
      ∫ x : Space3, inner ℝ (v x) (laplacianVec η x) := by
  have hvi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y : Space3 => v y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv
  have hηi : ∀ i : Fin 3, IsSmoothCompactScalar (fun y : Space3 => η y i) := fun i =>
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1,
      HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx =>
        subset_tsupport η fun h0 => hx (by dsimp only; rw [h0]; rfl)⟩
  have hpd_sm : ∀ {f : Space3 → ℝ}, ContDiff ℝ ∞ f → ∀ k : Fin 3,
      ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun hf k =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))
  have hpd_sc : ∀ {f : Space3 → ℝ}, IsSmoothCompactScalar f → ∀ k : Fin 3,
      IsSmoothCompactScalar (fun y => partialDerivScalar k f y) := fun {f} hf k =>
    ⟨hpd_sm hf.1 k, HasCompactSupport.of_support_subset_isCompact hf.2.isCompact fun x hx => by
      by_contra hnot
      have heq : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply hx; simp [partialDerivScalar, heq.fderiv_eq]⟩
  have hinnerL : ∀ x : Space3, inner ℝ (laplacianVec v x) (η x) =
      ∑ i : Fin 3, ∑ k : Fin 3, partialDerivScalar k (fun y => partialDerivScalar k (fun z => v z i) y) x * η x i := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, laplacianVec, laplacianScalar, divVec, gradScalar,
      WithLp.equiv_symm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hinnerR : ∀ x : Space3, inner ℝ (v x) (laplacianVec η x) =
      ∑ i : Fin 3, ∑ k : Fin 3, v x i * partialDerivScalar k (fun y => partialDerivScalar k (fun z => η z i) y) x := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, laplacianVec, laplacianScalar, divVec, gradScalar,
      WithLp.equiv_symm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp_rw [hinnerL, hinnerR]
  have hintL : ∀ i k : Fin 3, Integrable (fun x : Space3 =>
      partialDerivScalar k (fun y => partialDerivScalar k (fun z => v z i) y) x * η x i) := fun i k =>
    ((hpd_sm (hpd_sm (hvi i) k) k).continuous.mul (hηi i).1.continuous).integrable_of_hasCompactSupport
      (hηi i).2.mul_left
  have hintR : ∀ i k : Fin 3, Integrable (fun x : Space3 =>
      v x i * partialDerivScalar k (fun y => partialDerivScalar k (fun z => η z i) y) x) := fun i k =>
    ((hvi i).continuous.mul (hpd_sc (hpd_sc (hηi i) k) k).1.continuous).integrable_of_hasCompactSupport
      (hpd_sc (hpd_sc (hηi i) k) k).2.mul_left
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hintL i k,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hintR i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => hintL i k, integral_finsetSum _ fun k _ => hintR i k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := integral_partialDerivScalar_mul_eq_neg_C1
    ((hpd_sm (hvi i) k).differentiable (by simp))
    ((hpd_sm (hvi i) k).continuous_fderiv (by simp)) (hηi i) k
  have h2 := integral_partialDerivScalar_mul_eq_neg_C1
    ((hvi i).differentiable (by simp))
    ((hvi i).continuous_fderiv (by simp)) (hpd_sc (hηi i) k) k
  rw [h1, h2, neg_neg]

/-! ### Section 2B: Properties of `multiApproxProfile` (`V`), `multiGradV`, and `multiDefectTensor` -/

private lemma ae_ne_zero_space3' : ∀ᵐ x : Space3, x ≠ 0 := by
  rw [ae_iff]
  simp

lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) f
  have h2 : ∑ i ∈ s, (1 : ℝ) * f i = ∑ i ∈ s, f i := by simp
  have h3 : ∑ i ∈ s, (1 : ℝ) ^ 2 = (s.card : ℝ) := by simp
  rw [h2, h3] at h1
  by_cases hnn : 0 ≤ ∑ i ∈ s, f i
  · have hsq := pow_le_pow_left₀ hnn h1 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact hsq
  · have h1' := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) (fun i => -f i)
    have h2' : ∑ i ∈ s, (1 : ℝ) * (-f i) = -(∑ i ∈ s, f i) := by simp [Finset.sum_neg_distrib]
    have h3' : ∑ i ∈ s, (-f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by simp
    rw [h2', h3, h3'] at h1'
    have hsq := pow_le_pow_left₀ (by linarith) h1' 2
    rw [neg_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact hsq

private lemma lp_coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → L2Field) :
    ((∑ i ∈ s, f i : L2Field) : Space3 → Space3) =ᵐ[volume] fun x : Space3 => ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x hx
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

lemma scale_memLp2' {f : Space3 → Space3} {a : ℝ} (ha : 0 < a) (hf : MemLp f 2 volume) :
    MemLp (fun x : Space3 => f (a • x)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : Space3 => f (a • x)) volume :=
    aestronglyMeasurable_comp_smul_space3 ha.ne' hf.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hf2 : Integrable (fun y : Space3 => ‖f y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  exact hf2.comp_smul ha.ne'

private lemma cutoffPotential_contDiff' (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (fun x : Space3 => θ.dilate ρ x • cross3 (c.U0 x) x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < ρ / 2
  · have hopen : IsOpen {y : Space3 | ‖y‖ < ρ / 2} := isOpen_lt continuous_norm continuous_const
    have hzero : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hle : ‖ρ⁻¹ • y‖ ≤ (1 / 2 : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul, div_le_iff₀ hρ]
        linarith
      simp [SmoothRadialCutoff.dilate, θ.zero_inner _ hle]
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
    have hθ : ContDiffAt ℝ ∞ (θ.dilate ρ) x := by
      unfold SmoothRadialCutoff.dilate
      exact (θ.smooth.comp (contDiff_id.const_smul ρ⁻¹)).contDiffAt
    have hU0 : ContDiffAt ℝ ∞ c.U0 x :=
      c.U0_smooth_off_zero.contDiffAt (isOpen_compl_singleton.mem_nhds hx0)
    have hcross : ContDiffAt ℝ ∞ (fun y : Space3 => cross3 (c.U0 y) y) x := by
      have hcomp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : Space3 => cross3 (c.U0 y) y i) x := by
        intro i
        have hu : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun y : Space3 => c.U0 y j) x := fun j =>
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hU0
        have hy : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun y : Space3 => y j) x := fun j =>
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
        fin_cases i
        · exact ((hu 1).mul (hy 2)).sub ((hu 2).mul (hy 1))
        · exact ((hu 2).mul (hy 0)).sub ((hu 0).mul (hy 2))
        · exact ((hu 0).mul (hy 1)).sub ((hu 1).mul (hy 0))
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp x
        (contDiffAt_pi.mpr hcomp)
    exact hθ.smul hcross

private lemma curlVec_contDiff' {A : Space3 → Space3} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (curlVec A) := by
  have hpart : ∀ j k : Fin 3, ContDiff ℝ ∞ (fun x : Space3 => partialDerivScalar k (fun y => A y j) x) :=
    fun j k => (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hA).fderiv_right (by simp))
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x : Space3 => curlVec A x i) := by
    intro i; fin_cases i
    · exact (hpart 2 1).sub (hpart 1 2)
    · exact (hpart 0 2).sub (hpart 2 0)
    · exact (hpart 1 0).sub (hpart 0 1)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)

private lemma cutoffTail_contDiff' (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate ρ)) :=
  curlVec_contDiff' (cutoffPotential_contDiff' c θ hρ)

private lemma cutoffTail_eq_U0_outer' (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Space3} (hx : ρ < ‖x‖) :
    cutoffTail c.U0 (θ.dilate ρ) x = c.U0 x := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
  have hopen : IsOpen {y : Space3 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 x]
      (fun y : Space3 => cross3 (c.U0 y) y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hge : 1 ≤ ‖ρ⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul, le_div_iff₀ hρ]
      linarith
    simp [SmoothRadialCutoff.dilate, θ.one_outer _ hge]
  have hcurl_eq : curlVec (fun y => θ.dilate ρ y • cross3 (c.U0 y) y) x =
      curlVec (fun y => cross3 (c.U0 y) y) x := by
    have hcomp : ∀ j : Fin 3, (fun y : Space3 => (θ.dilate ρ y • cross3 (c.U0 y) y) j) =ᶠ[𝓝 x]
        (fun y : Space3 => cross3 (c.U0 y) y j) := fun j =>
      heq.mono fun y hy => congrArg (fun v : Space3 => v j) hy
    ext i
    fin_cases i <;> simp only [curlVec, WithLp.equiv_symm_apply, partialDerivScalar]
    · rw [(hcomp 2).fderiv_eq, (hcomp 1).fderiv_eq]
    · rw [(hcomp 0).fderiv_eq, (hcomp 2).fderiv_eq]
    · rw [(hcomp 1).fderiv_eq, (hcomp 0).fderiv_eq]
  rw [cutoffTail, hcurl_eq]
  exact sec2_curl_cross_eq_self_proof c.U0 c.U0_smooth_off_zero c.U0_div_free_off_zero
    c.U0_homog_neg_one x hx0

private lemma U0_grad_bound' (c : CIJPProfileData) :
    ∃ C_grad : ℝ, 0 < C_grad ∧ ∀ (k : Fin 3) (x : Space3), x ≠ 0 →
      ‖partialDerivVec k c.U0 x‖ ≤ C_grad * (‖x‖ ^ 2)⁻¹ := by
  have hcont_fd : ContinuousOn (fderiv ℝ c.U0) (Metric.sphere (0 : Space3) 1) :=
    (c.U0_smooth_off_zero.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).mono
      fun x hx => by
        intro h0
        have h1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
        rw [h0, norm_zero] at h1; norm_num at h1
  rcases (isCompact_sphere (0 : Space3) 1).exists_bound_of_continuousOn hcont_fd with ⟨M0, hM0⟩
  refine ⟨max M0 0 + 1, by positivity, fun k x hx => ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Space3 := ‖x‖⁻¹ • x
  have hu_mem : u ∈ Metric.sphere (0 : Space3) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnx.ne']
  have hopen : IsOpen ({(0 : Space3)}ᶜ : Set Space3) := isOpen_compl_singleton
  have heq : (fun y : Space3 => c.U0 (‖x‖⁻¹ • y)) =ᶠ[𝓝 x] (fun y : Space3 => ‖x‖ • c.U0 y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [c.U0_homog_neg_one ‖x‖⁻¹ (inv_pos.mpr hnx) y hy, inv_inv]
  have hfd_L : HasFDerivAt (fun y : Space3 => c.U0 (‖x‖⁻¹ • y))
      ((fderiv ℝ c.U0 u).comp (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Space3)) x := by
    have hdiff_u : DifferentiableAt ℝ c.U0 u :=
      (c.U0_smooth_off_zero.contDiffAt (hopen.mem_nhds (by
        intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu_mem; norm_num at hu_mem))).differentiableAt (by simp)
    exact hdiff_u.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul ‖x‖⁻¹)
  have hfd_R : HasFDerivAt (fun y : Space3 => ‖x‖ • c.U0 y) (‖x‖ • fderiv ℝ c.U0 x) x :=
    ((c.U0_smooth_off_zero.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.const_smul ‖x‖
  have hfd_eq := (hfd_L.congr_of_eventuallyEq heq.symm).unique hfd_R
  have happ := congrArg (fun L : Space3 →L[ℝ] Space3 => L (basis3 k)) hfd_eq
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at happ
  have hpd_eq : partialDerivVec k c.U0 x = (‖x‖ ^ 2)⁻¹ • partialDerivVec k c.U0 u := by
    unfold partialDerivVec
    have h1 : fderiv ℝ c.U0 x (basis3 k) = ‖x‖⁻¹ • (‖x‖ • fderiv ℝ c.U0 x (basis3 k)) := by
      rw [smul_smul, inv_mul_cancel₀ hnx.ne', one_smul]
    rw [h1, ← happ, smul_smul, sq, mul_inv]
  have hbk : ‖basis3 k‖ = 1 := by
    simp [basis3, EuclideanSpace.single]
  rw [hpd_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hdu : ‖partialDerivVec k c.U0 u‖ ≤ max M0 0 + 1 := by
    calc ‖fderiv ℝ c.U0 u (basis3 k)‖
        ≤ ‖fderiv ℝ c.U0 u‖ * ‖basis3 k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M0 * 1 := by rw [hbk]; exact mul_le_mul_of_nonneg_right (hM0 u hu_mem) zero_le_one
      _ ≤ max M0 0 + 1 := by linarith [le_max_left M0 0]
  have := mul_le_mul_of_nonneg_left hdu (inv_nonneg.mpr (sq_nonneg ‖x‖))
  linarith

private lemma cutoffTail_pointwise_and_gradL2 (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ CW : ℝ, 0 < CW ∧ ∀ x : Space3, ‖cutoffTail c.U0 (θ.dilate ρ) x‖ ≤ CW / (1 + ‖x‖)) ∧
    (∀ k : Fin 3, Integrable (fun x : Space3 => ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate ρ)) x‖ ^ 2)) := by
  let W := cutoffTail c.U0 (θ.dilate ρ)
  have hW_sm : ContDiff ℝ ∞ W := cutoffTail_contDiff' c θ hρ
  rcases c.U0_bound with ⟨C0, hC0, hU0_bd⟩
  rcases (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn
    hW_sm.continuous.continuousOn with ⟨MW0, hMW0⟩
  constructor
  · refine ⟨max (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹)) + 1, by positivity, fun x => ?_⟩
    have hden : 0 < 1 + ‖x‖ := by positivity
    rw [le_div_iff₀ hden]
    by_cases hx : ‖x‖ ≤ 2 * ρ
    · have hmem : x ∈ Metric.closedBall (0 : Space3) (2 * ρ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have h1 : ‖W x‖ ≤ max MW0 0 := le_trans (hMW0 x hmem) (le_max_left _ _)
      have h2 : 1 + ‖x‖ ≤ 1 + 2 * ρ := by linarith
      calc ‖W x‖ * (1 + ‖x‖) ≤ max MW0 0 * (1 + 2 * ρ) :=
            mul_le_mul h1 h2 hden.le (le_max_right _ _)
        _ ≤ max (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹)) + 1 := by
            linarith [le_max_left (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹))]
    · push Not at hx
      have hx_gt : ρ < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx_gt; linarith
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hWeq : W x = c.U0 x := cutoffTail_eq_U0_outer' c θ hρ hx_gt
      change ‖W x‖ * (1 + ‖x‖) ≤ _
      rw [hWeq]
      have h1 := hU0_bd x hx0
      have hinv : ‖x‖⁻¹ ≤ (2 * ρ)⁻¹ := inv_anti₀ (by positivity) hx.le
      calc ‖c.U0 x‖ * (1 + ‖x‖) ≤ (C0 * ‖x‖⁻¹) * (1 + ‖x‖) := mul_le_mul_of_nonneg_right h1 hden.le
        _ = C0 * (‖x‖⁻¹ + 1) := by field_simp [hnx.ne']
        _ ≤ C0 * (1 + (2 * ρ)⁻¹) := by nlinarith
        _ ≤ max (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹)) + 1 := by
            linarith [le_max_right (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹))]
  · intro k
    rcases U0_grad_bound' c with ⟨Cg, hCg, hU0g⟩
    have hpd_cont : Continuous (partialDerivVec k W) :=
      (ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp (hW_sm.continuous_fderiv (by simp))
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) (2 * ρ) ∪ (Metric.ball (0 : Space3) (2 * ρ))ᶜ := by
      ext x; simp
    rw [hunion, integrableOn_union]
    refine ⟨((hpd_cont.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * ρ))).mono_set Metric.ball_subset_closedBall, ?_⟩
    refine ((integrableOn_inv_norm_pow4_compl_ball (by positivity : 0 < 2 * ρ)).const_mul (Cg ^ 2)).mono'
      (hpd_cont.norm.pow 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hge : 2 * ρ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hgt : ρ < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have heq : W =ᶠ[𝓝 x] c.U0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      exact cutoffTail_eq_U0_outer' c θ hρ hy
    have hpd : partialDerivVec k W x = partialDerivVec k c.U0 x := by
      unfold partialDerivVec; rw [heq.fderiv_eq]
    rw [hpd]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hU0g k x hx0) 2
    rw [mul_pow, inv_pow, ← pow_mul] at h2
    exact h2

private lemma Phi_pointwise_bound' (c : CIJPProfileData) :
    ∃ C_Phi : ℝ, 0 < C_Phi ∧ ∀ y : Space3, ‖c.Phi y‖ ≤ C_Phi / (1 + ‖y‖) := by
  rcases c.Phi_decay with ⟨C1, hC1, hdec⟩
  rcases (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn
    c.Phi_smooth.continuous.continuousOn with ⟨M0, hM0⟩
  refine ⟨max (max M0 0 * 2) (2 * C1) + 1, by positivity, fun y => ?_⟩
  have hden : 0 < 1 + ‖y‖ := by positivity
  rw [le_div_iff₀ hden]
  by_cases hy : ‖y‖ ≤ 1
  · have hmem : y ∈ Metric.closedBall (0 : Space3) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have h1 : ‖c.Phi y‖ ≤ max M0 0 := le_trans (hM0 y hmem) (le_max_left _ _)
    calc ‖c.Phi y‖ * (1 + ‖y‖) ≤ max M0 0 * 2 := mul_le_mul h1 (by linarith) hden.le (le_max_right _ _)
      _ ≤ max (max M0 0 * 2) (2 * C1) + 1 := by linarith [le_max_left (max M0 0 * 2) (2 * C1)]
  · push Not at hy
    have hy1 : 1 ≤ ‖y‖ := hy.le
    have hny : 0 < ‖y‖ := by linarith
    have h1 := hdec y hy1
    have hpow : ‖y‖ ^ (-(4 : ℝ)) * (1 + ‖y‖) ≤ 2 := by
      have hle4 : (1 : ℝ) ≤ ‖y‖ ^ (3 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
      have hinv : ‖y‖ ^ (-(4 : ℝ)) = (‖y‖ ^ (4 : ℝ))⁻¹ := Real.rpow_neg hny.le 4
      have h4 : ‖y‖ ^ (4 : ℝ) = ‖y‖ * ‖y‖ ^ (3 : ℝ) := by
        rw [← Real.rpow_one_add' hny.le (by norm_num)]; norm_num
      rw [hinv, h4]
      have hpos4 : 0 < ‖y‖ * ‖y‖ ^ (3 : ℝ) := mul_pos hny (by linarith)
      rw [inv_mul_le_iff₀ hpos4]
      nlinarith
    calc ‖c.Phi y‖ * (1 + ‖y‖) ≤ (C1 * ‖y‖ ^ (-(4 : ℝ))) * (1 + ‖y‖) := mul_le_mul_of_nonneg_right h1 hden.le
      _ = C1 * (‖y‖ ^ (-(4 : ℝ)) * (1 + ‖y‖)) := by ring
      _ ≤ C1 * 2 := mul_le_mul_of_nonneg_left hpow hC1.le
      _ ≤ max (max M0 0 * 2) (2 * C1) + 1 := by linarith [le_max_right (max M0 0 * 2) (2 * C1)]

private lemma approxProfile_div_zero (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) (b0 : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (approxProfile c (θ.dilate ρ) b0 t) ∧
    ∀ x : Space3, divVec (approxProfile c (θ.dilate ρ) b0 t) x = 0 := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hu_sm : ContDiff ℝ ∞ (uStar c t) := by
    unfold uStar
    exact (c.U_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul (Real.sqrt t)⁻¹
  have hX_sm : ContDiff ℝ ∞ (XMode c b0 t) := by
    unfold XMode
    exact (c.Phi_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul (b0 * t ^ (c.lam - (1 / 2 : ℝ)))
  have hW_sm : ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate ρ)) := cutoffTail_contDiff' c θ hρ
  refine ⟨(hu_sm.add hX_sm).sub hW_sm, fun x => ?_⟩
  have hdiv_scale : ∀ (a0 s0 : ℝ) (f : Space3 → Space3), ContDiff ℝ ∞ f →
      (∀ y, divVec f y = 0) →
      divVec (fun y => a0 • f (s0 • y)) x = 0 := by
    intro a0 s0 f hf hdiv
    unfold divVec partialDerivScalar
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun y : Space3 => (a0 • f (s0 • y)) i) x (basis3 i) =
          (a0 * s0) * fderiv ℝ (fun y : Space3 => f y i) (s0 • x) (basis3 i) := by
      intro i
      have hf1 : HasFDerivAt (fun y : Space3 => f y i)
          (fderiv ℝ (fun y : Space3 => f y i) (s0 • x)) (s0 • x) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf).differentiable (by simp) _).hasFDerivAt
      have hf2 : HasFDerivAt (fun y : Space3 => f (s0 • y) i)
          ((fderiv ℝ (fun y : Space3 => f y i) (s0 • x)).comp (s0 • ContinuousLinearMap.id ℝ Space3)) x :=
        hf1.comp x ((hasFDerivAt_id x).const_smul s0)
      have hf3 : HasFDerivAt (fun y : Space3 => a0 * f (s0 • y) i)
          (a0 • ((fderiv ℝ (fun y : Space3 => f y i) (s0 • x)).comp (s0 • ContinuousLinearMap.id ℝ Space3))) x :=
        hf2.const_mul a0
      have heq : (fun y : Space3 => (a0 • f (s0 • y)) i) = fun y => a0 * f (s0 • y) i := by
        ext y; simp [PiLp.smul_apply]
      rw [heq, hf3.fderiv]
      simp; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have h0 : ∑ i : Fin 3, fderiv ℝ (fun y : Space3 => f y i) (s0 • x) (basis3 i) = 0 := hdiv (s0 • x)
    rw [h0, mul_zero]
  have hdiv_curl : ∀ (A : Space3 → Space3), ContDiff ℝ ∞ A → divVec (curlVec A) x = 0 := by
    intro A hA
    have hAi : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y : Space3 => A y j) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hA
    have hsymm : ∀ (j k l : Fin 3),
        partialDerivScalar k (fun y => partialDerivScalar l (fun z => A z j) y) x =
        partialDerivScalar l (fun y => partialDerivScalar k (fun z => A z j) y) x := by
      intro j k l
      have hs := ((hAi j).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (basis3 k) (basis3 l)
      have hfd : ∀ a b : Fin 3,
          partialDerivScalar a (fun y => partialDerivScalar b (fun z => A z j) y) x =
            fderiv ℝ (fderiv ℝ (fun z : Space3 => A z j)) x (basis3 a) (basis3 b) := by
        intro a b
        have h1 : HasFDerivAt (fderiv ℝ (fun z : Space3 => A z j))
            (fderiv ℝ (fderiv ℝ (fun z : Space3 => A z j)) x) x :=
          (((hAi j).fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
        have h2 := (ContinuousLinearMap.apply ℝ ℝ (basis3 b)).hasFDerivAt.comp x h1
        change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (basis3 b)) ∘
          fderiv ℝ (fun z : Space3 => A z j)) x (basis3 a) = _
        rw [h2.fderiv]; rfl
      rw [hfd k l, hfd l k, hs]
    unfold divVec
    rw [Fin.sum_univ_three]
    have hsub_pd : ∀ (f1 f2 : Space3 → ℝ) (k : Fin 3),
        ContDiff ℝ ∞ f1 → ContDiff ℝ ∞ f2 →
        partialDerivScalar k (fun y => f1 y - f2 y) x =
          partialDerivScalar k f1 x - partialDerivScalar k f2 x := fun f1 f2 k hf1 hf2 => by
      unfold partialDerivScalar
      rw [fderiv_fun_sub (hf1.differentiable (by simp) x) (hf2.differentiable (by simp) x)]; rfl
    have hpd_sm : ∀ j k : Fin 3, ContDiff ℝ ∞ (fun y : Space3 => partialDerivScalar k (fun z => A z j) y) :=
      fun j k => (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp ((hAi j).fderiv_right (by simp))
    change partialDerivScalar 0 (fun y => partialDerivScalar 1 (fun z => A z 2) y -
        partialDerivScalar 2 (fun z => A z 1) y) x +
      partialDerivScalar 1 (fun y => partialDerivScalar 2 (fun z => A z 0) y -
        partialDerivScalar 0 (fun z => A z 2) y) x +
      partialDerivScalar 2 (fun y => partialDerivScalar 0 (fun z => A z 1) y -
        partialDerivScalar 1 (fun z => A z 0) y) x = 0
    rw [hsub_pd _ _ 0 (hpd_sm 2 1) (hpd_sm 1 2),
      hsub_pd _ _ 1 (hpd_sm 0 2) (hpd_sm 2 0),
      hsub_pd _ _ 2 (hpd_sm 1 0) (hpd_sm 0 1),
      hsymm 2 0 1, hsymm 1 0 2, hsymm 0 1 2]
    ring
  have hdiv_lin : ∀ (v1 v2 : Space3 → Space3), ContDiff ℝ ∞ v1 → ContDiff ℝ ∞ v2 →
      divVec (fun y => v1 y + v2 y) x = divVec v1 x + divVec v2 x := fun v1 v2 hv1 hv2 => by
    unfold divVec; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold partialDerivScalar
    have h1 : DifferentiableAt ℝ (fun y : Space3 => v1 y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv1).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y : Space3 => v2 y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv2).differentiable (by simp) x
    have heq : (fun y : Space3 => (v1 y + v2 y) i) = fun y => v1 y i + v2 y i := by ext y; rfl
    rw [heq, fderiv_fun_add h1 h2]; rfl
  have hdiv_sub : ∀ (v1 v2 : Space3 → Space3), ContDiff ℝ ∞ v1 → ContDiff ℝ ∞ v2 →
      divVec (fun y => v1 y - v2 y) x = divVec v1 x - divVec v2 x := fun v1 v2 hv1 hv2 => by
    unfold divVec; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold partialDerivScalar
    have h1 : DifferentiableAt ℝ (fun y : Space3 => v1 y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv1).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y : Space3 => v2 y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv2).differentiable (by simp) x
    have heq : (fun y : Space3 => (v1 y - v2 y) i) = fun y => v1 y i - v2 y i := by ext y; rfl
    rw [heq, fderiv_fun_sub h1 h2]; rfl
  change divVec (fun y => (uStar c t y + XMode c b0 t y) - cutoffTail c.U0 (θ.dilate ρ) y) x = 0
  rw [hdiv_sub _ _ (hu_sm.add hX_sm) hW_sm, hdiv_lin _ _ hu_sm hX_sm]
  unfold uStar XMode cutoffTail
  rw [hdiv_scale _ _ c.U c.U_smooth c.U_div_free,
    hdiv_scale _ _ c.Phi c.Phi_smooth c.Phi_div_free,
    hdiv_curl _ (cutoffPotential_contDiff' c θ hρ)]
  ring

/-- `multiApproxProfile c θ cfg b t` is `L²` and weakly divergence-free for every `t > 0`,
lifting to a curve `V_H : ℝ → EnergySpace`. -/
lemma multiApproxProfile_V_H_exists
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (psiAt : Fin m → EnergySpace)
    (hpsi : ∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
      fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i))
    (b : Fin m → Set.Icc (-1 : ℝ) 1) :
    ∃ V_H : ℝ → EnergySpace,
      ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t := by
  -- For each `i` and `t > 0`, `v_i(t) - psiAt i = (√t)⁻¹ (U - U0)((· - x_i)/√t) + XMode_i(t)`.
  have hdiff_ae : ∀ (i : Fin m) (t : ℝ), 0 < t →
      (fun x : Space3 =>
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x) =ᵐ[volume]
      fun x : Space3 =>
        (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
          c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) +
        XMode c (b i).1 t (x - cfg.centers i) := by
    intro i t ht
    have hne : ∀ᵐ x : Space3, x - cfg.centers i ≠ 0 := by
      have hmp := measurePreserving_sub_right (volume : Measure Space3) (cfg.centers i)
      exact hmp.quasiMeasurePreserving.ae ae_ne_zero_space3'
    filter_upwards [hpsi i, hne] with x hx hx0
    rw [hx]
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hU0t : c.U0 (x - cfg.centers i) = (Real.sqrt t)⁻¹ • c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) := by
      have h := c.U0_homog_neg_one (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (x - cfg.centers i) hx0
      rw [h, inv_inv, smul_smul, inv_mul_cancel₀ hst.ne', one_smul]
    simp only [approxProfile, localizedField, uStar]
    rw [hU0t, smul_sub (Real.sqrt t)⁻¹ (c.U _) (c.U0 _)]
    abel
  have hmem_i : ∀ (i : Fin m) (t : ℝ), 0 < t →
      MemLp (fun x : Space3 => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
        2 volume := by
    intro i t ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h1 : MemLp (fun x : Space3 =>
        (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
          c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)))) 2 volume :=
      ((scale_memLp2' (inv_pos.mpr hst) c.diff_memLp2).comp_measurePreserving
        (measurePreserving_sub_right volume (cfg.centers i))).const_smul (Real.sqrt t)⁻¹
    have h2 : MemLp (fun x : Space3 => XMode c (b i).1 t (x - cfg.centers i)) 2 volume := by
      unfold XMode
      exact ((scale_memLp2' (inv_pos.mpr hst) c.Phi_memLp2).comp_measurePreserving
        (measurePreserving_sub_right volume (cfg.centers i))).const_smul ((b i).1 * t ^ (c.lam - (1 : ℝ) / 2))
    have hdiff_mem : MemLp (fun x : Space3 =>
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x) 2 volume :=
      (h1.add h2).ae_eq (hdiff_ae i t ht).symm
    have hsum := hdiff_mem.add (Lp.memLp (psiAt i).1)
    exact hsum.ae_eq (Filter.Eventually.of_forall fun x => sub_add_cancel _ _)
  have hmem_V : ∀ t : ℝ, 0 < t → MemLp (multiApproxProfile c θ cfg b t) 2 volume := fun t ht => by
    unfold multiApproxProfile
    exact memLp_finsetSum Finset.univ fun i _ => hmem_i i t ht
  have hdiv_V : ∀ t : ℝ, ∀ ht : 0 < t,
      IsWeaklyDivFree ((hmem_V t ht).toLp (multiApproxProfile c θ cfg b t)) := by
    intro t ht φ hφ
    have hae := (hmem_V t ht).coeFn_toLp
    have hcongr : (fun x : Space3 =>
        inner ℝ (((hmem_V t ht).toLp (multiApproxProfile c θ cfg b t)) x) (gradScalar φ x)) =ᵐ[volume]
        fun x : Space3 => inner ℝ (multiApproxProfile c θ cfg b t x) (gradScalar φ x) := by
      filter_upwards [hae] with x hx; rw [hx]
    rw [integral_congr_ae hcongr]
    have hV_sm : ContDiff ℝ ∞ (multiApproxProfile c θ cfg b t) := by
      unfold multiApproxProfile
      exact ContDiff.sum fun i _ =>
        (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht).1.comp (contDiff_id.sub contDiff_const)
    have hV_div : ∀ x : Space3, divVec (multiApproxProfile c θ cfg b t) x = 0 := by
      intro x
      unfold multiApproxProfile divVec
      have hterm : ∀ k : Fin 3,
          partialDerivScalar k (fun y => (∑ i : Fin m,
            approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i)) k) x =
          ∑ i : Fin m, partialDerivScalar k (fun y =>
            approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i) k) x := by
        intro k
        have hfn : (fun y : Space3 => (∑ i : Fin m,
            approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i)) k) =
            fun y => ∑ i : Fin m, approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i) k := by
          ext y; simp
        rw [hfn]
        unfold partialDerivScalar
        have hsum_fd : HasFDerivAt (fun y : Space3 => ∑ i : Fin m,
            approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i) k)
            (∑ i : Fin m, fderiv ℝ (fun y : Space3 =>
              approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i) k) x) x :=
          HasFDerivAt.fun_sum fun i _ =>
            (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
              ((approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht).1.comp
                (contDiff_id.sub contDiff_const))).differentiable (by simp) x).hasFDerivAt
        rw [hsum_fd.fderiv]; simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsh : ∀ k : Fin 3,
          partialDerivScalar k (fun y =>
            approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i) k) x =
          partialDerivScalar k (fun y =>
            approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t y k) (x - cfg.centers i) := fun k => by
        unfold partialDerivScalar
        have h1 : (fun y : Space3 =>
            approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i) k) =
            fun y => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y + (-cfg.centers i)) k := by
          ext y; simp [sub_eq_add_neg]
        rw [h1]
        have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := x) (f := fun y : Space3 =>
          approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t y k) (-cfg.centers i)
        have happ := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 k)) hfd
        simpa [sub_eq_add_neg] using happ
      simp_rw [hsh]
      exact (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht).2 (x - cfg.centers i)
    -- Integrate by parts `∫ ⟨V(t), ∇φ⟩ = - ∫ div(V(t)) * φ = 0`
    have hinner : ∀ x : Space3, inner ℝ (multiApproxProfile c θ cfg b t x) (gradScalar φ x) =
        ∑ k : Fin 3, multiApproxProfile c θ cfg b t x k * partialDerivScalar k φ x := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, gradScalar, WithLp.equiv_symm_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [hinner]
    have hpd_s : ∀ k : Fin 3, HasCompactSupport (fun x : Space3 => partialDerivScalar k φ x) := fun k => by
      refine HasCompactSupport.of_support_subset_isCompact hφ.2.isCompact fun x hx => ?_
      by_contra hnot
      have heq : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply hx; simp [partialDerivScalar, heq.fderiv_eq]
    have hint_k : ∀ k : Fin 3, Integrable (fun x : Space3 =>
        multiApproxProfile c θ cfg b t x k * partialDerivScalar k φ x) := fun k =>
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hV_sm.continuous).mul
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
          (hφ.1.continuous_fderiv (by simp)))).integrable_of_hasCompactSupport (hpd_s k).mul_left
    rw [integral_finsetSum _ fun k _ => hint_k k]
    have hibp : ∀ k : Fin 3,
        ∫ x : Space3, multiApproxProfile c θ cfg b t x k * partialDerivScalar k φ x =
          -(∫ x : Space3, partialDerivScalar k (fun y => multiApproxProfile c θ cfg b t y k) x * φ x) := by
      intro k
      have hk_sm : ContDiff ℝ ∞ (fun y : Space3 => multiApproxProfile c θ cfg b t y k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hV_sm
      have h1 := integral_partialDerivScalar_mul_eq_neg_C1
        (hk_sm.differentiable (by simp)) (hk_sm.continuous_fderiv (by simp)) hφ k
      linarith
    simp_rw [hibp]
    rw [Finset.sum_neg_distrib]
    have hint2 : ∀ k : Fin 3, Integrable (fun x : Space3 =>
        partialDerivScalar k (fun y => multiApproxProfile c θ cfg b t y k) x * φ x) := fun k => by
      have hk_sm : ContDiff ℝ ∞ (fun y : Space3 => multiApproxProfile c θ cfg b t y k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hV_sm
      exact (((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
        (hk_sm.continuous_fderiv (by simp))).mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
    rw [← integral_finsetSum _ fun k _ => hint2 k]
    have hzero : ∀ x : Space3,
        ∑ k : Fin 3, partialDerivScalar k (fun y => multiApproxProfile c θ cfg b t y k) x * φ x = 0 := by
      intro x; rw [← Finset.sum_mul]; change divVec (multiApproxProfile c θ cfg b t) x * φ x = 0
      rw [hV_div x, zero_mul]
    simp_rw [hzero, integral_zero, neg_zero]
  let V_H : ℝ → EnergySpace := fun t =>
    if ht : 0 < t then ⟨(hmem_V t ht).toLp (multiApproxProfile c θ cfg b t), hdiv_V t ht⟩
    else 0
  have hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t := by
    intro t ht
    simp only [V_H, dite_eq_left, ht]
    exact (hmem_V t ht).coeFn_toLp
  refine ⟨V_H, hV_ae⟩

lemma multiApproxProfile_V_H_continuousOn
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t) :
    ContinuousOn V_H (Set.Ioi 0) := by
  intro t0 ht0
  have ht0_pos : 0 < t0 := ht0
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hnorm_tendsto : Filter.Tendsto (fun t : ℝ => ‖V_H t - V_H t0‖ ^ 2)
      (nhdsWithin t0 (Set.Ioi 0)) (nhds 0) := by
    have hterm_tendsto : ∀ i : Fin m,
        Filter.Tendsto (fun t : ℝ => ∫ x : Space3,
          ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
            (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2)
          (nhdsWithin t0 (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (fun t : ℝ => ∫ x : Space3,
          ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2)
          (nhdsWithin t0 (Set.Ioi 0)) (nhds 0) := by
        intro i
        -- Shift `y = x - cfg.centers i`
        have hshift1 : ∀ t : ℝ,
            ∫ x : Space3,
              ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
                  c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
                (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
                  c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2 =
            ∫ y : Space3,
              ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y)) -
                (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • y) - c.U0 ((Real.sqrt t0)⁻¹ • y)))‖ ^ 2 := fun t =>
          integral_sub_right_eq_self (f := fun y =>
            ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y)) -
              (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • y) - c.U0 ((Real.sqrt t0)⁻¹ • y)))‖ ^ 2) (cfg.centers i)
        have hshift2 : ∀ t : ℝ,
            ∫ x : Space3, ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2 =
            ∫ y : Space3, ‖XMode c (b i).1 t y - XMode c (b i).1 t0 y‖ ^ 2 := fun t =>
          integral_sub_right_eq_self (f := fun y => ‖XMode c (b i).1 t y - XMode c (b i).1 t0 y‖ ^ 2) (cfg.centers i)
        simp_rw [hshift1, hshift2]
        have hnhds_Icc : Set.Icc (t0 / 2) (2 * t0) ∈ nhdsWithin t0 (Set.Ioi 0) :=
          mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        constructor
        · -- DCT for `U - U0` on `[t0/2, 2*t0]`
          rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
          rcases c.U0_bound with ⟨C0, hC0, hU0_bd⟩
          rcases c.diff_decay with ⟨Cd, hCd, hdiff_dec⟩
          let R : ℝ := Real.sqrt (2 * t0)
          have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
          let C_in : ℝ := (Real.sqrt (t0 / 2))⁻¹ * CU + C0
          let C_out : ℝ := (Real.sqrt (t0 / 2))⁻¹ * Cd * R ^ (3 : ℝ)
          let bound : Space3 → ℝ := fun y =>
            if ‖y‖ < R then 4 * (2 * ((Real.sqrt (t0 / 2))⁻¹ * CU) ^ 2 + 2 * C0 ^ 2 * (‖y‖ ^ 2)⁻¹)
            else 4 * (C_out ^ 2 * R ^ (-(2 : ℝ)) * (‖y‖ ^ 4)⁻¹)
          have hbound_int : Integrable bound := by
            rw [← integrableOn_univ]
            have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) R ∪ (Metric.ball (0 : Space3) R)ᶜ := by
              ext y; simp
            rw [hunion, integrableOn_union]
            constructor
            · have h1 : IntegrableOn (fun y : Space3 =>
                  4 * (2 * ((Real.sqrt (t0 / 2))⁻¹ * CU) ^ 2 + 2 * C0 ^ 2 * (‖y‖ ^ 2)⁻¹))
                  (Metric.ball (0 : Space3) R) :=
                ((integrableOn_const (hs := measure_ball_lt_top.ne)).add
                  ((integrableOn_inv_norm_sq_ball hR_pos).const_mul (2 * C0 ^ 2))).const_mul 4
              exact h1.congr_fun (fun y hy => by
                have hlt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
                simp [bound, hlt]) measurableSet_ball
            · have h2 : IntegrableOn (fun y : Space3 =>
                  4 * (C_out ^ 2 * R ^ (-(2 : ℝ)) * (‖y‖ ^ 4)⁻¹))
                  (Metric.ball (0 : Space3) R)ᶜ :=
                ((integrableOn_inv_norm_pow4_compl_ball hR_pos).const_mul _).const_mul 4
              exact h2.congr_fun (fun y hy => by
                have hge : ¬ ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
                simp [bound, hge]) measurableSet_ball.compl
          have hpt_bd : ∀ t ∈ Set.Icc (t0 / 2) (2 * t0), ∀ y : Space3, y ≠ 0 →
              ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y))‖ ^ 2 ≤
                bound y / 4 := by
            intro t ht y hy0
            have ht_pos : 0 < t := by linarith [ht.1]
            have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
            have hst_ge : Real.sqrt (t0 / 2) ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1
            have hst_le : Real.sqrt t ≤ R := Real.sqrt_le_sqrt ht.2
            have hinv_le : (Real.sqrt t)⁻¹ ≤ (Real.sqrt (t0 / 2))⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hst_ge
            by_cases hy : ‖y‖ < R
            · simp only [bound, ite_eq_left, hy]
              have h1 : ‖(Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)‖ ≤ (Real.sqrt (t0 / 2))⁻¹ * CU := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le)]
                have hu := hU_bd ((Real.sqrt t)⁻¹ • y)
                have hden : (1 : ℝ) ≤ 1 + ‖(Real.sqrt t)⁻¹ • y‖ := by linarith [norm_nonneg ((Real.sqrt t)⁻¹ • y)]
                have hu1 : ‖c.U ((Real.sqrt t)⁻¹ • y)‖ ≤ CU :=
                  le_trans hu (div_le_self hCU.le hden)
                exact mul_le_mul hinv_le hu1 (norm_nonneg _) (by positivity)
              have h2 : ‖(Real.sqrt t)⁻¹ • c.U0 ((Real.sqrt t)⁻¹ • y)‖ ≤ C0 * ‖y‖⁻¹ := by
                have hhom := c.U0_homog_neg_one (Real.sqrt t)⁻¹ (inv_pos.mpr hst_pos) y hy0
                rw [hhom, inv_inv, smul_smul, inv_mul_cancel₀ hst_pos.ne', one_smul]
                exact hU0_bd y hy0
              have htri : ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y))‖ ≤
                  (Real.sqrt (t0 / 2))⁻¹ * CU + C0 * ‖y‖⁻¹ := by
                rw [smul_sub]
                exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
              have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
              have hinv_sq : (C0 * ‖y‖⁻¹) ^ 2 = C0 ^ 2 * (‖y‖ ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
              nlinarith [sq_nonneg ((Real.sqrt (t0 / 2))⁻¹ * CU - C0 * ‖y‖⁻¹)]
            · simp [bound, hy]
              push Not at hy
              have harg_ge1 : 1 ≤ ‖(Real.sqrt t)⁻¹ • y‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le), ← div_eq_inv_mul,
                  one_le_div hst_pos]
                linarith
              have hdec := hdiff_dec ((Real.sqrt t)⁻¹ • y) harg_ge1
              have hny : 0 < ‖y‖ := by linarith
              have hnorm_le : ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y))‖ ≤
                  C_out * ‖y‖ ^ (-(3 : ℝ)) := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le)]
                have harg_pow : ‖(Real.sqrt t)⁻¹ • y‖ ^ (-(3 : ℝ)) ≤ R ^ (3 : ℝ) * ‖y‖ ^ (-(3 : ℝ)) := by
                  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le),
                    Real.mul_rpow (inv_nonneg.mpr hst_pos.le) (norm_nonneg y),
                    Real.inv_rpow hst_pos.le, Real.rpow_neg hst_pos.le, inv_inv]
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hst_pos.le hst_le (by norm_num)) (Real.rpow_nonneg hny.le _)
                calc (Real.sqrt t)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y)‖
                    ≤ (Real.sqrt (t0 / 2))⁻¹ * (Cd * ‖(Real.sqrt t)⁻¹ • y‖ ^ (-(3 : ℝ))) :=
                      mul_le_mul hinv_le hdec (norm_nonneg _) (by positivity)
                  _ ≤ (Real.sqrt (t0 / 2))⁻¹ * (Cd * (R ^ (3 : ℝ) * ‖y‖ ^ (-(3 : ℝ)))) := by gcongr
                  _ = C_out * ‖y‖ ^ (-(3 : ℝ)) := by dsimp [C_out]; ring
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
              have hpow6 : (‖y‖ ^ (-(3 : ℝ))) ^ 2 ≤ R ^ (-(2 : ℝ)) * (‖y‖ ^ 4)⁻¹ := by
                have h1 : (‖y‖ ^ (-(3 : ℝ))) ^ 2 = (‖y‖ ^ 2)⁻¹ * (‖y‖ ^ 4)⁻¹ := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hny.le]
                  norm_num
                  rw [← mul_inv, ← pow_add]
                have h2 : (‖y‖ ^ 2)⁻¹ ≤ R ^ (-(2 : ℝ)) := by
                  rw [Real.rpow_neg hR_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
                  exact inv_anti₀ (sq_pos_of_pos hR_pos) (pow_le_pow_left₀ hR_pos.le hy 2)
                rw [h1]
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
              rw [mul_pow] at hsq
              have h3 := le_trans hsq (mul_le_mul_of_nonneg_left hpow6 (sq_nonneg C_out))
              rw [Real.rpow_neg hR_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h3
              linarith
          have htend : Filter.Tendsto (fun t : ℝ => ∫ y : Space3,
              ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y)) -
                (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • y) - c.U0 ((Real.sqrt t0)⁻¹ • y))‖ ^ 2)
              (nhdsWithin t0 (Set.Ioi 0)) (nhds (∫ _ : Space3, (0 : ℝ))) := by
            refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
            · filter_upwards [self_mem_nhdsWithin] with t ht
              have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
              have hst0 : 0 < Real.sqrt t0 := Real.sqrt_pos.mpr ht0_pos
              have h1 := (scale_memLp2' (inv_pos.mpr hst) c.diff_memLp2).const_smul (Real.sqrt t)⁻¹
              have h2 := (scale_memLp2' (inv_pos.mpr hst0) c.diff_memLp2).const_smul (Real.sqrt t0)⁻¹
              exact ((h1.sub h2).aestronglyMeasurable.norm).pow 2
            · filter_upwards [hnhds_Icc] with t ht
              filter_upwards [ae_ne_zero_space3'] with y hy0
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have h1 := hpt_bd t ht y hy0
              have h2 := hpt_bd t0 ⟨by linarith, by linarith⟩ y hy0
              have htri := pow_le_pow_left₀ (norm_nonneg _)
                (norm_sub_le
                  ((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y)))
                  ((Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • y) - c.U0 ((Real.sqrt t0)⁻¹ • y)))) 2
              nlinarith [sq_nonneg (‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y))‖ -
                ‖(Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • y) - c.U0 ((Real.sqrt t0)⁻¹ • y))‖)]
            · filter_upwards [ae_ne_zero_space3'] with y hy0
              have harg_ne : (Real.sqrt t0)⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr ht0_pos).ne') hy0
              have hc_inv : ContinuousAt (fun t : ℝ => (Real.sqrt t)⁻¹) t0 :=
                (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.mpr ht0_pos).ne'
              have hc_arg : ContinuousAt (fun t : ℝ => (Real.sqrt t)⁻¹ • y) t0 :=
                hc_inv.smul continuousAt_const
              have hc_U : ContinuousAt (fun t : ℝ => c.U ((Real.sqrt t)⁻¹ • y)) t0 :=
                c.U_smooth.continuous.continuousAt.comp hc_arg
              have hc_U0 : ContinuousAt (fun t : ℝ => c.U0 ((Real.sqrt t)⁻¹ • y)) t0 :=
                ContinuousAt.comp (g := c.U0)
                  (c.U0_smooth_off_zero.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds harg_ne))
                  hc_arg
              have hc_tot : ContinuousAt (fun t : ℝ =>
                  ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y)) -
                    (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • y) - c.U0 ((Real.sqrt t0)⁻¹ • y))‖ ^ 2) t0 :=
                (((hc_inv.smul (hc_U.sub hc_U0)).sub continuousAt_const).norm).pow 2
              simpa [Function.comp_def] using hc_tot.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa only [integral_zero] using htend
        · -- DCT for `XMode` on `[t0/2, 2*t0]`
          rcases c.Phi_decay with ⟨C1, hC1, hPhi_dec⟩
          rcases (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn
            c.Phi_smooth.continuous.continuousOn with ⟨MPhi, hMPhi⟩
          let R : ℝ := Real.sqrt (2 * t0)
          have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
          let A_max : ℝ := max ((t0 / 2) ^ (c.lam - (1 / 2 : ℝ))) ((2 * t0) ^ (c.lam - (1 / 2 : ℝ)))
          have hA_nn : 0 ≤ A_max := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
          let B_in : ℝ := A_max * max (max MPhi 0) C1
          let B_out : ℝ := A_max * C1 * R ^ (4 : ℝ)
          let bound : Space3 → ℝ := fun y =>
            if ‖y‖ < R then 4 * B_in ^ 2
            else 4 * (B_out ^ 2 * R ^ (-(4 : ℝ)) * (‖y‖ ^ 4)⁻¹)
          have hbound_int : Integrable bound := by
            rw [← integrableOn_univ]
            have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) R ∪ (Metric.ball (0 : Space3) R)ᶜ := by
              ext y; simp
            rw [hunion, integrableOn_union]
            have h1 : IntegrableOn (fun _ : Space3 => 4 * B_in ^ 2) (Metric.ball (0 : Space3) R) :=
              integrableOn_const (hs := measure_ball_lt_top.ne)
            have h2 : IntegrableOn (fun y : Space3 => 4 * (B_out ^ 2 * R ^ (-(4 : ℝ)) * (‖y‖ ^ 4)⁻¹))
                (Metric.ball (0 : Space3) R)ᶜ :=
              ((integrableOn_inv_norm_pow4_compl_ball hR_pos).const_mul (B_out ^ 2 * R ^ (-(4 : ℝ)))).const_mul 4
            refine ⟨h1.congr_fun (fun y hy => by
                have hlt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
                simp [bound, hlt]) measurableSet_ball,
              h2.congr_fun (fun y hy => by
                have hge : ¬ ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
                simp [bound, hge]) measurableSet_ball.compl⟩
          have hpt_bd : ∀ t ∈ Set.Icc (t0 / 2) (2 * t0), ∀ y : Space3,
              ‖XMode c (b i).1 t y‖ ^ 2 ≤ bound y / 4 := by
            intro t ht y
            have ht_pos : 0 < t := by linarith [ht.1]
            have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
            have hst_le : Real.sqrt t ≤ R := Real.sqrt_le_sqrt ht.2
            have hb_le : |(b i).1| ≤ 1 := abs_le.mpr ⟨(b i).2.1, (b i).2.2⟩
            have hpow_le : t ^ (c.lam - (1 / 2 : ℝ)) ≤ A_max := by
              have hexp_neg : c.lam - (1 / 2 : ℝ) ≤ 0 := by linarith [c.lam_bounds.2]
              exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 hexp_neg) (le_max_left _ _)
            have hcoeff : |(b i).1 * t ^ (c.lam - (1 / 2 : ℝ))| ≤ A_max := by
              rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
              calc |(b i).1| * t ^ (c.lam - (1 / 2 : ℝ)) ≤ 1 * A_max :=
                    mul_le_mul hb_le hpow_le (Real.rpow_nonneg ht_pos.le _) zero_le_one
                _ = A_max := one_mul _
            by_cases hy : ‖y‖ < R
            · simp only [bound, ite_eq_left, hy]
              have hPhi_le : ‖c.Phi ((Real.sqrt t)⁻¹ • y)‖ ≤ max (max MPhi 0) C1 := by
                by_cases harg : ‖(Real.sqrt t)⁻¹ • y‖ ≤ 1
                · exact le_trans (le_trans (hMPhi _ (by simpa [Metric.mem_closedBall, dist_zero_right] using harg))
                    (le_max_left _ _)) (le_max_left _ _)
                · push Not at harg
                  have h1 := hPhi_dec _ harg.le
                  have h2 : ‖(Real.sqrt t)⁻¹ • y‖ ^ (-(4 : ℝ)) ≤ 1 :=
                    Real.rpow_le_one_of_one_le_of_nonpos harg.le (by norm_num)
                  exact le_trans (by nlinarith) (le_max_right _ _)
              have h1 : ‖XMode c (b i).1 t y‖ ≤ B_in := by
                unfold XMode; rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul hcoeff hPhi_le (norm_nonneg _) hA_nn
              have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
              linarith
            · simp [bound, hy]
              push Not at hy
              have hny : 0 < ‖y‖ := by linarith
              have harg_ge1 : 1 ≤ ‖(Real.sqrt t)⁻¹ • y‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le), ← div_eq_inv_mul,
                  one_le_div hst_pos]
                linarith
              have hdec := hPhi_dec _ harg_ge1
              have hnorm_le : ‖XMode c (b i).1 t y‖ ≤ B_out * ‖y‖ ^ (-(4 : ℝ)) := by
                unfold XMode; rw [norm_smul, Real.norm_eq_abs]
                have harg_pow : ‖(Real.sqrt t)⁻¹ • y‖ ^ (-(4 : ℝ)) ≤ R ^ (4 : ℝ) * ‖y‖ ^ (-(4 : ℝ)) := by
                  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le),
                    Real.mul_rpow (inv_nonneg.mpr hst_pos.le) (norm_nonneg y),
                    Real.inv_rpow hst_pos.le, Real.rpow_neg hst_pos.le, inv_inv]
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hst_pos.le hst_le (by norm_num)) (Real.rpow_nonneg hny.le _)
                calc |(b i).1 * t ^ (c.lam - (1 / 2 : ℝ))| * ‖c.Phi ((Real.sqrt t)⁻¹ • y)‖
                    ≤ A_max * (C1 * ‖(Real.sqrt t)⁻¹ • y‖ ^ (-(4 : ℝ))) :=
                      mul_le_mul hcoeff hdec (norm_nonneg _) hA_nn
                  _ ≤ A_max * (C1 * (R ^ (4 : ℝ) * ‖y‖ ^ (-(4 : ℝ)))) := by gcongr
                  _ = B_out * ‖y‖ ^ (-(4 : ℝ)) := by dsimp [B_out]; ring
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
              have hpow8 : (‖y‖ ^ (-(4 : ℝ))) ^ 2 ≤ R ^ (-(4 : ℝ)) * (‖y‖ ^ 4)⁻¹ := by
                have h1 : (‖y‖ ^ (-(4 : ℝ))) ^ 2 = (‖y‖ ^ 4)⁻¹ * (‖y‖ ^ 4)⁻¹ := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hny.le]
                  norm_num
                  rw [← mul_inv, ← pow_add]
                have h2 : (‖y‖ ^ 4)⁻¹ ≤ R ^ (-(4 : ℝ)) := by
                  rw [Real.rpow_neg hR_pos.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
                  exact inv_anti₀ (pow_pos hR_pos 4) (pow_le_pow_left₀ hR_pos.le hy 4)
                rw [h1]
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
              rw [mul_pow] at hsq
              have h3 := le_trans hsq (mul_le_mul_of_nonneg_left hpow8 (sq_nonneg B_out))
              rw [Real.rpow_neg hR_pos.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at h3
              linarith
          have htend : Filter.Tendsto (fun t : ℝ => ∫ y : Space3,
              ‖XMode c (b i).1 t y - XMode c (b i).1 t0 y‖ ^ 2)
              (nhdsWithin t0 (Set.Ioi 0)) (nhds (∫ _ : Space3, (0 : ℝ))) := by
            refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
            · filter_upwards [self_mem_nhdsWithin] with t ht
              have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
              have hst0 : 0 < Real.sqrt t0 := Real.sqrt_pos.mpr ht0_pos
              have h1 : MemLp (XMode c (b i).1 t) 2 volume := by
                unfold XMode
                exact (scale_memLp2' (inv_pos.mpr hst) c.Phi_memLp2).const_smul
                  ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ)))
              have h2 : MemLp (XMode c (b i).1 t0) 2 volume := by
                unfold XMode
                exact (scale_memLp2' (inv_pos.mpr hst0) c.Phi_memLp2).const_smul
                  ((b i).1 * t0 ^ (c.lam - (1 / 2 : ℝ)))
              exact ((h1.sub h2).aestronglyMeasurable.norm).pow 2
            · filter_upwards [hnhds_Icc] with t ht
              filter_upwards with y
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have h1 := hpt_bd t ht y
              have h2 := hpt_bd t0 ⟨by linarith, by linarith⟩ y
              have htri := pow_le_pow_left₀ (norm_nonneg _)
                (norm_sub_le (XMode c (b i).1 t y) (XMode c (b i).1 t0 y)) 2
              nlinarith [sq_nonneg (‖XMode c (b i).1 t y‖ - ‖XMode c (b i).1 t0 y‖)]
            · filter_upwards with y
              have hc_X : ContinuousAt (fun t : ℝ => XMode c (b i).1 t y) t0 := by
                unfold XMode
                have hc1 : ContinuousAt (fun t : ℝ => (b i).1 * t ^ (c.lam - (1 / 2 : ℝ))) t0 :=
                  continuousAt_const.mul (Real.continuousAt_rpow_const t0 _ (Or.inl ht0_pos.ne'))
                have hc2 : ContinuousAt (fun t : ℝ => c.Phi ((Real.sqrt t)⁻¹ • y)) t0 :=
                  c.Phi_smooth.continuous.continuousAt.comp
                    (((Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.mpr ht0_pos).ne').smul continuousAt_const)
                exact hc1.smul hc2
              have hc_tot : ContinuousAt (fun t : ℝ => ‖XMode c (b i).1 t y - XMode c (b i).1 t0 y‖ ^ 2) t0 :=
                ((hc_X.sub continuousAt_const).norm).pow 2
              simpa [Function.comp_def] using hc_tot.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa only [integral_zero] using htend
    have hsum_tendsto : Filter.Tendsto (fun t : ℝ =>
        2 * ((m : ℝ) + 1) * ∑ i : Fin m,
          ((∫ x : Space3,
            ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
                c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
              (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
                c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2) +
           (∫ x : Space3,
            ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2)))
        (nhdsWithin t0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => ∑ i : Fin m,
          ((∫ x : Space3,
            ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
                c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
              (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
                c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2) +
           (∫ x : Space3,
            ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2)))
          (nhdsWithin t0 (Set.Ioi 0)) (nhds 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ =>
          (hterm_tendsto i).1.add (hterm_tendsto i).2
      simpa using h1.const_mul (2 * ((m : ℝ) + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    rw [show ‖V_H t - V_H t0‖ ^ 2 = ∫ x : Space3, ‖(V_H t - V_H t0).1 x‖ ^ 2 from
      (l2_norm_sq_eq (V_H t - V_H t0).1).symm]
    have hae_sub : (fun x : Space3 => (V_H t - V_H t0).1 x) =ᵐ[volume]
        fun x : Space3 => ∑ i : Fin m,
          (((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
            (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)))) +
           (XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i))) := by
      have hne_all : ∀ᵐ x : Space3, ∀ i : Fin m, x - cfg.centers i ≠ 0 := by
        rw [ae_all_iff]; intro i
        exact (measurePreserving_sub_right (volume : Measure Space3) (cfg.centers i)).quasiMeasurePreserving.ae
          ae_ne_zero_space3'
      filter_upwards [Lp.coeFn_sub (V_H t).1 (V_H t0).1, hV_ae t ht_pos, hV_ae t0 ht0_pos, hne_all] with
        x hxsub hxt hxt0 hxne
      change ((V_H t).1 - (V_H t0).1) x = _
      rw [hxsub, Pi.sub_apply, hxt, hxt0]
      unfold multiApproxProfile
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hst0 : 0 < Real.sqrt t0 := Real.sqrt_pos.mpr ht0_pos
      have hU0t : (Real.sqrt t)⁻¹ • c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) = c.U0 (x - cfg.centers i) := by
        have h := c.U0_homog_neg_one (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (x - cfg.centers i) (hxne i)
        rw [h, inv_inv, smul_smul, inv_mul_cancel₀ hst.ne', one_smul]
      have hU0t0 : (Real.sqrt t0)⁻¹ • c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) = c.U0 (x - cfg.centers i) := by
        have h := c.U0_homog_neg_one (Real.sqrt t0)⁻¹ (inv_pos.mpr hst0) (x - cfg.centers i) (hxne i)
        rw [h, inv_inv, smul_smul, inv_mul_cancel₀ hst0.ne', one_smul]
      simp only [approxProfile, uStar]
      rw [smul_sub (Real.sqrt t)⁻¹ (c.U _) (c.U0 _),
        smul_sub (Real.sqrt t0)⁻¹ (c.U _) (c.U0 _), hU0t, hU0t0]
      abel
    have hLHS_int : Integrable (fun x : Space3 => ‖(V_H t - V_H t0).1 x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (V_H t - V_H t0).1).aestronglyMeasurable).mp
        (Lp.memLp (V_H t - V_H t0).1)
    have hterm_int : ∀ i : Fin m,
        Integrable (fun x : Space3 =>
          ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
            (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2) ∧
        Integrable (fun x : Space3 =>
          ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2) := by
      intro i
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hst0 : 0 < Real.sqrt t0 := Real.sqrt_pos.mpr ht0_pos
      have hm1 : MemLp (fun x : Space3 =>
          (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
            (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)))) 2 volume :=
        (((scale_memLp2' (inv_pos.mpr hst) c.diff_memLp2).comp_measurePreserving
          (measurePreserving_sub_right volume (cfg.centers i))).const_smul (Real.sqrt t)⁻¹).sub
        (((scale_memLp2' (inv_pos.mpr hst0) c.diff_memLp2).comp_measurePreserving
          (measurePreserving_sub_right volume (cfg.centers i))).const_smul (Real.sqrt t0)⁻¹)
      have hm2 : MemLp (fun x : Space3 =>
          XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)) 2 volume := by
        unfold XMode
        exact (((scale_memLp2' (inv_pos.mpr hst) c.Phi_memLp2).comp_measurePreserving
          (measurePreserving_sub_right volume (cfg.centers i))).const_smul ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ)))).sub
          (((scale_memLp2' (inv_pos.mpr hst0) c.Phi_memLp2).comp_measurePreserving
            (measurePreserving_sub_right volume (cfg.centers i))).const_smul ((b i).1 * t0 ^ (c.lam - (1 / 2 : ℝ))))
      exact ⟨(memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mp hm1,
        (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2⟩
    have hRHS_int : Integrable (fun x : Space3 => 2 * ((m : ℝ) + 1) * ∑ i : Fin m,
        (‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
            c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
          (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
            c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2 +
         ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2)) :=
      (integrable_finsetSum _ fun i _ => (hterm_int i).1.add (hterm_int i).2).const_mul _
    have hle_ae : (fun x : Space3 => ‖(V_H t - V_H t0).1 x‖ ^ 2) ≤ᵐ[volume]
        fun x : Space3 => 2 * ((m : ℝ) + 1) * ∑ i : Fin m,
          (‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
            (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2 +
           ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2) := by
      filter_upwards [hae_sub] with x hx
      rw [hx]
      have hsum_sq : ∀ (g : Fin m → Space3), ‖∑ i : Fin m, g i‖ ^ 2 ≤ ((m : ℝ) + 1) * ∑ i : Fin m, ‖g i‖ ^ 2 := by
        intro g
        have h1 : ‖∑ i : Fin m, g i‖ ≤ ∑ i : Fin m, ‖g i‖ := norm_sum_le _ _
        have h2 := sq_sum_le_card_mul_sum_sq' (s := (Finset.univ : Finset (Fin m))) (f := fun i => ‖g i‖)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hnn : 0 ≤ ∑ i : Fin m, ‖g i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have h1 := hsum_sq (fun i =>
        ((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
            c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
          (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
            c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)))) +
         (XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)))
      have h2 : ∑ i : Fin m, ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
            c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
          (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
            c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)))) +
          (XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i))‖ ^ 2 ≤
          2 * ∑ i : Fin m,
            (‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
            (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2 +
            ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have ht1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le
            ((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
            (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))
            (XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i))) 2
        nlinarith [sq_nonneg (‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
            c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
          (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
            c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)))‖ -
          ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖)]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      nlinarith
    calc ∫ x : Space3, ‖(V_H t - V_H t0).1 x‖ ^ 2
        ≤ ∫ x : Space3, 2 * ((m : ℝ) + 1) * ∑ i : Fin m,
            (‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
                c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
              (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
                c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2 +
             ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2) :=
          integral_mono_ae hLHS_int hRHS_int hle_ae
      _ = 2 * ((m : ℝ) + 1) * ∑ i : Fin m,
            ((∫ x : Space3,
              ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
                  c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
                (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
                  c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2) +
             (∫ x : Space3,
              ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2)) := by
          have hterm_add : ∀ i : Fin m, Integrable (fun x : Space3 =>
              ‖((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
                  c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) -
                (Real.sqrt t0)⁻¹ • (c.U ((Real.sqrt t0)⁻¹ • (x - cfg.centers i)) -
                  c.U0 ((Real.sqrt t0)⁻¹ • (x - cfg.centers i))))‖ ^ 2 +
              ‖XMode c (b i).1 t (x - cfg.centers i) - XMode c (b i).1 t0 (x - cfg.centers i)‖ ^ 2) :=
            fun i => (hterm_int i).1.add (hterm_int i).2
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hterm_add i]
          congr 1; refine Finset.sum_congr rfl fun i _ => integral_add (hterm_int i).1 (hterm_int i).2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_tendsto
  have hlim_norm : Filter.Tendsto (fun t : ℝ => ‖V_H t - V_H t0‖) (nhdsWithin t0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  rcases (Metric.tendsto_nhdsWithin_nhds.mp hlim_norm) ε hε with ⟨δ, hδ, hspec⟩
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hspec ht hdist

lemma multiApproxProfile_V_H_tendsto
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (psiAt : Fin m → EnergySpace)
    (hpsi : ∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
      fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i))
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t) :
    Filter.Tendsto V_H (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ i : Fin m, psiAt i)) := by
  have hdiff_ae : ∀ (i : Fin m) (t : ℝ), 0 < t →
      (fun x : Space3 =>
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x) =ᵐ[volume]
      fun x : Space3 =>
        (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
          c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))) +
        XMode c (b i).1 t (x - cfg.centers i) := by
    intro i t ht
    have hne : ∀ᵐ x : Space3, x - cfg.centers i ≠ 0 :=
      (measurePreserving_sub_right (volume : Measure Space3) (cfg.centers i)).quasiMeasurePreserving.ae
        ae_ne_zero_space3'
    filter_upwards [hpsi i, hne] with x hx hx0
    rw [hx]
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hU0t : c.U0 (x - cfg.centers i) = (Real.sqrt t)⁻¹ • c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) := by
      have h := c.U0_homog_neg_one (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (x - cfg.centers i) hx0
      rw [h, inv_inv, smul_smul, inv_mul_cancel₀ hst.ne', one_smul]
    simp only [approxProfile, localizedField, uStar]
    rw [hU0t, smul_sub (Real.sqrt t)⁻¹ (c.U _) (c.U0 _)]
    abel
  have hmem_i : ∀ (i : Fin m) (t : ℝ), 0 < t →
      MemLp (fun x : Space3 => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
        2 volume := by
    intro i t ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h1 : MemLp (fun x : Space3 =>
        (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
          c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)))) 2 volume :=
      ((scale_memLp2' (inv_pos.mpr hst) c.diff_memLp2).comp_measurePreserving
        (measurePreserving_sub_right volume (cfg.centers i))).const_smul (Real.sqrt t)⁻¹
    have h2 : MemLp (fun x : Space3 => XMode c (b i).1 t (x - cfg.centers i)) 2 volume := by
      unfold XMode
      exact ((scale_memLp2' (inv_pos.mpr hst) c.Phi_memLp2).comp_measurePreserving
        (measurePreserving_sub_right volume (cfg.centers i))).const_smul ((b i).1 * t ^ (c.lam - (1 : ℝ) / 2))
    have hdiff_mem : MemLp (fun x : Space3 =>
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x) 2 volume :=
      (h1.add h2).ae_eq (hdiff_ae i t ht).symm
    exact (hdiff_mem.add (Lp.memLp (psiAt i).1)).ae_eq (Filter.Eventually.of_forall fun x => sub_add_cancel _ _)
  let D0 : ℝ := ∫ y : Space3, ‖c.U y - c.U0 y‖ ^ 2
  let P0 : ℝ := ∫ y : Space3, ‖c.Phi y‖ ^ 2
  have hsq_tendsto : Filter.Tendsto (fun t : ℝ => ‖V_H t - ∑ i : Fin m, psiAt i‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hbound_lim : Filter.Tendsto (fun t : ℝ =>
          ((m : ℝ) + 1) * (m : ℝ) * (2 * Real.sqrt t * D0 + 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => 2 * Real.sqrt t * D0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hsq : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using (hsq.const_mul 2).mul_const D0
        have h2 : Filter.Tendsto (fun t : ℝ => 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hexp : 0 < 2 * c.lam + (1 : ℝ) / 2 := by linarith [c.lam_bounds.1]
          have hrp : Filter.Tendsto (fun t : ℝ => t ^ (2 * c.lam + (1 : ℝ) / 2))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            convert ((Real.continuous_rpow_const hexp.le).tendsto 0).mono_left nhdsWithin_le_nhds
            exact (Real.zero_rpow hexp.ne').symm
          simpa using (hrp.const_mul 2).mul_const P0
        simpa using (h1.add h2).const_mul (((m : ℝ) + 1) * (m : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      -- Bound each `i : Fin m`
      have hi_bd : ∀ i : Fin m,
          ∫ x : Space3,
            ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2 ≤
          2 * Real.sqrt t * D0 + 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 := by
        intro i
        have h1m : MemLp (fun x : Space3 =>
            (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)))) 2 volume :=
          ((scale_memLp2' (inv_pos.mpr hst) c.diff_memLp2).comp_measurePreserving
            (measurePreserving_sub_right volume (cfg.centers i))).const_smul (Real.sqrt t)⁻¹
        have h2m : MemLp (fun x : Space3 => XMode c (b i).1 t (x - cfg.centers i)) 2 volume := by
          unfold XMode
          exact ((scale_memLp2' (inv_pos.mpr hst) c.Phi_memLp2).comp_measurePreserving
            (measurePreserving_sub_right volume (cfg.centers i))).const_smul
            ((b i).1 * t ^ (c.lam - (1 : ℝ) / 2))
        have h1_int : Integrable (fun x : Space3 =>
            ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)))‖ ^ 2) :=
          (memLp_two_iff_integrable_sq_norm h1m.aestronglyMeasurable).mp h1m
        have h2_int : Integrable (fun x : Space3 => ‖XMode c (b i).1 t (x - cfg.centers i)‖ ^ 2) :=
          (memLp_two_iff_integrable_sq_norm h2m.aestronglyMeasurable).mp h2m
        have hLHS_i : Integrable (fun x : Space3 =>
            ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2) := by
          have hm : MemLp (fun x : Space3 =>
              approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x) 2 volume :=
            (hmem_i i t ht_pos).sub (Lp.memLp (psiAt i).1)
          exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
        have hle_i : (fun x : Space3 =>
            ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2) ≤ᵐ[volume]
            fun x => 2 * ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)))‖ ^ 2 +
              2 * ‖XMode c (b i).1 t (x - cfg.centers i)‖ ^ 2 := by
          filter_upwards [hdiff_ae i t ht_pos] with x hx
          rw [hx]
          have htri := pow_le_pow_left₀ (norm_nonneg _)
            (norm_add_le
              ((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
                c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i))))
              (XMode c (b i).1 t (x - cfg.centers i))) 2
          nlinarith [sq_nonneg (‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)))‖ - ‖XMode c (b i).1 t (x - cfg.centers i)‖)]
        have hI1 : ∫ x : Space3,
            ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
              c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)))‖ ^ 2 = Real.sqrt t * D0 := by
          rw [integral_sub_right_eq_self (f := fun y =>
            ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y))‖ ^ 2) (cfg.centers i)]
          have hfn : ∀ y : Space3,
              ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y))‖ ^ 2 =
                ((Real.sqrt t) ^ 2)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • y) - c.U0 ((Real.sqrt t)⁻¹ • y)‖ ^ 2 := fun y => by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le), mul_pow, inv_pow]
          simp_rw [hfn, integral_const_mul,
            space3_smul_integral_eq' (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖c.U y - c.U0 y‖ ^ 2),
            smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
          have hpow : ((Real.sqrt t) ^ 2)⁻¹ * (Real.sqrt t) ^ (3 : ℝ) = Real.sqrt t := by
            rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            field_simp [hst.ne']
          calc ((Real.sqrt t) ^ 2)⁻¹ * ((Real.sqrt t) ^ (3 : ℝ) * D0)
              = (((Real.sqrt t) ^ 2)⁻¹ * (Real.sqrt t) ^ (3 : ℝ)) * D0 := by ring
            _ = Real.sqrt t * D0 := by rw [hpow]
        have hI2 : ∫ x : Space3, ‖XMode c (b i).1 t (x - cfg.centers i)‖ ^ 2 =
            (b i).1 ^ 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 := by
          rw [integral_sub_right_eq_self (f := fun y => ‖XMode c (b i).1 t y‖ ^ 2) (cfg.centers i)]
          have hfn : ∀ y : Space3, ‖XMode c (b i).1 t y‖ ^ 2 =
              ((b i).1 ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2) * ‖c.Phi ((Real.sqrt t)⁻¹ • y)‖ ^ 2 := fun y => by
            unfold XMode; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
          simp_rw [hfn, integral_const_mul,
            space3_smul_integral_eq' (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖c.Phi y‖ ^ 2),
            smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
          have hpow : (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * (Real.sqrt t) ^ (3 : ℝ) =
              t ^ (2 * c.lam + (1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le,
              ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
            congr 1; norm_num; ring
          calc (b i).1 ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * ((Real.sqrt t) ^ (3 : ℝ) * P0)
              = (b i).1 ^ 2 * ((t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * (Real.sqrt t) ^ (3 : ℝ)) * P0 := by ring
            _ = (b i).1 ^ 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 := by rw [hpow]
        have hb2 : (b i).1 ^ 2 ≤ 1 := by have := (b i).2; nlinarith [this.1, this.2]
        have hP0_nn : 0 ≤ P0 := integral_nonneg fun _ => sq_nonneg _
        calc ∫ x : Space3,
              ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2
            ≤ ∫ x : Space3, (2 * ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
                c.U0 ((Real.sqrt t)⁻¹ • (x - cfg.centers i)))‖ ^ 2 +
                2 * ‖XMode c (b i).1 t (x - cfg.centers i)‖ ^ 2) :=
              integral_mono_ae hLHS_i ((h1_int.const_mul 2).add (h2_int.const_mul 2)) hle_i
          _ = 2 * (Real.sqrt t * D0) + 2 * ((b i).1 ^ 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0) := by
              rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
                integral_const_mul, integral_const_mul, hI1, hI2]
          _ ≤ 2 * Real.sqrt t * D0 + 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 := by
              have htpP : 0 ≤ t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 :=
                mul_nonneg (Real.rpow_nonneg ht_pos.le _) hP0_nn
              nlinarith
      -- Sum over `i : Fin m`
      rw [show ‖V_H t - ∑ i : Fin m, psiAt i‖ ^ 2 =
          ∫ x : Space3, ‖(V_H t - ∑ i : Fin m, psiAt i).1 x‖ ^ 2 from
        (l2_norm_sq_eq (V_H t - ∑ i : Fin m, psiAt i).1).symm]
      have hsum_ae : ((∑ i : Fin m, psiAt i : EnergySpace).1 : Space3 → Space3) =ᵐ[volume]
          fun x : Space3 => ∑ i : Fin m, (psiAt i).1 x := by
        have hcoe : (∑ i : Fin m, psiAt i : EnergySpace).1 = ∑ i : Fin m, (psiAt i).1 := by
          simp
        rw [hcoe]
        exact lp_coeFn_finsetSum Finset.univ (fun i => (psiAt i).1)
      have hae_diff : (fun x : Space3 => (V_H t - ∑ i : Fin m, psiAt i).1 x) =ᵐ[volume]
          fun x : Space3 => ∑ i : Fin m,
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x) := by
        filter_upwards [Lp.coeFn_sub (V_H t).1 (∑ i : Fin m, psiAt i).1, hV_ae t ht_pos, hsum_ae] with x h1 h2 h3
        change ((V_H t).1 - (∑ i : Fin m, psiAt i).1) x = _
        rw [h1, Pi.sub_apply, h2, h3]
        unfold multiApproxProfile
        rw [← Finset.sum_sub_distrib]
      have hLHS_int : Integrable (fun x : Space3 => ‖(V_H t - ∑ i : Fin m, psiAt i).1 x‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp (V_H t - ∑ i : Fin m, psiAt i).1).aestronglyMeasurable).mp
          (Lp.memLp (V_H t - ∑ i : Fin m, psiAt i).1)
      have hi_int : ∀ i : Fin m, Integrable (fun x : Space3 =>
          ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2) := fun i => by
        have hm := (hmem_i i t ht_pos).sub (Lp.memLp (psiAt i).1)
        exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hle_tot : (fun x : Space3 => ‖(V_H t - ∑ i : Fin m, psiAt i).1 x‖ ^ 2) ≤ᵐ[volume]
          fun x : Space3 => ((m : ℝ) + 1) * ∑ i : Fin m,
            ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2 := by
        filter_upwards [hae_diff] with x hx
        rw [hx]
        have h1 : ‖∑ i : Fin m,
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x)‖ ≤
            ∑ i : Fin m,
              ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ :=
          norm_sum_le _ _
        have h2 := sq_sum_le_card_mul_sum_sq' (s := (Finset.univ : Finset (Fin m)))
          (f := fun i => ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hnn : 0 ≤ ∑ i : Fin m,
            ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      calc ∫ x : Space3, ‖(V_H t - ∑ i : Fin m, psiAt i).1 x‖ ^ 2
          ≤ ∫ x : Space3, ((m : ℝ) + 1) * ∑ i : Fin m,
              ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2 :=
            integral_mono_ae hLHS_int ((integrable_finsetSum _ fun i _ => hi_int i).const_mul _) hle_tot
        _ = ((m : ℝ) + 1) * ∑ i : Fin m, ∫ x : Space3,
              ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) - (psiAt i).1 x‖ ^ 2 := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ => hi_int i]
        _ ≤ ((m : ℝ) + 1) * ∑ _i : Fin m, (2 * Real.sqrt t * D0 + 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi_bd i) (by positivity)
        _ = ((m : ℝ) + 1) * (m : ℝ) * (2 * Real.sqrt t * D0 + 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  have hnorm : Filter.Tendsto (fun t : ℝ => ‖V_H t - ∑ i : Fin m, psiAt i‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Pointwise bound on each single-center approximate profile and on `multiApproxProfile`:
for `t ∈ (0, 1]` and all `x : Space3`, `‖approxProfile_i(t, x)‖ ≤ C_i / (√t + ‖x - x_i‖)`. -/
lemma multiApproxProfile_pointwise_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) :
    ∃ C_V : ℝ, 0 < C_V ∧
      (∀ i : Fin m, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Space3,
        ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)‖ ≤
          C_V / (Real.sqrt t + ‖x - cfg.centers i‖)) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Space3,
        ‖multiApproxProfile c θ cfg b t x‖ ≤
          C_V * ∑ i : Fin m, (Real.sqrt t + ‖x - cfg.centers i‖)⁻¹) := by
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  rcases Phi_pointwise_bound' c with ⟨CPhi, hCPhi, hPhi_bd⟩
  have hW_all : ∀ i : Fin m, ∃ CW : ℝ, 0 < CW ∧
      ∀ z : Space3, ‖cutoffTail c.U0 (θ.dilate (cfg.radii i)) z‖ ≤ CW / (1 + ‖z‖) :=
    fun i => (cutoffTail_pointwise_and_gradL2 c θ (cfg.radii_pos i)).1
  choose CW hCW_pos hCW_bd using hW_all
  let C_V : ℝ := CU + CPhi + (∑ i : Fin m, CW i) + 1
  have hCV_pos : 0 < C_V := by
    have : 0 ≤ ∑ i : Fin m, CW i := Finset.sum_nonneg fun i _ => (hCW_pos i).le
    dsimp [C_V]; linarith
  have hsingle : ∀ i : Fin m, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Space3,
      ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)‖ ≤
        C_V / (Real.sqrt t + ‖x - cfg.centers i‖) := by
    intro i t ht ht1 x
    let z := x - cfg.centers i
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hst1 : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
    have hden : 0 < Real.sqrt t + ‖z‖ := by positivity
    have hu_bd : ‖uStar c t z‖ ≤ CU / (Real.sqrt t + ‖z‖) := by
      unfold uStar
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
      have h1 := hU_bd ((Real.sqrt t)⁻¹ • z)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)] at h1
      have hfac : (Real.sqrt t)⁻¹ * (CU / (1 + (Real.sqrt t)⁻¹ * ‖z‖)) = CU / (Real.sqrt t + ‖z‖) := by
        have hd1 : 0 < 1 + (Real.sqrt t)⁻¹ * ‖z‖ := by positivity
        field_simp [hst.ne', hd1.ne', hden.ne']
      calc (Real.sqrt t)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • z)‖
          ≤ (Real.sqrt t)⁻¹ * (CU / (1 + (Real.sqrt t)⁻¹ * ‖z‖)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hst.le)
        _ = CU / (Real.sqrt t + ‖z‖) := hfac
    have hX_bd : ‖XMode c (b i).1 t z‖ ≤ CPhi / (Real.sqrt t + ‖z‖) := by
      unfold XMode
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      have hb1 : |(b i).1| ≤ 1 := abs_le.mpr ⟨(b i).2.1, (b i).2.2⟩
      have hlam_pos : 0 < c.lam := by linarith [c.lam_bounds.1]
      have htlam : t ^ c.lam ≤ 1 := Real.rpow_le_one ht.le ht1 hlam_pos.le
      have hpow : t ^ (c.lam - (1 / 2 : ℝ)) = t ^ c.lam * (Real.sqrt t)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; ring_nf
      have hcoeff : |(b i).1| * t ^ (c.lam - (1 / 2 : ℝ)) ≤ (Real.sqrt t)⁻¹ := by
        rw [hpow, ← mul_assoc]
        calc |(b i).1| * t ^ c.lam * (Real.sqrt t)⁻¹ ≤ 1 * 1 * (Real.sqrt t)⁻¹ := by
              gcongr
          _ = (Real.sqrt t)⁻¹ := by ring
      have h1 := hPhi_bd ((Real.sqrt t)⁻¹ • z)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)] at h1
      have hfac : (Real.sqrt t)⁻¹ * (CPhi / (1 + (Real.sqrt t)⁻¹ * ‖z‖)) = CPhi / (Real.sqrt t + ‖z‖) := by
        have hd1 : 0 < 1 + (Real.sqrt t)⁻¹ * ‖z‖ := by positivity
        field_simp [hst.ne', hd1.ne', hden.ne']
      calc |(b i).1| * t ^ (c.lam - (1 / 2 : ℝ)) * ‖c.Phi ((Real.sqrt t)⁻¹ • z)‖
          ≤ (Real.sqrt t)⁻¹ * (CPhi / (1 + (Real.sqrt t)⁻¹ * ‖z‖)) :=
            mul_le_mul hcoeff h1 (norm_nonneg _) (inv_nonneg.mpr hst.le)
        _ = CPhi / (Real.sqrt t + ‖z‖) := hfac
    have hW_bd : ‖cutoffTail c.U0 (θ.dilate (cfg.radii i)) z‖ ≤ CW i / (Real.sqrt t + ‖z‖) := by
      have h1 := hCW_bd i z
      have hle : Real.sqrt t + ‖z‖ ≤ 1 + ‖z‖ := by linarith
      exact le_trans h1 (div_le_div_of_nonneg_left (hCW_pos i).le hden hle)
    have hCW_le : CW i ≤ ∑ j : Fin m, CW j :=
      Finset.single_le_sum (fun j _ => (hCW_pos j).le) (Finset.mem_univ i)
    unfold approxProfile
    calc ‖uStar c t z + XMode c (b i).1 t z - cutoffTail c.U0 (θ.dilate (cfg.radii i)) z‖
        ≤ ‖uStar c t z + XMode c (b i).1 t z‖ + ‖cutoffTail c.U0 (θ.dilate (cfg.radii i)) z‖ :=
          norm_sub_le _ _
      _ ≤ ‖uStar c t z‖ + ‖XMode c (b i).1 t z‖ + ‖cutoffTail c.U0 (θ.dilate (cfg.radii i)) z‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ CU / (Real.sqrt t + ‖z‖) + CPhi / (Real.sqrt t + ‖z‖) + CW i / (Real.sqrt t + ‖z‖) := by
          linarith
      _ = (CU + CPhi + CW i) / (Real.sqrt t + ‖z‖) := by ring
      _ ≤ C_V / (Real.sqrt t + ‖z‖) := by
          gcongr; dsimp [C_V]; linarith
  refine ⟨C_V, hCV_pos, hsingle, fun t ht ht1 x => ?_⟩
  unfold multiApproxProfile
  calc ‖∑ i : Fin m, approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)‖
      ≤ ∑ i : Fin m, ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin m, C_V / (Real.sqrt t + ‖x - cfg.centers i‖) :=
        Finset.sum_le_sum fun i _ => hsingle i t ht ht1 x
    _ = C_V * ∑ i : Fin m, (Real.sqrt t + ‖x - cfg.centers i‖)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _

/-- Classical spatial gradient of `multiApproxProfile c θ cfg b`. -/
noncomputable def multiGradV (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ}
    (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (t : ℝ) (x : Space3) (k : Fin 3) : Space3 :=
  partialDerivVec k (multiApproxProfile c θ cfg b t) x

/-- Space-time `L²((0, 1) × ℝ³)` bound and weak spatial gradient compatibility for `multiGradV`. -/
lemma multiGradV_L2_and_weakGrad
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t) :
    (∀ k : Fin 3, MemLp (fun tx : ℝ × Space3 => multiGradV c θ cfg b tx.1 tx.2 k) 2
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3))) ∧
    (∃ G_V : ℝ, 0 ≤ G_V ∧
      ∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x ≤ G_V) ∧
    (∀ t : ℝ, 0 < t → ∀ k : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ∫ x : Space3, inner ℝ (multiGradV c θ cfg b t x k) (η x) =
        -(∫ x : Space3, inner ℝ ((V_H t).1 x) (partialDerivVec k η x))) := by
  -- Express `partialDerivVec k (approxProfile_i t)` explicitly in terms of `∇U`, `∇Φ`, `∇W_i`.
  have hpd_uStar : ∀ (t : ℝ), 0 < t → ∀ (x : Space3) (k : Fin 3),
      partialDerivVec k (uStar c t) x = t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • x) := by
    intro t ht x k
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    unfold partialDerivVec uStar
    have h1 : HasFDerivAt (fun y : Space3 => c.U ((Real.sqrt t)⁻¹ • y))
        ((fderiv ℝ c.U ((Real.sqrt t)⁻¹ • x)).comp ((Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ Space3)) x :=
      (c.U_smooth.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (Real.sqrt t)⁻¹)
    have h2 : HasFDerivAt (fun y : Space3 => (Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y))
        ((Real.sqrt t)⁻¹ • ((fderiv ℝ c.U ((Real.sqrt t)⁻¹ • x)).comp ((Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ Space3))) x :=
      h1.const_smul (Real.sqrt t)⁻¹
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul]
    rw [← mul_inv, Real.mul_self_sqrt ht.le]
  have hpd_XMode : ∀ (b0 t : ℝ), 0 < t → ∀ (x : Space3) (k : Fin 3),
      partialDerivVec k (XMode c b0 t) x =
        (b0 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • x) := by
    intro b0 t ht x k
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    unfold partialDerivVec XMode
    have h1 : HasFDerivAt (fun y : Space3 => c.Phi ((Real.sqrt t)⁻¹ • y))
        ((fderiv ℝ c.Phi ((Real.sqrt t)⁻¹ • x)).comp ((Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ Space3)) x :=
      (c.Phi_smooth.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (Real.sqrt t)⁻¹)
    have h2 := h1.const_smul (b0 * t ^ (c.lam - (1 / 2 : ℝ)))
    change fderiv ℝ ((b0 * t ^ (c.lam - (1 / 2 : ℝ))) • fun y : Space3 => c.Phi ((Real.sqrt t)⁻¹ • y)) x (basis3 k) = _
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, mul_assoc, ← Real.rpow_add ht]
    congr 2; ring
  have hpd_multi : ∀ (t : ℝ), 0 < t → ∀ (x : Space3) (k : Fin 3),
      multiGradV c θ cfg b t x k = ∑ i : Fin m,
        (t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) +
         ((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
         partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)) := by
    intro t ht x k
    unfold multiGradV multiApproxProfile partialDerivVec
    have hdiff_i : ∀ i : Fin m,
        DifferentiableAt ℝ (fun y : Space3 =>
          approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i)) x := fun i =>
      ((approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht).1.comp
        (contDiff_id.sub contDiff_const)).differentiable (by simp) x
    have hsum_fd : HasFDerivAt (fun y : Space3 => ∑ i : Fin m,
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i))
        (∑ i : Fin m, fderiv ℝ (fun y : Space3 =>
          approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i)) x) x :=
      HasFDerivAt.fun_sum fun i _ => (hdiff_i i).hasFDerivAt
    rw [hsum_fd.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hshift : fderiv ℝ (fun y : Space3 =>
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i)) x =
        fderiv ℝ (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t) (x - cfg.centers i) := by
      have h1 : (fun y : Space3 => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i)) =
          fun y => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y + (-cfg.centers i)) := by
        ext y; simp [sub_eq_add_neg]
      rw [h1]
      simpa [sub_eq_add_neg] using
        fderiv_comp_add_right (𝕜 := ℝ) (x := x)
          (f := approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t) (-cfg.centers i)
    rw [hshift]
    have hu_sm : ContDiff ℝ ∞ (uStar c t) := by
      unfold uStar; exact (c.U_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul _
    have hX_sm : ContDiff ℝ ∞ (XMode c (b i).1 t) := by
      unfold XMode; exact (c.Phi_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul _
    have hW_sm : ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate (cfg.radii i))) :=
      cutoffTail_contDiff' c θ (cfg.radii_pos i)
    unfold approxProfile
    rw [fderiv_fun_sub ((hu_sm.add hX_sm).differentiable (by simp) _) (hW_sm.differentiable (by simp) _),
      fderiv_fun_add (hu_sm.differentiable (by simp) _) (hX_sm.differentiable (by simp) _)]
    simp only [sub_apply, add_apply]
    have hu_eq := hpd_uStar t ht (x - cfg.centers i) k
    have hX_eq := hpd_XMode (b i).1 t ht (x - cfg.centers i) k
    unfold partialDerivVec at hu_eq hX_eq
    rw [hu_eq, hX_eq]
  -- Joint continuity of `multiGradV` on `(0, 1) × ℝ³` gives joint `AEStronglyMeasurable`.
  have hmeas_grad : ∀ k : Fin 3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => multiGradV c θ cfg b tx.1 tx.2 k)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) := by
    intro k
    let g_explicit : ℝ × Space3 → Space3 := fun tx => ∑ i : Fin m,
      (tx.1⁻¹ • partialDerivVec k c.U ((Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers i)) +
       ((b i).1 * tx.1 ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers i)) -
       partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (tx.2 - cfg.centers i))
    have hcont_g : ContinuousOn g_explicit (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Space3)) := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      have hc_invt : ContinuousOn (fun tx : ℝ × Space3 => tx.1⁻¹) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
        continuousOn_fst.inv₀ fun tx htx => htx.1.1.ne'
      have hc_arg : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers i))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
        ((Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀
          fun tx htx => (Real.sqrt_pos.mpr htx.1.1).ne').smul (continuousOn_snd.sub continuousOn_const)
      have hc_dU : Continuous (partialDerivVec k c.U) :=
        (ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp (c.U_smooth.continuous_fderiv (by simp))
      have hc_dPhi : Continuous (partialDerivVec k c.Phi) :=
        (ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp (c.Phi_smooth.continuous_fderiv (by simp))
      have hc_dW : Continuous (partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i)))) :=
        (ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp
          ((cutoffTail_contDiff' c θ (cfg.radii_pos i)).continuous_fderiv (by simp))
      have hc_pow : ContinuousOn (fun tx : ℝ × Space3 => (b i).1 * tx.1 ^ (c.lam - 1))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_fst fun tx htx => Or.inl htx.1.1.ne')
      exact ((hc_invt.smul (hc_dU.continuousOn.comp hc_arg (fun _ _ => Set.mem_univ _))).add
        (hc_pow.smul (hc_dPhi.continuousOn.comp hc_arg (fun _ _ => Set.mem_univ _)))).sub
        (hc_dW.continuousOn.comp (continuousOn_snd.sub continuousOn_const) (fun _ _ => Set.mem_univ _))
    have hmeas_g : AEStronglyMeasurable g_explicit
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) := by
      have h1 : AEStronglyMeasurable g_explicit
          (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)) :=
        hcont_g.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
      rwa [← Measure.restrict_prod_eq_prod_univ] at h1
    refine hmeas_g.congr ?_
    have hae_set : ∀ᵐ tx ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)),
        tx.1 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
      exact htx.1
    filter_upwards [hae_set] with tx htx
    exact (hpd_multi tx.1 htx.1 tx.2 k).symm
  -- Spatial `L²` bound at each `t ∈ (0, 1)`
  let GU : ℝ := ∫ y : Space3, ∑ k : Fin 3, ‖partialDerivVec k c.U y‖ ^ 2
  let GPhi : ℝ := ∫ y : Space3, ∑ k : Fin 3, ‖partialDerivVec k c.Phi y‖ ^ 2
  let GW : ℝ := ∑ i : Fin m, ∑ k : Fin 3,
    ∫ y : Space3, ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) y‖ ^ 2
  have hGU_nn : 0 ≤ GU := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGPhi_nn : 0 ≤ GPhi := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGW_nn : 0 ≤ GW := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hgradU_k : ∀ k : Fin 3, Integrable (fun y : Space3 => ‖partialDerivVec k c.U y‖ ^ 2) := fun k => by
    have hc : Continuous (fun y : Space3 => ‖partialDerivVec k c.U y‖ ^ 2) :=
      ((ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp
        (c.U_smooth.continuous_fderiv (by simp))).norm.pow 2
    refine c.gradU_L2.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j : Fin 3 => ‖partialDerivVec j c.U y‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have hgradPhi_k : ∀ k : Fin 3, Integrable (fun y : Space3 => ‖partialDerivVec k c.Phi y‖ ^ 2) := fun k => by
    have hc : Continuous (fun y : Space3 => ‖partialDerivVec k c.Phi y‖ ^ 2) :=
      ((ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp
        (c.Phi_smooth.continuous_fderiv (by simp))).norm.pow 2
    refine c.gradPhi_L2.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j : Fin 3 => ‖partialDerivVec j c.Phi y‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have hslice_bd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun x : Space3 => gradNormSq (multiGradV c θ cfg b) t x) ∧
      ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x ≤
        3 * ((m : ℝ) + 1) * ((m : ℝ) * t ^ (-(1 : ℝ) / 2) * GU +
          (m : ℝ) * t ^ (2 * c.lam - (1 : ℝ) / 2) * GPhi + GW) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have h_pt : ∀ (x : Space3) (k : Fin 3),
        ‖multiGradV c θ cfg b t x k‖ ^ 2 ≤
          3 * ((m : ℝ) + 1) * ∑ i : Fin m,
            (t ^ (-(2 : ℝ)) * ‖partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
             t ^ (2 * c.lam - 2) * ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
             ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ ^ 2) := by
      intro x k
      rw [hpd_multi t ht_pos x k]
      have h1 := norm_sum_le Finset.univ fun i : Fin m =>
        t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) +
        ((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
        partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)
      have h2 := sq_sum_le_card_mul_sum_sq' Finset.univ fun i : Fin m =>
        ‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) +
         ((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
         partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      have h3 : ∀ i : Fin m,
          ‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) +
           ((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
           partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ ^ 2 ≤
          3 * (t ^ (-(2 : ℝ)) * ‖partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
               t ^ (2 * c.lam - 2) * ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
               ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ ^ 2) := by
        intro i
        have htri : ‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) +
            ((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
            partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ ≤
            ‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ +
            ‖((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ +
            ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ := by
          calc _ ≤ ‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) +
                ((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ +
                ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ := norm_sub_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have ha : ‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 =
            t ^ (-(2 : ℝ)) * ‖partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow,
            Real.rpow_neg ht_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        have hb : ‖((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 ≤
            t ^ (2 * c.lam - 2) * ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
          have hb2 : (b i).1 ^ 2 ≤ 1 := by have := (b i).2; nlinarith [this.1, this.2]
          have hpow : (t ^ (c.lam - 1)) ^ 2 = t ^ (2 * c.lam - 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; congr 1; ring
          rw [hpow]
          have hnn : 0 ≤ t ^ (2 * c.lam - 2) * ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 :=
            mul_nonneg (Real.rpow_nonneg ht_pos.le _) (sq_nonneg _)
          nlinarith
        nlinarith [sq_nonneg (‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ -
            ‖((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖),
          sq_nonneg (‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ -
            ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖),
          sq_nonneg (‖((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ -
            ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖)]
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => h3 i
      rw [← Finset.mul_sum] at hsum_le
      have hnn_sum : 0 ≤ ∑ i : Fin m,
          ‖t⁻¹ • partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) +
           ((b i).1 * t ^ (c.lam - 1)) • partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i)) -
           partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      nlinarith
    -- Integrability and integral computation of the dominating sum
    have hdom_k : ∀ k : Fin 3, ∀ i : Fin m,
        Integrable (fun x : Space3 =>
          t ^ (-(2 : ℝ)) * ‖partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
          t ^ (2 * c.lam - 2) * ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
          ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ ^ 2) := fun k i =>
      ((((hgradU_k k).comp_smul (inv_ne_zero hst.ne')).comp_sub_right (cfg.centers i)).const_mul _ |>.add
       ((((hgradPhi_k k).comp_smul (inv_ne_zero hst.ne')).comp_sub_right (cfg.centers i)).const_mul _)).add
       (((cutoffTail_pointwise_and_gradL2 c θ (cfg.radii_pos i)).2 k).comp_sub_right (cfg.centers i))
    have hcont_gk : ∀ k : Fin 3, Continuous (fun x : Space3 => ‖multiGradV c θ cfg b t x k‖ ^ 2) := fun k => by
      have hV_sm : ContDiff ℝ ∞ (multiApproxProfile c θ cfg b t) := by
        unfold multiApproxProfile
        exact ContDiff.sum fun i _ =>
          (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht_pos).1.comp (contDiff_id.sub contDiff_const)
      exact (((ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp
        (hV_sm.continuous_fderiv (by simp))).norm).pow 2
    have hint_k : ∀ k : Fin 3, Integrable (fun x : Space3 => ‖multiGradV c θ cfg b t x k‖ ^ 2) := fun k =>
      ((integrable_finsetSum _ fun i _ => hdom_k k i).const_mul (3 * ((m : ℝ) + 1))).mono'
        (hcont_gk k).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_pt x k)
    have hint_tot : Integrable (fun x : Space3 => gradNormSq (multiGradV c θ cfg b) t x) :=
      integrable_finsetSum _ fun k _ => hint_k k
    refine ⟨hint_tot, ?_⟩
    have hU_int_t : ∀ i : Fin m, ∀ k : Fin 3,
        ∫ x : Space3, t ^ (-(2 : ℝ)) * ‖partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 =
          t ^ (-(1 : ℝ) / 2) * ∫ y : Space3, ‖partialDerivVec k c.U y‖ ^ 2 := by
      intro i k
      rw [integral_const_mul,
        integral_sub_right_eq_self (f := fun y => ‖partialDerivVec k c.U ((Real.sqrt t)⁻¹ • y)‖ ^ 2) (cfg.centers i),
        space3_smul_integral_eq' (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖partialDerivVec k c.U y‖ ^ 2),
        smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv, ← mul_assoc]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]; congr 1; norm_num
    have hPhi_int_t : ∀ i : Fin m, ∀ k : Fin 3,
        ∫ x : Space3, t ^ (2 * c.lam - 2) * ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 =
          t ^ (2 * c.lam - (1 : ℝ) / 2) * ∫ y : Space3, ‖partialDerivVec k c.Phi y‖ ^ 2 := by
      intro i k
      rw [integral_const_mul,
        integral_sub_right_eq_self (f := fun y => ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • y)‖ ^ 2) (cfg.centers i),
        space3_smul_integral_eq' (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖partialDerivVec k c.Phi y‖ ^ 2),
        smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv, ← mul_assoc]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]; congr 1; ring
    have hW_int_t : ∀ i : Fin m, ∀ k : Fin 3,
        ∫ x : Space3, ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ ^ 2 =
          ∫ y : Space3, ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) y‖ ^ 2 := fun i k =>
      integral_sub_right_eq_self (f := fun y =>
        ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) y‖ ^ 2) (cfg.centers i)
    have hsum_k : ∀ k : Fin 3,
        ∫ x : Space3, ‖multiGradV c θ cfg b t x k‖ ^ 2 ≤
          3 * ((m : ℝ) + 1) * ∑ i : Fin m,
            (t ^ (-(1 : ℝ) / 2) * (∫ y : Space3, ‖partialDerivVec k c.U y‖ ^ 2) +
             t ^ (2 * c.lam - (1 : ℝ) / 2) * (∫ y : Space3, ‖partialDerivVec k c.Phi y‖ ^ 2) +
             ∫ y : Space3, ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) y‖ ^ 2) := by
      intro k
      calc ∫ x : Space3, ‖multiGradV c θ cfg b t x k‖ ^ 2
          ≤ ∫ x : Space3, 3 * ((m : ℝ) + 1) * ∑ i : Fin m,
              (t ^ (-(2 : ℝ)) * ‖partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
               t ^ (2 * c.lam - 2) * ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
               ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) (x - cfg.centers i)‖ ^ 2) :=
            integral_mono (hint_k k) ((integrable_finsetSum _ fun i _ => hdom_k k i).const_mul _) (fun x => h_pt x k)
        _ = 3 * ((m : ℝ) + 1) * ∑ i : Fin m,
              (t ^ (-(1 : ℝ) / 2) * (∫ y : Space3, ‖partialDerivVec k c.U y‖ ^ 2) +
               t ^ (2 * c.lam - (1 : ℝ) / 2) * (∫ y : Space3, ‖partialDerivVec k c.Phi y‖ ^ 2) +
               ∫ y : Space3, ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) y‖ ^ 2) := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ => hdom_k k i]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            have hA := (((hgradU_k k).comp_smul (inv_ne_zero hst.ne')).comp_sub_right (cfg.centers i)).const_mul (t ^ (-(2 : ℝ)))
            have hB := (((hgradPhi_k k).comp_smul (inv_ne_zero hst.ne')).comp_sub_right (cfg.centers i)).const_mul (t ^ (2 * c.lam - 2))
            have hC := ((cutoffTail_pointwise_and_gradL2 c θ (cfg.radii_pos i)).2 k).comp_sub_right (cfg.centers i)
            have hAB : Integrable (fun x : Space3 =>
                t ^ (-(2 : ℝ)) * ‖partialDerivVec k c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2 +
                t ^ (2 * c.lam - 2) * ‖partialDerivVec k c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖ ^ 2) :=
              hA.add hB
            rw [integral_add hAB hC, integral_add hA hB, hU_int_t i k, hPhi_int_t i k, hW_int_t i k]
    unfold gradNormSq
    rw [integral_finsetSum _ fun k _ => hint_k k]
    calc ∑ k : Fin 3, ∫ x : Space3, ‖multiGradV c θ cfg b t x k‖ ^ 2
        ≤ ∑ k : Fin 3, 3 * ((m : ℝ) + 1) * ∑ i : Fin m,
            (t ^ (-(1 : ℝ) / 2) * (∫ y : Space3, ‖partialDerivVec k c.U y‖ ^ 2) +
             t ^ (2 * c.lam - (1 : ℝ) / 2) * (∫ y : Space3, ‖partialDerivVec k c.Phi y‖ ^ 2) +
             ∫ y : Space3, ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) y‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => hsum_k k
      _ = 3 * ((m : ℝ) + 1) * ((m : ℝ) * t ^ (-(1 : ℝ) / 2) * GU +
            (m : ℝ) * t ^ (2 * c.lam - (1 : ℝ) / 2) * GPhi + GW) := by
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_add_distrib]
          have h1 : ∑ k : Fin 3, ∑ _i : Fin m,
              t ^ (-(1 : ℝ) / 2) * ∫ y : Space3, ‖partialDerivVec k c.U y‖ ^ 2 =
              (m : ℝ) * t ^ (-(1 : ℝ) / 2) * GU := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            dsimp [GU]; rw [integral_finsetSum _ fun k _ => hgradU_k k]; ring
          have h2 : ∑ k : Fin 3, ∑ _i : Fin m,
              t ^ (2 * c.lam - (1 : ℝ) / 2) * ∫ y : Space3, ‖partialDerivVec k c.Phi y‖ ^ 2 =
              (m : ℝ) * t ^ (2 * c.lam - (1 : ℝ) / 2) * GPhi := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            dsimp [GPhi]; rw [integral_finsetSum _ fun k _ => hgradPhi_k k]; ring
          have h3 : ∑ k : Fin 3, ∑ i : Fin m,
              ∫ y : Space3, ‖partialDerivVec k (cutoffTail c.U0 (θ.dilate (cfg.radii i))) y‖ ^ 2 = GW := by
            rw [Finset.sum_comm]
          rw [h1, h2, h3]
  -- Time integrability on `(0, 1)` of `t^(-1/2)` and `t^(2λ - 1/2)`
  have ht_int1 : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num) (a := 0) (b := 1)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h
  have ht_int2 : IntegrableOn (fun t : ℝ => t ^ (2 * c.lam - (1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (r := 2 * c.lam - (1 : ℝ) / 2)
      (by linarith [c.lam_bounds.1]) (a := 0) (b := 1)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h
  let timeBound : ℝ → ℝ := fun t =>
    3 * ((m : ℝ) + 1) * ((m : ℝ) * t ^ (-(1 : ℝ) / 2) * GU +
      (m : ℝ) * t ^ (2 * c.lam - (1 : ℝ) / 2) * GPhi + GW)
  have htimeBound_int : IntegrableOn timeBound (Set.Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun t : ℝ => (m : ℝ) * t ^ (-(1 : ℝ) / 2) * GU) (Set.Ioo (0 : ℝ) 1) :=
      (ht_int1.const_mul (m : ℝ)).mul_const GU
    have h2 : IntegrableOn (fun t : ℝ => (m : ℝ) * t ^ (2 * c.lam - (1 : ℝ) / 2) * GPhi) (Set.Ioo (0 : ℝ) 1) :=
      (ht_int2.const_mul (m : ℝ)).mul_const GPhi
    have h3 : IntegrableOn (fun _ : ℝ => GW) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    exact ((h1.add h2).add h3).const_mul _
  -- Deduce `MemLp 2` for each `k` and space-time bound `G_V`.
  have hmem_k : ∀ k : Fin 3, MemLp (fun tx : ℝ × Space3 => multiGradV c θ cfg b tx.1 tx.2 k) 2
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) := by
    intro k
    refine (memLp_two_iff_integrable_sq_norm (hmeas_grad k)).mpr ?_
    have hmeas_sq : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖multiGradV c θ cfg b tx.1 tx.2 k‖ ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) :=
      (hmeas_grad k).norm.pow 2
    rw [integrable_prod_iff hmeas_sq]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htot := (hslice_bd t ht).1
      have hV_sm : ContDiff ℝ ∞ (multiApproxProfile c θ cfg b t) := by
        unfold multiApproxProfile
        exact ContDiff.sum fun i _ =>
          (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht.1).1.comp (contDiff_id.sub contDiff_const)
      have hc : Continuous (fun x : Space3 => ‖multiGradV c θ cfg b t x k‖ ^ 2) :=
        (((ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp
          (hV_sm.continuous_fderiv (by simp))).norm).pow 2
      refine htot.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (f := fun j : Fin 3 => ‖multiGradV c θ cfg b t x j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    · refine htimeBound_int.mono' ((hmeas_grad k).norm.pow 2).norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnorm_eq : (fun x : Space3 => ‖‖multiGradV c θ cfg b t x k‖ ^ 2‖) =
          fun x => ‖multiGradV c θ cfg b t x k‖ ^ 2 := by
        ext x; exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hnorm_eq]
      have hle_tot : ∫ x : Space3, ‖multiGradV c θ cfg b t x k‖ ^ 2 ≤
          ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x := by
        have hV_sm : ContDiff ℝ ∞ (multiApproxProfile c θ cfg b t) := by
          unfold multiApproxProfile
          exact ContDiff.sum fun i _ =>
            (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht.1).1.comp (contDiff_id.sub contDiff_const)
        have hint_k : Integrable (fun x : Space3 => ‖multiGradV c θ cfg b t x k‖ ^ 2) :=
          (hslice_bd t ht).1.mono'
            ((((ContinuousLinearMap.apply ℝ Space3 (basis3 k)).continuous.comp
              (hV_sm.continuous_fderiv (by simp))).norm).pow 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact Finset.single_le_sum (f := fun j : Fin 3 => ‖multiGradV c θ cfg b t x j‖ ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ k))
        exact integral_mono hint_k (hslice_bd t ht).1 fun x =>
          Finset.single_le_sum (f := fun j : Fin 3 => ‖multiGradV c θ cfg b t x j‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      exact le_trans hle_tot (hslice_bd t ht).2
  refine ⟨hmem_k, ⟨∫ t in Set.Ioo (0 : ℝ) 1, timeBound t,
    setIntegral_nonneg measurableSet_Ioo fun t ht => le_trans
      (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hslice_bd t ht).2, ?_⟩, ?_⟩
  · have hmeas_tot : AEStronglyMeasurable (fun t : ℝ => ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ => (hmeas_grad k).norm.pow 2).integral_prod_right'
    have hint_lhs : IntegrableOn (fun t : ℝ => ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x)
        (Set.Ioo (0 : ℝ) 1) := by
      refine htimeBound_int.mono' hmeas_tot ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnn : 0 ≤ ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      exact (hslice_bd t ht).2
    exact setIntegral_mono_on hint_lhs htimeBound_int measurableSet_Ioo fun t ht => (hslice_bd t ht).2
  · -- Weak spatial gradient compatibility at every `t > 0` via componentwise IBP.
    intro t ht k η hη
    have hV_sm : ContDiff ℝ ∞ (multiApproxProfile c θ cfg b t) := by
      unfold multiApproxProfile
      exact ContDiff.sum fun i _ =>
        (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht).1.comp (contDiff_id.sub contDiff_const)
    have hcongr_R : ∫ x : Space3, inner ℝ ((V_H t).1 x) (partialDerivVec k η x) =
        ∫ x : Space3, inner ℝ (multiApproxProfile c θ cfg b t x) (partialDerivVec k η x) := by
      refine integral_congr_ae ?_
      filter_upwards [hV_ae t ht] with x hx; rw [hx]
    rw [hcongr_R]
    have hpd_comp : ∀ (f : Space3 → Space3), ContDiff ℝ ∞ f → ∀ (x : Space3) (j : Fin 3),
        (partialDerivVec k f x) j = partialDerivScalar k (fun y => f y j) x := fun f hf x j => by
      unfold partialDerivVec partialDerivScalar
      have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
        (hf.differentiable (by simp) x).hasFDerivAt)
      have heq : (fun y : Space3 => f y j) = (EuclideanSpace.proj (𝕜 := ℝ) j) ∘ f := rfl
      rw [heq, hcomp.fderiv]; rfl
    have hinnerL : ∀ x : Space3, inner ℝ (multiGradV c θ cfg b t x k) (η x) =
        ∑ j : Fin 3, partialDerivScalar k (fun y => multiApproxProfile c θ cfg b t y j) x * η x j := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, multiGradV]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpd_comp _ hV_sm x j, mul_comm]
    have hinnerR : ∀ x : Space3, inner ℝ (multiApproxProfile c θ cfg b t x) (partialDerivVec k η x) =
        ∑ j : Fin 3, multiApproxProfile c θ cfg b t x j * partialDerivScalar k (fun y => η y j) x := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpd_comp _ hη.1 x j, mul_comm]
    simp_rw [hinnerL, hinnerR]
    have hηj : ∀ j : Fin 3, IsSmoothCompactScalar (fun y : Space3 => η y j) := fun j =>
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hη.1,
        HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx =>
          subset_tsupport η fun h0 => hx (by dsimp only; rw [h0]; rfl)⟩
    have hintL : ∀ j : Fin 3, Integrable (fun x : Space3 =>
        partialDerivScalar k (fun y => multiApproxProfile c θ cfg b t y j) x * η x j) := fun j =>
      (((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hV_sm).continuous_fderiv (by simp))).mul
        (hηj j).1.continuous).integrable_of_hasCompactSupport (hηj j).2.mul_left
    have hintR : ∀ j : Fin 3, Integrable (fun x : Space3 =>
        multiApproxProfile c θ cfg b t x j * partialDerivScalar k (fun y => η y j) x) := fun j => by
      have hpd_s : HasCompactSupport (fun x : Space3 => partialDerivScalar k (fun y => η y j) x) := by
        refine HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => ?_
        by_contra hnot
        have heq : (fun y : Space3 => η y j) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
          rw [image_eq_zero_of_notMem_tsupport hy]; rfl
        apply hx; simp [partialDerivScalar, heq.fderiv_eq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hV_sm.continuous).mul
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
          ((hηj j).1.continuous_fderiv (by simp)))).integrable_of_hasCompactSupport hpd_s.mul_left
    rw [integral_finsetSum _ fun j _ => hintL j, integral_finsetSum _ fun j _ => hintR j,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hVj : ContDiff ℝ ∞ (fun y : Space3 => multiApproxProfile c θ cfg b t y j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hV_sm
    exact integral_partialDerivScalar_mul_eq_neg_C1 (hVj.differentiable (by simp))
      (hVj.continuous_fderiv (by simp)) (hηj j) k

lemma outerProd_sq_le (u v : Space3) (p q : Fin 3) :
    (outerProd u v p q) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold outerProd; rw [mul_pow]
  have h1 : (u p) ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le u p) 2
  have h2 : (v q) ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v q) 2
  exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)

/-- Uniform spatial `L²` bound for a single-center translated `defectTensor`. -/
private lemma single_defectTensor_L2_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (i : Fin m) :
    ∃ CD_i : ℝ, 0 < CD_i ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p q : Fin 3,
        Integrable (fun x : Space3 =>
          (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2) ∧
        ∫ x : Space3, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 ≤ CD_i := by
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  have houter_sq := outerProd_sq_le
  let W := cutoffTail c.U0 (θ.dilate (cfg.radii i))
  have hW_sm : ContDiff ℝ ∞ W := cutoffTail_contDiff' c θ (cfg.radii_pos i)
  rcases (cutoffTail_pointwise_and_gradL2 c θ (cfg.radii_pos i)) with ⟨⟨CW, hCW, hW_bd⟩, hgradW_int⟩
  let dom_uW : Space3 → ℝ := fun y =>
    if ‖y‖ < 1 then CU ^ 2 * CW ^ 2 * (‖y‖ ^ 2)⁻¹ else CU ^ 2 * CW ^ 2 * (‖y‖ ^ 4)⁻¹
  have hdom_uW_int : Integrable dom_uW := by
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) 1 ∪ (Metric.ball (0 : Space3) 1)ᶜ := by
      ext y; simp
    rw [hunion, integrableOn_union]
    have h1 : IntegrableOn (fun y : Space3 => CU ^ 2 * CW ^ 2 * (‖y‖ ^ 2)⁻¹) (Metric.ball (0 : Space3) 1) :=
      (integrableOn_inv_norm_sq_ball zero_lt_one).const_mul _
    have h2 : IntegrableOn (fun y : Space3 => CU ^ 2 * CW ^ 2 * (‖y‖ ^ 4)⁻¹) (Metric.ball (0 : Space3) 1)ᶜ :=
      (integrableOn_inv_norm_pow4_compl_ball zero_lt_one).const_mul _
    exact ⟨h1.congr_fun (fun y hy => by
        have hlt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        simp [dom_uW, hlt]) measurableSet_ball,
      h2.congr_fun (fun y hy => by
        have hge : ¬ ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        simp [dom_uW, hge]) measurableSet_ball.compl⟩
  have hW4_int : Integrable (fun y : Space3 => ‖W y‖ ^ 4) := by
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) 1 ∪ (Metric.ball (0 : Space3) 1)ᶜ := by
      ext y; simp
    rw [hunion, integrableOn_union]
    refine ⟨((hW_sm.continuous.norm.pow 4).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall, ?_⟩
    refine ((integrableOn_inv_norm_pow4_compl_ball zero_lt_one).const_mul (CW ^ 4)).mono'
      (hW_sm.continuous.norm.pow 4).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    have hge : 1 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy
    have hny : 0 < ‖y‖ := by linarith
    have h1 : ‖W y‖ ≤ CW * ‖y‖⁻¹ := by
      have := hW_bd y
      have hden : ‖y‖ ≤ 1 + ‖y‖ := by linarith
      exact le_trans this (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hCW.le hny hden)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 4
    rwa [mul_pow, inv_pow] at h4
  have hPhi4_int : Integrable (fun y : Space3 => ‖c.Phi y‖ ^ 4) := by
    have h := (integrable_norm_rpow_iff c.Phi_memLp4.aestronglyMeasurable (by norm_num) (by norm_num)).mpr c.Phi_memLp4
    simpa using h
  have hPhi2_int : Integrable (fun y : Space3 => ‖c.Phi y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm c.Phi_memLp2.aestronglyMeasurable).mp c.Phi_memLp2
  let B_gW : ℝ := ∑ q : Fin 3, ∫ y : Space3, ‖partialDerivVec q W y‖ ^ 2
  let CD_i : ℝ := 5 * B_gW + 5 * (∫ y : Space3, ‖c.Phi y‖ ^ 4) +
    20 * (∫ y : Space3, dom_uW y) + 20 * CW ^ 2 * (∫ y : Space3, ‖c.Phi y‖ ^ 2) +
    5 * (∫ y : Space3, ‖W y‖ ^ 4) + 1
  have hCD_i_pos : 0 < CD_i := by
    have h1 : 0 ≤ B_gW := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∫ y : Space3, ‖c.Phi y‖ ^ 4 := integral_nonneg fun _ => by positivity
    have h3 : 0 ≤ ∫ y : Space3, dom_uW y := integral_nonneg fun y => by
      dsimp [dom_uW]; split_ifs <;> positivity
    have h4 : 0 ≤ ∫ y : Space3, ‖c.Phi y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h5 : 0 ≤ ∫ y : Space3, ‖W y‖ ^ 4 := integral_nonneg fun _ => by positivity
    dsimp [CD_i]; positivity
  refine ⟨CD_i, hCD_i_pos, fun t ht ht1 p q => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hcont_D : Continuous (fun y : Space3 => defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t y p q) := by
    unfold defectTensor outerProd
    have hu_c : Continuous (uStar c t) := by
      unfold uStar
      exact (c.U_smooth.continuous.comp (by fun_prop : Continuous fun x : Space3 => (Real.sqrt t)⁻¹ • x)).const_smul
        (Real.sqrt t)⁻¹
    have hX_c : Continuous (XMode c (b i).1 t) := by
      unfold XMode
      exact (c.Phi_smooth.continuous.comp (by fun_prop : Continuous fun x : Space3 => (Real.sqrt t)⁻¹ • x)).const_smul
        ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ)))
    have hdW_c : Continuous (fun y : Space3 => partialDerivScalar q (fun z => W z p) y) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 q)).continuous.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hW_sm).continuous_fderiv (by simp))
    have hpi : ∀ (f : Space3 → Space3) (j : Fin 3), Continuous f → Continuous (fun y => f y j) :=
      fun f j hf => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hf
    exact (((hdW_c.add ((hpi _ p hX_c).mul (hpi _ q hX_c))).sub
      ((hpi _ p (hu_c.add hX_c)).mul (hpi _ q hW_sm.continuous))).sub
      ((hpi _ p hW_sm.continuous).mul (hpi _ q (hu_c.add hX_c)))).add
      ((hpi _ p hW_sm.continuous).mul (hpi _ q hW_sm.continuous))
  -- Pointwise domination on `y ∈ Space3 \ {0}`
  have hX4_int_t : Integrable (fun y : Space3 => ‖XMode c (b i).1 t y‖ ^ 4) := by
    have hfn : (fun y : Space3 => ‖XMode c (b i).1 t y‖ ^ 4) =
        fun y => ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ))) ^ 4 * ‖c.Phi ((Real.sqrt t)⁻¹ • y)‖ ^ 4 := by
      ext y; unfold XMode; rw [norm_smul, Real.norm_eq_abs, mul_pow, pow_abs, abs_of_nonneg (by positivity)]
    rw [hfn]
    exact (hPhi4_int.comp_smul (inv_ne_zero hst.ne')).const_mul _
  have hX2_int_t : Integrable (fun y : Space3 => ‖XMode c (b i).1 t y‖ ^ 2) := by
    have hfn : (fun y : Space3 => ‖XMode c (b i).1 t y‖ ^ 2) =
        fun y => ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 * ‖c.Phi ((Real.sqrt t)⁻¹ • y)‖ ^ 2 := by
      ext y; unfold XMode; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hfn]
    exact (hPhi2_int.comp_smul (inv_ne_zero hst.ne')).const_mul _
  have huW_pt : ∀ y : Space3, y ≠ 0 → ‖uStar c t y‖ ^ 2 * ‖W y‖ ^ 2 ≤ dom_uW y := by
    intro y hy0
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hu1 : ‖uStar c t y‖ ≤ CU * ‖y‖⁻¹ := by
      unfold uStar; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
      have h1 := hU_bd ((Real.sqrt t)⁻¹ • y)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)] at h1
      have hden : (Real.sqrt t)⁻¹ * ‖y‖ ≤ 1 + (Real.sqrt t)⁻¹ * ‖y‖ := by linarith
      have h2 : CU / (1 + (Real.sqrt t)⁻¹ * ‖y‖) ≤ CU / ((Real.sqrt t)⁻¹ * ‖y‖) :=
        div_le_div_of_nonneg_left hCU.le (by positivity) hden
      have h3 : (Real.sqrt t)⁻¹ * (CU / ((Real.sqrt t)⁻¹ * ‖y‖)) = CU * ‖y‖⁻¹ := by
        field_simp [hst.ne', hny.ne']
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h2) (inv_nonneg.mpr hst.le)) h3.le
    have hu2 : ‖uStar c t y‖ ^ 2 ≤ CU ^ 2 * (‖y‖ ^ 2)⁻¹ := by
      have := pow_le_pow_left₀ (norm_nonneg _) hu1 2; rwa [mul_pow, inv_pow] at this
    by_cases hy1 : ‖y‖ < 1
    · simp only [dom_uW, ite_eq_left, hy1]
      have hW1 : ‖W y‖ ≤ CW := le_trans (hW_bd y) (div_le_self hCW.le (by linarith [norm_nonneg y]))
      have hW2 : ‖W y‖ ^ 2 ≤ CW ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW1 2
      have hmul := mul_le_mul hu2 hW2 (sq_nonneg _) (by positivity)
      linarith
    · simp [dom_uW, hy1]
      have hW1 : ‖W y‖ ≤ CW * ‖y‖⁻¹ := by
        have hden : ‖y‖ ≤ 1 + ‖y‖ := by linarith
        exact le_trans (hW_bd y) (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hCW.le hny hden)
      have hW2 : ‖W y‖ ^ 2 ≤ CW ^ 2 * (‖y‖ ^ 2)⁻¹ := by
        have := pow_le_pow_left₀ (norm_nonneg _) hW1 2; rwa [mul_pow, inv_pow] at this
      have hmul := mul_le_mul hu2 hW2 (sq_nonneg _) (by positivity)
      have halg : CU ^ 2 * (‖y‖ ^ 2)⁻¹ * (CW ^ 2 * (‖y‖ ^ 2)⁻¹) = CU ^ 2 * CW ^ 2 * (‖y‖ ^ 4)⁻¹ := by
        rw [show (‖y‖ ^ 4)⁻¹ = (‖y‖ ^ 2)⁻¹ * (‖y‖ ^ 2)⁻¹ by rw [← mul_inv, ← pow_add]]; ring
      linarith
  have hpdW_le : ∀ y : Space3, (partialDerivScalar q (fun z => W z p) y) ^ 2 ≤ ‖partialDerivVec q W y‖ ^ 2 := by
    intro y
    have hcomp : partialDerivScalar q (fun z => W z p) y = (partialDerivVec q W y) p := by
      unfold partialDerivScalar partialDerivVec
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp y (hW_sm.differentiable (by simp) y).hasFDerivAt)
      have heq : (fun z : Space3 => W z p) = (EuclideanSpace.proj (𝕜 := ℝ) p) ∘ W := rfl
      rw [heq, hc.fderiv]; rfl
    rw [hcomp]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (partialDerivVec q W y) p) 2
  let dom_D : Space3 → ℝ := fun y =>
    5 * ‖partialDerivVec q W y‖ ^ 2 + 5 * ‖XMode c (b i).1 t y‖ ^ 4 +
    20 * dom_uW y + 20 * CW ^ 2 * ‖XMode c (b i).1 t y‖ ^ 2 + 5 * ‖W y‖ ^ 4
  have hdom_D_int : Integrable dom_D :=
    ((((hgradW_int q).const_mul 5).add (hX4_int_t.const_mul 5)).add
      (hdom_uW_int.const_mul 20)).add (hX2_int_t.const_mul (20 * CW ^ 2)) |>.add (hW4_int.const_mul 5)
  have hpt_D : ∀ y : Space3, y ≠ 0 →
      (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t y p q) ^ 2 ≤ dom_D y := by
    intro y hy0
    have h5 : ∀ a1 a2 a3 a4 a5 : ℝ,
        (a1 + a2 - a3 - a4 + a5) ^ 2 ≤ 5 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) := by
      intro a1 a2 a3 a4 a5
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 + a3), sq_nonneg (a1 + a4), sq_nonneg (a1 - a5),
        sq_nonneg (a2 + a3), sq_nonneg (a2 + a4), sq_nonneg (a2 - a5),
        sq_nonneg (a3 - a4), sq_nonneg (a3 + a5), sq_nonneg (a4 + a5)]
    have hdef := h5
      (partialDerivScalar q (fun z => W z p) y)
      (outerProd (XMode c (b i).1 t y) (XMode c (b i).1 t y) p q)
      (outerProd (uStar c t y + XMode c (b i).1 t y) (W y) p q)
      (outerProd (W y) (uStar c t y + XMode c (b i).1 t y) p q)
      (outerProd (W y) (W y) p q)
    have h1 := hpdW_le y
    have h2 : (outerProd (XMode c (b i).1 t y) (XMode c (b i).1 t y) p q) ^ 2 ≤ ‖XMode c (b i).1 t y‖ ^ 4 := by
      calc _ ≤ ‖XMode c (b i).1 t y‖ ^ 2 * ‖XMode c (b i).1 t y‖ ^ 2 := houter_sq _ _ p q
        _ = ‖XMode c (b i).1 t y‖ ^ 4 := by ring
    have h5' : (outerProd (W y) (W y) p q) ^ 2 ≤ ‖W y‖ ^ 4 := by
      calc _ ≤ ‖W y‖ ^ 2 * ‖W y‖ ^ 2 := houter_sq _ _ p q
        _ = ‖W y‖ ^ 4 := by ring
    have hW_le : ‖W y‖ ^ 2 ≤ CW ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_trans (hW_bd y) (div_le_self hCW.le (by linarith [norm_nonneg y]))) 2
    have hUX : ‖uStar c t y + XMode c (b i).1 t y‖ ^ 2 * ‖W y‖ ^ 2 ≤
        2 * dom_uW y + 2 * CW ^ 2 * ‖XMode c (b i).1 t y‖ ^ 2 := by
      have ht1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (uStar c t y) (XMode c (b i).1 t y)) 2
      have hsq : ‖uStar c t y + XMode c (b i).1 t y‖ ^ 2 ≤
          2 * ‖uStar c t y‖ ^ 2 + 2 * ‖XMode c (b i).1 t y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖uStar c t y‖ - ‖XMode c (b i).1 t y‖)]
      have hmul1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖W y‖)
      have huw := huW_pt y hy0
      have hxw : ‖XMode c (b i).1 t y‖ ^ 2 * ‖W y‖ ^ 2 ≤ CW ^ 2 * ‖XMode c (b i).1 t y‖ ^ 2 := by
        nlinarith [sq_nonneg ‖XMode c (b i).1 t y‖]
      linarith
    have h3 : (outerProd (uStar c t y + XMode c (b i).1 t y) (W y) p q) ^ 2 ≤
        2 * dom_uW y + 2 * CW ^ 2 * ‖XMode c (b i).1 t y‖ ^ 2 :=
      le_trans (houter_sq _ _ p q) hUX
    have h4 : (outerProd (W y) (uStar c t y + XMode c (b i).1 t y) p q) ^ 2 ≤
        2 * dom_uW y + 2 * CW ^ 2 * ‖XMode c (b i).1 t y‖ ^ 2 := by
      calc _ ≤ ‖W y‖ ^ 2 * ‖uStar c t y + XMode c (b i).1 t y‖ ^ 2 := houter_sq _ _ p q
        _ = ‖uStar c t y + XMode c (b i).1 t y‖ ^ 2 * ‖W y‖ ^ 2 := by ring
        _ ≤ _ := hUX
    change (_ + _ - _ - _ + _) ^ 2 ≤ dom_D y
    dsimp [dom_D]; linarith
  have hint_D0 : Integrable (fun y : Space3 => (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t y p q) ^ 2) := by
    refine hdom_D_int.mono' (hcont_D.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_ne_zero_space3'] with y hy0
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_D y hy0
  refine ⟨hint_D0.comp_sub_right (cfg.centers i), ?_⟩
  rw [integral_sub_right_eq_self (f := fun y =>
    (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t y p q) ^ 2) (cfg.centers i)]
  have hX4_le : ∫ y : Space3, ‖XMode c (b i).1 t y‖ ^ 4 ≤ ∫ y : Space3, ‖c.Phi y‖ ^ 4 := by
    have hfn : ∀ y : Space3, ‖XMode c (b i).1 t y‖ ^ 4 =
        ((b i).1 ^ 4 * (t ^ (c.lam - (1 / 2 : ℝ))) ^ 4) * ‖c.Phi ((Real.sqrt t)⁻¹ • y)‖ ^ 4 := fun y => by
      unfold XMode
      rw [norm_smul, Real.norm_eq_abs, mul_pow, pow_abs, abs_of_nonneg (by positivity), mul_pow]
    simp_rw [hfn, integral_const_mul,
      space3_smul_integral_eq' (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖c.Phi y‖ ^ 4),
      smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
    have hpow : (t ^ (c.lam - (1 / 2 : ℝ))) ^ 4 * (Real.sqrt t) ^ (3 : ℝ) = t ^ (4 * c.lam - (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul ht.le,
        ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; norm_num; ring
    have hb4 : (b i).1 ^ 4 ≤ 1 := by
      have hb2 : (b i).1 ^ 2 ≤ 1 := by have := (b i).2; nlinarith [this.1, this.2]
      nlinarith [sq_nonneg ((b i).1 ^ 2)]
    have ht_le : t ^ (4 * c.lam - (1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one ht.le ht1 (by linarith [c.lam_bounds.1])
    have hP4_nn : 0 ≤ ∫ y : Space3, ‖c.Phi y‖ ^ 4 := integral_nonneg fun _ => by positivity
    calc (b i).1 ^ 4 * (t ^ (c.lam - (1 / 2 : ℝ))) ^ 4 * ((Real.sqrt t) ^ (3 : ℝ) * ∫ y, ‖c.Phi y‖ ^ 4)
        = ((b i).1 ^ 4 * t ^ (4 * c.lam - (1 / 2 : ℝ))) * ∫ y, ‖c.Phi y‖ ^ 4 := by rw [← hpow]; ring
      _ ≤ 1 * ∫ y, ‖c.Phi y‖ ^ 4 := by
          gcongr
          calc (b i).1 ^ 4 * t ^ (4 * c.lam - (1 / 2 : ℝ)) ≤ 1 * 1 :=
                mul_le_mul hb4 ht_le (Real.rpow_nonneg ht.le _) zero_le_one
            _ = 1 := one_mul 1
      _ = ∫ y, ‖c.Phi y‖ ^ 4 := one_mul _
  have hX2_le : ∫ y : Space3, ‖XMode c (b i).1 t y‖ ^ 2 ≤ ∫ y : Space3, ‖c.Phi y‖ ^ 2 := by
    have hfn : ∀ y : Space3, ‖XMode c (b i).1 t y‖ ^ 2 =
        ((b i).1 ^ 2 * (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2) * ‖c.Phi ((Real.sqrt t)⁻¹ • y)‖ ^ 2 := fun y => by
      unfold XMode; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
    simp_rw [hfn, integral_const_mul,
      space3_smul_integral_eq' (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖c.Phi y‖ ^ 2),
      smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
    have hpow : (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt t) ^ (3 : ℝ) = t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le,
        ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; norm_num; ring
    have hb2 : (b i).1 ^ 2 ≤ 1 := by have := (b i).2; nlinarith [this.1, this.2]
    have ht_le : t ^ (2 * c.lam + (1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one ht.le ht1 (by linarith [c.lam_bounds.1])
    have hP2_nn : 0 ≤ ∫ y : Space3, ‖c.Phi y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    calc (b i).1 ^ 2 * (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 * ((Real.sqrt t) ^ (3 : ℝ) * ∫ y, ‖c.Phi y‖ ^ 2)
        = ((b i).1 ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ))) * ∫ y, ‖c.Phi y‖ ^ 2 := by rw [← hpow]; ring
      _ ≤ 1 * ∫ y, ‖c.Phi y‖ ^ 2 := by
          gcongr
          calc (b i).1 ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ)) ≤ 1 * 1 :=
                mul_le_mul hb2 ht_le (Real.rpow_nonneg ht.le _) zero_le_one
            _ = 1 := one_mul 1
      _ = ∫ y, ‖c.Phi y‖ ^ 2 := one_mul _
  have hle_dom := integral_mono_ae hint_D0 hdom_D_int (by
    filter_upwards [ae_ne_zero_space3'] with y hy0; exact hpt_D y hy0)
  have hdom_eq : ∫ y : Space3, dom_D y =
      5 * (∫ y, ‖partialDerivVec q W y‖ ^ 2) + 5 * (∫ y, ‖XMode c (b i).1 t y‖ ^ 4) +
      20 * (∫ y, dom_uW y) + 20 * CW ^ 2 * (∫ y, ‖XMode c (b i).1 t y‖ ^ 2) +
      5 * (∫ y, ‖W y‖ ^ 4) := by
    have ha1 := (hgradW_int q).const_mul 5
    have ha2 := hX4_int_t.const_mul 5
    have ha3 := hdom_uW_int.const_mul 20
    have ha4 := hX2_int_t.const_mul (20 * CW ^ 2)
    have ha5 := hW4_int.const_mul 5
    have h12 : Integrable (fun y : Space3 => 5 * ‖partialDerivVec q W y‖ ^ 2 + 5 * ‖XMode c (b i).1 t y‖ ^ 4) :=
      ha1.add ha2
    have h123 : Integrable (fun y : Space3 =>
        5 * ‖partialDerivVec q W y‖ ^ 2 + 5 * ‖XMode c (b i).1 t y‖ ^ 4 + 20 * dom_uW y) := h12.add ha3
    have h1234 : Integrable (fun y : Space3 =>
        5 * ‖partialDerivVec q W y‖ ^ 2 + 5 * ‖XMode c (b i).1 t y‖ ^ 4 + 20 * dom_uW y +
        20 * CW ^ 2 * ‖XMode c (b i).1 t y‖ ^ 2) := h123.add ha4
    dsimp only [dom_D]
    rw [integral_add h1234 ha5, integral_add h123 ha4, integral_add h12 ha3, integral_add ha1 ha2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hgq_le : ∫ y : Space3, ‖partialDerivVec q W y‖ ^ 2 ≤ B_gW :=
    Finset.single_le_sum (f := fun r : Fin 3 => ∫ y : Space3, ‖partialDerivVec r W y‖ ^ 2)
      (fun r _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ q)
  rw [hdom_eq] at hle_dom
  dsimp [CD_i]
  nlinarith [sq_nonneg CW]

/-- Uniform spatial `L²` bound on cross-interaction terms `V_i ⊗ V_j` for `i ≠ j`. -/
private lemma cross_outerProd_L2_bound
  (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
  (b : Fin m → Set.Icc (-1 : ℝ) 1) (i j : Fin m) (hij : i ≠ j) :
  ∃ Cij : ℝ, 0 < Cij ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p q : Fin 3,
      Integrable (fun x : Space3 =>
          (outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2) ∧
        ∫ x : Space3,
          (outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤ Cij := by
  rcases multiApproxProfile_pointwise_bound c θ cfg b with ⟨CV, hCV, hVi_bd, _⟩
  have houter_sq := outerProd_sq_le
  have hne : cfg.centers i ≠ cfg.centers j := by
    intro heq
    have hmem_i : cfg.centers i ∈ Metric.closedBall (cfg.centers i) (cfg.radii i) :=
      Metric.mem_closedBall_self (cfg.radii_pos i).le
    have hmem_j : cfg.centers i ∈ Metric.closedBall (cfg.centers j) (cfg.radii j) := by
      rw [heq]; exact Metric.mem_closedBall_self (cfg.radii_pos j).le
    exact Set.disjoint_left.mp (cfg.disjoint_balls i j hij) hmem_i hmem_j
  let δ : ℝ := ‖cfg.centers i - cfg.centers j‖ / 2
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) two_pos
  let dom_ij : Space3 → ℝ := fun x =>
    (if ‖x - cfg.centers i‖ < δ then CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers i‖ ^ 2)⁻¹ else 0) +
    (if ‖x - cfg.centers j‖ < δ then CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers j‖ ^ 2)⁻¹ else 0) +
    (if δ ≤ ‖x - cfg.centers i‖ then CV ^ 4 * (‖x - cfg.centers i‖ ^ 4)⁻¹ else 0) +
    (if δ ≤ ‖x - cfg.centers j‖ then CV ^ 4 * (‖x - cfg.centers j‖ ^ 4)⁻¹ else 0)
  have hdom_ij_int : Integrable dom_ij := by
    have hint_in : ∀ k : Fin m, Integrable (fun x : Space3 =>
        if ‖x - cfg.centers k‖ < δ then CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers k‖ ^ 2)⁻¹ else 0) := by
      intro k
      have h1 : Integrable (fun y : Space3 =>
          (Metric.ball (0 : Space3) δ).indicator (fun z => CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖z‖ ^ 2)⁻¹) y) :=
        IntegrableOn.integrable_indicator
          ((integrableOn_inv_norm_sq_ball hδ).const_mul (CV ^ 4 * δ ^ (-(2 : ℝ)))) measurableSet_ball
      have h2 := h1.comp_sub_right (cfg.centers k)
      exact h2.congr (Filter.Eventually.of_forall fun x => by
        by_cases hx : ‖x - cfg.centers k‖ < δ
        · have hm : x - cfg.centers k ∈ Metric.ball (0 : Space3) δ := by
            simpa [Metric.mem_ball, dist_zero_right] using hx
          simp [hm, hx]
        · have hm : x - cfg.centers k ∉ Metric.ball (0 : Space3) δ := by
            simpa [Metric.mem_ball, dist_zero_right] using hx
          simp [hm, hx])
    have hint_out : ∀ k : Fin m, Integrable (fun x : Space3 =>
        if δ ≤ ‖x - cfg.centers k‖ then CV ^ 4 * (‖x - cfg.centers k‖ ^ 4)⁻¹ else 0) := by
      intro k
      have h1 : Integrable (fun y : Space3 =>
          (Metric.ball (0 : Space3) δ)ᶜ.indicator (fun z => CV ^ 4 * (‖z‖ ^ 4)⁻¹) y) :=
        IntegrableOn.integrable_indicator
          ((integrableOn_inv_norm_pow4_compl_ball hδ).const_mul (CV ^ 4)) measurableSet_ball.compl
      have h2 := h1.comp_sub_right (cfg.centers k)
      exact h2.congr (Filter.Eventually.of_forall fun x => by
        by_cases hx : δ ≤ ‖x - cfg.centers k‖
        · have hm : x - cfg.centers k ∈ (Metric.ball (0 : Space3) δ)ᶜ := by
            simpa [Metric.mem_ball, dist_zero_right] using hx
          simp [hm, hx]
        · have hm : x - cfg.centers k ∉ (Metric.ball (0 : Space3) δ)ᶜ := by
            simpa [Metric.mem_ball, dist_zero_right] using hx
          simp [hm, hx])
    exact (((hint_in i).add (hint_in j)).add (hint_out i)).add (hint_out j)
  refine ⟨(∫ x : Space3, dom_ij x) + 1, ?_, fun t ht ht1 p q => ?_⟩
  · have hnn : 0 ≤ ∫ x : Space3, dom_ij x := integral_nonneg fun x => by
      dsimp [dom_ij]; positivity
    linarith
  · have hc_i : Continuous (fun x : Space3 =>
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)) :=
      (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht).1.continuous.comp
        (continuous_id.sub continuous_const)
    have hc_j : Continuous (fun x : Space3 =>
        approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) :=
      (approxProfile_div_zero c θ (cfg.radii_pos j) (b j).1 ht).1.continuous.comp
        (continuous_id.sub continuous_const)
    have hc_out : Continuous (fun x : Space3 =>
        (outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp hc_i).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hc_j)).pow 2
    have hne_both : ∀ᵐ x : Space3, x - cfg.centers i ≠ 0 ∧ x - cfg.centers j ≠ 0 := by
      have h1 : ∀ᵐ x : Space3, x - cfg.centers i ≠ 0 :=
        (measurePreserving_sub_right (volume : Measure Space3) (cfg.centers i)).quasiMeasurePreserving.ae
          ae_ne_zero_space3'
      have h2 : ∀ᵐ x : Space3, x - cfg.centers j ≠ 0 :=
        (measurePreserving_sub_right (volume : Measure Space3) (cfg.centers j)).quasiMeasurePreserving.ae
          ae_ne_zero_space3'
      exact h1.and h2
    have hpt_ae : ∀ᵐ x : Space3,
        (outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤
        dom_ij x := by
      filter_upwards [hne_both] with x ⟨hxi, hxj⟩
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hnxi : 0 < ‖x - cfg.centers i‖ := norm_pos_iff.mpr hxi
      have hnxj : 0 < ‖x - cfg.centers j‖ := norm_pos_iff.mpr hxj
      have hbi : ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)‖ ^ 2 ≤
          CV ^ 2 * (‖x - cfg.centers i‖ ^ 2)⁻¹ := by
        have h1 : ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)‖ ≤
            CV * ‖x - cfg.centers i‖⁻¹ :=
          le_trans (hVi_bd i t ht ht1 x)
            (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hCV.le hnxi (by linarith))
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [mul_pow, inv_pow] at h2
      have hbj : ‖approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)‖ ^ 2 ≤
          CV ^ 2 * (‖x - cfg.centers j‖ ^ 2)⁻¹ := by
        have h1 : ‖approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)‖ ≤
            CV * ‖x - cfg.centers j‖⁻¹ :=
          le_trans (hVi_bd j t ht ht1 x)
            (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hCV.le hnxj (by linarith))
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [mul_pow, inv_pow] at h2
      have hprod : (outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤
          CV ^ 4 * ((‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹) := by
        have h1 := le_trans (houter_sq _ _ p q) (mul_le_mul hbi hbj (sq_nonneg _) (by positivity))
        have halg : CV ^ 2 * (‖x - cfg.centers i‖ ^ 2)⁻¹ * (CV ^ 2 * (‖x - cfg.centers j‖ ^ 2)⁻¹) =
            CV ^ 4 * ((‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹) := by ring
        linarith
      have htri_ij : 2 * δ ≤ ‖x - cfg.centers i‖ + ‖x - cfg.centers j‖ := by
        have hsub : cfg.centers i - cfg.centers j = (x - cfg.centers j) - (x - cfg.centers i) := by abel
        have h1 : ‖cfg.centers i - cfg.centers j‖ ≤ ‖x - cfg.centers j‖ + ‖x - cfg.centers i‖ := by
          rw [hsub]; exact norm_sub_le _ _
        dsimp [δ]; linarith
      have hδ_pow : (δ ^ 2)⁻¹ = δ ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hδ.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      by_cases hi_lt : ‖x - cfg.centers i‖ < δ
      · have hj_ge : δ ≤ ‖x - cfg.centers j‖ := by linarith
        have hj_inv : (‖x - cfg.centers j‖ ^ 2)⁻¹ ≤ δ ^ (-(2 : ℝ)) := by
          rw [← hδ_pow]; exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hj_ge 2)
        have hle1 : CV ^ 4 * ((‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹) ≤
            CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers i‖ ^ 2)⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left hj_inv (by positivity : 0 ≤ (‖x - cfg.centers i‖ ^ 2)⁻¹)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ CV ^ 4)
          linarith
        have hterm1 : CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers i‖ ^ 2)⁻¹ ≤ dom_ij x := by
          dsimp [dom_ij]; simp only [ite_eq_left, hi_lt]
          have : 0 ≤ (if ‖x - cfg.centers j‖ < δ then CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers j‖ ^ 2)⁻¹ else 0) +
            (if δ ≤ ‖x - cfg.centers i‖ then CV ^ 4 * (‖x - cfg.centers i‖ ^ 4)⁻¹ else 0) +
            (if δ ≤ ‖x - cfg.centers j‖ then CV ^ 4 * (‖x - cfg.centers j‖ ^ 4)⁻¹ else 0) := by positivity
          linarith
        exact le_trans hprod (le_trans hle1 hterm1)
      · by_cases hj_lt : ‖x - cfg.centers j‖ < δ
        · have hi_ge : δ ≤ ‖x - cfg.centers i‖ := by linarith
          have hi_inv : (‖x - cfg.centers i‖ ^ 2)⁻¹ ≤ δ ^ (-(2 : ℝ)) := by
            rw [← hδ_pow]; exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hi_ge 2)
          have hle1 : CV ^ 4 * ((‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹) ≤
              CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers j‖ ^ 2)⁻¹ := by
            have h1 := mul_le_mul_of_nonneg_right hi_inv (by positivity : 0 ≤ (‖x - cfg.centers j‖ ^ 2)⁻¹)
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ CV ^ 4)
            linarith
          have hterm2 : CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers j‖ ^ 2)⁻¹ ≤ dom_ij x := by
            dsimp [dom_ij]; simp only [ite_eq_left, hj_lt]
            have : 0 ≤ (if ‖x - cfg.centers i‖ < δ then CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers i‖ ^ 2)⁻¹ else 0) +
              (if δ ≤ ‖x - cfg.centers i‖ then CV ^ 4 * (‖x - cfg.centers i‖ ^ 4)⁻¹ else 0) +
              (if δ ≤ ‖x - cfg.centers j‖ then CV ^ 4 * (‖x - cfg.centers j‖ ^ 4)⁻¹ else 0) := by positivity
            linarith
          exact le_trans hprod (le_trans hle1 hterm2)
        · push Not at hi_lt hj_lt
          have h2ab : (‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹ ≤
              (‖x - cfg.centers i‖ ^ 4)⁻¹ + (‖x - cfg.centers j‖ ^ 4)⁻¹ := by
            have hsq1 : ((‖x - cfg.centers i‖ ^ 2)⁻¹) ^ 2 = (‖x - cfg.centers i‖ ^ 4)⁻¹ := by
              rw [inv_pow, ← pow_mul]
            have hsq2 : ((‖x - cfg.centers j‖ ^ 2)⁻¹) ^ 2 = (‖x - cfg.centers j‖ ^ 4)⁻¹ := by
              rw [inv_pow, ← pow_mul]
            nlinarith [sq_nonneg ((‖x - cfg.centers i‖ ^ 2)⁻¹ - (‖x - cfg.centers j‖ ^ 2)⁻¹)]
          have hle1 : CV ^ 4 * ((‖x - cfg.centers i‖ ^ 2)⁻¹ * (‖x - cfg.centers j‖ ^ 2)⁻¹) ≤
              CV ^ 4 * (‖x - cfg.centers i‖ ^ 4)⁻¹ + CV ^ 4 * (‖x - cfg.centers j‖ ^ 4)⁻¹ := by
            have := mul_le_mul_of_nonneg_left h2ab (by positivity : 0 ≤ CV ^ 4); linarith
          have hterm34 : CV ^ 4 * (‖x - cfg.centers i‖ ^ 4)⁻¹ + CV ^ 4 * (‖x - cfg.centers j‖ ^ 4)⁻¹ ≤ dom_ij x := by
            dsimp [dom_ij]; simp only [ite_eq_left, hi_lt, hj_lt]
            have : 0 ≤ (if ‖x - cfg.centers i‖ < δ then CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers i‖ ^ 2)⁻¹ else 0) +
              (if ‖x - cfg.centers j‖ < δ then CV ^ 4 * δ ^ (-(2 : ℝ)) * (‖x - cfg.centers j‖ ^ 2)⁻¹ else 0) := by positivity
            linarith
          exact le_trans hprod (le_trans hle1 hterm34)
    have hint_out : Integrable (fun x : Space3 =>
        (outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2) := by
      refine hdom_ij_int.mono' hc_out.aestronglyMeasurable ?_
      filter_upwards [hpt_ae] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
    refine ⟨hint_out, ?_⟩
    have hle := integral_mono_ae hint_out hdom_ij_int hpt_ae
    linarith

/-- Uniform spatial `L²` bound and joint space-time `MemLp 2` for `multiDefectTensor` on `(0, 1]`. -/
lemma multiDefectTensor_L2_bound
  (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
  (b : Fin m → Set.Icc (-1 : ℝ) 1) :
  ∃ C_D : ℝ, 0 < C_D ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      (∀ p q : Fin 3, MemLp (fun x : Space3 => multiDefectTensor c θ cfg b t x p q) 2 volume) ∧
      ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b t x) ≤ C_D) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p q : Fin 3,
        MemLp (fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 p q) 2
          ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) := by
  classical
  have hsingle_D := fun i => single_defectTensor_L2_bound c θ cfg b i
  choose CD_i hCD_i_pos hCD_i_bd using hsingle_D
  have hcross_D := fun i j hij => cross_outerProd_L2_bound c θ cfg b i j hij
  let Cij_val : Fin m → Fin m → ℝ := fun i j =>
    if h : i = j then 0 else (hcross_D i j h).choose
  have hCij_spec : ∀ i j : Fin m, ∀ h : i ≠ j, 0 < Cij_val i j ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p q : Fin 3,
        Integrable (fun x : Space3 =>
          (outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2) ∧
        ∫ x : Space3,
          (outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤ Cij_val i j := by
    intro i j h
    simpa [Cij_val, h] using (hcross_D i j h).choose_spec
  let B_comp : ℝ := 2 * ((m : ℝ) + 1) * (∑ i : Fin m, CD_i i) +
    2 * ((m : ℝ) + 1) ^ 2 * (∑ i : Fin m, ∑ j : Fin m, Cij_val i j) + 1
  have hB_pos : 0 < B_comp := by
    have h1 : 0 ≤ ∑ i : Fin m, CD_i i := Finset.sum_nonneg fun i _ => (hCD_i_pos i).le
    have h2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, Cij_val i j := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by
        by_cases h : i = j
        · simp [Cij_val, h]
        · exact (hCij_spec i j h).1.le
    dsimp [B_comp]; positivity
  have hcomp_t : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p q : Fin 3,
      MemLp (fun x : Space3 => multiDefectTensor c θ cfg b t x p q) 2 volume ∧
      ∫ x : Space3, (multiDefectTensor c θ cfg b t x p q) ^ 2 ≤ B_comp := by
    intro t ht ht1 p q
    have hcont_mD : Continuous (fun x : Space3 => multiDefectTensor c θ cfg b t x p q) := by
      unfold multiDefectTensor
      have h1 : Continuous (fun x : Space3 =>
          ∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) := by
        refine continuous_finsetSum _ fun i _ => ?_
        let W := cutoffTail c.U0 (θ.dilate (cfg.radii i))
        have hW_sm : ContDiff ℝ ∞ W := cutoffTail_contDiff' c θ (cfg.radii_pos i)
        have hu_c : Continuous (uStar c t) := by
          unfold uStar
          exact (c.U_smooth.continuous.comp (by fun_prop : Continuous fun x : Space3 => (Real.sqrt t)⁻¹ • x)).const_smul
            (Real.sqrt t)⁻¹
        have hX_c : Continuous (XMode c (b i).1 t) := by
          unfold XMode
          exact (c.Phi_smooth.continuous.comp (by fun_prop : Continuous fun x : Space3 => (Real.sqrt t)⁻¹ • x)).const_smul
            ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ)))
        have hdW_c : Continuous (fun y : Space3 => partialDerivScalar q (fun z => W z p) y) :=
          (ContinuousLinearMap.apply ℝ ℝ (basis3 q)).continuous.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hW_sm).continuous_fderiv (by simp))
        have hpi : ∀ (f : Space3 → Space3) (j : Fin 3), Continuous f → Continuous (fun y => f y j) :=
          fun f j hf => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hf
        have hD_c : Continuous (fun y : Space3 => defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t y p q) := by
          unfold defectTensor outerProd
          exact (((hdW_c.add ((hpi _ p hX_c).mul (hpi _ q hX_c))).sub
            ((hpi _ p (hu_c.add hX_c)).mul (hpi _ q hW_sm.continuous))).sub
            ((hpi _ p hW_sm.continuous).mul (hpi _ q (hu_c.add hX_c)))).add
            ((hpi _ p hW_sm.continuous).mul (hpi _ q hW_sm.continuous))
        exact hD_c.comp (continuous_id.sub continuous_const)
      have h2 : Continuous (fun x : Space3 =>
          ∑ i : Fin m, ∑ j : Fin m,
            if i = j then (0 : ℝ) else outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) := by
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        by_cases h : i = j
        · simp [h]; exact continuous_const
        · simp only [h, ↓reduceIte]
          have hci : Continuous (fun x : Space3 =>
              approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)) :=
            (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht).1.continuous.comp
              (continuous_id.sub continuous_const)
          have hcj : Continuous (fun x : Space3 =>
              approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) :=
            (approxProfile_div_zero c θ (cfg.radii_pos j) (b j).1 ht).1.continuous.comp
              (continuous_id.sub continuous_const)
          exact ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp hci).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hcj)
      exact h1.add h2
    let dom_tot : Space3 → ℝ := fun x =>
      2 * ((m : ℝ) + 1) * (∑ i : Fin m, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2) +
      2 * ((m : ℝ) + 1) ^ 2 * (∑ i : Fin m, ∑ j : Fin m,
        if i = j then (0 : ℝ) else (outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2)
    have hcross_int_ij : ∀ i j : Fin m, Integrable (fun x : Space3 =>
        if i = j then (0 : ℝ) else (outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2) := fun i j => by
      by_cases h : i = j
      · simp [h]
      · simp only [h, ↓reduceIte]; exact ((hCij_spec i j h).2 t ht ht1 p q).1
    have hdom_tot_int : Integrable dom_tot :=
      ((integrable_finsetSum _ fun i _ => (hCD_i_bd i t ht ht1 p q).1).const_mul _).add
      ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcross_int_ij i j).const_mul _)
    have hpt_tot : ∀ x : Space3, (multiDefectTensor c θ cfg b t x p q) ^ 2 ≤ dom_tot x := by
      intro x
      unfold multiDefectTensor
      have h1 : (∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 ≤
          ((m : ℝ) + 1) * ∑ i : Fin m, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 := by
        have hs := sq_sum_le_card_mul_sum_sq' Finset.univ
          (fun i : Fin m => defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q)
        simp only [Finset.card_univ, Fintype.card_fin] at hs
        have hnn : 0 ≤ ∑ i : Fin m, (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have h2 : (∑ i : Fin m, ∑ j : Fin m,
          if i = j then (0 : ℝ) else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤
          ((m : ℝ) + 1) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
            if i = j then (0 : ℝ) else (outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := by
        have hs1 := sq_sum_le_card_mul_sum_sq' Finset.univ
          (fun i : Fin m => ∑ j : Fin m,
            if i = j then (0 : ℝ) else outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)
        simp only [Finset.card_univ, Fintype.card_fin] at hs1
        have hs2 : ∀ i : Fin m, (∑ j : Fin m,
            if i = j then (0 : ℝ) else outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 ≤
            ((m : ℝ) + 1) * ∑ j : Fin m,
              if i = j then (0 : ℝ) else (outerProd
                (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
                (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := by
          intro i
          have h := sq_sum_le_card_mul_sum_sq' Finset.univ
            (fun j : Fin m => if i = j then (0 : ℝ) else outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q)
          simp only [Finset.card_univ, Fintype.card_fin] at h
          have hsq_if : ∀ j : Fin m,
              (if i = j then (0 : ℝ) else outerProd
                (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
                (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 =
              if i = j then (0 : ℝ) else (outerProd
                (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
                (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 := fun j => by
            split_ifs <;> simp
          simp_rw [hsq_if] at h
          have hnn : 0 ≤ ∑ j : Fin m, if i = j then (0 : ℝ) else (outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 :=
            Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
          nlinarith
        have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hs2 i
        rw [← Finset.mul_sum] at hsum_le
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        have hnn_tot : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else (outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
        nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m)))
          (f := fun i => (∑ j : Fin m, if i = j then (0 : ℝ) else outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2)
          (fun _ _ => sq_nonneg _)]
      dsimp [dom_tot]
      nlinarith [sq_nonneg ((∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) -
        (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q))]
    have hsq_int : Integrable (fun x : Space3 => (multiDefectTensor c θ cfg b t x p q) ^ 2) :=
      hdom_tot_int.mono' (hcont_mD.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_tot x)
    refine ⟨(memLp_two_iff_integrable_sq hcont_mD.aestronglyMeasurable).mpr hsq_int, ?_⟩
    have hle := integral_mono hsq_int hdom_tot_int hpt_tot
    have hdom_eq : ∫ x : Space3, dom_tot x =
        2 * ((m : ℝ) + 1) * (∑ i : Fin m, ∫ x : Space3,
          (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2) +
        2 * ((m : ℝ) + 1) ^ 2 * (∑ i : Fin m, ∑ j : Fin m, ∫ x : Space3,
          if i = j then (0 : ℝ) else (outerProd
            (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2) := by
      have hA := (integrable_finsetSum Finset.univ fun i _ => (hCD_i_bd i t ht ht1 p q).1).const_mul (2 * ((m : ℝ) + 1))
      have hB := (integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => hcross_int_ij i j).const_mul
        (2 * ((m : ℝ) + 1) ^ 2)
      dsimp only [dom_tot]
      rw [integral_add hA hB, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ => (hCD_i_bd i t ht ht1 p q).1,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcross_int_ij i j]
      congr 2; refine Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hcross_int_ij i j
    rw [hdom_eq] at hle
    have hsum1 : ∑ i : Fin m, ∫ x : Space3,
        (defectTensor c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p q) ^ 2 ≤
        ∑ i : Fin m, CD_i i := Finset.sum_le_sum fun i _ => (hCD_i_bd i t ht ht1 p q).2
    have hsum2 : ∑ i : Fin m, ∑ j : Fin m, ∫ x : Space3,
        (if i = j then (0 : ℝ) else (outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) ^ 2) ≤
        ∑ i : Fin m, ∑ j : Fin m, Cij_val i j := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · simp [Cij_val, h]
      · simp only [h, ↓reduceIte]; exact ((hCij_spec i j h).2 t ht ht1 p q).2
    dsimp [B_comp]
    have hm1 : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by positivity
    have hm2 : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  refine ⟨9 * B_comp, by positivity, fun t ht ht1 => ?_, fun ε hε hε1 p q => ?_⟩
  · refine ⟨fun p q => (hcomp_t t ht ht1 p q).1, ?_⟩
    unfold tensorNormSq
    have hint_pq : ∀ p q : Fin 3, Integrable (fun x : Space3 => (multiDefectTensor c θ cfg b t x p q) ^ 2) :=
      fun p q => (memLp_two_iff_integrable_sq (hcomp_t t ht ht1 p q).1.aestronglyMeasurable).mp
        (hcomp_t t ht ht1 p q).1
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint_pq p q]
    calc ∑ p : Fin 3, ∫ x : Space3, ∑ q : Fin 3, (multiDefectTensor c θ cfg b t x p q) ^ 2
        = ∑ p : Fin 3, ∑ q : Fin 3, ∫ x : Space3, (multiDefectTensor c θ cfg b t x p q) ^ 2 :=
          Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => hint_pq p q
      _ ≤ ∑ _p : Fin 3, ∑ _q : Fin 3, B_comp :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => (hcomp_t t ht ht1 p q).2
      _ = 9 * B_comp := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · -- Joint `MemLp 2` on `(ε, 1) × ℝ³` from joint continuity + uniform spatial `L²` bound!
    have hcont_st : ContinuousOn (fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 p q)
        (Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3)) := by
      have hc_uStar : ∀ i : Fin m, ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - cfg.centers i))
          (Set.Ioo ε 1 ×ˢ Set.univ) := fun i => by
        unfold uStar
        have hc_inv : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioo ε 1 ×ˢ Set.univ) :=
          (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun tx htx =>
            (Real.sqrt_pos.mpr (lt_trans hε htx.1.1)).ne'
        exact hc_inv.smul (c.U_smooth.continuous.continuousOn.comp
          (hc_inv.smul (continuousOn_snd.sub continuousOn_const)) fun _ _ => Set.mem_univ _)
      have hc_XMode : ∀ i : Fin m, ContinuousOn (fun tx : ℝ × Space3 => XMode c (b i).1 tx.1 (tx.2 - cfg.centers i))
          (Set.Ioo ε 1 ×ˢ Set.univ) := fun i => by
        unfold XMode
        have hc_inv : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioo ε 1 ×ˢ Set.univ) :=
          (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun tx htx =>
            (Real.sqrt_pos.mpr (lt_trans hε htx.1.1)).ne'
        have hc_pow : ContinuousOn (fun tx : ℝ × Space3 => (b i).1 * tx.1 ^ (c.lam - (1 / 2 : ℝ)))
            (Set.Ioo ε 1 ×ˢ Set.univ) :=
          continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_fst fun tx htx =>
            Or.inl (lt_trans hε htx.1.1).ne')
        exact hc_pow.smul (c.Phi_smooth.continuous.continuousOn.comp
          (hc_inv.smul (continuousOn_snd.sub continuousOn_const)) fun _ _ => Set.mem_univ _)
      have hc_W : ∀ i : Fin m, ContinuousOn (fun tx : ℝ × Space3 =>
          cutoffTail c.U0 (θ.dilate (cfg.radii i)) (tx.2 - cfg.centers i)) (Set.Ioo ε 1 ×ˢ Set.univ) := fun i =>
        (cutoffTail_contDiff' c θ (cfg.radii_pos i)).continuous.continuousOn.comp
          (continuousOn_snd.sub continuousOn_const) fun _ _ => Set.mem_univ _
      have hpi : ∀ {f : ℝ × Space3 → Space3} (j : Fin 3),
          ContinuousOn f (Set.Ioo ε 1 ×ˢ Set.univ) →
          ContinuousOn (fun tx => f tx j) (Set.Ioo ε 1 ×ˢ Set.univ) := fun j hf =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn.comp hf fun _ _ => Set.mem_univ _
      unfold multiDefectTensor
      refine (continuousOn_finsetSum _ fun i _ => ?_).add
        (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_)
      · unfold defectTensor outerProd
        have hdW : ContinuousOn (fun tx : ℝ × Space3 =>
            partialDerivScalar q (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii i)) y p) (tx.2 - cfg.centers i))
            (Set.Ioo ε 1 ×ˢ Set.univ) :=
          ((ContinuousLinearMap.apply ℝ ℝ (basis3 q)).continuous.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp
              (cutoffTail_contDiff' c θ (cfg.radii_pos i))).continuous_fderiv (by simp))).continuousOn.comp
            (continuousOn_snd.sub continuousOn_const) fun _ _ => Set.mem_univ _
        exact (((hdW.add ((hpi p (hc_XMode i)).mul (hpi q (hc_XMode i)))).sub
          ((hpi p ((hc_uStar i).add (hc_XMode i))).mul (hpi q (hc_W i)))).sub
          ((hpi p (hc_W i)).mul (hpi q ((hc_uStar i).add (hc_XMode i))))).add
          ((hpi p (hc_W i)).mul (hpi q (hc_W i)))
      · by_cases h : i = j
        · simp [h]; exact continuousOn_const
        · simp only [h, ↓reduceIte]
          have hVi : ContinuousOn (fun tx : ℝ × Space3 =>
              approxProfile c (θ.dilate (cfg.radii i)) (b i).1 tx.1 (tx.2 - cfg.centers i))
              (Set.Ioo ε 1 ×ˢ Set.univ) := ((hc_uStar i).add (hc_XMode i)).sub (hc_W i)
          have hVj : ContinuousOn (fun tx : ℝ × Space3 =>
              approxProfile c (θ.dilate (cfg.radii j)) (b j).1 tx.1 (tx.2 - cfg.centers j))
              (Set.Ioo ε 1 ×ˢ Set.univ) := ((hc_uStar j).add (hc_XMode j)).sub (hc_W j)
          exact (hpi p hVi).mul (hpi q hVj)
    have hmeas_st : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 p q)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 p q)
          (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε 1 ×ˢ Set.univ)) :=
        hcont_st.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
      rwa [← Measure.restrict_prod_eq_prod_univ] at h1
    refine (memLp_two_iff_integrable_sq hmeas_st).mpr ?_
    have hmeas_sq : AEStronglyMeasurable (fun tx : ℝ × Space3 => (multiDefectTensor c θ cfg b tx.1 tx.2 p q) ^ 2)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := hmeas_st.pow 2
    rw [integrable_prod_iff hmeas_sq]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1 := (hcomp_t t (lt_trans hε ht.1) ht.2.le p q).1
      exact (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mp h1
    · refine (integrableOn_const (C := B_comp) (hs := measure_Ioo_lt_top.ne)).mono'
        (hmeas_st.pow 2).norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnn : (fun x : Space3 => ‖(multiDefectTensor c θ cfg b t x p q) ^ 2‖) =
          fun x => (multiDefectTensor c θ cfg b t x p q) ^ 2 := by
        ext x; exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hnn]
      exact (hcomp_t t (lt_trans hε ht.1) ht.2.le p q).2

/-! ### Section 2C: Forced Heat Equation and Exact Riesz Pressure for `V_H` -/

/-- Exact flux tensor for `V`: `F_V = V ⊗ V - multiDefectTensor`. -/
noncomputable def multiApproxFlux
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ) (x : Space3) (p q : Fin 3) : ℝ :=
  outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) p q -
    multiDefectTensor c θ cfg b t x p q

lemma multiApproxProfile_contDiffOn_spacetime
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) := by
  unfold multiApproxProfile
  refine ContDiffOn.sum fun i _ => ?_
  unfold approxProfile uStar XMode
  have hsqrt : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => Real.sqrt tx.1) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ContDiffOn.sqrt contDiffOn_fst fun tx htx => htx.1.ne'
  have hinv : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    hsqrt.inv fun tx htx => (Real.sqrt_pos.mpr htx.1).ne'
  have harg : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers i))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    hinv.smul (contDiffOn_snd.sub contDiffOn_const)
  have hu : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 =>
      (Real.sqrt tx.1)⁻¹ • c.U ((Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers i)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    hinv.smul (c.U_smooth.comp_contDiffOn harg)
  have hpow : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => (b i).1 * tx.1 ^ (c.lam - (1 / 2 : ℝ)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    contDiffOn_const.mul (contDiffOn_fst.rpow_const_of_ne fun tx htx => htx.1.ne')
  have hX : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 =>
      ((b i).1 * tx.1 ^ (c.lam - (1 / 2 : ℝ))) • c.Phi ((Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers i)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    hpow.smul (c.Phi_smooth.comp_contDiffOn harg)
  have hW : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 =>
      cutoffTail c.U0 (θ.dilate (cfg.radii i)) (tx.2 - cfg.centers i))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (cutoffTail_contDiff' c θ (cfg.radii_pos i)).comp_contDiffOn (contDiffOn_snd.sub contDiffOn_const)
  exact (hu.add hX).sub hW

/-- Pointwise algebraic identity cancelling the cross terms and defect tensor in `multiApproxFlux`:
`multiApproxFlux t x p q = ∑ i, (uStar_i ⊗ uStar_i + uStar_i ⊗ X_i + X_i ⊗ uStar_i - ∇W_i)`. -/
private lemma multiApproxFlux_eq_sum
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ) (x : Space3) (p q : Fin 3) :
    multiApproxFlux c θ cfg b t x p q =
      ∑ i : Fin m,
        (outerProd (uStar c t (x - cfg.centers i)) (uStar c t (x - cfg.centers i)) p q +
         outerProd (uStar c t (x - cfg.centers i)) (XMode c (b i).1 t (x - cfg.centers i)) p q +
         outerProd (XMode c (b i).1 t (x - cfg.centers i)) (uStar c t (x - cfg.centers i)) p q -
         partialDerivScalar q (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii i)) y p) (x - cfg.centers i)) := by
  unfold multiApproxFlux multiApproxProfile multiDefectTensor
  have hvv : outerProd
      (∑ i : Fin m, approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
      (∑ j : Fin m, approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q =
      (∑ i : Fin m, outerProd
        (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
        (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)) p q) +
      (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else outerProd
        (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i))
        (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j)) p q) := by
    unfold outerProd
    have hsum_app : ∀ (f : Fin m → Space3) (k : Fin 3), (∑ i : Fin m, f i) k = ∑ i : Fin m, (f i) k := by
      intro f k
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
    rw [hsum_app, hsum_app, Finset.sum_mul]
    have hsplit : ∀ i : Fin m,
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p *
          ∑ j : Fin m, approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j) q =
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p *
          approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) q +
        ∑ j : Fin m, if i = j then (0 : ℝ) else
          approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p *
            approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j) q := by
      intro i
      rw [Finset.mul_sum]
      have hite : ∀ j : Fin m,
          approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p *
            approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j) q =
          (if i = j then approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p *
            approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) q else 0) +
          (if i = j then 0 else approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p *
            approxProfile c (θ.dilate (cfg.radii j)) (b j).1 t (x - cfg.centers j) q) := fun j => by
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, add_zero]
        · simp only [h, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl fun j _ => hite j, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq Finset.univ i (fun _ =>
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) p *
          approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i) q)]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
  rw [hvv]
  have hcancel : ∀ a1 b1 c1 : ℝ, (a1 + c1) - (b1 + c1) = a1 - b1 := fun a1 b1 c1 => by ring
  rw [hcancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold approxProfile defectTensor outerProd
  simp only [PiLp.add_apply, PiLp.sub_apply]
  ring

private lemma fderiv_const_mul_any (c0 : ℝ) (f : Space3 → ℝ) (x : Space3) :
    fderiv ℝ (fun y : Space3 => c0 * f y) x = c0 • fderiv ℝ f x := by
  by_cases hc : c0 = 0
  · subst hc; simp
  · by_cases hd : DifferentiableAt ℝ f x
    · exact fderiv_const_mul hd c0
    · have hnd : ¬ DifferentiableAt ℝ (fun y : Space3 => c0 * f y) x := by
        intro h
        apply hd
        have h1 := h.const_mul c0⁻¹
        have heq : (fun y : Space3 => c0⁻¹ * (c0 * f y)) = f := by
          ext y; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rwa [heq] at h1
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd, smul_zero]

/-- Pointwise PDE decomposition of `∂_t V - Δ V + div F_V` into per-center `uStar` and `XMode` blocks. -/
private lemma multiApproxProfile_pt_decomp
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht_pos : 0 < t) (x : Space3) :
    deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t -
    laplacianVec (multiApproxProfile c θ cfg b t) x +
    divTensor (multiApproxFlux c θ cfg b t) x =
    ∑ i : Fin m,
      ((deriv (fun s : ℝ => uStar c s (x - cfg.centers i)) t -
        laplacianVec (fun y => uStar c t (y - cfg.centers i)) x +
        divTensor (fun y => outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i))) x) +
       (deriv (fun s : ℝ => XMode c (b i).1 s (x - cfg.centers i)) t -
        laplacianVec (fun y => XMode c (b i).1 t (y - cfg.centers i)) x +
        divTensor (fun y p q =>
          outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
          outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q) x)) := by
  -- Time derivative of `V`:
  have hdt_sum : deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t =
      ∑ i : Fin m, (deriv (fun s : ℝ => uStar c s (x - cfg.centers i)) t +
        deriv (fun s : ℝ => XMode c (b i).1 s (x - cfg.centers i)) t) := by
    unfold multiApproxProfile
    have hdiff_u : ∀ i : Fin m, DifferentiableAt ℝ (fun s : ℝ => uStar c s (x - cfg.centers i)) t := by
      intro i; unfold uStar
      have hs : DifferentiableAt ℝ Real.sqrt t := (Real.hasDerivAt_sqrt ht_pos.ne').differentiableAt
      have hi : DifferentiableAt ℝ (fun s : ℝ => (Real.sqrt s)⁻¹) t := hs.inv (Real.sqrt_pos.mpr ht_pos).ne'
      exact hi.smul ((c.U_smooth.differentiable (by simp) _).comp t (hi.smul_const (x - cfg.centers i)))
    have hdiff_X : ∀ i : Fin m, DifferentiableAt ℝ (fun s : ℝ => XMode c (b i).1 s (x - cfg.centers i)) t := by
      intro i; unfold XMode
      have hs : DifferentiableAt ℝ Real.sqrt t := (Real.hasDerivAt_sqrt ht_pos.ne').differentiableAt
      have hi : DifferentiableAt ℝ (fun s : ℝ => (Real.sqrt s)⁻¹) t := hs.inv (Real.sqrt_pos.mpr ht_pos).ne'
      have hp : DifferentiableAt ℝ (fun s : ℝ => (b i).1 * s ^ (c.lam - (1 / 2 : ℝ))) t :=
        (Real.differentiableAt_rpow_const_of_ne _ ht_pos.ne').const_mul _
      exact hp.smul ((c.Phi_smooth.differentiable (by simp) _).comp t (hi.smul_const (x - cfg.centers i)))
    have hdiff_uX : ∀ i : Fin m, DifferentiableAt ℝ
        (fun s : ℝ => uStar c s (x - cfg.centers i) + XMode c (b i).1 s (x - cfg.centers i)) t := fun i =>
      (hdiff_u i).add (hdiff_X i)
    have hdiff_i : ∀ i : Fin m, DifferentiableAt ℝ
        (fun s : ℝ => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 s (x - cfg.centers i)) t := fun i =>
      (hdiff_uX i).sub (differentiableAt_const _)
    rw [deriv_fun_sum fun i _ => hdiff_i i]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold approxProfile
    rw [deriv_fun_sub (hdiff_uX i) (differentiableAt_const _),
      deriv_fun_add (hdiff_u i) (hdiff_X i), deriv_const, sub_zero]
  -- Laplacian of `V`:
  have hlap_sum : laplacianVec (multiApproxProfile c θ cfg b t) x =
      ∑ i : Fin m, (laplacianVec (fun y => uStar c t (y - cfg.centers i)) x +
        laplacianVec (fun y => XMode c (b i).1 t (y - cfg.centers i)) x -
        laplacianVec (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (y - cfg.centers i)) x) := by
    have hlap_lin : ∀ {v1 v2 : Space3 → Space3}, ContDiff ℝ ∞ v1 → ContDiff ℝ ∞ v2 →
        laplacianVec (fun y => v1 y + v2 y) x = laplacianVec v1 x + laplacianVec v2 x := by
      intro v1 v2 hv1 hv2; ext p
      change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => (v1 w + v2 w) p) z) x =
        (∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => v1 w p) z) x) +
        (∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => v2 w p) z) x)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ∀ z : Space3, partialDerivScalar k (fun w => (v1 w + v2 w) p) z =
          partialDerivScalar k (fun w => v1 w p) z + partialDerivScalar k (fun w => v2 w p) z := fun z => by
        unfold partialDerivScalar
        have hd1 : DifferentiableAt ℝ (fun w : Space3 => v1 w p) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hv1).differentiable (by simp) z
        have hd2 : DifferentiableAt ℝ (fun w : Space3 => v2 w p) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hv2).differentiable (by simp) z
        have heq : (fun w : Space3 => (v1 w + v2 w) p) = fun w => v1 w p + v2 w p := by ext w; rfl
        rw [heq, fderiv_fun_add hd1 hd2]; rfl
      simp_rw [h1]
      have hd1' : DifferentiableAt ℝ (fun z : Space3 => partialDerivScalar k (fun w => v1 w p) z) x :=
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hv1).fderiv_right (m := (1 : ℕ∞)) (by simp))).differentiable (by simp) x
      have hd2' : DifferentiableAt ℝ (fun z : Space3 => partialDerivScalar k (fun w => v2 w p) z) x :=
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hv2).fderiv_right (m := (1 : ℕ∞)) (by simp))).differentiable (by simp) x
      change fderiv ℝ (fun z : Space3 =>
          partialDerivScalar k (fun w => v1 w p) z + partialDerivScalar k (fun w => v2 w p) z) x (basis3 k) =
        fderiv ℝ (fun z : Space3 => partialDerivScalar k (fun w => v1 w p) z) x (basis3 k) +
        fderiv ℝ (fun z : Space3 => partialDerivScalar k (fun w => v2 w p) z) x (basis3 k)
      rw [fderiv_fun_add hd1' hd2']; rfl
    have hlap_sub : ∀ {v1 v2 : Space3 → Space3}, ContDiff ℝ ∞ v1 → ContDiff ℝ ∞ v2 →
        laplacianVec (fun y => v1 y - v2 y) x = laplacianVec v1 x - laplacianVec v2 x := by
      intro v1 v2 hv1 hv2; ext p
      change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => (v1 w - v2 w) p) z) x =
        (∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => v1 w p) z) x) -
        (∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => v2 w p) z) x)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ∀ z : Space3, partialDerivScalar k (fun w => (v1 w - v2 w) p) z =
          partialDerivScalar k (fun w => v1 w p) z - partialDerivScalar k (fun w => v2 w p) z := fun z => by
        unfold partialDerivScalar
        have hd1 : DifferentiableAt ℝ (fun w : Space3 => v1 w p) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hv1).differentiable (by simp) z
        have hd2 : DifferentiableAt ℝ (fun w : Space3 => v2 w p) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hv2).differentiable (by simp) z
        have heq : (fun w : Space3 => (v1 w - v2 w) p) = fun w => v1 w p - v2 w p := by ext w; rfl
        rw [heq, fderiv_fun_sub hd1 hd2]; rfl
      simp_rw [h1]
      have hd1' : DifferentiableAt ℝ (fun z : Space3 => partialDerivScalar k (fun w => v1 w p) z) x :=
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hv1).fderiv_right (m := (1 : ℕ∞)) (by simp))).differentiable (by simp) x
      have hd2' : DifferentiableAt ℝ (fun z : Space3 => partialDerivScalar k (fun w => v2 w p) z) x :=
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hv2).fderiv_right (m := (1 : ℕ∞)) (by simp))).differentiable (by simp) x
      change fderiv ℝ (fun z : Space3 =>
          partialDerivScalar k (fun w => v1 w p) z - partialDerivScalar k (fun w => v2 w p) z) x (basis3 k) =
        fderiv ℝ (fun z : Space3 => partialDerivScalar k (fun w => v1 w p) z) x (basis3 k) -
        fderiv ℝ (fun z : Space3 => partialDerivScalar k (fun w => v2 w p) z) x (basis3 k)
      rw [fderiv_fun_sub hd1' hd2']; rfl
    have hlap_finset : ∀ (s : Finset (Fin m)) (f : Fin m → Space3 → Space3),
        (∀ i ∈ s, ContDiff ℝ ∞ (f i)) →
        laplacianVec (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, laplacianVec (f i) x := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h0 : (fun y : Space3 => ∑ i ∈ (∅ : Finset (Fin m)), f i y) = fun _ => 0 := by
          funext y; simp
        rw [h0, Finset.sum_empty]
        ext p; simp [laplacianVec, laplacianScalar, divVec, gradScalar, partialDerivScalar]
      | insert a s ha ih =>
        have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
        have hfs : ContDiff ℝ ∞ (fun y => ∑ i ∈ s, f i y) :=
          ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
        have h1 : (fun y : Space3 => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y :=
          funext fun y => Finset.sum_insert ha
        rw [h1, hlap_lin hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]
    unfold multiApproxProfile
    rw [hlap_finset Finset.univ (fun i y => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (y - cfg.centers i))
      fun i _ => (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht_pos).1.comp (contDiff_id.sub contDiff_const)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu_sm : ContDiff ℝ ∞ (fun y : Space3 => uStar c t (y - cfg.centers i)) := by
      unfold uStar
      exact ((c.U_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
        (Real.sqrt t)⁻¹).comp (contDiff_id.sub contDiff_const)
    have hX_sm : ContDiff ℝ ∞ (fun y : Space3 => XMode c (b i).1 t (y - cfg.centers i)) := by
      unfold XMode
      exact ((c.Phi_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
        ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ)))).comp (contDiff_id.sub contDiff_const)
    have hW_sm : ContDiff ℝ ∞ (fun y : Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (y - cfg.centers i)) :=
      (cutoffTail_contDiff' c θ (cfg.radii_pos i)).comp (contDiff_id.sub contDiff_const)
    unfold approxProfile
    rw [hlap_sub (hu_sm.add hX_sm) hW_sm, hlap_lin hu_sm hX_sm]
  -- Divergence of `F_V`:
  have hdivF_sum : divTensor (multiApproxFlux c θ cfg b t) x =
      ∑ i : Fin m, (divTensor (fun y => outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i))) x +
        divTensor (fun y p q =>
          outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
          outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q) x -
        laplacianVec (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (y - cfg.centers i)) x) := by
    ext p
    have hsum_app : ∀ (f : Fin m → Space3), (∑ i : Fin m, f i) p = ∑ i : Fin m, (f i) p := by
      intro f
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
    rw [hsum_app]
    change ∑ q : Fin 3, partialDerivScalar q (fun y => multiApproxFlux c θ cfg b t y p q) x =
      ∑ i : Fin m, _
    have hterm_q : ∀ q : Fin 3,
        partialDerivScalar q (fun y => multiApproxFlux c θ cfg b t y p q) x =
        ∑ i : Fin m,
          (partialDerivScalar q (fun y => outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q) x +
           partialDerivScalar q (fun y =>
             outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
             outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q) x -
           partialDerivScalar q (fun y =>
             partialDerivScalar q (fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z - cfg.centers i) p) y) x) := by
      intro q
      have hfn : (fun y : Space3 => multiApproxFlux c θ cfg b t y p q) =
          fun y => ∑ i : Fin m,
            ((outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q +
              (outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
               outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q)) -
             partialDerivScalar q (fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z - cfg.centers i) p) y) := by
        ext y
        rw [multiApproxFlux_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hshW : partialDerivScalar q (fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z - cfg.centers i) p) y =
            partialDerivScalar q (fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) z p) (y - cfg.centers i) := by
          unfold partialDerivScalar
          have h1 : (fun z : Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z - cfg.centers i) p) =
              fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z + (-cfg.centers i)) p := by
            ext z; simp [sub_eq_add_neg]
          rw [h1]
          have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := y)
            (f := fun z : Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii i)) z p) (-cfg.centers i)
          have happ := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 q)) hfd
          simpa [sub_eq_add_neg] using happ
        rw [hshW]; ring
      rw [hfn]
      have hu_sm : ∀ i : Fin m, ContDiff ℝ ∞ (fun y : Space3 => uStar c t (y - cfg.centers i)) := fun i => by
        unfold uStar
        exact ((c.U_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
          (Real.sqrt t)⁻¹).comp (contDiff_id.sub contDiff_const)
      have hX_sm : ∀ i : Fin m, ContDiff ℝ ∞ (fun y : Space3 => XMode c (b i).1 t (y - cfg.centers i)) := fun i => by
        unfold XMode
        exact ((c.Phi_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
          ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ)))).comp (contDiff_id.sub contDiff_const)
      have hW_sm : ∀ i : Fin m, ContDiff ℝ ∞ (fun y : Space3 =>
          cutoffTail c.U0 (θ.dilate (cfg.radii i)) (y - cfg.centers i)) := fun i =>
        (cutoffTail_contDiff' c θ (cfg.radii_pos i)).comp (contDiff_id.sub contDiff_const)
      have hpi : ∀ {f : Space3 → Space3} (j : Fin 3), ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun y => f y j) :=
        fun j hf => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hf
      have hd1 : ∀ i : Fin m, ContDiff ℝ ∞ (fun y : Space3 =>
          outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q) := fun i =>
        (hpi p (hu_sm i)).mul (hpi q (hu_sm i))
      have hd2 : ∀ i : Fin m, ContDiff ℝ ∞ (fun y : Space3 =>
          outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
          outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q) := fun i =>
        ((hpi p (hu_sm i)).mul (hpi q (hX_sm i))).add ((hpi p (hX_sm i)).mul (hpi q (hu_sm i)))
      have hd3 : ∀ i : Fin m, ContDiff ℝ ∞ (fun y : Space3 =>
          partialDerivScalar q (fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z - cfg.centers i) p) y) := fun i =>
        (ContinuousLinearMap.apply ℝ ℝ (basis3 q)).contDiff.comp ((hpi p (hW_sm i)).fderiv_right (by simp))
      have h12 : ∀ i : Fin m, ContDiff ℝ ∞ (fun y : Space3 =>
          outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q +
          (outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
           outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q)) :=
        fun i => (hd1 i).add (hd2 i)
      have hsum_fd : HasFDerivAt (fun y : Space3 => ∑ i : Fin m,
          ((outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q +
            (outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
             outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q)) -
           partialDerivScalar q (fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z - cfg.centers i) p) y))
          (∑ i : Fin m, fderiv ℝ (fun y : Space3 =>
            ((outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q +
              (outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
               outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q)) -
             partialDerivScalar q (fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z - cfg.centers i) p) y)) x) x :=
        HasFDerivAt.fun_sum fun i _ => ((h12 i).sub (hd3 i)).differentiable (by simp) x |>.hasFDerivAt
      change fderiv ℝ (fun y : Space3 => ∑ i : Fin m,
          ((outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q +
            (outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
             outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q)) -
           partialDerivScalar q (fun z => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (z - cfg.centers i) p) y)) x (basis3 q) = _
      rw [hsum_fd.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_fun_sub ((h12 i).differentiable (by simp) x) ((hd3 i).differentiable (by simp) x),
        fderiv_fun_add ((hd1 i).differentiable (by simp) x) ((hd2 i).differentiable (by simp) x)]
      rfl
    simp_rw [hterm_q]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply, PiLp.add_apply, divTensor, laplacianVec, laplacianScalar, divVec,
      gradScalar, WithLp.equiv_symm_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hdt_sum, hlap_sum, hdivF_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by abel

private lemma uStar_shifted_smooth_and_orth
    (c : CIJPProfileData) (center : Space3) {t : ℝ} (ht_pos : 0 < t)
    {ηt : Space3 → Space3} (hηt_sol : IsSmoothCompactSolenoidal ηt) :
    let GU : Space3 → Space3 := fun x =>
      deriv (fun s : ℝ => uStar c s (x - center)) t -
      laplacianVec (fun y => uStar c t (y - center)) x +
      divTensor (fun y => outerProd (uStar c t (y - center)) (uStar c t (y - center))) x
    ContDiff ℝ ∞ GU ∧ ∫ x : Space3, inner ℝ (GU x) (ηt x) = 0 := by
  dsimp only
  let GU : Space3 → Space3 := fun x =>
    deriv (fun s : ℝ => uStar c s (x - center)) t -
    laplacianVec (fun y => uStar c t (y - center)) x +
    divTensor (fun y => outerProd (uStar c t (y - center)) (uStar c t (y - center))) x
  have hV_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  have hGU_sm : ContDiff ℝ ∞ GU := by
    have h1 : ContDiff ℝ ∞ (fun x : Space3 => deriv (fun s : ℝ => uStar c s (x - center)) t) := by
      have hst_u : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - center))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
        unfold uStar
        have hsqrt : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => Real.sqrt tx.1) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          ContDiffOn.sqrt contDiffOn_fst fun tx htx => htx.1.ne'
        have hinv : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          hsqrt.inv fun tx htx => (Real.sqrt_pos.mpr htx.1).ne'
        exact hinv.smul (c.U_smooth.comp_contDiffOn (hinv.smul (contDiffOn_snd.sub contDiffOn_const)))
      have hfd_st : ContDiffOn ℝ ∞ (fderiv ℝ (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - center)))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := hst_u.fderiv_of_isOpen hV_open (by simp)
      have hcomp : ContDiff ℝ ∞ (fun x : Space3 =>
          fderiv ℝ (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - center)) (t, x) ((1 : ℝ), (0 : Space3))) := by
        have hpair : ContDiffOn ℝ ∞ (fun x : Space3 => (t, x)) Set.univ :=
          contDiffOn_const.prodMk contDiffOn_id
        have hmaps : Set.MapsTo (fun x : Space3 => (t, x)) Set.univ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          fun x _ => ⟨ht_pos, Set.mem_univ x⟩
        have hc : ContDiffOn ℝ ∞ (fun x : Space3 =>
            fderiv ℝ (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - center)) (t, x) ((1 : ℝ), (0 : Space3))) Set.univ :=
          (ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).contDiff.comp_contDiffOn
            (hfd_st.comp hpair hmaps)
        exact contDiffOn_univ.mp hc
      have heq : (fun x : Space3 => deriv (fun s : ℝ => uStar c s (x - center)) t) =
          fun x => fderiv ℝ (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - center)) (t, x) ((1 : ℝ), (0 : Space3)) := by
        funext x
        have hfd := (hst_u.contDiffAt (x := (t, x)) (hV_open.mem_nhds ⟨ht_pos, Set.mem_univ x⟩)).differentiableAt (by simp) |>.hasFDerivAt
        have hpair : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Space3)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
        exact (hfd.comp_hasDerivAt t hpair).deriv
      rw [heq]; exact hcomp
    have hu_sm : ContDiff ℝ ∞ (fun y : Space3 => uStar c t (y - center)) := by
      unfold uStar
      exact ((c.U_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
        (Real.sqrt t)⁻¹).comp (contDiff_id.sub contDiff_const)
    have hpd : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
        ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hf =>
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))
    have h2 : ContDiff ℝ ∞ (laplacianVec (fun y => uStar c t (y - center))) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun p => ?_)
      change ContDiff ℝ ∞ (fun y => ∑ k : Fin 3,
        partialDerivScalar k (fun z => partialDerivScalar k (fun w => uStar c t (w - center) p) z) y)
      exact ContDiff.sum fun k _ => hpd _ k (hpd _ k ((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hu_sm))
    have h3 : ContDiff ℝ ∞ (divTensor (fun y => outerProd (uStar c t (y - center)) (uStar c t (y - center)))) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun p => ?_)
      exact ContDiff.sum fun q _ => hpd _ q
        (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hu_sm).mul
         ((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp hu_sm))
    exact (h1.sub h2).add h3
  refine ⟨hGU_sm, ?_⟩
  have hGU_grad : ∀ x : Space3,
      gradScalar (fun y => -(t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • (y - center)))) x = GU x := by
    intro x
    have hns := c.uStar_solves_NS t ht_pos (x - center)
    have hsh_grad : gradScalar (fun y => -(t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • (y - center)))) x =
        -gradScalar (fun y => t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • y)) (x - center) := by
      ext p
      change partialDerivScalar p (fun y => -(t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • (y - center)))) x =
        -(partialDerivScalar p (fun y => t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • y)) (x - center))
      unfold partialDerivScalar
      rw [fderiv_fun_neg]
      have h1 : (fun y : Space3 => t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • (y - center))) =
          fun y => t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • (y + (-center))) := by
        ext y; simp [sub_eq_add_neg]
      rw [h1]
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := x)
        (f := fun y : Space3 => t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • y)) (-center)
      have happ := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 p)) hfd
      simp only [neg_apply, sub_eq_add_neg] at happ ⊢
      rw [happ]
    have hsh_lap : laplacianVec (fun y => uStar c t (y - center)) x =
        laplacianVec (uStar c t) (x - center) := by
      ext p
      change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => uStar c t (w - center) p) z) x =
        ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => uStar c t w p) z) (x - center)
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinner1 : ∀ z : Space3,
          partialDerivScalar k (fun w => uStar c t (w - center) p) z =
          partialDerivScalar k (fun w => uStar c t w p) (z - center) := fun z => by
        unfold partialDerivScalar
        have h1 : (fun w : Space3 => uStar c t (w - center) p) =
            fun w => uStar c t (w + (-center)) p := by ext w; simp [sub_eq_add_neg]
        rw [h1]
        have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := z)
          (f := fun w : Space3 => uStar c t w p) (-center)
        simpa [sub_eq_add_neg] using congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 k)) hfd
      simp_rw [hinner1]
      change fderiv ℝ (fun z : Space3 => partialDerivScalar k (fun w => uStar c t w p) (z - center)) x (basis3 k) =
        fderiv ℝ (fun z : Space3 => partialDerivScalar k (fun w => uStar c t w p) z) (x - center) (basis3 k)
      have h1 : (fun z : Space3 => partialDerivScalar k (fun w => uStar c t w p) (z - center)) =
          fun z => partialDerivScalar k (fun w => uStar c t w p) (z + (-center)) := by
        ext z; simp [sub_eq_add_neg]
      rw [h1]
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := x)
        (f := fun z : Space3 => partialDerivScalar k (fun w => uStar c t w p) z) (-center)
      simpa [sub_eq_add_neg] using congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 k)) hfd
    have hsh_div : divTensor (fun y => outerProd (uStar c t (y - center)) (uStar c t (y - center))) x =
        divTensor (fun y => outerProd (uStar c t y) (uStar c t y)) (x - center) := by
      ext p
      change ∑ q : Fin 3, partialDerivScalar q (fun y => outerProd (uStar c t (y - center)) (uStar c t (y - center)) p q) x =
        ∑ q : Fin 3, partialDerivScalar q (fun y => outerProd (uStar c t y) (uStar c t y) p q) (x - center)
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold partialDerivScalar
      have h1 : (fun y : Space3 => outerProd (uStar c t (y - center)) (uStar c t (y - center)) p q) =
          fun y => outerProd (uStar c t (y + (-center))) (uStar c t (y + (-center))) p q := by
        ext y; simp [sub_eq_add_neg]
      rw [h1]
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := x)
        (f := fun y : Space3 => outerProd (uStar c t y) (uStar c t y) p q) (-center)
      simpa [sub_eq_add_neg] using congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 q)) hfd
    rw [hsh_grad]
    dsimp only [GU]
    rw [hsh_lap, hsh_div]
    unfold uStar at *
    exact (eq_neg_of_add_eq_zero_left hns).symm
  exact integral_inner_gradScalar_solenoidal_eq_zero hGU_sm ⟨_, hGU_grad⟩ hηt_sol

private lemma XMode_shifted_smooth_and_orth
    (c : CIJPProfileData) (center : Space3) (b0 : ℝ) {t : ℝ} (ht_pos : 0 < t)
    {ηt : Space3 → Space3} (hηt_sol : IsSmoothCompactSolenoidal ηt) :
    let GX : Space3 → Space3 := fun x =>
      deriv (fun s : ℝ => XMode c b0 s (x - center)) t -
      laplacianVec (fun y => XMode c b0 t (y - center)) x +
      divTensor (fun y p q =>
        outerProd (uStar c t (y - center)) (XMode c b0 t (y - center)) p q +
        outerProd (XMode c b0 t (y - center)) (uStar c t (y - center)) p q) x
    ContDiff ℝ ∞ GX ∧ ∫ x : Space3, inner ℝ (GX x) (ηt x) = 0 := by
  dsimp only
  let GX : Space3 → Space3 := fun x =>
    deriv (fun s : ℝ => XMode c b0 s (x - center)) t -
    laplacianVec (fun y => XMode c b0 t (y - center)) x +
    divTensor (fun y p q =>
      outerProd (uStar c t (y - center)) (XMode c b0 t (y - center)) p q +
      outerProd (XMode c b0 t (y - center)) (uStar c t (y - center)) p q) x
  have hV_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  have hGX_sm : ContDiff ℝ ∞ GX := by
    have h1 : ContDiff ℝ ∞ (fun x : Space3 => deriv (fun s : ℝ => XMode c b0 s (x - center)) t) := by
      have hst_X : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => XMode c b0 tx.1 (tx.2 - center))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
        unfold XMode
        have hsqrt : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => Real.sqrt tx.1) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          ContDiffOn.sqrt contDiffOn_fst fun tx htx => htx.1.ne'
        have hinv : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          hsqrt.inv fun tx htx => (Real.sqrt_pos.mpr htx.1).ne'
        have hpow : ContDiffOn ℝ ∞ (fun tx : ℝ × Space3 => b0 * tx.1 ^ (c.lam - (1 / 2 : ℝ)))
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          contDiffOn_const.mul (contDiffOn_fst.rpow_const_of_ne fun tx htx => htx.1.ne')
        exact hpow.smul (c.Phi_smooth.comp_contDiffOn (hinv.smul (contDiffOn_snd.sub contDiffOn_const)))
      have hfd_st : ContDiffOn ℝ ∞ (fderiv ℝ (fun tx : ℝ × Space3 => XMode c b0 tx.1 (tx.2 - center)))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := hst_X.fderiv_of_isOpen hV_open (by simp)
      have hcomp : ContDiff ℝ ∞ (fun x : Space3 =>
          fderiv ℝ (fun tx : ℝ × Space3 => XMode c b0 tx.1 (tx.2 - center)) (t, x) ((1 : ℝ), (0 : Space3))) := by
        have hpair : ContDiffOn ℝ ∞ (fun x : Space3 => (t, x)) Set.univ :=
          contDiffOn_const.prodMk contDiffOn_id
        have hmaps : Set.MapsTo (fun x : Space3 => (t, x)) Set.univ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          fun x _ => ⟨ht_pos, Set.mem_univ x⟩
        have hc : ContDiffOn ℝ ∞ (fun x : Space3 =>
            fderiv ℝ (fun tx : ℝ × Space3 => XMode c b0 tx.1 (tx.2 - center)) (t, x) ((1 : ℝ), (0 : Space3))) Set.univ :=
          (ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).contDiff.comp_contDiffOn
            (hfd_st.comp hpair hmaps)
        exact contDiffOn_univ.mp hc
      have heq : (fun x : Space3 => deriv (fun s : ℝ => XMode c b0 s (x - center)) t) =
          fun x => fderiv ℝ (fun tx : ℝ × Space3 => XMode c b0 tx.1 (tx.2 - center)) (t, x) ((1 : ℝ), (0 : Space3)) := by
        funext x
        have hfd := (hst_X.contDiffAt (x := (t, x)) (hV_open.mem_nhds ⟨ht_pos, Set.mem_univ x⟩)).differentiableAt (by simp) |>.hasFDerivAt
        have hpair : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Space3)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
        exact (hfd.comp_hasDerivAt t hpair).deriv
      rw [heq]; exact hcomp
    have hu_sm : ContDiff ℝ ∞ (fun y : Space3 => uStar c t (y - center)) := by
      unfold uStar
      exact ((c.U_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
        (Real.sqrt t)⁻¹).comp (contDiff_id.sub contDiff_const)
    have hX_sm : ContDiff ℝ ∞ (fun y : Space3 => XMode c b0 t (y - center)) := by
      unfold XMode
      exact ((c.Phi_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
        (b0 * t ^ (c.lam - (1 / 2 : ℝ)))).comp (contDiff_id.sub contDiff_const)
    have hpd : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
        ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hf =>
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))
    have h2 : ContDiff ℝ ∞ (laplacianVec (fun y => XMode c b0 t (y - center))) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun p => ?_)
      change ContDiff ℝ ∞ (fun y => ∑ k : Fin 3,
        partialDerivScalar k (fun z => partialDerivScalar k (fun w => XMode c b0 t (w - center) p) z) y)
      exact ContDiff.sum fun k _ => hpd _ k (hpd _ k ((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hX_sm))
    have h3 : ContDiff ℝ ∞ (divTensor (fun y p q =>
        outerProd (uStar c t (y - center)) (XMode c b0 t (y - center)) p q +
        outerProd (XMode c b0 t (y - center)) (uStar c t (y - center)) p q)) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun p => ?_)
      exact ContDiff.sum fun q _ => hpd _ q
        ((((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hu_sm).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp hX_sm)).add
         (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hX_sm).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp hu_sm)))
    exact (h1.sub h2).add h3
  -- Show each `GU` and `GX` is smooth and a pointwise `gradScalar`, hence orthogonal to `η(t, ·)`!
  refine ⟨hGX_sm, ?_⟩
  have hGX_grad : ∀ x : Space3,
      gradScalar (fun y => -(b0 * (t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • (y - center))))) x = GX x := by
    intro x
    have hlin := c.XMode_solves_linear t ht_pos (x - center)
    have hsh_grad : gradScalar (fun y => -(b0 * (t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • (y - center))))) x =
        -(b0 • gradScalar (fun y => t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • y)) (x - center)) := by
      ext p
      change partialDerivScalar p (fun y => -(b0 * (t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • (y - center))))) x =
        -(b0 * partialDerivScalar p (fun y => t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • y)) (x - center))
      unfold partialDerivScalar
      rw [fderiv_fun_neg, fderiv_const_mul_any]
      have h1 : (fun y : Space3 => t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • (y - center))) =
          fun y => t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • (y + (-center))) := by
        ext y; simp [sub_eq_add_neg]
      rw [h1]
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := x)
        (f := fun y : Space3 => t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • y)) (-center)
      have happ := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 p)) hfd
      simp only [neg_apply, smul_apply, smul_eq_mul, sub_eq_add_neg] at happ ⊢
      rw [happ]
    -- Factor `b0` out of `GX x`
    have hGX_fac : GX x = b0 •
        (deriv (fun s : ℝ => s ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt s)⁻¹ • (x - center))) t -
         laplacianVec (fun y => t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) (x - center) +
         divTensor (fun y p q =>
           outerProd ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y))
             (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) p q +
           outerProd (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y))
             ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)) p q) (x - center)) := by
      dsimp only [GX]
      have hdt_fac : deriv (fun s : ℝ => XMode c b0 s (x - center)) t =
          b0 • deriv (fun s : ℝ => s ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt s)⁻¹ • (x - center))) t := by
        have hfn : (fun s : ℝ => XMode c b0 s (x - center)) =
            fun s => b0 • (s ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt s)⁻¹ • (x - center))) :=
          funext fun s => by unfold XMode; rw [mul_smul]
        have hdiff_base : DifferentiableAt ℝ
            (fun s : ℝ => s ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt s)⁻¹ • (x - center))) t := by
          have hs : DifferentiableAt ℝ Real.sqrt t := (Real.hasDerivAt_sqrt ht_pos.ne').differentiableAt
          have hi : DifferentiableAt ℝ (fun s : ℝ => (Real.sqrt s)⁻¹) t := hs.inv (Real.sqrt_pos.mpr ht_pos).ne'
          have hp : DifferentiableAt ℝ (fun s : ℝ => s ^ (c.lam - (1 / 2 : ℝ))) t :=
            Real.differentiableAt_rpow_const_of_ne _ ht_pos.ne'
          exact hp.smul ((c.Phi_smooth.differentiable (by simp) _).comp t (hi.smul_const (x - center)))
        rw [hfn]
        exact (hdiff_base.hasDerivAt.const_smul b0).deriv
      have hlap_fac : laplacianVec (fun y => XMode c b0 t (y - center)) x =
          b0 • laplacianVec (fun y => t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) (x - center) := by
        ext p
        change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => XMode c b0 t (w - center) p) z) x =
          b0 * ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • w)) p) z) (x - center)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ∀ z : Space3,
            partialDerivScalar k (fun w => XMode c b0 t (w - center) p) z =
            b0 * partialDerivScalar k (fun w => (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • w)) p) (z - center) := fun z => by
          unfold partialDerivScalar
          have hfn : (fun w : Space3 => XMode c b0 t (w - center) p) =
              fun w => b0 * (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • (w + (-center)))) p := by
            ext w; unfold XMode; simp [PiLp.smul_apply, mul_assoc, sub_eq_add_neg]
          rw [hfn, fderiv_const_mul_any]
          have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := z)
            (f := fun w : Space3 => (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • w)) p) (-center)
          have happ := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 k)) hfd
          simp only [smul_apply, smul_eq_mul, sub_eq_add_neg] at happ ⊢
          rw [happ]
        simp_rw [h1]
        change fderiv ℝ (fun z : Space3 => b0 * partialDerivScalar k (fun w =>
            (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • w)) p) (z - center)) x (basis3 k) =
          b0 * fderiv ℝ (fun z : Space3 => partialDerivScalar k (fun w =>
            (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • w)) p) z) (x - center) (basis3 k)
        rw [fderiv_const_mul_any]
        have hfn2 : (fun z : Space3 => partialDerivScalar k (fun w => (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • w)) p) (z - center)) =
            fun z => partialDerivScalar k (fun w => (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • w)) p) (z + (-center)) := by
          ext z; simp [sub_eq_add_neg]
        rw [hfn2]
        have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := x)
          (f := fun z : Space3 => partialDerivScalar k (fun w => (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • w)) p) z) (-center)
        have happ := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 k)) hfd
        simp only [smul_apply, smul_eq_mul, sub_eq_add_neg] at happ ⊢
        rw [happ]
      have hdiv_fac : divTensor (fun y p q =>
            outerProd (uStar c t (y - center)) (XMode c b0 t (y - center)) p q +
            outerProd (XMode c b0 t (y - center)) (uStar c t (y - center)) p q) x =
          b0 • divTensor (fun y p q =>
            outerProd ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y))
              (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) p q +
            outerProd (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y))
              ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)) p q) (x - center) := by
        ext p
        change ∑ q : Fin 3, partialDerivScalar q (fun y =>
            outerProd (uStar c t (y - center)) (XMode c b0 t (y - center)) p q +
            outerProd (XMode c b0 t (y - center)) (uStar c t (y - center)) p q) x =
          b0 * ∑ q : Fin 3, partialDerivScalar q (fun y =>
            outerProd ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y))
              (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) p q +
            outerProd (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y))
              ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)) p q) (x - center)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        unfold partialDerivScalar
        have hfn : (fun y : Space3 =>
            outerProd (uStar c t (y - center)) (XMode c b0 t (y - center)) p q +
            outerProd (XMode c b0 t (y - center)) (uStar c t (y - center)) p q) =
            fun y => b0 * (
              outerProd ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • (y + (-center))))
                (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • (y + (-center)))) p q +
              outerProd (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • (y + (-center))))
                ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • (y + (-center)))) p q) := by
          ext y; unfold uStar XMode outerProd; simp [PiLp.smul_apply, sub_eq_add_neg]; ring
        rw [hfn, fderiv_const_mul_any]
        have hfd := fderiv_comp_add_right (𝕜 := ℝ) (x := x)
          (f := fun y : Space3 =>
            outerProd ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y))
              (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) p q +
            outerProd (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y))
              ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)) p q) (-center)
        have happ := congrArg (fun L : Space3 →L[ℝ] ℝ => L (basis3 q)) hfd
        simp only [smul_apply, smul_eq_mul, sub_eq_add_neg] at happ ⊢
        rw [happ]
      rw [hdt_fac, hlap_fac, hdiv_fac, smul_add, smul_sub]
    rw [hsh_grad, hGX_fac]
    have hlin' := eq_neg_of_add_eq_zero_left hlin
    rw [hlin', smul_neg]
  exact integral_inner_gradScalar_solenoidal_eq_zero hGX_sm ⟨_, hGX_grad⟩ hηt_sol

/-- Pointwise-in-time solenoidal orthogonality of `∂_t V - Δ V + div F_V` for `t > 0`. -/
private lemma multiApproxProfile_slice_orth
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht_pos : 0 < t)
    (hdtV_cont : ContinuousOn (fun tx : ℝ × Space3 =>
      deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)))
    {ηt : Space3 → Space3} (hηt_sol : IsSmoothCompactSolenoidal ηt)
    (hs_lap : Integrable (fun x : Space3 => -inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec ηt x)))
    (hs_flux : Integrable (fun x : Space3 => -∑ p : Fin 3, ∑ q : Fin 3,
      multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => ηt y p) x)) :
    (∫ x : Space3, inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (ηt x)) +
    (∫ x : Space3, (-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec ηt x)
        - ∑ p : Fin 3, ∑ q : Fin 3,
            multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => ηt y p) x)) = 0 := by
  have hV_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  have hV_sm : ContDiff ℝ ∞ (multiApproxProfile c θ cfg b t) := by
    unfold multiApproxProfile
    exact ContDiff.sum fun i _ =>
      (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht_pos).1.comp (contDiff_id.sub contDiff_const)
  have hF_sm : ∀ p q : Fin 3, ContDiff ℝ ∞ (fun x : Space3 => multiApproxFlux c θ cfg b t x p q) := by
    intro p q
    simp_rw [multiApproxFlux_eq_sum c θ cfg b t _ p q]
    refine ContDiff.sum fun i _ => ?_
    have hu_sm : ContDiff ℝ ∞ (fun x : Space3 => uStar c t (x - cfg.centers i)) := by
      unfold uStar
      exact ((c.U_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
        (Real.sqrt t)⁻¹).comp (contDiff_id.sub contDiff_const)
    have hX_sm : ContDiff ℝ ∞ (fun x : Space3 => XMode c (b i).1 t (x - cfg.centers i)) := by
      unfold XMode
      exact ((c.Phi_smooth.comp (contDiff_id.const_smul (Real.sqrt t)⁻¹)).const_smul
        ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ)))).comp (contDiff_id.sub contDiff_const)
    have hdW_sm : ContDiff ℝ ∞ (fun x : Space3 =>
        partialDerivScalar q (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii i)) y p) (x - cfg.centers i)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (basis3 q)).contDiff.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp
          (cutoffTail_contDiff' c θ (cfg.radii_pos i))).fderiv_right (by simp))).comp
        (contDiff_id.sub contDiff_const)
    have hpi : ∀ {f : Space3 → Space3} (j : Fin 3), ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun x => f x j) :=
      fun j hf => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hf
    exact ((((hpi p hu_sm).mul (hpi q hu_sm)).add ((hpi p hu_sm).mul (hpi q hX_sm))).add
      ((hpi p hX_sm).mul (hpi q hu_sm))).sub hdW_sm
  -- Rewrite spatial terms via `integral_inner_laplacianVec_eq` and `integral_inner_divTensor_eq_neg`
  have hsp_eq : ∫ x : Space3,
      (-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec ηt x)
        - ∑ p : Fin 3, ∑ q : Fin 3,
            multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => ηt y p) x) =
      ∫ x : Space3, inner ℝ (-laplacianVec (multiApproxProfile c θ cfg b t) x +
        divTensor (multiApproxFlux c θ cfg b t) x) (ηt x) := by
    have hsub_fn : ∀ x : Space3,
        -inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec ηt x) -
          ∑ p : Fin 3, ∑ q : Fin 3,
            multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => ηt y p) x =
        (-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec ηt x)) +
        (-∑ p : Fin 3, ∑ q : Fin 3,
          multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => ηt y p) x) := fun x => by ring
    simp_rw [hsub_fn]
    rw [integral_add hs_lap hs_flux, integral_neg, integral_neg,
      ← integral_inner_laplacianVec_eq hV_sm hηt_sol.1,
      ← integral_inner_divTensor_eq_neg hF_sm hηt_sol.1]
    have hlap_sm : ContDiff ℝ ∞ (laplacianVec (multiApproxProfile c θ cfg b t)) := by
      have hpd : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
          ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hf =>
        (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      change ContDiff ℝ ∞ (fun y => ∑ k : Fin 3,
        partialDerivScalar k (fun z => partialDerivScalar k (fun w => multiApproxProfile c θ cfg b t w i) z) y)
      exact ContDiff.sum fun k _ => hpd _ k (hpd _ k ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hV_sm))
    have hdivF_sm : ContDiff ℝ ∞ (divTensor (multiApproxFlux c θ cfg b t)) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun p => ?_)
      exact ContDiff.sum fun q _ => (ContinuousLinearMap.apply ℝ ℝ (basis3 q)).contDiff.comp
        ((hF_sm p q).fderiv_right (by simp))
    have hintL : Integrable (fun x : Space3 => inner ℝ (-laplacianVec (multiApproxProfile c θ cfg b t) x) (ηt x)) :=
      (hlap_sm.continuous.neg.inner hηt_sol.1.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hηt_sol.1.2.isCompact fun x hx =>
          subset_tsupport _ fun h0 => hx (by simp [h0]))
    have hintR : Integrable (fun x : Space3 => inner ℝ (divTensor (multiApproxFlux c θ cfg b t) x) (ηt x)) :=
      (hdivF_sm.continuous.inner hηt_sol.1.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hηt_sol.1.2.isCompact fun x hx =>
          subset_tsupport _ fun h0 => hx (by simp [h0]))
    simp_rw [inner_add_left]
    rw [integral_add hintL hintR]
    simp_rw [inner_neg_left, integral_neg]
  rw [hsp_eq]
  -- Combine into `∑ i, (∫ ⟨G_U_i, η t⟩ + ∫ ⟨G_X_i, η t⟩)` where each `G_U_i, G_X_i` is smooth and a pointwise `gradScalar`!
  let GU_i : Fin m → Space3 → Space3 := fun i x =>
    deriv (fun s : ℝ => uStar c s (x - cfg.centers i)) t -
    laplacianVec (fun y => uStar c t (y - cfg.centers i)) x +
    divTensor (fun y => outerProd (uStar c t (y - cfg.centers i)) (uStar c t (y - cfg.centers i))) x
  let GX_i : Fin m → Space3 → Space3 := fun i x =>
    deriv (fun s : ℝ => XMode c (b i).1 s (x - cfg.centers i)) t -
    laplacianVec (fun y => XMode c (b i).1 t (y - cfg.centers i)) x +
    divTensor (fun y p q =>
      outerProd (uStar c t (y - cfg.centers i)) (XMode c (b i).1 t (y - cfg.centers i)) p q +
      outerProd (XMode c (b i).1 t (y - cfg.centers i)) (uStar c t (y - cfg.centers i)) p q) x
  have hpt_decomp : ∀ x : Space3,
      deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t -
      laplacianVec (multiApproxProfile c θ cfg b t) x +
      divTensor (multiApproxFlux c θ cfg b t) x =
      ∑ i : Fin m, (GU_i i x + GX_i i x) :=
    fun x => multiApproxProfile_pt_decomp c θ cfg b ht_pos x
  -- Smoothness of `GU_i i` and `GX_i i`
  have hGU_sm : ∀ i : Fin m, ContDiff ℝ ∞ (GU_i i) :=
    fun i => (uStar_shifted_smooth_and_orth c (cfg.centers i) ht_pos hηt_sol).1
  have hGX_sm : ∀ i : Fin m, ContDiff ℝ ∞ (GX_i i) :=
    fun i => (XMode_shifted_smooth_and_orth c (cfg.centers i) (b i).1 ht_pos hηt_sol).1
  have hGU_orth : ∀ i : Fin m, ∫ x : Space3, inner ℝ (GU_i i x) (ηt x) = 0 :=
    fun i => (uStar_shifted_smooth_and_orth c (cfg.centers i) ht_pos hηt_sol).2
  have hGX_orth : ∀ i : Fin m, ∫ x : Space3, inner ℝ (GX_i i x) (ηt x) = 0 :=
    fun i => (XMode_shifted_smooth_and_orth c (cfg.centers i) (b i).1 ht_pos hηt_sol).2
  have hint_dt : Integrable (fun x : Space3 =>
      inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (ηt x)) := by
    have hpair : Continuous (fun x : Space3 => (t, x)) := continuous_const.prodMk continuous_id
    have hc : Continuous (fun x : Space3 => deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) := by
      simpa [Function.comp_def] using hdtV_cont.comp_continuous hpair fun x => ⟨ht_pos, Set.mem_univ x⟩
    exact (hc.inner hηt_sol.1.1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηt_sol.1.2.isCompact fun x hx =>
        subset_tsupport ηt fun h0 => hx (by simp [h0]))
  have hint_sp : Integrable (fun x : Space3 =>
      inner ℝ (-laplacianVec (multiApproxProfile c θ cfg b t) x +
        divTensor (multiApproxFlux c θ cfg b t) x) (ηt x)) := by
    have hlap_sm : ContDiff ℝ ∞ (laplacianVec (multiApproxProfile c θ cfg b t)) := by
      have hpd : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
          ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hf =>
        (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      change ContDiff ℝ ∞ (fun y => ∑ k : Fin 3,
        partialDerivScalar k (fun z => partialDerivScalar k (fun w => multiApproxProfile c θ cfg b t w i) z) y)
      exact ContDiff.sum fun k _ => hpd _ k (hpd _ k ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hV_sm))
    have hdivF_sm : ContDiff ℝ ∞ (divTensor (multiApproxFlux c θ cfg b t)) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun p => ?_)
      exact ContDiff.sum fun q _ => (ContinuousLinearMap.apply ℝ ℝ (basis3 q)).contDiff.comp
        ((hF_sm p q).fderiv_right (by simp))
    exact ((hlap_sm.continuous.neg.add hdivF_sm.continuous).inner hηt_sol.1.1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηt_sol.1.2.isCompact fun x hx =>
        subset_tsupport ηt fun h0 => hx (by simp [h0]))
  rw [← integral_add hint_dt hint_sp]
  have hcomb : ∀ x : Space3,
      inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (ηt x) +
      inner ℝ (-laplacianVec (multiApproxProfile c θ cfg b t) x +
        divTensor (multiApproxFlux c θ cfg b t) x) (ηt x) =
      ∑ i : Fin m, (inner ℝ (GU_i i x) (ηt x) + inner ℝ (GX_i i x) (ηt x)) := by
    intro x
    rw [← inner_add_left]
    have h1 : deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t +
        (-laplacianVec (multiApproxProfile c θ cfg b t) x + divTensor (multiApproxFlux c θ cfg b t) x) =
        deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t -
        laplacianVec (multiApproxProfile c θ cfg b t) x + divTensor (multiApproxFlux c θ cfg b t) x := by abel
    rw [h1, hpt_decomp x, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_add_left _ _ _
  simp_rw [hcomb]
  have hint_GU : ∀ i : Fin m, Integrable (fun x : Space3 => inner ℝ (GU_i i x) (ηt x)) := fun i =>
    ((hGU_sm i).continuous.inner hηt_sol.1.1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηt_sol.1.2.isCompact fun x hx =>
        subset_tsupport ηt fun h0 => hx (by simp [h0]))
  have hint_GX : ∀ i : Fin m, Integrable (fun x : Space3 => inner ℝ (GX_i i x) (ηt x)) := fun i =>
    ((hGX_sm i).continuous.inner hηt_sol.1.1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηt_sol.1.2.isCompact fun x hx =>
        subset_tsupport ηt fun h0 => hx (by simp [h0]))
  have hint_sum : ∀ i : Fin m, Integrable (fun x : Space3 =>
      inner ℝ (GU_i i x) (ηt x) + inner ℝ (GX_i i x) (ηt x)) := fun i => (hint_GU i).add (hint_GX i)
  rw [integral_finsetSum _ fun i _ => hint_sum i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_add (hint_GU i) (hint_GX i), hGU_orth i, hGX_orth i, add_zero]

/-- `V_H` solves `SatisfiesForcedHeatEq ε 1 (multiApproxFlux c θ cfg b) (fun t => (V_H t).1)`
for every `0 < ε < 1`. -/
private lemma multiApproxProfile_forced_heat
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    SatisfiesForcedHeatEq ε 1 (multiApproxFlux c θ cfg b) (fun t => (V_H t).1) := by
  refine ⟨fun s _ R _ => (Lp.memLp (V_H s).1).restrict (Metric.ball 0 R), fun s _ φ hφ => (V_H s).2 φ hφ, ?_⟩
  intro η hη_sm hη_supp hη_tsupp hη_div
  -- Extract compact time support `[a0, b0] ⊆ (ε, 1)`
  have htsupp_comp : IsCompact (tsupport η) := hη_supp.isCompact
  have hbound_t : ∃ a0 b0 : ℝ, ε < a0 ∧ a0 < b0 ∧ b0 < 1 ∧
      tsupport η ⊆ Set.Ioo a0 b0 ×ˢ (Set.univ : Set Space3) := by
    by_cases hemp : (tsupport η).Nonempty
    · have hfst_comp : IsCompact (Prod.fst '' tsupport η) := htsupp_comp.image continuous_fst
      have hfst_ne : (Prod.fst '' tsupport η).Nonempty := hemp.image Prod.fst
      rcases hfst_comp.exists_isMinOn hfst_ne continuousOn_id with ⟨t_min, ht_min_mem, ht_min_le⟩
      rcases hfst_comp.exists_isMaxOn hfst_ne continuousOn_id with ⟨t_max, ht_max_mem, ht_max_ge⟩
      rcases ht_min_mem with ⟨⟨t1, x1⟩, hm1, ht1⟩
      rcases ht_max_mem with ⟨⟨t2, x2⟩, hm2, ht2⟩
      dsimp only at ht1 ht2
      have hmin_gt : ε < t_min := ht1 ▸ (hη_tsupp hm1).1.1
      have hmax_lt : t_max < 1 := ht2 ▸ (hη_tsupp hm2).1.2
      have hle : t_min ≤ t_max := ht_min_le ⟨(t2, x2), hm2, ht2⟩
      refine ⟨(ε + t_min) / 2, (t_max + 1) / 2, by linarith, by linarith, by linarith, ?_⟩
      rintro ⟨t, x⟩ htx
      have h1 : t_min ≤ t := ht_min_le ⟨(t, x), htx, rfl⟩
      have h2 : t ≤ t_max := ht_max_ge ⟨(t, x), htx, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, Set.mem_univ x⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine ⟨(2 * ε + 1) / 3, (ε + 2) / 3, by linarith, by linarith, by linarith, by simp [hemp]⟩
  rcases hbound_t with ⟨a0, b0, hε_a0, ha0_b0, hb0_1, hη_ab⟩
  -- Replace `(V_H t).1` by `V t` inside the spatial integral for each `t ∈ (ε, 1)`
  have hreplace : ∀ t ∈ Set.Ioo ε 1,
      (∫ x : Space3,
        (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ p : Fin 3, ∑ q : Fin 3,
              multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x)) =
      (∫ x : Space3,
        (-inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ p : Fin 3, ∑ q : Fin 3,
              multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x)) := by
    intro t ht
    refine integral_congr_ae ?_
    filter_upwards [hV_ae t (lt_trans hε ht.1)] with x hx; rw [hx]
  rw [setIntegral_congr_fun measurableSet_Ioo hreplace]
  -- Smoothness of `V` on `(0, ∞) × ℝ³`
  have hV_st := multiApproxProfile_contDiffOn_spacetime c θ cfg b
  have hIoo_sub : Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) :=
    Set.prod_mono (fun t ht => lt_trans hε ht.1) Set.Subset.rfl
  have hV_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  -- Time derivative `∂_t V` on `(0, ∞) × ℝ³` is continuous
  have hdtV_cont : ContinuousOn (fun tx : ℝ × Space3 =>
      deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) := by
    have hfd_cont : ContinuousOn (fderiv ℝ (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      hV_st.continuousOn_fderiv_of_isOpen hV_open (by simp)
    have hcomp : ContinuousOn (fun tx : ℝ × Space3 =>
        fderiv ℝ (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2) tx (1, 0))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).continuous.comp_continuousOn hfd_cont
    refine hcomp.congr fun tx htx => ?_
    have hfd : HasFDerivAt (fun p : ℝ × Space3 => multiApproxProfile c θ cfg b p.1 p.2)
        (fderiv ℝ (fun p : ℝ × Space3 => multiApproxProfile c θ cfg b p.1 p.2) tx) tx :=
      (hV_st.contDiffAt (hV_open.mem_nhds htx)).differentiableAt (by simp) |>.hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ => (s, tx.2)) ((1 : ℝ), (0 : Space3)) tx.1 :=
      (hasDerivAt_id tx.1).prodMk (hasDerivAt_const tx.1 tx.2)
    exact (hfd.comp_hasDerivAt tx.1 hd).deriv
  -- Time derivative of `η` is continuous with compact support in `(a0, b0) × ℝ³`
  have hdtη_cont : Continuous (fun tx : ℝ × Space3 => timeDerivVec η tx.1 tx.2) := by
    have h1 : Continuous (fun tx : ℝ × Space3 => fderiv ℝ η tx ((1 : ℝ), (0 : Space3))) :=
      (ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).continuous.comp
        (hη_sm.continuous_fderiv (by simp))
    have heq : (fun tx : ℝ × Space3 => timeDerivVec η tx.1 tx.2) =
        fun tx => fderiv ℝ η tx ((1 : ℝ), (0 : Space3)) := by
      funext ⟨t, x⟩
      unfold timeDerivVec
      have hfd := (hη_sm.differentiable (by simp) (t, x)).hasFDerivAt
      have hd : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Space3)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact (hfd.comp_hasDerivAt t hd).deriv
    rw [heq]; exact h1
  have hdtη_supp : tsupport (fun tx : ℝ × Space3 => timeDerivVec η tx.1 tx.2) ⊆ tsupport η := by
    intro tx htx
    by_contra hnot
    have heq : η =ᶠ[𝓝 tx] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with p hp
      exact image_eq_zero_of_notMem_tsupport hp
    have hzero : (fun p : ℝ × Space3 => timeDerivVec η p.1 p.2) =ᶠ[𝓝 tx] 0 := by
      filter_upwards [heq.eventually_nhds] with p hp
      change deriv (fun s => η (s, p.2)) p.1 = 0
      have hline : (fun s : ℝ => η (s, p.2)) =ᶠ[𝓝 p.1] 0 := by
        have hc : ContinuousAt (fun s : ℝ => (s, p.2)) p.1 := (continuous_id.prodMk continuous_const).continuousAt
        exact hc.eventually hp
      rw [hline.deriv_eq]; simp
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) htx
  -- Time IBP via Fubini + 1D FTC:
  -- `∫_ε^1 ∫_x (-⟨V, ∂_t η⟩) = ∫_ε^1 ∫_x ⟨∂_t V, η⟩`
  have htime_ibp :
      ∫ t in Set.Ioo ε 1, ∫ x : Space3, (-inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) =
      ∫ t in Set.Ioo ε 1, ∫ x : Space3,
        inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x)) := by
    have hsupp_comp_prod : HasCompactSupport (fun tx : ℝ × Space3 =>
        inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2) (timeDerivVec η tx.1 tx.2)) :=
      HasCompactSupport.of_support_subset_isCompact htsupp_comp fun tx htx =>
        hdtη_supp (subset_tsupport _ fun h0 => htx (by simp [h0]))
    have hsupp_comp_prod2 : HasCompactSupport (fun tx : ℝ × Space3 =>
        inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1) (η tx)) :=
      HasCompactSupport.of_support_subset_isCompact htsupp_comp fun tx htx =>
        subset_tsupport η fun h0 => htx (by simp [h0])
    have hint1 : Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2) (timeDerivVec η tx.1 tx.2))
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
      have hc : ContinuousOn (fun tx : ℝ × Space3 =>
          -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2) (timeDerivVec η tx.1 tx.2)) (tsupport η) :=
        ((hV_st.continuousOn.mono fun tx htx => ⟨lt_trans hε (hη_tsupp htx).1.1, trivial⟩).inner
          hdtη_cont.continuousOn).neg
      have h1 : IntegrableOn (fun tx : ℝ × Space3 =>
          -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2) (timeDerivVec η tx.1 tx.2)) (tsupport η) :=
        hc.integrableOn_compact htsupp_comp
      have h2 : Integrable (fun tx : ℝ × Space3 =>
          -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2) (timeDerivVec η tx.1 tx.2))
          ((volume : Measure ℝ).prod (volume : Measure Space3)) := by
        rw [← integrableOn_univ]
        have hunion : (Set.univ : Set (ℝ × Space3)) = tsupport η ∪ (tsupport η)ᶜ := by ext p; simp
        rw [hunion, integrableOn_union]
        refine ⟨h1, integrableOn_zero.congr_fun (fun tx htx => ?_) (isClosed_tsupport η).measurableSet.compl⟩
        have h0 : timeDerivVec η tx.1 tx.2 = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Space3 => timeDerivVec η p.1 p.2)
            fun hm => htx (hdtη_supp hm)
        simp [h0]
      rw [Measure.restrict_prod_eq_prod_univ]
      exact h2.integrableOn
    have hint2 : Integrable (fun tx : ℝ × Space3 =>
        inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1) (η tx))
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
      have hc : ContinuousOn (fun tx : ℝ × Space3 =>
          inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1) (η tx)) (tsupport η) :=
        (hdtV_cont.mono fun tx htx => ⟨lt_trans hε (hη_tsupp htx).1.1, trivial⟩).inner hη_sm.continuous.continuousOn
      have h1 : IntegrableOn (fun tx : ℝ × Space3 =>
          inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1) (η tx)) (tsupport η) :=
        hc.integrableOn_compact htsupp_comp
      have h2 : Integrable (fun tx : ℝ × Space3 =>
          inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1) (η tx))
          ((volume : Measure ℝ).prod (volume : Measure Space3)) := by
        rw [← integrableOn_univ]
        have hunion : (Set.univ : Set (ℝ × Space3)) = tsupport η ∪ (tsupport η)ᶜ := by ext p; simp
        rw [hunion, integrableOn_union]
        refine ⟨h1, integrableOn_zero.congr_fun (fun tx htx => ?_) (isClosed_tsupport η).measurableSet.compl⟩
        have h0 : η tx = 0 := image_eq_zero_of_notMem_tsupport htx
        simp [h0]
      rw [Measure.restrict_prod_eq_prod_univ]
      exact h2.integrableOn
    rw [integral_integral_swap hint1]
    symm
    rw [integral_integral_swap hint2]
    symm
    congr 1; ext x
    have hftc_x : ∫ t in Set.Ioo ε 1,
        (inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x)) +
         inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) = 0 := by
      -- Restrict to `[a0, b0]` since integrand vanishes outside `(a0, b0)`
      have hsub_ab : ∫ t in Set.Ioo ε 1,
          (inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x)) +
           inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) =
          ∫ t in a0..b0,
            (inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x)) +
             inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) := by
        rw [intervalIntegral.integral_of_le ha0_b0.le, ← integral_Ioc_eq_integral_Ioo]
        have hsub : Set.Ioc a0 b0 ⊆ Set.Ioc ε 1 := fun t ht => ⟨lt_trans hε_a0 ht.1, le_trans ht.2 hb0_1.le⟩
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub ?_
        filter_upwards with t ht
        have hnot : (t, x) ∉ tsupport η := fun hm => ht.2 ⟨(hη_ab hm).1.1, (hη_ab hm).1.2.le⟩
        have h0 : η (t, x) = 0 := image_eq_zero_of_notMem_tsupport hnot
        have h1 : timeDerivVec η t x = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Space3 => timeDerivVec η p.1 p.2)
            fun hm => hnot (hdtη_supp hm)
        simp [h0, h1]
      rw [hsub_ab]
      have hderiv_s : ∀ s ∈ Set.uIcc a0 b0,
          HasDerivAt (fun r : ℝ => inner ℝ (multiApproxProfile c θ cfg b r x) (η (r, x)))
            (inner ℝ (deriv (fun r : ℝ => multiApproxProfile c θ cfg b r x) s) (η (s, x)) +
             inner ℝ (multiApproxProfile c θ cfg b s x) (timeDerivVec η s x)) s := by
        intro s hs
        rw [Set.uIcc_of_le ha0_b0.le] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le (lt_trans hε hε_a0) hs.1
        have hfdV := (hV_st.contDiffAt (x := (s, x)) (hV_open.mem_nhds ⟨hs_pos, Set.mem_univ x⟩)).differentiableAt (by simp) |>.hasFDerivAt
        have hpair : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : Space3)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
        have hdV : HasDerivAt (fun r : ℝ => multiApproxProfile c θ cfg b r x)
            (deriv (fun r : ℝ => multiApproxProfile c θ cfg b r x) s) s := by
          simpa [Function.comp_def] using (hfdV.comp_hasDerivAt s hpair).differentiableAt.hasDerivAt
        have hfdη := (hη_sm.differentiable (by simp) (s, x)).hasFDerivAt
        have hdη : HasDerivAt (fun r : ℝ => η (r, x)) (timeDerivVec η s x) s := by
          simpa [Function.comp_def, timeDerivVec] using (hfdη.comp_hasDerivAt s hpair).differentiableAt.hasDerivAt
        have hprod := HasDerivAt.inner ℝ hdV hdη
        simpa [add_comm] using hprod
      have hcont_d : ContinuousOn (fun s : ℝ =>
          inner ℝ (deriv (fun r : ℝ => multiApproxProfile c θ cfg b r x) s) (η (s, x)) +
          inner ℝ (multiApproxProfile c θ cfg b s x) (timeDerivVec η s x)) (Set.uIcc a0 b0) := by
        rw [Set.uIcc_of_le ha0_b0.le]
        have h1 : ContinuousOn (fun s : ℝ => (s, x)) (Set.Icc a0 b0) :=
          continuousOn_id.prodMk continuousOn_const
        have hmap : Set.MapsTo (fun s : ℝ => (s, x)) (Set.Icc a0 b0) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          fun s hs => ⟨lt_of_lt_of_le (lt_trans hε hε_a0) hs.1, Set.mem_univ x⟩
        exact ((hdtV_cont.comp h1 hmap).inner (hη_sm.continuous.continuousOn.comp h1 fun _ _ => Set.mem_univ _)).add
          ((hV_st.continuousOn.comp h1 hmap).inner (hdtη_cont.continuousOn.comp h1 fun _ _ => Set.mem_univ _))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s (hcont_d.intervalIntegrable)]
      have ha0_zero : η (a0, x) = 0 := image_eq_zero_of_notMem_tsupport fun hm => (hη_ab hm).1.1.ne rfl
      have hb0_zero : η (b0, x) = 0 := image_eq_zero_of_notMem_tsupport fun hm => (hη_ab hm).1.2.ne rfl
      simp [ha0_zero, hb0_zero]
    have hint1_x : IntegrableOn (fun t : ℝ =>
        inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) (Set.Ioo ε 1) := by
      have hc : ContinuousOn (fun t : ℝ =>
          inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) (Set.Icc a0 b0) :=
        (hV_st.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨lt_of_lt_of_le (lt_trans hε hε_a0) hs.1, Set.mem_univ x⟩).inner
          (hdtη_cont.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => Set.mem_univ _)
      have h1 := hc.integrableOn_compact (μ := volume) isCompact_Icc
      have h2 : Integrable (fun t : ℝ =>
          inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) := by
        rw [← integrableOn_univ]
        have hunion : (Set.univ : Set ℝ) = Set.Icc a0 b0 ∪ (Set.Icc a0 b0)ᶜ := by ext s; simp
        rw [hunion, integrableOn_union]
        refine ⟨h1, integrableOn_zero.congr_fun (fun s hs => ?_) isClosed_Icc.measurableSet.compl⟩
        have hnot : (s, x) ∉ tsupport η := fun hm => hs ⟨(hη_ab hm).1.1.le, (hη_ab hm).1.2.le⟩
        have h0 : timeDerivVec η s x = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Space3 => timeDerivVec η p.1 p.2)
            fun hm => hnot (hdtη_supp hm)
        simp [h0]
      exact h2.integrableOn
    have hint2_x : IntegrableOn (fun t : ℝ =>
        inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x))) (Set.Ioo ε 1) := by
      have hc : ContinuousOn (fun t : ℝ =>
          inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x))) (Set.Icc a0 b0) :=
        (hdtV_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨lt_of_lt_of_le (lt_trans hε hε_a0) hs.1, Set.mem_univ x⟩).inner
          (hη_sm.continuous.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => Set.mem_univ _)
      have h1 := hc.integrableOn_compact (μ := volume) isCompact_Icc
      have h2 : Integrable (fun t : ℝ =>
          inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x))) := by
        rw [← integrableOn_univ]
        have hunion : (Set.univ : Set ℝ) = Set.Icc a0 b0 ∪ (Set.Icc a0 b0)ᶜ := by ext s; simp
        rw [hunion, integrableOn_union]
        refine ⟨h1, integrableOn_zero.congr_fun (fun s hs => ?_) isClosed_Icc.measurableSet.compl⟩
        have hnot : (s, x) ∉ tsupport η := fun hm => hs ⟨(hη_ab hm).1.1.le, (hη_ab hm).1.2.le⟩
        have h0 : η (s, x) = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [h0]
      exact h2.integrableOn
    rw [integral_add hint2_x hint1_x] at hftc_x
    rw [integral_neg]
    linarith
  -- Now split the integral into time term + spatial terms, use `htime_ibp`, and show each `t`-slice is `0`!
  have hslice_int : ∀ t ∈ Set.Ioo ε 1,
      Integrable (fun x : Space3 => -inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) ∧
      Integrable (fun x : Space3 => -inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec (fun y => η (t, y)) x)) ∧
      Integrable (fun x : Space3 => -∑ p : Fin 3, ∑ q : Fin 3,
        multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hε ht.1
    have hV_sm : ContDiff ℝ ∞ (multiApproxProfile c θ cfg b t) := by
      unfold multiApproxProfile
      exact ContDiff.sum fun i _ =>
        (approxProfile_div_zero c θ (cfg.radii_pos i) (b i).1 ht_pos).1.comp (contDiff_id.sub contDiff_const)
    have hηt_sm : ContDiff ℝ ∞ (fun y : Space3 => η (t, y)) :=
      hη_sm.comp (contDiff_const.prodMk contDiff_id)
    have hηt_supp : HasCompactSupport (fun y : Space3 => η (t, y)) := by
      have hcomp : IsCompact (Prod.snd '' tsupport η) := htsupp_comp.image continuous_snd
      refine HasCompactSupport.of_support_subset_isCompact hcomp fun y hy => ?_
      exact ⟨(t, y), subset_tsupport η fun h0 => hy h0, rfl⟩
    have h1 : Integrable (fun x : Space3 => -inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) := by
      have hsupp : HasCompactSupport (fun x : Space3 => timeDerivVec η t x) := by
        have hcomp : IsCompact (Prod.snd '' tsupport η) := htsupp_comp.image continuous_snd
        refine HasCompactSupport.of_support_subset_isCompact hcomp fun y hy => ?_
        exact ⟨(t, y), hdtη_supp (subset_tsupport _ fun h0 => hy h0), rfl⟩
      exact ((hV_sm.continuous.inner (hdtη_cont.comp (continuous_const.prodMk continuous_id))).neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx =>
          subset_tsupport _ fun h0 => hx (by simp [h0]))
    have h2 : Integrable (fun x : Space3 => -inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec (fun y => η (t, y)) x)) := by
      have hlap_sm : ContDiff ℝ ∞ (laplacianVec (fun y : Space3 => η (t, y))) := by
        have hpd : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
            ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hf =>
          (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        change ContDiff ℝ ∞ (fun y => ∑ k : Fin 3,
          partialDerivScalar k (fun z => partialDerivScalar k (fun w => η (t, w) i) z) y)
        exact ContDiff.sum fun k _ => hpd _ k (hpd _ k ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hηt_sm))
      have hlap_supp : HasCompactSupport (laplacianVec (fun y : Space3 => η (t, y))) := by
        refine HasCompactSupport.of_support_subset_isCompact hηt_supp.isCompact fun x hx => ?_
        by_contra hnot
        have heq : (fun y : Space3 => η (t, y)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (fun y : Space3 => η (t, y))).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport (f := fun y : Space3 => η (t, y)) hy
        apply hx; ext i
        change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => η (t, w) i) z) x = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hzero1 : (fun z : Space3 => partialDerivScalar k (fun w => η (t, w) i) z) =ᶠ[𝓝 x] 0 := by
          filter_upwards [heq.eventually_nhds] with z hz
          have hc : (fun w : Space3 => η (t, w) i) =ᶠ[𝓝 z] 0 := hz.mono fun w hw => by
            dsimp only; rw [hw]; rfl
          simp [partialDerivScalar, hc.fderiv_eq]
        rw [partialDerivScalar, hzero1.fderiv_eq]; simp
      exact ((hV_sm.continuous.inner hlap_sm.continuous).neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hlap_supp.isCompact fun x hx =>
          subset_tsupport _ fun h0 => hx (by simp [h0]))
    have h3 : Integrable (fun x : Space3 => -∑ p : Fin 3, ∑ q : Fin 3,
        multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x) := by
      refine (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => ?_).neg
      have hF_c : Continuous (fun x : Space3 => multiApproxFlux c θ cfg b t x p q) := by
        simp_rw [multiApproxFlux_eq_sum c θ cfg b t _ p q]
        refine continuous_finsetSum _ fun i _ => ?_
        have hu_c : Continuous (fun x : Space3 => uStar c t (x - cfg.centers i)) := by
          unfold uStar
          exact ((c.U_smooth.continuous.comp (by fun_prop : Continuous fun x : Space3 => (Real.sqrt t)⁻¹ • x)).const_smul
            (Real.sqrt t)⁻¹).comp (continuous_id.sub continuous_const)
        have hX_c : Continuous (fun x : Space3 => XMode c (b i).1 t (x - cfg.centers i)) := by
          unfold XMode
          exact ((c.Phi_smooth.continuous.comp (by fun_prop : Continuous fun x : Space3 => (Real.sqrt t)⁻¹ • x)).const_smul
            ((b i).1 * t ^ (c.lam - (1 / 2 : ℝ)))).comp (continuous_id.sub continuous_const)
        have hdW_c : Continuous (fun x : Space3 =>
            partialDerivScalar q (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii i)) y p) (x - cfg.centers i)) :=
          ((ContinuousLinearMap.apply ℝ ℝ (basis3 q)).continuous.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp
              (cutoffTail_contDiff' c θ (cfg.radii_pos i))).continuous_fderiv (by simp))).comp
            (continuous_id.sub continuous_const)
        have hpi : ∀ (f : Space3 → Space3) (j : Fin 3), Continuous f → Continuous (fun x => f x j) :=
          fun f j hf => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hf
        exact ((((hpi _ p hu_c).mul (hpi _ q hu_c)).add ((hpi _ p hu_c).mul (hpi _ q hX_c))).add
          ((hpi _ p hX_c).mul (hpi _ q hu_c))).sub hdW_c
      have hpd_c : Continuous (fun x : Space3 => partialDerivScalar q (fun y => η (t, y) p) x) :=
        (ContinuousLinearMap.apply ℝ ℝ (basis3 q)).continuous.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hηt_sm).continuous_fderiv (by simp))
      have hpd_s : HasCompactSupport (fun x : Space3 => partialDerivScalar q (fun y => η (t, y) p) x) := by
        refine HasCompactSupport.of_support_subset_isCompact hηt_supp.isCompact fun x hx => ?_
        by_contra hnot
        have heq : (fun y : Space3 => η (t, y) p) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (fun y : Space3 => η (t, y))).isOpen_compl.mem_nhds hnot] with y hy
          have h0 := image_eq_zero_of_notMem_tsupport (f := fun y : Space3 => η (t, y)) hy
          rw [h0]; rfl
        apply hx; simp [partialDerivScalar, heq.fderiv_eq]
      exact (hF_c.mul hpd_c).integrable_of_hasCompactSupport hpd_s.mul_left
    exact ⟨h1, h2, h3⟩
  -- Rewrite the `t`-integral by separating the time term and applying `htime_ibp`
  have hsplit_t : ∀ t ∈ Set.Ioo ε 1,
      (∫ x : Space3,
        (-inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ p : Fin 3, ∑ q : Fin 3,
              multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x)) =
      (∫ x : Space3, -inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) +
      (∫ x : Space3, (-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec (fun y => η (t, y)) x)
          - ∑ p : Fin 3, ∑ q : Fin 3,
              multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x)) := by
    intro t ht
    have hfn : ∀ x : Space3,
        -inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) -
          ∑ p : Fin 3, ∑ q : Fin 3,
            multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x =
        (-inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) +
        ((-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec (fun y => η (t, y)) x)) +
          (-∑ p : Fin 3, ∑ q : Fin 3,
            multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x)) := fun x => by
      rw [inner_add_right]; ring
    simp_rw [hfn]
    have hs := hslice_int t ht
    have h23 : Integrable (fun x : Space3 =>
        (-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec (fun y => η (t, y)) x)) +
        (-∑ p : Fin 3, ∑ q : Fin 3,
          multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x)) := hs.2.1.add hs.2.2
    rw [integral_add hs.1 h23]
    congr 1
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit_t]
  -- Pointwise-in-`t` vanishing after combining `∂_t V` with `-Δ V + div F_V`!
  have hzero_slice : ∀ t ∈ Set.Ioo ε 1,
      (∫ x : Space3, inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x))) +
      (∫ x : Space3, (-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec (fun y => η (t, y)) x)
          - ∑ p : Fin 3, ∑ q : Fin 3,
              multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x)) = 0 := by
    intro t ht
    have hηt_sm : ContDiff ℝ ∞ (fun y : Space3 => η (t, y)) :=
      hη_sm.comp (contDiff_const.prodMk contDiff_id)
    have hηt_supp : HasCompactSupport (fun y : Space3 => η (t, y)) := by
      have hcomp : IsCompact (Prod.snd '' tsupport η) := htsupp_comp.image continuous_snd
      refine HasCompactSupport.of_support_subset_isCompact hcomp fun y hy => ?_
      exact ⟨(t, y), subset_tsupport η fun h0 => hy h0, rfl⟩
    exact multiApproxProfile_slice_orth c θ cfg b (lt_trans hε ht.1) hdtV_cont
      ⟨⟨hηt_sm, hηt_supp⟩, hη_div t⟩ (hslice_int t ht).2.1 (hslice_int t ht).2.2
  -- Integrate `hzero_slice` over `t ∈ Ioo ε 1` and apply `htime_ibp`!
  have hint_t1 : IntegrableOn (fun t : ℝ =>
      ∫ x : Space3, -inner ℝ (multiApproxProfile c θ cfg b t x) (timeDerivVec η t x)) (Set.Ioo ε 1) := by
    have hc : ContinuousOn (fun tx : ℝ × Space3 =>
        -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2) (timeDerivVec η tx.1 tx.2)) (tsupport η) :=
      ((hV_st.continuousOn.mono fun tx htx => ⟨lt_trans hε (hη_tsupp htx).1.1, trivial⟩).inner
        hdtη_cont.continuousOn).neg
    have h2 : Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2) (timeDerivVec η tx.1 tx.2))
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      refine Integrable.integrableOn ?_
      rw [← integrableOn_univ]
      have hunion : (Set.univ : Set (ℝ × Space3)) = tsupport η ∪ (tsupport η)ᶜ := by ext p; simp
      rw [hunion, integrableOn_union]
      refine ⟨hc.integrableOn_compact htsupp_comp,
        integrableOn_zero.congr_fun (fun tx htx => ?_) (isClosed_tsupport η).measurableSet.compl⟩
      have h0 : timeDerivVec η tx.1 tx.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Space3 => timeDerivVec η p.1 p.2)
          fun hm => htx (hdtη_supp hm)
      simp [h0]
    exact h2.integral_prod_left
  have hint_t2 : IntegrableOn (fun t : ℝ =>
      ∫ x : Space3, inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x))) (Set.Ioo ε 1) := by
    have hc : ContinuousOn (fun tx : ℝ × Space3 =>
        inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1) (η tx)) (tsupport η) :=
      (hdtV_cont.mono fun tx htx => ⟨lt_trans hε (hη_tsupp htx).1.1, trivial⟩).inner hη_sm.continuous.continuousOn
    have h2 : Integrable (fun tx : ℝ × Space3 =>
        inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s tx.2) tx.1) (η tx))
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      refine Integrable.integrableOn ?_
      rw [← integrableOn_univ]
      have hunion : (Set.univ : Set (ℝ × Space3)) = tsupport η ∪ (tsupport η)ᶜ := by ext p; simp
      rw [hunion, integrableOn_union]
      refine ⟨hc.integrableOn_compact htsupp_comp,
        integrableOn_zero.congr_fun (fun tx htx => ?_) (isClosed_tsupport η).measurableSet.compl⟩
      have h0 : η tx = 0 := image_eq_zero_of_notMem_tsupport htx
      simp [h0]
    exact h2.integral_prod_left
  have hint_t3 : IntegrableOn (fun t : ℝ =>
      ∫ x : Space3, (-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec (fun y => η (t, y)) x)
        - ∑ p : Fin 3, ∑ q : Fin 3,
            multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x)) (Set.Ioo ε 1) := by
    refine hint_t2.neg.congr_fun (fun t ht => ?_) measurableSet_Ioo
    have := hzero_slice t ht
    change -(∫ x : Space3, inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x))) = _
    linarith
  rw [integral_add hint_t1 hint_t3, htime_ibp, ← integral_add hint_t2 hint_t3]
  have heq0 : ∫ t in Set.Ioo ε 1,
      ((∫ x : Space3, inner ℝ (deriv (fun s : ℝ => multiApproxProfile c θ cfg b s x) t) (η (t, x))) +
       (∫ x : Space3, (-inner ℝ (multiApproxProfile c θ cfg b t x) (laplacianVec (fun y => η (t, y)) x)
        - ∑ p : Fin 3, ∑ q : Fin 3,
            multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x))) =
      ∫ _ in Set.Ioo ε 1, (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo hzero_slice
  rw [heq0, integral_zero]

/-- Any continuous curve `u : ℝ → EnergySpace` on `[a, b]` (`0 ≤ a < b`) admits a jointly
`AEStronglyMeasurable` space-time representative `u_rep` on `(a, b) × ℝ³` agreeing a.e. at
every `s ∈ [a, b]`. -/
lemma energySpace_joint_rep (hf : HeatAndFredholmFacts)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u : ℝ → EnergySpace) (hu : ContinuousOn u (Set.Icc a b)) :
    ∃ u_rep : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => u_rep tx.1 tx.2)
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
      ∀ s ∈ Set.Icc a b, u_rep s =ᵐ[volume] (u s).1 := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hu with ⟨M0, hM0⟩
  let C_poly : ℝ := max M0 0
  have hC_nn : 0 ≤ C_poly := le_max_right M0 0
  refine hf.weyl_liouville_joint_measurable a b ((1 : ℝ) / 2) C_poly (fun s => (u s).1)
    ha hab (by norm_num) (by norm_num) hC_nn
    (fun s _ R _ => (Lp.memLp (u s).1).restrict (Metric.ball 0 R))
    (fun s _ φ hφ => (u s).2 φ hφ) ?_ ?_
  · intro s hs R hR
    have hball_le : ∫ y in Metric.ball (0 : Space3) R, ‖(u s).1 y‖ ^ 2 ≤ ∫ y : Space3, ‖(u s).1 y‖ ^ 2 :=
      setIntegral_le_integral
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u s).1).aestronglyMeasurable).mp (Lp.memLp (u s).1))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    rw [l2_norm_sq_eq (u s).1] at hball_le
    have hnorm : ‖(u s).1‖ ≤ C_poly := le_trans (hM0 s hs) (le_max_left _ _)
    have hR1 : C_poly ≤ C_poly * (1 + R ^ ((1 : ℝ) / 2)) := by
      have : (1 : ℝ) ≤ 1 + R ^ ((1 : ℝ) / 2) := by linarith [Real.rpow_nonneg hR.le ((1 : ℝ) / 2)]
      nlinarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (le_trans hnorm hR1) 2
    exact le_trans hball_le hsq
  · intro η hη
    have hη_L2 : MemLp η 2 volume := hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2
    have hη_div : IsWeaklyDivFree (hη_L2.toLp η) := by
      intro φ hφ
      have hae : (fun x : Space3 => inner ℝ ((hη_L2.toLp η) x) (gradScalar φ x)) =ᵐ[volume]
          fun x => inner ℝ (η x) (gradScalar φ x) := by
        filter_upwards [hη_L2.coeFn_toLp] with x hx; rw [hx]
      rw [integral_congr_ae hae]
      have hinner : ∀ x : Space3, inner ℝ (η x) (gradScalar φ x) =
          ∑ k : Fin 3, η x k * partialDerivScalar k φ x := fun x => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, gradScalar, WithLp.equiv_symm_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      simp_rw [hinner]
      have hpd_s : ∀ k : Fin 3, HasCompactSupport (fun x : Space3 => partialDerivScalar k φ x) := fun k => by
        refine HasCompactSupport.of_support_subset_isCompact hφ.2.isCompact fun x hx => ?_
        by_contra hnot
        have heq : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        apply hx; simp [partialDerivScalar, heq.fderiv_eq]
      have hint_k : ∀ k : Fin 3, Integrable (fun x : Space3 => η x k * partialDerivScalar k φ x) := fun k =>
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hη.1.1.continuous).mul
          ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
            (hφ.1.continuous_fderiv (by simp)))).integrable_of_hasCompactSupport (hpd_s k).mul_left
      rw [integral_finsetSum _ fun k _ => hint_k k]
      have hibp : ∀ k : Fin 3, ∫ x : Space3, η x k * partialDerivScalar k φ x =
          -(∫ x : Space3, partialDerivScalar k (fun y => η y k) x * φ x) := fun k => by
        have hk := integral_partialDerivScalar_mul_eq_neg_C1
          (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hη.1.1).differentiable (by simp))
          (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hη.1.1).continuous_fderiv (by simp)) hφ k
        change ∫ x : Space3, partialDerivScalar k (fun y => η y k) x * φ x =
          -(∫ x : Space3, η x k * partialDerivScalar k φ x) at hk
        linarith
      simp_rw [hibp]
      rw [Finset.sum_neg_distrib]
      have hint2 : ∀ k : Fin 3, Integrable (fun x : Space3 => partialDerivScalar k (fun y => η y k) x * φ x) := fun k =>
        (((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hη.1.1).continuous_fderiv (by simp))).mul
          hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
      rw [← integral_finsetSum _ fun k _ => hint2 k]
      have h0 : ∀ x : Space3, ∑ k : Fin 3, partialDerivScalar k (fun y => η y k) x * φ x = 0 := fun x => by
        rw [← Finset.sum_mul]; change divVec η x * φ x = 0; rw [hη.2 x, zero_mul]
      simp_rw [h0, integral_zero, neg_zero]
    let φ_η : EnergySpace := ⟨hη_L2.toLp η, hη_div⟩
    have heq : (fun s : ℝ => ∫ y : Space3, inner ℝ ((u s).1 y) (η y)) = fun s => inner ℝ (u s) φ_η := by
      ext s
      change ∫ y : Space3, inner ℝ ((u s).1 y) (η y) = inner ℝ (u s).1 (hη_L2.toLp η)
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hη_L2.coeFn_toLp] with y hy; rw [hy, real_inner_comm]
    rw [heq]
    exact hu.inner continuousOn_const

/-- Smooth compactly supported space-time test `η`: `∂_t η + Δ η` is `MemLp 2` on `(a, b) × ℝ³`. -/
lemma spacetime_test_lin_memLp2 {a b : ℝ} {η : ℝ × Space3 → Space3}
    (hη_sm : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) :
    MemLp (fun tx : ℝ × Space3 =>
      timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) := by
  have htsupp_comp : IsCompact (tsupport η) := hη_supp.isCompact
  have hc1 : Continuous (fun tx : ℝ × Space3 => timeDerivVec η tx.1 tx.2) := by
    have heq : (fun tx : ℝ × Space3 => timeDerivVec η tx.1 tx.2) =
        fun tx => fderiv ℝ η tx ((1 : ℝ), (0 : Space3)) := funext fun ⟨s, x⟩ => by
      unfold timeDerivVec
      have hfd := (hη_sm.differentiable (by simp) (s, x)).hasFDerivAt
      have hpair : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : Space3)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      exact (hfd.comp_hasDerivAt s hpair).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).continuous.comp
      (hη_sm.continuous_fderiv (by simp))
  have hc2 : Continuous (fun tx : ℝ × Space3 => laplacianVec (fun y => η (tx.1, y)) tx.2) := by
    have hpd_st : ∀ (f : ℝ × Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
        ContDiff ℝ ∞ (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => f (tx.1, y)) tx.2) := by
      intro f k hf
      have heq : (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => f (tx.1, y)) tx.2) =
          fun tx => fderiv ℝ f tx ((0 : ℝ), basis3 k) := funext fun ⟨s, x⟩ => by
        unfold partialDerivScalar
        have hcomp := (hf.differentiable (by simp) (s, x)).hasFDerivAt.comp x
          ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
        have h1 : fderiv ℝ (fun y : Space3 => f (s, y)) x =
            (fderiv ℝ f (s, x)).comp ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) :=
          hcomp.fderiv
        rw [h1]; rfl
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).contDiff.comp (hf.fderiv_right (by simp))
    have hc_sm : ContDiff ℝ ∞ (fun tx : ℝ × Space3 => laplacianVec (fun y => η (tx.1, y)) tx.2) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      change ContDiff ℝ ∞ (fun tx : ℝ × Space3 => ∑ k : Fin 3,
        partialDerivScalar k (fun z => partialDerivScalar k (fun w => η (tx.1, w) i) z) tx.2)
      exact ContDiff.sum fun k _ => hpd_st _ k (hpd_st _ k ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη_sm))
    exact hc_sm.continuous
  have hsupp : HasCompactSupport (fun tx : ℝ × Space3 =>
      timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) := by
    refine HasCompactSupport.of_support_subset_isCompact htsupp_comp fun tx htx => ?_
    by_contra hnot
    have heq : η =ᶠ[𝓝 tx] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with p hp
      exact image_eq_zero_of_notMem_tsupport hp
    have h1 : timeDerivVec η tx.1 tx.2 = 0 := by
      unfold timeDerivVec
      have hline : (fun s : ℝ => η (s, tx.2)) =ᶠ[𝓝 tx.1] 0 :=
        ((continuous_id.prodMk continuous_const).continuousAt.eventually heq)
      rw [hline.deriv_eq]; simp
    have h2 : laplacianVec (fun y => η (tx.1, y)) tx.2 = 0 := by
      have hsp : (fun y : Space3 => η (tx.1, y)) =ᶠ[𝓝 tx.2] 0 :=
        ((continuous_const.prodMk continuous_id).continuousAt.eventually heq)
      ext i
      change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun w => η (tx.1, w) i) z) tx.2 = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz1 : (fun z : Space3 => partialDerivScalar k (fun w => η (tx.1, w) i) z) =ᶠ[𝓝 tx.2] 0 := by
        filter_upwards [hsp.eventually_nhds] with z hz
        have hc : (fun w : Space3 => η (tx.1, w) i) =ᶠ[𝓝 z] 0 := hz.mono fun w hw => by
          dsimp only; rw [hw]; rfl
        simp [partialDerivScalar, hc.fderiv_eq]
      rw [partialDerivScalar, hz1.fderiv_eq]; simp
    exact htx (by simp [h1, h2])
  rw [Measure.restrict_prod_eq_prod_univ]
  exact ((hc1.add hc2).memLp_of_hasCompactSupport hsupp).restrict _

/-- Smooth compactly supported space-time test `η`: `∂_q η_p` is `MemLp 2` on `(a, b) × ℝ³`. -/
lemma spacetime_test_pd_memLp2 {a b : ℝ} {η : ℝ × Space3 → Space3}
    (hη_sm : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) (p q : Fin 3) :
    MemLp (fun tx : ℝ × Space3 => partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) := by
  have heq : (fun tx : ℝ × Space3 => partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) =
      fun tx => fderiv ℝ (fun r : ℝ × Space3 => η r p) tx ((0 : ℝ), basis3 q) := funext fun ⟨s, x⟩ => by
    unfold partialDerivScalar
    have hf : ContDiff ℝ ∞ (fun r : ℝ × Space3 => η r p) := (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hη_sm
    have hcomp := (hf.differentiable (by simp) (s, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    have h1 : fderiv ℝ (fun y : Space3 => η (s, y) p) x =
        (fderiv ℝ (fun r : ℝ × Space3 => η r p) (s, x)).comp
          ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) := hcomp.fderiv
    rw [h1]; rfl
  have hc : Continuous (fun tx : ℝ × Space3 => partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) := by
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 q)).continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hη_sm).continuous_fderiv (by simp))
  have hsupp : HasCompactSupport (fun tx : ℝ × Space3 => partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) := by
    refine HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun tx htx => ?_
    by_contra hnot
    have hz : (fun y : Space3 => η (tx.1, y) p) =ᶠ[𝓝 tx.2] 0 := by
      have h0 : η =ᶠ[𝓝 tx] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with r hr
        exact image_eq_zero_of_notMem_tsupport hr
      exact ((continuous_const.prodMk continuous_id).continuousAt.eventually h0).mono fun y hy => by
        simpa using congrArg (fun v : Space3 => v p) hy
    exact htx (by simp [partialDerivScalar, hz.fderiv_eq])
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hc.memLp_of_hasCompactSupport hsupp).restrict _

/-- Smooth compactly supported space-time test `η`: `div η` is `MemLp 2` on `(a, b) × ℝ³`. -/
lemma spacetime_test_div_memLp2 {a b : ℝ} {η : ℝ × Space3 → Space3}
    (hη_sm : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) :
    MemLp (fun tx : ℝ × Space3 => divVec (fun y => η (tx.1, y)) tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) :=
  memLp_finsetSum Finset.univ fun p _ => spacetime_test_pd_memLp2 hη_sm hη_supp p p

/-- Smooth compactly supported solenoidal test `η` defines an element of `EnergySpace`. -/
lemma solenoidal_test_to_energySpace {η : Space3 → Space3}
    (hη : IsSmoothCompactSolenoidal η) :
    ∃ φ : EnergySpace, (φ.1 : Space3 → Space3) =ᵐ[volume] η ∧
      ∀ u : EnergySpace, ∫ y : Space3, inner ℝ (u.1 y) (η y) = inner ℝ u φ := by
  have hη_L2 : MemLp η 2 volume := hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2
  have hη_div : IsWeaklyDivFree (hη_L2.toLp η) := by
    intro φ hφ
    have hae : (fun x : Space3 => inner ℝ ((hη_L2.toLp η) x) (gradScalar φ x)) =ᵐ[volume]
        fun x => inner ℝ (η x) (gradScalar φ x) := by
      filter_upwards [hη_L2.coeFn_toLp] with x hx; rw [hx]
    rw [integral_congr_ae hae]
    have hinner : ∀ x : Space3, inner ℝ (η x) (gradScalar φ x) =
        ∑ k : Fin 3, η x k * partialDerivScalar k φ x := fun x => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, gradScalar, WithLp.equiv_symm_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [hinner]
    have hpd_s : ∀ k : Fin 3, HasCompactSupport (fun x : Space3 => partialDerivScalar k φ x) := fun k => by
      refine HasCompactSupport.of_support_subset_isCompact hφ.2.isCompact fun x hx => ?_
      by_contra hnot
      have heq : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply hx; simp [partialDerivScalar, heq.fderiv_eq]
    have hint_k : ∀ k : Fin 3, Integrable (fun x : Space3 => η x k * partialDerivScalar k φ x) := fun k =>
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hη.1.1.continuous).mul
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
          (hφ.1.continuous_fderiv (by simp)))).integrable_of_hasCompactSupport (hpd_s k).mul_left
    rw [integral_finsetSum _ fun k _ => hint_k k]
    have hibp : ∀ k : Fin 3, ∫ x : Space3, η x k * partialDerivScalar k φ x =
        -(∫ x : Space3, partialDerivScalar k (fun y => η y k) x * φ x) := fun k => by
      have hk := integral_partialDerivScalar_mul_eq_neg_C1
        (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hη.1.1).differentiable (by simp))
        (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hη.1.1).continuous_fderiv (by simp)) hφ k
      change ∫ x : Space3, partialDerivScalar k (fun y => η y k) x * φ x =
        -(∫ x : Space3, η x k * partialDerivScalar k φ x) at hk
      linarith
    simp_rw [hibp]; rw [Finset.sum_neg_distrib]
    have hint2 : ∀ k : Fin 3, Integrable (fun x : Space3 => partialDerivScalar k (fun y => η y k) x * φ x) := fun k =>
      (((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hη.1.1).continuous_fderiv (by simp))).mul
        hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
    rw [← integral_finsetSum _ fun k _ => hint2 k]
    have h0 : ∀ x : Space3, ∑ k : Fin 3, partialDerivScalar k (fun y => η y k) x * φ x = 0 := fun x => by
      rw [← Finset.sum_mul]; change divVec η x * φ x = 0; rw [hη.2 x, zero_mul]
    simp_rw [h0, integral_zero, neg_zero]
  refine ⟨⟨hη_L2.toLp η, hη_div⟩, hη_L2.coeFn_toLp, fun u => ?_⟩
  change ∫ y : Space3, inner ℝ (u.1 y) (η y) = inner ℝ u.1 (hη_L2.toLp η)
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hη_L2.coeFn_toLp] with y hy; rw [hy, real_inner_comm]

/-- Regularity and `MemLp 2` bounds for `multiApproxProfile` and `multiApproxFlux` on `[ε, 1]`. -/
lemma multiApproxFlux_memLp2
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (MV BV : ℝ), 0 < MV ∧ 0 ≤ BV ∧
      (∀ t ∈ Set.Icc ε 1, ‖V_H t‖ ≤ MV) ∧
      (∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖multiApproxProfile c θ cfg b t x‖ ≤ BV) ∧
      MemLp (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) ∧
      (∀ p q : Fin 3, MemLp (fun tx : ℝ × Space3 => multiApproxFlux c θ cfg b tx.1 tx.2 p q) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) ∧
      (∀ s ∈ Set.Ioo ε 1, ∀ p q : Fin 3, MemLp (fun x : Space3 => multiApproxFlux c θ cfg b s x p q) 2 volume) := by
  let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
  rcases multiApproxProfile_pointwise_bound c θ cfg b with ⟨CV, hCV, _, hV_pt⟩
  rcases multiDefectTensor_L2_bound c θ cfg b with ⟨CD, hCD, hD_slice, hD_st⟩
  have hV_Icc : ContinuousOn V_H (Set.Icc ε 1) := hV_cont.mono fun t ht => lt_of_lt_of_le hε ht.1
  rcases isCompact_Icc.exists_bound_of_continuousOn hV_Icc with ⟨MV0, hMV0⟩
  let MV : ℝ := max MV0 0 + 1
  have hMV_pos : 0 < MV := by positivity
  have hV_norm_le : ∀ t ∈ Set.Icc ε 1, ‖V_H t‖ ≤ MV := fun t ht =>
    le_trans (hMV0 t ht) (by dsimp [MV]; linarith [le_max_left MV0 0])
  let BV : ℝ := CV * (m : ℝ) * (Real.sqrt ε)⁻¹
  have hBV_nn : 0 ≤ BV := by positivity
  have hV_unif : ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖multiApproxProfile c θ cfg b t x‖ ≤ BV := by
    intro t ht x
    have h1 := hV_pt t (lt_of_lt_of_le hε ht.1) ht.2 x
    have hsum : ∑ i : Fin m, (Real.sqrt t + ‖x - cfg.centers i‖)⁻¹ ≤ (m : ℝ) * (Real.sqrt ε)⁻¹ := by
      calc ∑ i : Fin m, (Real.sqrt t + ‖x - cfg.centers i‖)⁻¹
          ≤ ∑ _i : Fin m, (Real.sqrt ε)⁻¹ := Finset.sum_le_sum fun i _ =>
            inv_anti₀ (Real.sqrt_pos.mpr hε) (by linarith [Real.sqrt_le_sqrt ht.1, norm_nonneg (x - cfg.centers i)])
        _ = (m : ℝ) * (Real.sqrt ε)⁻¹ := by simp
    exact le_trans h1 (by dsimp [BV]; nlinarith)
  have hV_st := multiApproxProfile_contDiffOn_spacetime c θ cfg b
  have hV_memLp : MemLp (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2) 2 μ_st := by
    have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2) μ_st := by
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2)
          (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε 1 ×ˢ Set.univ)) :=
        (hV_st.continuousOn.mono (Set.prod_mono (fun s hs => lt_trans hε hs.1) Set.Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioo.prod MeasurableSet.univ)
      rwa [← Measure.restrict_prod_eq_prod_univ] at h1
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2) μ_st :=
      hmeas.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp (V_H s).1).aestronglyMeasurable).mp
          (Lp.memLp (V_H s).1)).congr (by filter_upwards [hV_ae s (lt_trans hε hs.1)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := MV ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖multiApproxProfile c θ cfg b s x‖ ^ 2‖) =
        fun x => ‖multiApproxProfile c θ cfg b s x‖ ^ 2 := by ext x; exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖multiApproxProfile c θ cfg b s x‖ ^ 2 = ‖(V_H s).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (V_H s).1]
      exact integral_congr_ae (by filter_upwards [hV_ae s (lt_trans hε hs.1)] with x hx; rw [hx])
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (hV_norm_le s (Set.Ioo_subset_Icc_self hs)) 2
  have hVV_memLp2 : ∀ p q : Fin 3,
      MemLp (fun tx : ℝ × Space3 =>
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) p q) 2 μ_st := by
    intro p q
    have hcont : ContinuousOn (fun tx : ℝ × Space3 =>
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) p q)
        (Set.Ioo ε 1 ×ˢ Set.univ) := by
      have hVc := hV_st.continuousOn.mono (Set.prod_mono (fun (t : ℝ) (ht : t ∈ Set.Ioo ε 1) => lt_trans hε ht.1) Set.Subset.rfl)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp_continuousOn hVc).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp_continuousOn hVc)
    have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space3 =>
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) p q) μ_st := by
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 =>
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) p q)
          (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε 1 ×ˢ Set.univ)) :=
        hcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
      rwa [← Measure.restrict_prod_eq_prod_univ] at h1
    refine (hV_memLp.norm.const_mul BV).mono' hmeas ?_
    dsimp only [μ_st]; rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    have htx_u : ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ≤ BV := hV_unif tx.1 (Set.Ioo_subset_Icc_self htx.1) tx.2
    have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) p q
    have hsq : ‖outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) p q‖ ^ 2 ≤
        (BV * ‖multiApproxProfile c θ cfg b tx.1 tx.2‖) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, mul_pow]
      exact le_trans h1 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htx_u 2) (sq_nonneg _))
    nlinarith [norm_nonneg (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) p q),
      mul_nonneg hBV_nn (norm_nonneg (multiApproxProfile c θ cfg b tx.1 tx.2))]
  have hFV_memLp2 : ∀ p q : Fin 3, MemLp (fun tx : ℝ × Space3 => multiApproxFlux c θ cfg b tx.1 tx.2 p q) 2 μ_st :=
    fun p q => (hVV_memLp2 p q).sub (hD_st ε hε hε1 p q)
  have hFV_slice : ∀ s ∈ Set.Ioo ε 1, ∀ p q : Fin 3,
      MemLp (fun x : Space3 => multiApproxFlux c θ cfg b s x p q) 2 volume := by
    intro s hs p q
    have hs_pos : 0 < s := lt_trans hε hs.1
    have hpair : Continuous (fun x : Space3 => (s, x)) := continuous_const.prodMk continuous_id
    have hVc : Continuous (multiApproxProfile c θ cfg b s) := by
      simpa [Function.comp_def] using hV_st.continuousOn.comp_continuous hpair fun x => ⟨hs_pos, Set.mem_univ x⟩
    have hVV : MemLp (fun x : Space3 =>
        outerProd (multiApproxProfile c θ cfg b s x) (multiApproxProfile c θ cfg b s x) p q) 2 volume := by
      have hc : Continuous (fun x : Space3 =>
          outerProd (multiApproxProfile c θ cfg b s x) (multiApproxProfile c θ cfg b s x) p q) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp hVc).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hVc)
      have hVm : MemLp (multiApproxProfile c θ cfg b s) 2 volume :=
        (Lp.memLp (V_H s).1).ae_eq (hV_ae s hs_pos)
      refine (hVm.norm.const_mul BV).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b s x) (multiApproxProfile c θ cfg b s x) p q
      have h2 := hV_unif s (Set.Ioo_subset_Icc_self hs) x
      have hsq : ‖outerProd (multiApproxProfile c θ cfg b s x) (multiApproxProfile c θ cfg b s x) p q‖ ^ 2 ≤
          (BV * ‖multiApproxProfile c θ cfg b s x‖) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, mul_pow]
        exact le_trans h1 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _))
      nlinarith [norm_nonneg (outerProd (multiApproxProfile c θ cfg b s x) (multiApproxProfile c θ cfg b s x) p q),
        mul_nonneg hBV_nn (norm_nonneg (multiApproxProfile c θ cfg b s x))]
    exact hVV.sub ((hD_slice s hs_pos hs.2.le).1 p q)
  exact ⟨MV, BV, hMV_pos, hBV_nn, hV_norm_le, hV_unif, hV_memLp, hFV_memLp2, hFV_slice⟩

/-- Uniform `L²` pressure extraction `p_V` and scaled approximation sequence `(z_n, q_n, z_rep, B_n)`
for `multiApproxProfile` on `(ε, 1) × ℝ³`. -/
private lemma scaled_mollified_seq_and_pressure
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts) (ns : MollifiedNSFacts)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
    let lam : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    ∃ (E0 C_B : ℝ) (z_n : ℕ → ℝ → EnergySpace) (z_rep : ℕ → ℝ → Space3 → Space3)
      (B_n : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (q_n : ℕ → ℝ → Space3 → ℝ)
      (p_V : ℝ → Space3 → ℝ) (q_Lp : ℕ → Lp ℝ 2 μ_st) (pV_Lp : Lp ℝ 2 μ_st),
      0 < E0 ∧ 0 ≤ C_B ∧
      (∀ n, ContinuousOn (z_n n) (Set.Icc ε 1)) ∧
      (∀ n, ∀ t ∈ Set.Icc ε 1, ‖z_n n t‖ ≤ Real.sqrt E0) ∧
      (∀ n, z_n n ε = V_H ε) ∧
      (∀ n, AEStronglyMeasurable (fun tx : ℝ × Space3 => z_rep n tx.1 tx.2) μ_st) ∧
      (∀ n, ∀ s ∈ Set.Icc ε 1, z_rep n s =ᵐ[volume] (z_n n s).1) ∧
      (∀ n p q, MemLp (fun tx : ℝ × Space3 => B_n n tx.1 tx.2 p q) 2 μ_st) ∧
      (∀ n, ∀ s ∈ Set.Ioo ε 1, ∀ p q, MemLp (fun x : Space3 => B_n n s x p q) 2 volume) ∧
      (∀ n, ∫ tx : ℝ × Space3, tensorNormSq (B_n n tx.1 tx.2) ∂μ_st ≤ C_B) ∧
      (∀ n, MemLp (fun tx : ℝ × Space3 => q_n n tx.1 tx.2) 2 μ_st) ∧
      (∀ n, (q_Lp n : ℝ × Space3 → ℝ) =ᵐ[μ_st] fun tx => q_n n tx.1 tx.2) ∧
      (p_V = fun t x => pV_Lp (t, x)) ∧
      MemLp (fun tx : ℝ × Space3 => p_V tx.1 tx.2) 2 μ_st ∧
      Filter.Tendsto q_Lp Filter.atTop (nhds pV_Lp) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)), p_V t =ᵐ[volume] ns.rieszPressure (multiApproxFlux c θ cfg b t)) ∧
      (∀ n, ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) →
        ∫ s in Set.Ioo ε 1, ∫ x : Space3,
          (-inner ℝ ((z_n n s).1 x) (timeDerivVec η s x + laplacianVec (fun y => η (s, y)) x)
            - ∑ p : Fin 3, ∑ q : Fin 3,
                (lam n * B_n n s x p q + multiApproxFlux c θ cfg b s x p q) *
                  partialDerivScalar q (fun y => η (s, y) p) x
            - q_n n s x * divVec (fun y => η (s, y)) x) = 0) := by
  dsimp only
  let F_V := multiApproxFlux c θ cfg b
  let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
  let lam : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n => by dsimp [lam]; positivity
  rcases multiApproxFlux_memLp2 c θ cfg b V_H hV_ae hV_cont hε hε1 with
    ⟨MV, BV, hMV_pos, hBV_nn, hV_norm_le, hV_unif, hV_memLp, hFV_memLp2, hFV_slice⟩
  have hFV_sq_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (F_V tx.1 tx.2)) μ_st :=
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      (memLp_two_iff_integrable_sq (hFV_memLp2 p q).aestronglyMeasurable).mp (hFV_memLp2 p q)
  let h : ℝ := Real.sqrt ε
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hε
  have hsol_all : ∀ n : ℕ,
      ∃ (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        IsRegularizedSolution ker (fun _ _ => (0 : Space3)) (fun t x p q => lam n * F_V t x p q)
          (lam n • V_H ε) ε h w gradW p := fun n =>
    ns.mollified_NS_wellposed ker (fun _ _ => (0 : Space3)) (fun t x p q => lam n * F_V t x p q)
      ε h hε hε1 hh_pos (le_refl h) aestronglyMeasurable_const ⟨0, fun _ _ _ => by simp⟩
      (fun p q => (hFV_memLp2 p q).const_mul (lam n)) (lam n • V_H ε)
  choose w_n gradW_n p_n hreg_n using hsol_all
  let E0 : ℝ := ‖V_H ε‖ ^ 2 + ∫ tx : ℝ × Space3, tensorNormSq (F_V tx.1 tx.2) ∂μ_st + 1
  have hE0_pos : 0 < E0 := by
    have : 0 ≤ ∫ tx : ℝ × Space3, tensorNormSq (F_V tx.1 tx.2) ∂μ_st :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [E0]; positivity
  have hw_energy_le : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc ε 1 → ‖w_n n t‖ ^ 2 ≤ (lam n) ^ 2 * E0 := by
    intro n t ht
    have hid := (hreg_n n).energy_identity t ht
    have hgrad_sq_int : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradW_n n) tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) := by
      have h1 : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradW_n n) tx.1 tx.2) μ_st :=
        integrable_finsetSum _ fun k _ =>
          (memLp_two_iff_integrable_sq_norm ((hreg_n n).grad_memLp2 k).aestronglyMeasurable).mp
            ((hreg_n n).grad_memLp2 k)
      exact h1.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    have hF_sq_int_t : Integrable (fun tx : ℝ × Space3 => (lam n) ^ 2 * tensorNormSq (F_V tx.1 tx.2))
        ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) :=
      (hFV_sq_int.const_mul _).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    have hcross_le :
        ∫ q in Set.Ioo ε t, ∫ x : Space3,
          ∑ i : Fin 3, ∑ k : Fin 3,
            (outerProd ((w_n n q).1 x) 0 i k + outerProd 0 ((w_n n q).1 x) i k + lam n * F_V q x i k) *
              (gradW_n n q x k) i ≤
        (1 / 2 : ℝ) * (∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq (gradW_n n) q x) +
        (1 / 2 : ℝ) * ((lam n) ^ 2 * ∫ tx : ℝ × Space3, tensorNormSq (F_V tx.1 tx.2) ∂μ_st) := by
      have hpt : ∀ (q : ℝ) (x : Space3),
          ∑ i : Fin 3, ∑ k : Fin 3,
            (outerProd ((w_n n q).1 x) 0 i k + outerProd 0 ((w_n n q).1 x) i k + lam n * F_V q x i k) *
              (gradW_n n q x k) i ≤
          (1 / 2 : ℝ) * gradNormSq (gradW_n n) q x + (1 / 2 : ℝ) * ((lam n) ^ 2 * tensorNormSq (F_V q x)) := by
        intro q x
        have hzero : ∀ i k : Fin 3,
            outerProd ((w_n n q).1 x) 0 i k + outerProd 0 ((w_n n q).1 x) i k + lam n * F_V q x i k =
            lam n * F_V q x i k := fun i k => by simp [outerProd]
        simp_rw [hzero]
        have hgrad_eq : gradNormSq (gradW_n n) q x = ∑ i : Fin 3, ∑ k : Fin 3, ((gradW_n n q x k) i) ^ 2 := by
          unfold gradNormSq; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
        rw [hgrad_eq, tensorNormSq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        nlinarith [sq_nonneg (lam n * F_V q x i k - (gradW_n n q x k) i)]
      have hprod_int : Integrable (fun tx : ℝ × Space3 =>
          ∑ i : Fin 3, ∑ k : Fin 3,
            (outerProd ((w_n n tx.1).1 tx.2) 0 i k + outerProd 0 ((w_n n tx.1).1 tx.2) i k + lam n * F_V tx.1 tx.2 i k) *
              (gradW_n n tx.1 tx.2 k) i)
          ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) := by
        have hzero : ∀ tx : ℝ × Space3,
            ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd ((w_n n tx.1).1 tx.2) 0 i k + outerProd 0 ((w_n n tx.1).1 tx.2) i k + lam n * F_V tx.1 tx.2 i k) *
                (gradW_n n tx.1 tx.2 k) i =
            ∑ i : Fin 3, ∑ k : Fin 3, (lam n * F_V tx.1 tx.2 i k) * (gradW_n n tx.1 tx.2 k) i := fun tx =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp [outerProd]
        simp_rw [hzero]
        refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
        have h1 : MemLp (fun tx : ℝ × Space3 => lam n * F_V tx.1 tx.2 i k) 2
            ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) :=
          ((hFV_memLp2 i k).const_mul (lam n)).mono_measure
            (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
        have h2 : MemLp (fun tx : ℝ × Space3 => (gradW_n n tx.1 tx.2 k) i) 2
            ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) := by
          have hg2 : MemLp (fun tx : ℝ × Space3 => gradW_n n tx.1 tx.2 k) 2
              ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) :=
            ((hreg_n n).grad_memLp2 k).mono_measure
              (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
          exact hg2.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg2.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun tx => PiLp.norm_apply_le (gradW_n n tx.1 tx.2 k) i)
        exact h1.integrable_mul h2
      have hdom_int : Integrable (fun tx : ℝ × Space3 =>
            (1 / 2 : ℝ) * gradNormSq (gradW_n n) tx.1 tx.2 +
            (1 / 2 : ℝ) * ((lam n) ^ 2 * tensorNormSq (F_V tx.1 tx.2)))
          ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) :=
        (hgrad_sq_int.const_mul (1 / 2 : ℝ)).add (hF_sq_int_t.const_mul (1 / 2 : ℝ))
      have hle_prod := integral_mono hprod_int hdom_int fun tx => hpt tx.1 tx.2
      rw [integral_prod _ hprod_int] at hle_prod
      have hdom_eq : ∫ tx : ℝ × Space3,
          ((1 / 2 : ℝ) * gradNormSq (gradW_n n) tx.1 tx.2 +
           (1 / 2 : ℝ) * ((lam n) ^ 2 * tensorNormSq (F_V tx.1 tx.2)))
          ∂((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) =
          (1 / 2 : ℝ) * (∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq (gradW_n n) q x) +
          (1 / 2 : ℝ) * ((lam n) ^ 2 * ∫ tx : ℝ × Space3, tensorNormSq (F_V tx.1 tx.2)
            ∂((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3))) := by
        rw [integral_add (hgrad_sq_int.const_mul _) (hF_sq_int_t.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_prod _ hgrad_sq_int]
      rw [hdom_eq] at hle_prod
      have hmono_F : ∫ tx : ℝ × Space3, tensorNormSq (F_V tx.1 tx.2)
            ∂((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) ≤
          ∫ tx : ℝ × Space3, tensorNormSq (F_V tx.1 tx.2) ∂μ_st := by
        have hsub_st : Set.Ioo ε t ×ˢ (Set.univ : Set Space3) ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) :=
          Set.prod_mono (Set.Ioo_subset_Ioo_right ht.2) Set.Subset.rfl
        dsimp only [μ_st]
        rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
        have hFV_on : IntegrableOn (fun tx : ℝ × Space3 => tensorNormSq (F_V tx.1 tx.2))
            (Set.Ioo ε 1 ×ˢ Set.univ) ((volume : Measure ℝ).prod volume) := by
          change Integrable _ (((volume : Measure ℝ).prod volume).restrict (Set.Ioo ε 1 ×ˢ Set.univ))
          rwa [← Measure.restrict_prod_eq_prod_univ]
        exact setIntegral_mono_set hFV_on
          (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ htx => hsub_st htx)
      have hnn_lam : 0 ≤ (1 / 2 : ℝ) * (lam n) ^ 2 := by positivity
      nlinarith
    have hgrad_nn : 0 ≤ ∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq (gradW_n n) q x :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hinit_norm : ‖lam n • V_H ε‖ ^ 2 = (lam n) ^ 2 * ‖V_H ε‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos n).le, mul_pow]
    rw [hinit_norm] at hid
    change ‖w_n n t‖ ^ 2 ≤ (lam n) ^ 2 * (‖V_H ε‖ ^ 2 + ∫ tx : ℝ × Space3, tensorNormSq (F_V tx.1 tx.2) ∂μ_st + 1)
    nlinarith [sq_nonneg (lam n)]
  let z_n : ℕ → ℝ → EnergySpace := fun n t => (lam n)⁻¹ • w_n n t
  let q_n : ℕ → ℝ → Space3 → ℝ := fun n t x => (lam n)⁻¹ * p_n n t x
  have hz_cont : ∀ n : ℕ, ContinuousOn (z_n n) (Set.Icc ε 1) := fun n =>
    ((hreg_n n).continuous_H).const_smul (lam n)⁻¹
  have hz_norm_le : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc ε 1 → ‖z_n n t‖ ≤ Real.sqrt E0 := by
    intro n t ht
    have h1 := hw_energy_le n t ht
    have h2 : ‖z_n n t‖ ^ 2 ≤ E0 := by
      dsimp [z_n]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hlam_pos n).le), mul_pow, inv_pow]
      rw [inv_mul_le_iff₀ (sq_pos_of_pos (hlam_pos n))]; exact h1
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (norm_nonneg _)] at h3
  have hz_init : ∀ n : ℕ, z_n n ε = V_H ε := fun n => by
    dsimp [z_n]; rw [(hreg_n n).init_eq, smul_smul, inv_mul_cancel₀ (hlam_pos n).ne', one_smul]
  have hz_rep_all : ∀ n : ℕ, ∃ zr : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => zr tx.1 tx.2) μ_st ∧
      ∀ s ∈ Set.Icc ε 1, zr s =ᵐ[volume] (z_n n s).1 := fun n =>
    energySpace_joint_rep hf hε.le hε1 (z_n n) (hz_cont n)
  choose z_rep hz_rep_meas hz_rep_ae using hz_rep_all
  let C_ker : ℝ := (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2)
  have hC_ker_nn : 0 ≤ C_ker := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (Real.rpow_nonneg hh_pos.le _)
  let B_n : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun n t x p q =>
    outerProd (z_rep n t x) (mollify ker h (z_n n t).1 x) p q
  have hBn_slice_bound : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo ε 1 → ∀ p q : Fin 3,
      MemLp (fun x : Space3 => B_n n t x p q) 2 volume ∧
      ∫ x : Space3, (B_n n t x p q) ^ 2 ≤ (C_ker * Real.sqrt E0) ^ 2 * E0 := by
    intro n t ht p q
    have ht_Icc : t ∈ Set.Icc ε 1 := Set.Ioo_subset_Icc_self ht
    have hm1 : AEStronglyMeasurable (fun x : Space3 => z_rep n t x) volume :=
      (Lp.memLp (z_n n t).1).aestronglyMeasurable.congr (hz_rep_ae n t ht_Icc).symm
    have hpair : Continuous (fun x : Space3 => (t, x)) := continuous_const.prodMk continuous_id
    have hm2 : Continuous (fun x : Space3 => mollify ker h (z_n n t).1 x) := by
      simpa [Function.comp_def] using
        (mollify_continuousOn_spacetime ker hh_pos (hz_cont n)).comp_continuous hpair fun x => ⟨ht_Icc, Set.mem_univ x⟩
    have hmB : AEStronglyMeasurable (fun x : Space3 => B_n n t x p q) volume :=
      ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp_aestronglyMeasurable hm1).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hm2).aestronglyMeasurable
    have hzr_sq : Integrable (fun x : Space3 => ‖z_rep n t x‖ ^ 2) :=
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp (z_n n t).1).aestronglyMeasurable).mp
        (Lp.memLp (z_n n t).1)).congr (by filter_upwards [hz_rep_ae n t ht_Icc] with x hx; rw [hx])
    have hpt : ∀ x : Space3, (B_n n t x p q) ^ 2 ≤ (C_ker * Real.sqrt E0) ^ 2 * ‖z_rep n t x‖ ^ 2 := fun x => by
      have h1 := outerProd_sq_le (z_rep n t x) (mollify ker h (z_n n t).1 x) p q
      have h2 : ‖mollify ker h (z_n n t).1 x‖ ≤ C_ker * Real.sqrt E0 :=
        le_trans (mollify_norm_le_L2 ker hh_pos (z_n n t).1 x)
          (mul_le_mul_of_nonneg_left (hz_norm_le n t ht_Icc) hC_ker_nn)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖z_rep n t x‖)
      linarith
    have hint : Integrable (fun x : Space3 => (B_n n t x p q) ^ 2) :=
      (hzr_sq.const_mul _).mono' (hmB.pow 2)
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
    refine ⟨(memLp_two_iff_integrable_sq hmB).mpr hint, ?_⟩
    calc ∫ x : Space3, (B_n n t x p q) ^ 2
        ≤ ∫ x : Space3, (C_ker * Real.sqrt E0) ^ 2 * ‖z_rep n t x‖ ^ 2 :=
          integral_mono hint (hzr_sq.const_mul _) hpt
      _ = (C_ker * Real.sqrt E0) ^ 2 * ‖(z_n n t).1‖ ^ 2 := by
          rw [integral_const_mul, ← l2_norm_sq_eq (z_n n t).1]; congr 1
          exact integral_congr_ae (by filter_upwards [hz_rep_ae n t ht_Icc] with x hx; rw [hx])
      _ ≤ (C_ker * Real.sqrt E0) ^ 2 * E0 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hz_norm_le n t ht_Icc) 2
          rw [Real.sq_sqrt hE0_pos.le] at hsq
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hBn_memLp2 : ∀ n : ℕ, ∀ p q : Fin 3, MemLp (fun tx : ℝ × Space3 => B_n n tx.1 tx.2 p q) 2 μ_st := by
    intro n p q
    have hmoll_c := mollify_continuousOn_spacetime ker hh_pos (hz_cont n)
    have hmoll_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (z_n n tx.1).1 tx.2) μ_st := by
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (z_n n tx.1).1 tx.2)
          (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε 1 ×ˢ Set.univ)) :=
        (hmoll_c.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioo.prod MeasurableSet.univ)
      rwa [← Measure.restrict_prod_eq_prod_univ] at h1
    have hmeas_B : AEStronglyMeasurable (fun tx : ℝ × Space3 => B_n n tx.1 tx.2 p q) μ_st :=
      ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp_aestronglyMeasurable (hz_rep_meas n)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp_aestronglyMeasurable hmoll_m)
    refine (memLp_two_iff_integrable_sq hmeas_B).mpr ?_
    have hmsq : AEStronglyMeasurable (fun tx : ℝ × Space3 => (B_n n tx.1 tx.2 p q) ^ 2) μ_st := hmeas_B.pow 2
    rw [integrable_prod_iff hmsq]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact (memLp_two_iff_integrable_sq (hBn_slice_bound n t ht p q).1.aestronglyMeasurable).mp
                 (hBn_slice_bound n t ht p q).1, ?_⟩
    refine (integrableOn_const (C := (C_ker * Real.sqrt E0) ^ 2 * E0) (hs := measure_Ioo_lt_top.ne)).mono'
      (hmeas_B.pow 2).norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖(B_n n t x p q) ^ 2‖) = fun x => (B_n n t x p q) ^ 2 := by
      ext x; exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]; exact (hBn_slice_bound n t ht p q).2
  let C_B : ℝ := 9 * (C_ker * Real.sqrt E0) ^ 2 * E0
  have hC_B_nn : 0 ≤ C_B := by positivity
  have hBn_slice_tensor : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo ε 1 →
      ∫ x : Space3, tensorNormSq (B_n n t x) ≤ C_B := by
    intro n t ht
    have hi_pq : ∀ p q : Fin 3, Integrable (fun x : Space3 => (B_n n t x p q) ^ 2) := fun p q =>
      (memLp_two_iff_integrable_sq (hBn_slice_bound n t ht p q).1.aestronglyMeasurable).mp (hBn_slice_bound n t ht p q).1
    unfold tensorNormSq
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi_pq p q]
    calc ∑ p : Fin 3, ∫ x : Space3, ∑ q : Fin 3, (B_n n t x p q) ^ 2
        = ∑ p : Fin 3, ∑ q : Fin 3, ∫ x : Space3, (B_n n t x p q) ^ 2 :=
          Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => hi_pq p q
      _ ≤ ∑ _p : Fin 3, ∑ _q : Fin 3, (C_ker * Real.sqrt E0) ^ 2 * E0 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => (hBn_slice_bound n t ht p q).2
      _ = C_B := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_B]; ring
  have hBn_int_le : ∀ n : ℕ, ∫ tx : ℝ × Space3, tensorNormSq (B_n n tx.1 tx.2) ∂μ_st ≤ C_B := by
    intro n
    have hint : Integrable (fun tx : ℝ × Space3 => tensorNormSq (B_n n tx.1 tx.2)) μ_st :=
      integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
        (memLp_two_iff_integrable_sq (hBn_memLp2 n p q).aestronglyMeasurable).mp (hBn_memLp2 n p q)
    rw [integral_prod _ hint]
    calc ∫ t in Set.Ioo ε 1, ∫ x : Space3, tensorNormSq (B_n n t x)
        ≤ ∫ _t in Set.Ioo ε 1, C_B :=
          setIntegral_mono_on hint.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun t ht => hBn_slice_tensor n t ht
      _ = (1 - ε) * C_B := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      _ ≤ 1 * C_B := by gcongr; linarith
      _ = C_B := one_mul _
  -- Scaled distributional equation for `(z_n, q_n)`
  have hzn_dist : ∀ (n : ℕ) (η : ℝ × Space3 → Space3),
      ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) →
      ∫ s in Set.Ioo ε 1, ∫ x : Space3,
        (-inner ℝ ((z_n n s).1 x) (timeDerivVec η s x + laplacianVec (fun y => η (s, y)) x)
          - ∑ p : Fin 3, ∑ q : Fin 3,
              (lam n * B_n n s x p q + F_V s x p q) * partialDerivScalar q (fun y => η (s, y) p) x
          - q_n n s x * divVec (fun y => η (s, y)) x) = 0 := by
    intro n η hη_sm hη_supp hη_tsupp
    have hw_eq := (hreg_n n).distributional_eq η hη_sm hη_supp hη_tsupp
    have hsc : (lam n)⁻¹ * ∫ s in Set.Ioo ε 1, ∫ x : Space3,
        (-inner ℝ ((w_n n s).1 x) (timeDerivVec η s x + laplacianVec (fun y => η (s, y)) x)
          - ∑ p : Fin 3, ∑ q : Fin 3,
              (outerProd ((w_n n s).1 x) (mollify ker h (w_n n s).1 x) p q
                + outerProd ((w_n n s).1 x) 0 p q + outerProd 0 ((w_n n s).1 x) p q
                + lam n * F_V s x p q) * partialDerivScalar q (fun y => η (s, y) p) x
          - p_n n s x * divVec (fun y => η (s, y)) x) = 0 := by rw [hw_eq, mul_zero]
    rw [← integral_const_mul] at hsc; rw [← hsc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [← integral_const_mul]
    have hs_Icc : s ∈ Set.Icc ε 1 := Set.Ioo_subset_Icc_self hs
    have hwm : (w_n n s).1 = lam n • (z_n n s).1 := by
      dsimp [z_n]; rw [smul_smul, mul_inv_cancel₀ (hlam_pos n).ne', one_smul]
    have hmoll_scale : ∀ x : Space3, mollify ker h (w_n n s).1 x = lam n • mollify ker h (z_n n s).1 x := fun x => by
      unfold mollify; rw [← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (lam n) (z_n n s).1] with y hy
      rw [hwm, hy, Pi.smul_apply, smul_comm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (lam n)⁻¹ (w_n n s).1, hz_rep_ae n s hs_Icc,
      Lp.coeFn_smul (lam n) (z_n n s).1] with x hsm1 hzr hsm2
    have hz_x : (z_n n s).1 x = (lam n)⁻¹ • (w_n n s).1 x := by dsimp [z_n]; rw [hsm1, Pi.smul_apply]
    have hw_x : (w_n n s).1 x = lam n • z_rep n s x := by rw [hwm, hsm2, Pi.smul_apply, hzr]
    rw [hz_x, real_inner_smul_left]
    have hsum_eq : ∑ p : Fin 3, ∑ q : Fin 3,
        (outerProd ((w_n n s).1 x) (mollify ker h (w_n n s).1 x) p q
          + outerProd ((w_n n s).1 x) 0 p q + outerProd 0 ((w_n n s).1 x) p q
          + lam n * F_V s x p q) * partialDerivScalar q (fun y => η (s, y) p) x =
        lam n * ∑ p : Fin 3, ∑ q : Fin 3,
          (lam n * B_n n s x p q + F_V s x p q) * partialDerivScalar q (fun y => η (s, y) p) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [B_n]; rw [hw_x, hmoll_scale x]; unfold outerProd
      simp only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, zero_mul, add_zero]; ring
    rw [hsum_eq]; dsimp only [q_n]
    have hne : lam n ≠ 0 := (hlam_pos n).ne'
    field_simp [hne]
  -- Identify `q_n` via `ns.pressure_eq_riesz`
  have hqn_memLp : ∀ n : ℕ, MemLp (fun tx : ℝ × Space3 => q_n n tx.1 tx.2) 2 μ_st := fun n =>
    (hreg_n n).pressure_memLp2.const_mul (lam n)⁻¹
  have hqn_riesz : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
      q_n n t =ᵐ[volume] fun x => lam n * ns.rieszPressure (B_n n t) x + ns.rieszPressure (F_V t) x := by
    intro n
    let Ftot : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x p q => lam n * B_n n t x p q + F_V t x p q
    have hFtot_mem : ∀ p q : Fin 3, MemLp (fun tx : ℝ × Space3 => Ftot tx.1 tx.2 p q) 2 μ_st := fun p q =>
      ((hBn_memLp2 n p q).const_mul (lam n)).add (hFV_memLp2 p q)
    have hpr := ns.pressure_eq_riesz ε 1 (z_n n) Ftot (q_n n) hε1 hFtot_mem (hqn_memLp n) (hzn_dist n)
    filter_upwards [hpr, ae_restrict_mem measurableSet_Ioo] with t hpt ht
    have hBt : ∀ p q : Fin 3, MemLp (fun x : Space3 => B_n n t x p q) 2 volume := fun p q =>
      (hBn_slice_bound n t ht p q).1
    have hFVt : ∀ p q : Fin 3, MemLp (fun x : Space3 => F_V t x p q) 2 volume := hFV_slice t ht
    have hadd := ns.rieszPressure_add (fun x p q => lam n * B_n n t x p q) (F_V t)
      (fun p q => Or.inl ((hBt p q).const_mul _)) (fun p q => Or.inl (hFVt p q))
    have hsm1 := ns.rieszPressure_smul (lam n) (B_n n t) (fun p q => Or.inl (hBt p q))
    filter_upwards [hpt, hadd, hsm1] with x hx1 hx2 hx3
    rw [hx1, show Ftot t = fun y p q => lam n * B_n n t y p q + F_V t y p q from rfl, hx2, hx3]
  -- `q_Lp` is Cauchy in `Lp ℝ 2 μ_st`
  let q_Lp : ℕ → Lp ℝ 2 μ_st := fun n => (hqn_memLp n).toLp (fun tx => q_n n tx.1 tx.2)
  have hq_diff_le : ∀ n₁ n₂ : ℕ,
      ‖q_Lp n₁ - q_Lp n₂‖ ^ 2 ≤ 2 * ns.C_CZ2 * C_B * ((lam n₁) ^ 2 + (lam n₂) ^ 2) := by
    intro n₁ n₂
    have hnorm_sq : ‖q_Lp n₁ - q_Lp n₂‖ ^ 2 = ∫ tx : ℝ × Space3, (q_n n₁ tx.1 tx.2 - q_n n₂ tx.1 tx.2) ^ 2 ∂μ_st := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (q_Lp n₁) (q_Lp n₂), (hqn_memLp n₁).coeFn_toLp, (hqn_memLp n₂).coeFn_toLp] with tx h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; simp [sq]
    rw [hnorm_sq]
    have hint_diff : Integrable (fun tx : ℝ × Space3 => (q_n n₁ tx.1 tx.2 - q_n n₂ tx.1 tx.2) ^ 2) μ_st :=
      (memLp_two_iff_integrable_sq ((hqn_memLp n₁).sub (hqn_memLp n₂)).aestronglyMeasurable).mp
        ((hqn_memLp n₁).sub (hqn_memLp n₂))
    rw [integral_prod _ hint_diff]
    have hslice_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
        ∫ x : Space3, (q_n n₁ t x - q_n n₂ t x) ^ 2 ≤
          2 * ns.C_CZ2 * ((lam n₁) ^ 2 * (∫ x : Space3, tensorNormSq (B_n n₁ t x)) +
                          (lam n₂) ^ 2 * (∫ x : Space3, tensorNormSq (B_n n₂ t x))) := by
      filter_upwards [hqn_riesz n₁, hqn_riesz n₂, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
      have hr1 := ns.rieszPressure_L2 (B_n n₁ t) (fun p q => (hBn_slice_bound n₁ t ht p q).1)
      have hr2 := ns.rieszPressure_L2 (B_n n₂ t) (fun p q => (hBn_slice_bound n₂ t ht p q).1)
      have hsub_ae : (fun x : Space3 => (q_n n₁ t x - q_n n₂ t x) ^ 2) =ᵐ[volume]
          fun x => (lam n₁ * ns.rieszPressure (B_n n₁ t) x - lam n₂ * ns.rieszPressure (B_n n₂ t) x) ^ 2 := by
        filter_upwards [h1, h2] with x hx1 hx2; rw [hx1, hx2]; ring
      rw [integral_congr_ae hsub_ae]
      have hi1 : Integrable (fun x : Space3 => (lam n₁ * ns.rieszPressure (B_n n₁ t) x) ^ 2) :=
        (memLp_two_iff_integrable_sq (hr1.1.const_mul (lam n₁)).aestronglyMeasurable).mp (hr1.1.const_mul (lam n₁))
      have hi2 : Integrable (fun x : Space3 => (lam n₂ * ns.rieszPressure (B_n n₂ t) x) ^ 2) :=
        (memLp_two_iff_integrable_sq (hr2.1.const_mul (lam n₂)).aestronglyMeasurable).mp (hr2.1.const_mul (lam n₂))
      have hi_diff : Integrable (fun x : Space3 =>
          (lam n₁ * ns.rieszPressure (B_n n₁ t) x - lam n₂ * ns.rieszPressure (B_n n₂ t) x) ^ 2) :=
        (memLp_two_iff_integrable_sq ((hr1.1.const_mul _).sub (hr2.1.const_mul _)).aestronglyMeasurable).mp
          ((hr1.1.const_mul _).sub (hr2.1.const_mul _))
      calc ∫ x : Space3, (lam n₁ * ns.rieszPressure (B_n n₁ t) x - lam n₂ * ns.rieszPressure (B_n n₂ t) x) ^ 2
          ≤ ∫ x : Space3, (2 * (lam n₁ * ns.rieszPressure (B_n n₁ t) x) ^ 2 +
              2 * (lam n₂ * ns.rieszPressure (B_n n₂ t) x) ^ 2) :=
            integral_mono hi_diff ((hi1.const_mul 2).add (hi2.const_mul 2)) fun x => by
              nlinarith [sq_nonneg (lam n₁ * ns.rieszPressure (B_n n₁ t) x + lam n₂ * ns.rieszPressure (B_n n₂ t) x)]
        _ = 2 * ((lam n₁) ^ 2 * ∫ x : Space3, (ns.rieszPressure (B_n n₁ t) x) ^ 2) +
            2 * ((lam n₂) ^ 2 * ∫ x : Space3, (ns.rieszPressure (B_n n₂ t) x) ^ 2) := by
            rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
            simp_rw [mul_pow, integral_const_mul]
        _ ≤ 2 * ((lam n₁) ^ 2 * (ns.C_CZ2 * ∫ x : Space3, tensorNormSq (B_n n₁ t x))) +
            2 * ((lam n₂) ^ 2 * (ns.C_CZ2 * ∫ x : Space3, tensorNormSq (B_n n₂ t x))) := by
            gcongr; exact hr1.2; exact hr2.2
        _ = 2 * ns.C_CZ2 * ((lam n₁) ^ 2 * (∫ x : Space3, tensorNormSq (B_n n₁ t x)) +
                            (lam n₂) ^ 2 * (∫ x : Space3, tensorNormSq (B_n n₂ t x))) := by ring
    have hB_prod : ∀ k : ℕ, Integrable (fun tx : ℝ × Space3 => tensorNormSq (B_n k tx.1 tx.2)) μ_st := fun k =>
      integrable_finsetSum Finset.univ fun p _ => integrable_finsetSum Finset.univ fun q _ =>
        (memLp_two_iff_integrable_sq (hBn_memLp2 k p q).aestronglyMeasurable).mp (hBn_memLp2 k p q)
    have hB_int_t : ∀ k : ℕ, IntegrableOn (fun t : ℝ => ∫ x : Space3, tensorNormSq (B_n k t x)) (Set.Ioo ε 1) :=
      fun k => (hB_prod k).integral_prod_left
    have hRHS_int : IntegrableOn (fun t : ℝ =>
        2 * ns.C_CZ2 * ((lam n₁) ^ 2 * (∫ x : Space3, tensorNormSq (B_n n₁ t x)) +
                        (lam n₂) ^ 2 * (∫ x : Space3, tensorNormSq (B_n n₂ t x)))) (Set.Ioo ε 1) :=
      (((hB_int_t n₁).const_mul ((lam n₁) ^ 2)).add ((hB_int_t n₂).const_mul ((lam n₂) ^ 2))).const_mul (2 * ns.C_CZ2)
    have hCZ_pos := ns.C_CZ2_pos
    calc ∫ t in Set.Ioo ε 1, ∫ x : Space3, (q_n n₁ t x - q_n n₂ t x) ^ 2
        ≤ ∫ t in Set.Ioo ε 1,
            2 * ns.C_CZ2 * ((lam n₁) ^ 2 * (∫ x : Space3, tensorNormSq (B_n n₁ t x)) +
                            (lam n₂) ^ 2 * (∫ x : Space3, tensorNormSq (B_n n₂ t x))) :=
          integral_mono_ae hint_diff.integral_prod_left hRHS_int hslice_ae
      _ = 2 * ns.C_CZ2 * ((lam n₁) ^ 2 * (∫ tx : ℝ × Space3, tensorNormSq (B_n n₁ tx.1 tx.2) ∂μ_st) +
                          (lam n₂) ^ 2 * (∫ tx : ℝ × Space3, tensorNormSq (B_n n₂ tx.1 tx.2) ∂μ_st)) := by
          rw [integral_const_mul, integral_add ((hB_int_t n₁).const_mul _) ((hB_int_t n₂).const_mul _),
            integral_const_mul, integral_const_mul, ← integral_prod _ (hB_prod n₁), ← integral_prod _ (hB_prod n₂)]
      _ ≤ 2 * ns.C_CZ2 * ((lam n₁) ^ 2 * C_B + (lam n₂) ^ 2 * C_B) := by
          gcongr; exact hBn_int_le n₁; exact hBn_int_le n₂
      _ = 2 * ns.C_CZ2 * C_B * ((lam n₁) ^ 2 + (lam n₂) ^ 2) := by ring
  have hq_cauchy : CauchySeq q_Lp := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlim : Filter.Tendsto (fun n : ℕ => lam n) Filter.atTop (nhds 0) := by
      simpa only [lam, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hB_pos : 0 < 4 * ns.C_CZ2 * C_B + 1 := by have := ns.C_CZ2_pos; positivity
    have hev := hlim.eventually (Metric.ball_mem_nhds 0 (show 0 < δ / Real.sqrt (4 * ns.C_CZ2 * C_B + 1) by positivity))
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ => ?_⟩
    have h1 : lam n₁ < δ / Real.sqrt (4 * ns.C_CZ2 * C_B + 1) := by
      have := hN n₁ hn₁; rwa [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos n₁)] at this
    have h2 : lam n₂ < δ / Real.sqrt (4 * ns.C_CZ2 * C_B + 1) := by
      have := hN n₂ hn₂; rwa [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos n₂)] at this
    have hsq1 : (lam n₁) ^ 2 + (lam n₂) ^ 2 < 2 * (δ ^ 2 / (4 * ns.C_CZ2 * C_B + 1)) := by
      have ha : (lam n₁) ^ 2 < (δ / Real.sqrt (4 * ns.C_CZ2 * C_B + 1)) ^ 2 :=
        pow_lt_pow_left₀ h1 (hlam_pos n₁).le two_ne_zero
      have hb : (lam n₂) ^ 2 < (δ / Real.sqrt (4 * ns.C_CZ2 * C_B + 1)) ^ 2 :=
        pow_lt_pow_left₀ h2 (hlam_pos n₂).le two_ne_zero
      rw [div_pow, Real.sq_sqrt hB_pos.le] at ha hb; linarith
    have hdist_sq : dist (q_Lp n₁) (q_Lp n₂) ^ 2 < δ ^ 2 := by
      rw [dist_eq_norm]
      calc ‖q_Lp n₁ - q_Lp n₂‖ ^ 2
          ≤ 2 * ns.C_CZ2 * C_B * ((lam n₁) ^ 2 + (lam n₂) ^ 2) := hq_diff_le n₁ n₂
        _ ≤ (2 * ns.C_CZ2 * C_B) * (2 * (δ ^ 2 / (4 * ns.C_CZ2 * C_B + 1))) :=
            mul_le_mul_of_nonneg_left hsq1.le (by have := ns.C_CZ2_pos; positivity)
        _ = (4 * ns.C_CZ2 * C_B) / (4 * ns.C_CZ2 * C_B + 1) * δ ^ 2 := by ring
        _ < 1 * δ ^ 2 := by gcongr; rw [div_lt_one hB_pos]; linarith
        _ = δ ^ 2 := one_mul _
    nlinarith [dist_nonneg (x := q_Lp n₁) (y := q_Lp n₂)]
  rcases cauchySeq_tendsto_of_complete hq_cauchy with ⟨pV_Lp, hpV_tendsto⟩
  let p_V : ℝ → Space3 → ℝ := fun t x => pV_Lp (t, x)
  have hpV_memLp : MemLp (fun tx : ℝ × Space3 => p_V tx.1 tx.2) 2 μ_st := Lp.memLp pV_Lp
  -- Identify `p_V t =ᵐ ns.rieszPressure (F_V t)` for a.e. `t ∈ (ε, 1)`
  have hpV_riesz : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
      p_V t =ᵐ[volume] ns.rieszPressure (F_V t) := by
    have hL1_tendsto : Filter.Tendsto (fun n : ℕ =>
        ∫ t in Set.Ioo ε 1, ∫ x : Space3, (q_n n t x - p_V t x) ^ 2) Filter.atTop (nhds 0) := by
      have heq : ∀ n : ℕ, ∫ t in Set.Ioo ε 1, ∫ x : Space3, (q_n n t x - p_V t x) ^ 2 = ‖q_Lp n - pV_Lp‖ ^ 2 := by
        intro n
        have hint : Integrable (fun tx : ℝ × Space3 => (q_n n tx.1 tx.2 - p_V tx.1 tx.2) ^ 2) μ_st :=
          (memLp_two_iff_integrable_sq ((hqn_memLp n).sub hpV_memLp).aestronglyMeasurable).mp
            ((hqn_memLp n).sub hpV_memLp)
        rw [← integral_prod _ hint, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (q_Lp n) pV_Lp, (hqn_memLp n).coeFn_toLp] with tx h1 h2
        rw [h1, Pi.sub_apply, h2]; simp [p_V, sq]
      simp_rw [heq]
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hpV_tendsto).pow 2
    have hex_sub : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
        ∫ t in Set.Ioo ε 1, ∫ x : Space3, (q_n m t x - p_V t x) ^ 2 ≤ ((2 : ℝ)⁻¹) ^ k := fun k => by
      have hev := (hL1_tendsto.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k))).and
        (Filter.eventually_ge_atTop k)
      rcases hev.exists with ⟨m, hm1, hm2⟩
      exact ⟨m, hm2, hm1.le⟩
    choose sub hsub_ge hsub_le using hex_sub
    have hae_sub : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
        Filter.Tendsto (fun k : ℕ => ∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2) Filter.atTop (nhds 0) := by
      have hint_k : ∀ k : ℕ, IntegrableOn (fun t : ℝ => ∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2) (Set.Ioo ε 1) :=
        fun k => ((memLp_two_iff_integrable_sq ((hqn_memLp (sub k)).sub hpV_memLp).aestronglyMeasurable).mp
          ((hqn_memLp (sub k)).sub hpV_memLp)).integral_prod_left
      have hmeas_k : ∀ k : ℕ, AEMeasurable (fun t : ℝ =>
          ENNReal.ofReal (∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2)) (volume.restrict (Set.Ioo ε 1)) :=
        fun k => (hint_k k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have htsum_lt : ∫⁻ t in Set.Ioo ε 1,
          ∑' k : ℕ, ENNReal.ofReal (∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2) < ⊤ := by
        rw [lintegral_tsum hmeas_k]
        calc ∑' k : ℕ, ∫⁻ t in Set.Ioo ε 1, ENNReal.ofReal (∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2)
            = ∑' k : ℕ, ENNReal.ofReal (∫ t in Set.Ioo ε 1, ∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2) := by
              congr 1; ext k
              rw [ofReal_integral_eq_lintegral_ofReal (hint_k k)
                (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
          _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
              refine ENNReal.tsum_le_tsum fun k => ?_
              rw [← ENNReal.ofReal_pow (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (hsub_le k)
          _ = (1 - ENNReal.ofReal ((2 : ℝ)⁻¹))⁻¹ := ENNReal.tsum_geometric _
          _ < ⊤ := by
              have h1 : ENNReal.ofReal ((2 : ℝ)⁻¹) < 1 := by
                rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
              exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr fun h0 => not_le_of_gt h1 (tsub_eq_zero_iff_le.mp h0))
      filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_k) htsum_lt.ne] with t ht_fin
      exact (ENNReal.summable_toReal ht_fin.ne |>.congr fun k =>
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)).tendsto_atTop_zero
    have hpV_slice_memLp : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)), MemLp (p_V t) 2 volume := by
      have hint := (memLp_two_iff_integrable_sq hpV_memLp.aestronglyMeasurable).mp hpV_memLp
      filter_upwards [hint.prod_right_ae] with t ht_int
      have hsm : StronglyMeasurable (p_V t) :=
        (Lp.stronglyMeasurable pV_Lp).comp_measurable (measurable_const.prodMk measurable_id)
      exact (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ht_int
    have hqn_riesz_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
        ∀ k : ℕ, q_n (sub k) t =ᵐ[volume] fun x =>
          lam (sub k) * ns.rieszPressure (B_n (sub k) t) x + ns.rieszPressure (F_V t) x := by
      rw [ae_all_iff]; intro k; exact hqn_riesz (sub k)
    have hdiff_sub_int_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
        ∀ k : ℕ, Integrable (fun x : Space3 => (q_n (sub k) t x - p_V t x) ^ 2) volume := by
      rw [ae_all_iff]; intro k
      have hint := (memLp_two_iff_integrable_sq ((hqn_memLp (sub k)).sub hpV_memLp).aestronglyMeasurable).mp
        ((hqn_memLp (sub k)).sub hpV_memLp)
      exact hint.prod_right_ae
    filter_upwards [hae_sub, hpV_slice_memLp, hqn_riesz_all, hdiff_sub_int_all,
      ae_restrict_mem measurableSet_Ioo] with t ht_sub ht_pV ht_r ht_d1 ht_mem
    have hR_FV := ns.rieszPressure_L2 (F_V t) (hFV_slice t ht_mem)
    have hdiff_mem : MemLp (fun x : Space3 => p_V t x - ns.rieszPressure (F_V t) x) 2 volume := ht_pV.sub hR_FV.1
    have hdiff_sq_int : Integrable (fun x : Space3 => (p_V t x - ns.rieszPressure (F_V t) x) ^ 2) :=
      (memLp_two_iff_integrable_sq hdiff_mem.aestronglyMeasurable).mp hdiff_mem
    have hzero_int : ∫ x : Space3, (p_V t x - ns.rieszPressure (F_V t) x) ^ 2 = 0 := by
      have hle_k : ∀ k : ℕ, ∫ x : Space3, (p_V t x - ns.rieszPressure (F_V t) x) ^ 2 ≤
          2 * (∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2) +
          2 * (lam (sub k)) ^ 2 * ns.C_CZ2 * C_B := by
        intro k
        have hRB := ns.rieszPressure_L2 (B_n (sub k) t) (fun p q => (hBn_slice_bound (sub k) t ht_mem p q).1)
        have h1_int : Integrable (fun x : Space3 => (q_n (sub k) t x - p_V t x) ^ 2) := ht_d1 k
        have hae_eq : (fun x : Space3 => (q_n (sub k) t x - ns.rieszPressure (F_V t) x) ^ 2) =ᵐ[volume]
            fun x => (lam (sub k)) ^ 2 * (ns.rieszPressure (B_n (sub k) t) x) ^ 2 := by
          filter_upwards [ht_r k] with x hx; rw [hx]; ring
        have h2_int : Integrable (fun x : Space3 => (q_n (sub k) t x - ns.rieszPressure (F_V t) x) ^ 2) :=
          (((memLp_two_iff_integrable_sq hRB.1.aestronglyMeasurable).mp hRB.1).const_mul ((lam (sub k)) ^ 2)).congr hae_eq.symm
        have htri : ∀ x : Space3, (p_V t x - ns.rieszPressure (F_V t) x) ^ 2 ≤
            2 * (q_n (sub k) t x - p_V t x) ^ 2 + 2 * (q_n (sub k) t x - ns.rieszPressure (F_V t) x) ^ 2 := fun x => by
          nlinarith [sq_nonneg ((q_n (sub k) t x - p_V t x) + (q_n (sub k) t x - ns.rieszPressure (F_V t) x))]
        have h2_le : ∫ x : Space3, (q_n (sub k) t x - ns.rieszPressure (F_V t) x) ^ 2 ≤
            (lam (sub k)) ^ 2 * ns.C_CZ2 * C_B := by
          rw [integral_congr_ae hae_eq, integral_const_mul]
          have := ns.C_CZ2_pos
          calc (lam (sub k)) ^ 2 * ∫ x : Space3, (ns.rieszPressure (B_n (sub k) t) x) ^ 2
              ≤ (lam (sub k)) ^ 2 * (ns.C_CZ2 * ∫ x : Space3, tensorNormSq (B_n (sub k) t x)) :=
                mul_le_mul_of_nonneg_left hRB.2 (sq_nonneg _)
            _ ≤ (lam (sub k)) ^ 2 * (ns.C_CZ2 * C_B) := by gcongr; exact hBn_slice_tensor (sub k) t ht_mem
            _ = (lam (sub k)) ^ 2 * ns.C_CZ2 * C_B := by ring
        calc ∫ x : Space3, (p_V t x - ns.rieszPressure (F_V t) x) ^ 2
            ≤ ∫ x : Space3, (2 * (q_n (sub k) t x - p_V t x) ^ 2 +
                2 * (q_n (sub k) t x - ns.rieszPressure (F_V t) x) ^ 2) :=
              integral_mono hdiff_sq_int ((h1_int.const_mul 2).add (h2_int.const_mul 2)) htri
          _ = 2 * (∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2) +
              2 * (∫ x : Space3, (q_n (sub k) t x - ns.rieszPressure (F_V t) x) ^ 2) := by
              rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2), integral_const_mul, integral_const_mul]
          _ ≤ 2 * (∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2) +
              2 * (lam (sub k)) ^ 2 * ns.C_CZ2 * C_B := by linarith
      have hlim_rhs : Filter.Tendsto (fun k : ℕ =>
          2 * (∫ x : Space3, (q_n (sub k) t x - p_V t x) ^ 2) +
          2 * (lam (sub k)) ^ 2 * ns.C_CZ2 * C_B) Filter.atTop (nhds 0) := by
        have hlam0 : Filter.Tendsto (fun k : ℕ => lam (sub k)) Filter.atTop (nhds 0) :=
          (by simpa only [lam, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
            Filter.Tendsto lam Filter.atTop (nhds 0)).comp (Filter.tendsto_atTop_mono hsub_ge tendsto_id)
        have h2 : Filter.Tendsto (fun k : ℕ => 2 * (lam (sub k)) ^ 2 * ns.C_CZ2 * C_B) Filter.atTop (nhds 0) := by
          simpa using (((hlam0.pow 2).const_mul 2).mul_const ns.C_CZ2).mul_const C_B
        simpa using (ht_sub.const_mul 2).add h2
      exact le_antisymm (ge_of_tendsto' hlim_rhs hle_k) (integral_nonneg fun _ => sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hdiff_sq_int).mp hzero_int] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact ⟨E0, C_B, z_n, z_rep, B_n, q_n, p_V, q_Lp, pV_Lp, hE0_pos, hC_B_nn, hz_cont, hz_norm_le, hz_init,
    hz_rep_meas, hz_rep_ae, hBn_memLp2, fun n s hs p q => (hBn_slice_bound n s hs p q).1, hBn_int_le,
    hqn_memLp, fun n => (hqn_memLp n).coeFn_toLp, rfl, hpV_memLp, hpV_tendsto, hpV_riesz, hzn_dist⟩

/-- Exact jointly `MemLp 2` Riesz pressure `p_V` for `V_H` on `(ε, 1)` obeying the FULL
(non-solenoidal!) distributional equation with flux `multiApproxFlux c θ cfg b`. -/
lemma multiApproxProfile_pressure_exists
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts) (ns : MollifiedNSFacts)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ p_V : ℝ → Space3 → ℝ,
      MemLp (fun tx : ℝ × Space3 => p_V tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
        p_V t =ᵐ[volume] ns.rieszPressure (multiApproxFlux c θ cfg b t)) ∧
      (∀ η : ℝ × Space3 → Space3,
        ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) →
        ∫ t in Set.Ioo ε 1, ∫ x : Space3,
          (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ p : Fin 3, ∑ q : Fin 3,
                multiApproxFlux c θ cfg b t x p q * partialDerivScalar q (fun y => η (t, y) p) x
            - p_V t x * divVec (fun y => η (t, y)) x) = 0) := by
  let F_V := multiApproxFlux c θ cfg b
  let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
  let lam : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n => by dsimp [lam]; positivity
  rcases multiApproxFlux_memLp2 c θ cfg b V_H hV_ae hV_cont hε hε1 with
    ⟨MV, BV, hMV_pos, hBV_nn, hV_norm_le, hV_unif, hV_memLp, hFV_memLp2, hFV_slice⟩
  rcases scaled_mollified_seq_and_pressure c hf ns θ ker cfg b V_H hV_ae hV_cont hε hε1 with
    ⟨E0, C_B, z_n, z_rep, B_n, q_n, p_V, q_Lp, pV_Lp, hE0_pos, hC_B_nn, hz_cont, hz_norm_le, hz_init,
      hz_rep_meas, hz_rep_ae, hBn_memLp2, hBn_slice, hBn_int_le, hqn_memLp, hqLp_ae, hpV_def,
      hpV_memLp, hpV_tendsto, hpV_riesz, hzn_dist⟩
  have hV_Icc : ContinuousOn V_H (Set.Icc ε 1) := hV_cont.mono fun t ht => lt_of_lt_of_le hε ht.1
  have hz_memLp_st : ∀ n : ℕ, MemLp (fun tx : ℝ × Space3 => z_rep n tx.1 tx.2) 2 μ_st := fun n => by
    refine (memLp_two_iff_integrable_sq_norm (hz_rep_meas n)).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖z_rep n tx.1 tx.2‖ ^ 2) μ_st :=
      (hz_rep_meas n).norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp (z_n n s).1).aestronglyMeasurable).mp
          (Lp.memLp (z_n n s).1)).congr (by filter_upwards [hz_rep_ae n s (Set.Ioo_subset_Icc_self hs)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := E0) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖z_rep n s x‖ ^ 2‖) = fun x => ‖z_rep n s x‖ ^ 2 := by
      ext x; exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖z_rep n s x‖ ^ 2 = ‖(z_n n s).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (z_n n s).1]
      exact integral_congr_ae (by filter_upwards [hz_rep_ae n s (Set.Ioo_subset_Icc_self hs)] with x hx; rw [hx])
    rw [heq]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hz_norm_le n s (Set.Ioo_subset_Icc_self hs)) 2
    rwa [Real.sq_sqrt hE0_pos.le] at hsq
  -- Strong convergence `‖z_n n t - V_H t‖² ≤ C_heat (lam n)² C_B` via `hf.forced_heat_liouville`
  have hz_tendsto_V : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc ε 1 →
      ‖z_n n t - V_H t‖ ^ 2 ≤ hf.C_heat * (lam n) ^ 2 * C_B := by
    intro n t ht
    let e_n : ℝ → EnergySpace := fun s => z_n n s - V_H s
    have he_cont : ContinuousOn e_n (Set.Icc ε 1) := (hz_cont n).sub hV_Icc
    have he_init : e_n ε = 0 := by dsimp [e_n]; rw [hz_init n, sub_self]
    have hV_fh := multiApproxProfile_forced_heat c θ cfg b V_H hV_ae hε hε1
    have he_fh : SatisfiesForcedHeatEq ε 1 (fun s x p q => lam n * B_n n s x p q) (fun s => (e_n s).1) := by
      refine ⟨fun s _ R _ => (Lp.memLp (e_n s).1).restrict (Metric.ball 0 R),
        fun s _ φ hφ => (e_n s).2 φ hφ, ?_⟩
      intro η hη_sm hη_supp hη_tsupp hη_div
      have htest_lin := spacetime_test_lin_memLp2 (a := ε) (b := 1) hη_sm hη_supp
      have htest_pd := fun p q => spacetime_test_pd_memLp2 (a := ε) (b := 1) hη_sm hη_supp p q
      have hprod1 : Integrable (fun tx : ℝ × Space3 =>
          -inner ℝ (z_rep n tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
          ∑ p : Fin 3, ∑ q : Fin 3,
            (lam n * B_n n tx.1 tx.2 p q + F_V tx.1 tx.2 p q) * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) μ_st :=
        ((L2.integrable_inner ((hz_memLp_st n).toLp _) (htest_lin.toLp _)).congr (by
          filter_upwards [(hz_memLp_st n).coeFn_toLp, htest_lin.coeFn_toLp] with tx h1 h2
          rw [h1, h2, real_inner_comm])).neg.sub
          (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
            (((hBn_memLp2 n p q).const_mul (lam n)).add (hFV_memLp2 p q)).integrable_mul (htest_pd p q))
      have hprod2 : Integrable (fun tx : ℝ × Space3 =>
          -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
          ∑ p : Fin 3, ∑ q : Fin 3, F_V tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) μ_st :=
        ((L2.integrable_inner (hV_memLp.toLp _) (htest_lin.toLp _)).congr (by
          filter_upwards [hV_memLp.coeFn_toLp, htest_lin.coeFn_toLp] with tx h1 h2
          rw [h1, h2, real_inner_comm])).neg.sub
          (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
            (hFV_memLp2 p q).integrable_mul (htest_pd p q))
      have h1_eq : ∫ tx : ℝ × Space3,
          (-inner ℝ (z_rep n tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
          ∑ p : Fin 3, ∑ q : Fin 3,
            (lam n * B_n n tx.1 tx.2 p q + F_V tx.1 tx.2 p q) * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) ∂μ_st = 0 := by
        rw [integral_prod _ hprod1, ← hzn_dist n η hη_sm hη_supp hη_tsupp]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_congr_ae ?_
        filter_upwards [hz_rep_ae n s (Set.Ioo_subset_Icc_self hs)] with x hx
        rw [hx, hη_div s x, mul_zero, sub_zero]
      have h2_eq : ∫ tx : ℝ × Space3,
          (-inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
          ∑ p : Fin 3, ∑ q : Fin 3, F_V tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) ∂μ_st = 0 := by
        rw [integral_prod _ hprod2, ← hV_fh.2.2 η hη_sm hη_supp hη_tsupp hη_div]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_congr_ae ?_
        filter_upwards [hV_ae s (lt_trans hε hs.1)] with x hx; rw [hx]
      have hsub := integral_sub hprod1 hprod2
      rw [h1_eq, h2_eq, sub_self] at hsub
      have hprod12 : Integrable (fun tx : ℝ × Space3 =>
          (-inner ℝ (z_rep n tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
            ∑ p : Fin 3, ∑ q : Fin 3,
              (lam n * B_n n tx.1 tx.2 p q + F_V tx.1 tx.2 p q) * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) -
          (-inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
              (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
            ∑ p : Fin 3, ∑ q : Fin 3, F_V tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2)) μ_st :=
        hprod1.sub hprod2
      rw [integral_prod _ hprod12] at hsub
      rw [← hsub]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_congr_ae ?_
      filter_upwards [hz_rep_ae n s (Set.Ioo_subset_Icc_self hs), hV_ae s (lt_trans hε hs.1),
        Lp.coeFn_sub (z_n n s).1 (V_H s).1] with x h1 h2 h3
      change -inner ℝ (((z_n n s).1 - (V_H s).1) x) _ - _ = _
      rw [h3, Pi.sub_apply, inner_sub_left, h1, h2]
      have hsum_sub : (∑ p : Fin 3, ∑ q : Fin 3,
          (lam n * B_n n s x p q + F_V s x p q) * partialDerivScalar q (fun y => η (s, y) p) x) -
          (∑ p : Fin 3, ∑ q : Fin 3, F_V s x p q * partialDerivScalar q (fun y => η (s, y) p) x) =
          ∑ p : Fin 3, ∑ q : Fin 3, (lam n * B_n n s x p q) * partialDerivScalar q (fun y => η (s, y) p) x := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by ring
      linarith
    let M_e : ℝ := Real.sqrt E0 + MV
    have hM_e_nn : 0 ≤ M_e := by positivity
    have hliouv := hf.forced_heat_liouville ε 1 ((1 : ℝ) / 2) M_e
      (fun s x p q => lam n * B_n n s x p q) (fun s => (e_n s).1) 0
      hε.le hε1 (le_refl 1) (by norm_num) (by norm_num) hM_e_nn
      (fun p q => (hBn_memLp2 n p q).const_mul (lam n)) he_fh
      (fun s hs R hR => by
        have hball_le : ∫ y in Metric.ball (0 : Space3) R, ‖(e_n s).1 y‖ ^ 2 ≤ ‖e_n s‖ ^ 2 := by
          change ∫ y in Metric.ball (0 : Space3) R, ‖(e_n s).1 y‖ ^ 2 ≤ ‖(e_n s).1‖ ^ 2
          rw [← l2_norm_sq_eq (e_n s).1]
          exact setIntegral_le_integral
            ((memLp_two_iff_integrable_sq_norm (Lp.memLp (e_n s).1).aestronglyMeasurable).mp (Lp.memLp (e_n s).1))
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        have hnorm_e : ‖e_n s‖ ≤ M_e :=
          le_trans (norm_sub_le _ _) (add_le_add (hz_norm_le n s hs) (hV_norm_le s hs))
        have hR1 : M_e ≤ M_e * (1 + R ^ ((1 : ℝ) / 2)) := by
          have : (1 : ℝ) ≤ 1 + R ^ ((1 : ℝ) / 2) := by linarith [Real.rpow_nonneg hR.le ((1 : ℝ) / 2)]
          nlinarith
        exact le_trans hball_le (pow_le_pow_left₀ (norm_nonneg _) (le_trans hnorm_e hR1) 2))
      (fun η hη => by
        rcases solenoidal_test_to_energySpace hη with ⟨φ_η, _, hφ_eq⟩
        have heq_f : (fun s : ℝ => ∫ y : Space3, inner ℝ ((e_n s).1 y) (η y)) = fun s => inner ℝ (e_n s) φ_η :=
          funext fun s => hφ_eq (e_n s)
        exact ⟨by rw [heq_f]; exact he_cont.inner continuousOn_const, by rw [he_init]⟩)
    rcases hliouv with ⟨zH, gradZ, _, _, hzH_ae, _, _, hzH_en⟩
    have hnorm_eq : ‖z_n n t - V_H t‖ ^ 2 = ‖zH t‖ ^ 2 := by
      change ‖(e_n t).1‖ ^ 2 = ‖(zH t).1‖ ^ 2
      rw [← l2_norm_sq_eq (e_n t).1, ← l2_norm_sq_eq (zH t).1]
      exact integral_congr_ae (by filter_upwards [hzH_ae t ht] with x hx; rw [hx])
    have hen := hzH_en t ht
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at hen
    have hG_le : ∫ r in Set.Ioo ε t, ∫ y : Space3, tensorNormSq (fun p q => lam n * B_n n r y p q) ≤
        (lam n) ^ 2 * C_B := by
      have hfac : ∀ (r : ℝ) (y : Space3), tensorNormSq (fun p q => lam n * B_n n r y p q) =
          (lam n) ^ 2 * tensorNormSq (B_n n r y) := fun r y => by
        unfold tensorNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => mul_pow _ _ 2
      simp_rw [hfac, integral_const_mul]
      have hB_prod : Integrable (fun tx : ℝ × Space3 => tensorNormSq (B_n n tx.1 tx.2)) μ_st :=
        integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
          (memLp_two_iff_integrable_sq (hBn_memLp2 n p q).aestronglyMeasurable).mp (hBn_memLp2 n p q)
      have hle_1 : ∫ r in Set.Ioo ε t, ∫ y : Space3, tensorNormSq (B_n n r y) ≤
          ∫ r in Set.Ioo ε 1, ∫ y : Space3, tensorNormSq (B_n n r y) :=
        setIntegral_mono_set hB_prod.integral_prod_left
          (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hr => Set.Ioo_subset_Ioo_right ht.2 hr)
      rw [← integral_prod _ hB_prod] at hle_1
      exact mul_le_mul_of_nonneg_left (le_trans hle_1 (hBn_int_le n)) (sq_nonneg _)
    have hgrad_nn : 0 ≤ ∫ r in Set.Ioo ε t, ∫ y : Space3, gradNormSq gradZ r y :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hnorm_eq]; have := hf.C_heat_pos; nlinarith
  -- Pass `n → ∞` in `hzn_dist` for ANY `η ∈ C_c^∞((ε, 1) × ℝ³; ℝ³)`!
  refine ⟨p_V, hpV_memLp, hpV_riesz, ?_⟩
  intro η hη_sm hη_supp hη_tsupp
  have htest_lin := spacetime_test_lin_memLp2 (a := ε) (b := 1) hη_sm hη_supp
  have htest_pd := fun p q => spacetime_test_pd_memLp2 (a := ε) (b := 1) hη_sm hη_supp p q
  have htest_div := spacetime_test_div_memLp2 (a := ε) (b := 1) hη_sm hη_supp
  let I_val : ℝ := ∫ t in Set.Ioo ε 1, ∫ x : Space3,
    (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
      - ∑ p : Fin 3, ∑ q : Fin 3, F_V t x p q * partialDerivScalar q (fun y => η (t, y) p) x
      - p_V t x * divVec (fun y => η (t, y)) x)
  have hI_err : ∀ n : ℕ, |I_val| ≤
      Real.sqrt (hf.C_heat * C_B) * lam n * ‖htest_lin.toLp _‖ +
      lam n * (∑ p : Fin 3, ∑ q : Fin 3, Real.sqrt C_B * ‖(htest_pd p q).toLp _‖) +
      ‖q_Lp n - pV_Lp‖ * ‖htest_div.toLp _‖ := by
    intro n
    have hint_V_prod : Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
          (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
        ∑ p : Fin 3, ∑ q : Fin 3, F_V tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2 -
        p_V tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) μ_st :=
      (((L2.integrable_inner (hV_memLp.toLp _) (htest_lin.toLp _)).congr (by
        filter_upwards [hV_memLp.coeFn_toLp, htest_lin.coeFn_toLp] with tx h1 h2
        rw [h1, h2, real_inner_comm])).neg.sub
        (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
          (hFV_memLp2 p q).integrable_mul (htest_pd p q))).sub
        (hpV_memLp.integrable_mul htest_div)
    have hint_z_prod : Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (z_rep n tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
        ∑ p : Fin 3, ∑ q : Fin 3,
          (lam n * B_n n tx.1 tx.2 p q + F_V tx.1 tx.2 p q) * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2 -
        q_n n tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) μ_st :=
      (((L2.integrable_inner ((hz_memLp_st n).toLp _) (htest_lin.toLp _)).congr (by
        filter_upwards [(hz_memLp_st n).coeFn_toLp, htest_lin.coeFn_toLp] with tx h1 h2
        rw [h1, h2, real_inner_comm])).neg.sub
        (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
          (((hBn_memLp2 n p q).const_mul (lam n)).add (hFV_memLp2 p q)).integrable_mul (htest_pd p q))).sub
        ((hqn_memLp n).integrable_mul htest_div)
    have hI_eq_prod : I_val = ∫ tx : ℝ × Space3,
        (inner ℝ (z_rep n tx.1 tx.2 - multiApproxProfile c θ cfg b tx.1 tx.2)
          (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) +
        lam n * ∑ p : Fin 3, ∑ q : Fin 3,
          B_n n tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2 +
        (q_n n tx.1 tx.2 - p_V tx.1 tx.2) * divVec (fun y => η (tx.1, y)) tx.2) ∂μ_st := by
      have h1 : I_val = ∫ tx : ℝ × Space3,
          (-inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
          ∑ p : Fin 3, ∑ q : Fin 3, F_V tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2 -
          p_V tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) ∂μ_st := by
        rw [integral_prod _ hint_V_prod]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_congr_ae ?_
        filter_upwards [hV_ae s (lt_trans hε hs.1)] with x hx; rw [hx]
      have h2 : (0 : ℝ) = ∫ tx : ℝ × Space3,
          (-inner ℝ (z_rep n tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) -
          ∑ p : Fin 3, ∑ q : Fin 3,
            (lam n * B_n n tx.1 tx.2 p q + F_V tx.1 tx.2 p q) * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2 -
          q_n n tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) ∂μ_st := by
        rw [integral_prod _ hint_z_prod, ← hzn_dist n η hη_sm hη_supp hη_tsupp]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_congr_ae ?_
        filter_upwards [hz_rep_ae n s (Set.Ioo_subset_Icc_self hs)] with x hx; rw [hx]
      calc I_val = I_val - 0 := (sub_zero _).symm
        _ = ∫ tx : ℝ × Space3, _ ∂μ_st := by
            rw [h1, h2, ← integral_sub hint_V_prod hint_z_prod]
            refine integral_congr_ae (Filter.Eventually.of_forall fun tx => ?_)
            dsimp only
            rw [inner_sub_left]
            have hsum_d : (∑ p : Fin 3, ∑ q : Fin 3,
                (lam n * B_n n tx.1 tx.2 p q + F_V tx.1 tx.2 p q) * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) -
                (∑ p : Fin 3, ∑ q : Fin 3, F_V tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) =
                lam n * ∑ p : Fin 3, ∑ q : Fin 3,
                  B_n n tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2 := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
            linarith
    have ht1_int : Integrable (fun tx : ℝ × Space3 =>
        inner ℝ (z_rep n tx.1 tx.2 - multiApproxProfile c θ cfg b tx.1 tx.2)
          (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)) μ_st :=
      (L2.integrable_inner (((hz_memLp_st n).sub hV_memLp).toLp _) (htest_lin.toLp _)).congr (by
        filter_upwards [((hz_memLp_st n).sub hV_memLp).coeFn_toLp, htest_lin.coeFn_toLp] with tx h1 h2
        rw [h1, h2, Pi.sub_apply, real_inner_comm])
    have ht2_int : Integrable (fun tx : ℝ × Space3 =>
        lam n * ∑ p : Fin 3, ∑ q : Fin 3,
          B_n n tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) μ_st :=
      (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
        (hBn_memLp2 n p q).integrable_mul (htest_pd p q)).const_mul _
    have ht3_int : Integrable (fun tx : ℝ × Space3 =>
        (q_n n tx.1 tx.2 - p_V tx.1 tx.2) * divVec (fun y => η (tx.1, y)) tx.2) μ_st :=
      ((hqn_memLp n).sub hpV_memLp).integrable_mul htest_div
    have ht12_int : Integrable (fun tx : ℝ × Space3 =>
        inner ℝ (z_rep n tx.1 tx.2 - multiApproxProfile c θ cfg b tx.1 tx.2)
          (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) +
        lam n * ∑ p : Fin 3, ∑ q : Fin 3,
          B_n n tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) μ_st :=
      ht1_int.add ht2_int
    rw [hI_eq_prod, integral_add ht12_int ht3_int, integral_add ht1_int ht2_int]
    have hbd1 : |∫ tx : ℝ × Space3, inner ℝ (z_rep n tx.1 tx.2 - multiApproxProfile c θ cfg b tx.1 tx.2)
        (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) ∂μ_st| ≤
        Real.sqrt (hf.C_heat * C_B) * lam n * ‖htest_lin.toLp _‖ := by
      have hin : ∫ tx : ℝ × Space3, inner ℝ (z_rep n tx.1 tx.2 - multiApproxProfile c θ cfg b tx.1 tx.2)
          (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2) ∂μ_st =
          inner ℝ (((hz_memLp_st n).sub hV_memLp).toLp _) (htest_lin.toLp _) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [((hz_memLp_st n).sub hV_memLp).coeFn_toLp, htest_lin.coeFn_toLp] with tx h1 h2
        rw [h1, h2, Pi.sub_apply, real_inner_comm]
      rw [hin]
      have hnorm_diff : ‖((hz_memLp_st n).sub hV_memLp).toLp _‖ ≤ Real.sqrt (hf.C_heat * C_B) * lam n := by
        have hsq : ‖((hz_memLp_st n).sub hV_memLp).toLp _‖ ^ 2 ≤ hf.C_heat * (lam n) ^ 2 * C_B := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hae_sq : ∫ tx : ℝ × Space3,
              inner ℝ ((((hz_memLp_st n).sub hV_memLp).toLp _) tx) ((((hz_memLp_st n).sub hV_memLp).toLp _) tx) ∂μ_st =
              ∫ tx : ℝ × Space3, ‖z_rep n tx.1 tx.2 - multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 ∂μ_st := by
            refine integral_congr_ae ?_
            filter_upwards [((hz_memLp_st n).sub hV_memLp).coeFn_toLp] with tx hx
            rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq]
          rw [hae_sq]
          have hint_sq : Integrable (fun tx : ℝ × Space3 =>
              ‖z_rep n tx.1 tx.2 - multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2) μ_st :=
            (memLp_two_iff_integrable_sq_norm ((hz_memLp_st n).sub hV_memLp).aestronglyMeasurable).mp
              ((hz_memLp_st n).sub hV_memLp)
          rw [integral_prod _ hint_sq]
          have hsl : ∀ s ∈ Set.Ioo ε 1, ∫ x : Space3, ‖z_rep n s x - multiApproxProfile c θ cfg b s x‖ ^ 2 ≤
              hf.C_heat * (lam n) ^ 2 * C_B := fun s hs => by
            have heq : ∫ x : Space3, ‖z_rep n s x - multiApproxProfile c θ cfg b s x‖ ^ 2 = ‖(z_n n s - V_H s).1‖ ^ 2 := by
              rw [← l2_norm_sq_eq (z_n n s - V_H s).1]; refine integral_congr_ae ?_
              filter_upwards [hz_rep_ae n s (Set.Ioo_subset_Icc_self hs), hV_ae s (lt_trans hε hs.1),
                Lp.coeFn_sub (z_n n s).1 (V_H s).1] with x h1 h2 h3
              change ‖z_rep n s x - multiApproxProfile c θ cfg b s x‖ ^ 2 = ‖((z_n n s).1 - (V_H s).1) x‖ ^ 2
              rw [h3, Pi.sub_apply, h1, h2]
            rw [heq]; exact hz_tendsto_V n s (Set.Ioo_subset_Icc_self hs)
          calc ∫ s in Set.Ioo ε 1, ∫ x : Space3, ‖z_rep n s x - multiApproxProfile c θ cfg b s x‖ ^ 2
              ≤ ∫ _ in Set.Ioo ε 1, hf.C_heat * (lam n) ^ 2 * C_B :=
                setIntegral_mono_on hint_sq.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                  measurableSet_Ioo hsl
            _ = (1 - ε) * (hf.C_heat * (lam n) ^ 2 * C_B) := by
                rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            _ ≤ 1 * (hf.C_heat * (lam n) ^ 2 * C_B) := by have := hf.C_heat_pos; gcongr; linarith
            _ = hf.C_heat * (lam n) ^ 2 * C_B := one_mul _
        have hsq2 := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (norm_nonneg _)] at hsq2
        have hrhs : Real.sqrt (hf.C_heat * (lam n) ^ 2 * C_B) = Real.sqrt (hf.C_heat * C_B) * lam n := by
          rw [show hf.C_heat * (lam n) ^ 2 * C_B = (hf.C_heat * C_B) * (lam n) ^ 2 by ring,
            Real.sqrt_mul (mul_nonneg hf.C_heat_pos.le hC_B_nn), Real.sqrt_sq (hlam_pos n).le]
        rwa [hrhs] at hsq2
      exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _))
    have hbd2 : |∫ tx : ℝ × Space3, lam n * ∑ p : Fin 3, ∑ q : Fin 3,
        B_n n tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2 ∂μ_st| ≤
        lam n * (∑ p : Fin 3, ∑ q : Fin 3, Real.sqrt C_B * ‖(htest_pd p q).toLp _‖) := by
      rw [integral_const_mul, abs_mul, abs_of_pos (hlam_pos n)]
      refine mul_le_mul_of_nonneg_left ?_ (hlam_pos n).le
      have hmul_int : ∀ p q : Fin 3, Integrable (fun tx : ℝ × Space3 =>
          B_n n tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2) μ_st :=
        fun p q => (hBn_memLp2 n p q).integrable_mul (htest_pd p q)
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hmul_int p q]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [integral_finsetSum _ fun q _ => hmul_int p q]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => ?_)
      have hin : ∫ tx : ℝ × Space3,
          B_n n tx.1 tx.2 p q * partialDerivScalar q (fun y => η (tx.1, y) p) tx.2 ∂μ_st =
          inner ℝ ((hBn_memLp2 n p q).toLp _) ((htest_pd p q).toLp _) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(hBn_memLp2 n p q).coeFn_toLp, (htest_pd p q).coeFn_toLp] with tx h1 h2
        rw [h1, h2, real_inner_comm]; rfl
      rw [hin]
      have hBn_norm : ‖(hBn_memLp2 n p q).toLp _‖ ≤ Real.sqrt C_B := by
        have hsq : ‖(hBn_memLp2 n p q).toLp _‖ ^ 2 ≤ C_B := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ tx : ℝ × Space3,
              inner ℝ (((hBn_memLp2 n p q).toLp _) tx) (((hBn_memLp2 n p q).toLp _) tx) ∂μ_st =
              ∫ tx : ℝ × Space3, (B_n n tx.1 tx.2 p q) ^ 2 ∂μ_st := by
            refine integral_congr_ae ?_
            filter_upwards [(hBn_memLp2 n p q).coeFn_toLp] with tx hx; rw [hx]; simp [sq]
          rw [heq]
          have hpt : ∀ tx : ℝ × Space3, (B_n n tx.1 tx.2 p q) ^ 2 ≤ tensorNormSq (B_n n tx.1 tx.2) := fun tx =>
            le_trans (Finset.single_le_sum (f := fun r : Fin 3 => (B_n n tx.1 tx.2 p r) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ q))
              (Finset.single_le_sum (f := fun r : Fin 3 => ∑ s : Fin 3, (B_n n tx.1 tx.2 r s) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p))
          have hi1 := (memLp_two_iff_integrable_sq (hBn_memLp2 n p q).aestronglyMeasurable).mp (hBn_memLp2 n p q)
          have hi2 : Integrable (fun tx : ℝ × Space3 => tensorNormSq (B_n n tx.1 tx.2)) μ_st :=
            integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
              (memLp_two_iff_integrable_sq (hBn_memLp2 n r s).aestronglyMeasurable).mp (hBn_memLp2 n r s)
          exact le_trans (integral_mono hi1 hi2 hpt) (hBn_int_le n)
        have h2 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _)] at h2
      exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hBn_norm (norm_nonneg _))
    have hbd3 : |∫ tx : ℝ × Space3, (q_n n tx.1 tx.2 - p_V tx.1 tx.2) * divVec (fun y => η (tx.1, y)) tx.2 ∂μ_st| ≤
        ‖q_Lp n - pV_Lp‖ * ‖htest_div.toLp _‖ := by
      have hin : ∫ tx : ℝ × Space3, (q_n n tx.1 tx.2 - p_V tx.1 tx.2) * divVec (fun y => η (tx.1, y)) tx.2 ∂μ_st =
          inner ℝ (q_Lp n - pV_Lp) (htest_div.toLp _) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (q_Lp n) pV_Lp, hqLp_ae n, htest_div.coeFn_toLp] with tx h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, hpV_def, real_inner_comm]; rfl
      rw [hin]
      exact abs_real_inner_le_norm _ _
    exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hbd1 hbd2)) hbd3)
  have hlim_err : Filter.Tendsto (fun n : ℕ =>
      Real.sqrt (hf.C_heat * C_B) * lam n * ‖htest_lin.toLp _‖ +
      lam n * (∑ p : Fin 3, ∑ q : Fin 3, Real.sqrt C_B * ‖(htest_pd p q).toLp _‖) +
      ‖q_Lp n - pV_Lp‖ * ‖htest_div.toLp _‖) Filter.atTop (nhds 0) := by
    have hlam0 : Filter.Tendsto lam Filter.atTop (nhds 0) := by
      simpa only [lam, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq0 : Filter.Tendsto (fun n : ℕ => ‖q_Lp n - pV_Lp‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hpV_tendsto
    have h1 : Filter.Tendsto (fun n : ℕ => Real.sqrt (hf.C_heat * C_B) * lam n * ‖htest_lin.toLp _‖)
        Filter.atTop (nhds 0) := by simpa using (hlam0.const_mul _).mul_const _
    have h2 : Filter.Tendsto (fun n : ℕ => lam n * (∑ p : Fin 3, ∑ q : Fin 3, Real.sqrt C_B * ‖(htest_pd p q).toLp _‖))
        Filter.atTop (nhds 0) := by simpa using hlam0.mul_const _
    have h3 : Filter.Tendsto (fun n : ℕ => ‖q_Lp n - pV_Lp‖ * ‖htest_div.toLp _‖) Filter.atTop (nhds 0) := by
      simpa using hq0.mul_const _
    simpa using (h1.add h2).add h3
  exact abs_nonpos_iff.mp (ge_of_tendsto' hlim_err hI_err)


end NavierStokesPrevalence.Section6SwitchedHelpers
