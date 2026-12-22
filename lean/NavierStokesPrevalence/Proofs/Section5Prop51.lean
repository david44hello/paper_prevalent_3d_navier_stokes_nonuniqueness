-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.DyadicShells
public import NavierStokesPrevalence.Proofs.Section2Curl
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31
public import NavierStokesPrevalence.Proofs.Section5Shooting
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! ## Section 5: Proposition 5.1 from Lemma 4.1 via Finite-Dimensional Shooting -/

/-! ### Part 1: Basic `Space3` Scaling, Affine Change-of-Variables, and Continuity Helpers -/

private lemma space3_smul_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (hs : 0 < s) (f : Space3 → E) :
    ∫ x : Space3, f (s • x) = s ^ (-(3 : ℝ)) • ∫ y : Space3, f y := by
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space3)) f s (hR := hs.le)
  rw [finrank_euclideanSpace_fin] at h1
  have habs : (s ^ 3)⁻¹ = s ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast s 3, ← Real.rpow_neg hs.le]; norm_num
  rw [habs] at h1
  exact h1

private lemma ae_comp_smul_space3 {s : ℝ} (hs : s ≠ 0) {p : Space3 → Prop}
    (hp : ∀ᵐ y : Space3, p y) :
    ∀ᵐ x : Space3, p (s • x) := by
  have hqm := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure Space3)) hs
  exact hqm.ae hp

private lemma ae_comp_affine_space3 {s : ℝ} (hs : s ≠ 0) (x0 : Space3) {p : Space3 → Prop}
    (hp : ∀ᵐ y : Space3, p y) :
    ∀ᵐ x : Space3, p (x0 + s • x) := by
  have h1 : ∀ᵐ z : Space3, p (x0 + z) := (measurePreserving_add_left volume x0).quasiMeasurePreserving.ae hp
  exact ae_comp_smul_space3 hs h1

private lemma ae_comp_sub_smul_space3 {s : ℝ} (hs : s ≠ 0) (x0 : Space3) {p : Space3 → Prop}
    (hp : ∀ᵐ y : Space3, p y) :
    ∀ᵐ x : Space3, p (s • (x - x0)) := by
  have h1 : ∀ᵐ z : Space3, p (s • z) := ae_comp_smul_space3 hs hp
  exact (measurePreserving_sub_right volume x0).quasiMeasurePreserving.ae h1

private lemma proj_contDiff (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma cross3_contDiffOn {f g : Space3 → Space3} {s : Set Space3}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => cross3 (f x) (g x)) s := by
  have hcomp : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun x => cross3 (f x) (g x) i) s := by
    have hfi : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun x => f x k) s :=
      fun k => (proj_contDiff k).comp_contDiffOn hf
    have hgi : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun x => g x k) s :=
      fun k => (proj_contDiff k).comp_contDiffOn hg
    intro i
    fin_cases i
    · exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
    · exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
    · exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcomp)

private lemma partialDerivScalar_contDiff {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) :
    ContDiff ℝ ∞ (partialDerivScalar k f) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))

private lemma curlVec_contDiff {A : Space3 → Space3} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (curlVec A) := by
  have hpart : ∀ (k i : Fin 3), ContDiff ℝ ∞ (fun x => partialDerivScalar k (fun y => A y i) x) :=
    fun k i => partialDerivScalar_contDiff ((proj_contDiff i).comp hA) k
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => curlVec A x i) := by
    intro i
    fin_cases i
    · exact (hpart 1 2).sub (hpart 2 1)
    · exact (hpart 2 0).sub (hpart 0 2)
    · exact (hpart 0 1).sub (hpart 1 0)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)

private lemma memLp_comp_smul_space3 {f : Space3 → Space3} {s : ℝ} (hs : 0 < s)
    (hf : MemLp f 2 volume) :
    MemLp (fun x : Space3 => f (s • x)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : Space3 => f (s • x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure Space3)) hs.ne')
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq : Integrable (fun y : Space3 => ‖f y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  exact hsq.comp_smul hs.ne'

private lemma continuousOn_setIntegral_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε T : ℝ} {K : Set Space3} (hK : IsCompact K)
    {F : ℝ × Space3 → E}
    (hcont : ContinuousOn F (Set.Icc ε T ×ˢ Set.univ))
    (hsupp : ∀ t ∈ Set.Icc ε T, ∀ x ∉ K, F (t, x) = 0) :
    ContinuousOn (fun t : ℝ => ∫ x : Space3, F (t, x)) (Set.Icc ε T) := by
  by_cases hIcc : (Set.Icc ε T).Nonempty
  · have hcomp : IsCompact (Set.Icc ε T ×ˢ K) := isCompact_Icc.prod hK
    rcases hcomp.exists_bound_of_continuousOn
      (hcont.mono (Set.prod_mono_right (Set.subset_univ K))) with ⟨M, hM⟩
    let bound : Space3 → ℝ := Set.indicator K (fun _ => max M 0)
    have hbound_int : Integrable bound := by
      exact (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
    refine MeasureTheory.continuousOn_of_dominated ?_ ?_ hbound_int ?_
    · intro t ht
      have hct : Continuous (fun x : Space3 => F (t, x)) := by
        rw [← continuousOn_univ]
        exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht, trivial⟩)
      exact hct.aestronglyMeasurable
    · intro t ht
      filter_upwards with x
      by_cases hx : x ∈ K
      · simp only [bound, Set.indicator_of_mem hx]
        exact le_trans (hM (t, x) ⟨ht, hx⟩) (le_max_left M 0)
      · rw [hsupp t ht x hx, norm_zero]
        simp only [bound, Set.indicator_of_notMem hx, le_refl]
    · filter_upwards with x
      exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, trivial⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hIcc]
    exact continuousOn_empty _

private lemma l2_norm_sq_eq_integral (u : L2Field) :
    ‖u‖ ^ 2 = ∫ x : Space3, ‖u x‖ ^ 2 := by
  have h : inner ℝ u u = ∫ x : Space3, inner ℝ (u x) (u x) := L2.inner_def u u
  rw [real_inner_self_eq_norm_sq] at h
  simp_rw [real_inner_self_eq_norm_sq] at h
  exact h

private lemma measurePreserving_sub_left_space3 (x : Space3) :
    MeasurePreserving (fun y : Space3 => x - y) volume volume := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure Space3) x).comp (Measure.measurePreserving_neg volume)

private lemma integral_mul_le_l2_real {f g : Space3 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y) :
    ∫ y : Space3, f y * g y ≤
      Real.sqrt (∫ y : Space3, (f y) ^ 2) * Real.sqrt (∫ y : Space3, (g y) ^ 2) := by
  let Sf := ∫ y : Space3, (f y) ^ 2
  let Sg := ∫ y : Space3, (g y) ^ 2
  let Sfg := ∫ y : Space3, f y * g y
  have hSf_nn : 0 ≤ Sf := integral_nonneg fun _ => sq_nonneg _
  have hSg_nn : 0 ≤ Sg := integral_nonneg fun _ => sq_nonneg _
  have hSfg_nn : 0 ≤ Sfg := integral_nonneg fun y => mul_nonneg (hf_nn y) (hg_nn y)
  have hf2 : Integrable (fun y : Space3 => (f y) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun y : Space3 => (g y) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hfg : Integrable (fun y : Space3 => f y * g y) volume := hf.integrable_mul hg
  have hquad : ∀ s : ℝ, 0 ≤ Sf - 2 * s * Sfg + s ^ 2 * Sg := by
    intro s
    have hnn : 0 ≤ ∫ y : Space3, (f y - s * g y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h1 : (fun y : Space3 => (f y - s * g y) ^ 2) =
        fun y => (f y ^ 2 - (2 * s) * (f y * g y)) + s ^ 2 * g y ^ 2 := by
      ext y; ring
    have hsub_i : Integrable (fun y : Space3 => f y ^ 2 - (2 * s) * (f y * g y)) volume :=
      hf2.sub (hfg.const_mul (2 * s))
    rw [h1, integral_add hsub_i (hg2.const_mul (s ^ 2)), integral_sub hf2 (hfg.const_mul (2 * s)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hdisc : Sfg ^ 2 ≤ Sf * Sg := by
    by_cases hSg0 : Sg = 0
    · rw [hSg0, mul_zero]
      by_contra hpos; push Not at hpos
      have hne : Sfg ≠ 0 := by intro h0; rw [h0] at hpos; norm_num at hpos
      have hq := hquad ((Sf + 1) / (2 * Sfg))
      rw [hSg0, mul_zero, add_zero] at hq
      have hc : 2 * ((Sf + 1) / (2 * Sfg)) * Sfg = Sf + 1 := by field_simp [hne]
      linarith
    · have hSg_pos : 0 < Sg := lt_of_le_of_ne hSg_nn (Ne.symm hSg0)
      have hq := hquad (Sfg / Sg)
      have hc : Sf - 2 * (Sfg / Sg) * Sfg + (Sfg / Sg) ^ 2 * Sg = (Sf * Sg - Sfg ^ 2) / Sg := by
        field_simp [hSg_pos.ne']; ring
      rw [hc] at hq
      have hnum : 0 ≤ Sf * Sg - Sfg ^ 2 :=
        (div_nonneg_iff.mp hq).resolve_right (fun h => by linarith [h.2]) |>.1
      linarith
  have hsq := Real.sqrt_le_sqrt hdisc
  rwa [Real.sqrt_sq hSfg_nn, Real.sqrt_mul hSf_nn] at hsq

private lemma aestronglyMeasurable_prod_Ioo_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {ε : ℝ} {F : ℝ × Space3 → E}
    (hcont : ContinuousOn F (Set.Ioo ε 1 ×ˢ Set.univ)) :
    AEStronglyMeasurable F ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
  have hmeas_eq : ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) =
      ((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε 1 ×ˢ Set.univ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
  rw [hmeas_eq]
  exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)

private lemma integral_inner_eq_l2_inner (u v : L2Field) :
    ∫ x : Space3, inner ℝ (u x) (v x) = inner ℝ u v :=
  (L2.inner_def u v).symm

private lemma norm_integral_inner_le_l2 (u : L2Field) {η : Space3 → Space3} (hη : MemLp η 2 volume) :
    |∫ x : Space3, inner ℝ (u x) (η x)| ≤ ‖u‖ * Real.sqrt (∫ x : Space3, ‖η x‖ ^ 2) := by
  have h1 : ∫ x : Space3, inner ℝ (u x) (η x) = inner ℝ u (hη.toLp η) := by
    rw [← integral_inner_eq_l2_inner]
    refine integral_congr_ae ?_
    filter_upwards [hη.coeFn_toLp] with x hx
    rw [hx]
  rw [h1]
  have hcs : |inner ℝ u (hη.toLp η)| ≤ ‖u‖ * ‖hη.toLp η‖ := abs_real_inner_le_norm _ _
  have hnorm : ‖hη.toLp η‖ = Real.sqrt (∫ x : Space3, ‖η x‖ ^ 2) := by
    have hsq : ‖hη.toLp η‖ ^ 2 = ∫ x : Space3, ‖η x‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hη.coeFn_toLp] with x hx
      rw [hx]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rwa [hnorm] at hcs

/-! ### Part 2: Spatial Mollification `mollifyEnergy` on `EnergySpace` -/

private noncomputable def mollKerScaled (ker : MollifierKernel) (h : ℝ) (z : Space3) : ℝ :=
  h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)

private lemma mollKerScaled_nonneg (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (z : Space3) :
    0 ≤ mollKerScaled ker h z :=
  mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)

private lemma mollKerScaled_contDiff (ker : MollifierKernel) (h : ℝ) :
    ContDiff ℝ ∞ (mollKerScaled ker h) :=
  contDiff_const.mul (ker.smooth.comp (contDiff_id.const_smul h⁻¹))

private lemma mollKerScaled_tsupport_subset (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    tsupport (mollKerScaled ker h) ⊆ Metric.ball (0 : Space3) h := by
  have h1 : Function.support (mollKerScaled ker h) ⊆ Metric.ball (0 : Space3) h := by
    intro z hz
    have hne : ker.j (h⁻¹ • z) ≠ 0 := by
      intro hj; apply hz; simp [mollKerScaled, hj]
    have hmem : h⁻¹ • z ∈ Metric.ball (0 : Space3) 1 :=
      ker.supp_ball (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
      inv_mul_lt_iff₀ hh, mul_one] at hmem
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  have h2 : tsupport (mollKerScaled ker h) ⊆ (fun z : Space3 => h⁻¹ • z) ⁻¹' tsupport ker.j := by
    refine closure_minimal ?_ (isClosed_tsupport ker.j |>.preimage (continuous_const_smul h⁻¹))
    intro z hz
    have hne : ker.j (h⁻¹ • z) ≠ 0 := by intro hj; apply hz; simp [mollKerScaled, hj]
    exact subset_tsupport _ hne
  intro z hz
  have hmem : h⁻¹ • z ∈ Metric.ball (0 : Space3) 1 := ker.supp_ball (h2 hz)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
    inv_mul_lt_iff₀ hh, mul_one] at hmem
  simpa [Metric.mem_ball, dist_zero_right] using hmem

private lemma mollKerScaled_hasCompactSupport (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (mollKerScaled ker h) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 h)
    (Set.Subset.trans (subset_tsupport _)
      (Set.Subset.trans (mollKerScaled_tsupport_subset ker hh) Metric.ball_subset_closedBall))

private lemma mollKerScaled_integral_one (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    ∫ z : Space3, mollKerScaled ker h z = 1 := by
  unfold mollKerScaled
  rw [integral_const_mul, space3_smul_integral_eq h⁻¹ (inv_pos.mpr hh) ker.j, smul_eq_mul,
    ker.integral_one, mul_one, Real.inv_rpow hh.le, Real.rpow_neg hh.le, inv_inv,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hh 3).ne']

private lemma mollKerScaled_bounded (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : Space3, mollKerScaled ker h z ≤ M := by
  rcases (isCompact_closedBall (0 : Space3) h).exists_bound_of_continuousOn
    (mollKerScaled_contDiff ker h).continuous.continuousOn with ⟨M, hM⟩
  refine ⟨max M 0 + 1, by positivity, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : Space3) h
  · have h1 := hM z hz
    rw [Real.norm_of_nonneg (mollKerScaled_nonneg ker hh z)] at h1
    linarith [le_max_left M 0]
  · have hnot : z ∉ tsupport (mollKerScaled ker h) := fun hmem =>
      hz (Metric.ball_subset_closedBall (mollKerScaled_tsupport_subset ker hh hmem))
    rw [image_eq_zero_of_notMem_tsupport hnot]
    positivity

private lemma mollify_eq_conv_sub (ker : MollifierKernel) (h : ℝ) (u : Space3 → Space3) (x : Space3) :
    mollify ker h u x = ∫ z : Space3, mollKerScaled ker h z • u (x - z) := by
  unfold mollify mollKerScaled
  have h1 := MeasureTheory.integral_sub_left_eq_self
    (fun z : Space3 => (h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)) • u (x - z)) volume x
  simpa [sub_sub_cancel] using h1

private lemma mollify_integrable_slice (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u : L2Field)
    (x : Space3) :
    Integrable (fun z : Space3 => mollKerScaled ker h z • u (x - z)) := by
  have hk_mem : MemLp (mollKerScaled ker h) 2 volume :=
    (mollKerScaled_contDiff ker h).continuous.memLp_of_hasCompactSupport
      (mollKerScaled_hasCompactSupport ker hh)
  have hu_mem : MemLp (fun z : Space3 => u (x - z)) 2 volume :=
    (Lp.memLp u).comp_measurePreserving (measurePreserving_sub_left_space3 x)
  have hprod : Integrable (fun z : Space3 => ‖mollKerScaled ker h z‖ * ‖u (x - z)‖) :=
    hk_mem.norm.integrable_mul hu_mem.norm
  have hmeas : AEStronglyMeasurable (fun z : Space3 => mollKerScaled ker h z • u (x - z)) volume :=
    hk_mem.aestronglyMeasurable.smul hu_mem.aestronglyMeasurable
  refine hprod.mono' hmeas ?_
  filter_upwards with z
  rw [norm_smul]

private lemma mollify_norm_sq_le_conv (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u : L2Field)
    (x : Space3) :
    ‖mollify ker h u x‖ ^ 2 ≤ ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2 := by
  rcases mollKerScaled_bounded ker hh with ⟨M, _, hM⟩
  have hu_mem : MemLp (fun z : Space3 => u (x - z)) 2 volume :=
    (Lp.memLp u).comp_measurePreserving (measurePreserving_sub_left_space3 x)
  have hu2_int : Integrable (fun z : Space3 => ‖u (x - z)‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hu_mem.aestronglyMeasurable).mp hu_mem
  have hk_int : Integrable (mollKerScaled ker h) :=
    (mollKerScaled_contDiff ker h).continuous.integrable_of_hasCompactSupport
      (mollKerScaled_hasCompactSupport ker hh)
  have hku_int : Integrable (fun z : Space3 => mollKerScaled ker h z * ‖u (x - z)‖) := by
    have h1 := (mollify_integrable_slice ker hh u x).norm
    refine h1.congr ?_
    filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (mollKerScaled_nonneg ker hh z)]
  have hku2_int : Integrable (fun z : Space3 => mollKerScaled ker h z * ‖u (x - z)‖ ^ 2) := by
    refine (hu2_int.const_mul M).mono'
      ((mollKerScaled_contDiff ker h).continuous.aestronglyMeasurable.mul
        (hu_mem.aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (mollKerScaled_nonneg ker hh z) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hM z) (sq_nonneg _)
  have hnorm_le : ‖mollify ker h u x‖ ≤ ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ := by
    rw [mollify_eq_conv_sub]
    calc ‖∫ z : Space3, mollKerScaled ker h z • u (x - z)‖
        ≤ ∫ z : Space3, ‖mollKerScaled ker h z • u (x - z)‖ := norm_integral_le_integral_norm _
      _ = ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ := by
          congr 1; ext z; rw [norm_smul, Real.norm_of_nonneg (mollKerScaled_nonneg ker hh z)]
  let t : ℝ := ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖
  have hcs : t ^ 2 ≤ ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2 := by
    have hnn : 0 ≤ ∫ z : Space3, mollKerScaled ker h z * (‖u (x - z)‖ - t) ^ 2 :=
      integral_nonneg fun z => mul_nonneg (mollKerScaled_nonneg ker hh z) (sq_nonneg _)
    let f1 : Space3 → ℝ := fun z => mollKerScaled ker h z * ‖u (x - z)‖ ^ 2
    let f2 : Space3 → ℝ := fun z => (2 * t) * (mollKerScaled ker h z * ‖u (x - z)‖)
    let f3 : Space3 → ℝ := fun z => t ^ 2 * mollKerScaled ker h z
    have hexp : (fun z : Space3 => mollKerScaled ker h z * (‖u (x - z)‖ - t) ^ 2) =
        fun z => (f1 z - f2 z) + f3 z := by
      ext z; dsimp [f1, f2, f3]; ring
    have hf12 : Integrable (fun z => f1 z - f2 z) volume := hku2_int.sub (hku_int.const_mul (2 * t))
    rw [hexp, integral_add hf12 (hk_int.const_mul (t ^ 2)),
      integral_sub hku2_int (hku_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, mollKerScaled_integral_one ker hh] at hnn
    change 0 ≤ (∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2) - 2 * t * t + t ^ 2 * 1 at hnn
    linarith
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hcs

private lemma mollify_sup_dist_le (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    ∃ C_h : ℝ, 0 < C_h ∧ ∀ (u v : L2Field) (x : Space3),
      ‖mollify ker h u x - mollify ker h v x‖ ≤ C_h * ‖u - v‖ := by
  have hk_mem : MemLp (mollKerScaled ker h) 2 volume :=
    (mollKerScaled_contDiff ker h).continuous.memLp_of_hasCompactSupport
      (mollKerScaled_hasCompactSupport ker hh)
  let C_h : ℝ := Real.sqrt (∫ z : Space3, ‖mollKerScaled ker h z‖ ^ 2) + 1
  refine ⟨C_h, by positivity, fun u v x => ?_⟩
  rw [mollify_eq_conv_sub, mollify_eq_conv_sub,
    ← integral_sub (mollify_integrable_slice ker hh u x) (mollify_integrable_slice ker hh v x)]
  have hsub : ∫ z : Space3, (mollKerScaled ker h z • u (x - z) - mollKerScaled ker h z • v (x - z)) =
      ∫ z : Space3, mollKerScaled ker h z • ((u - v : L2Field) (x - z)) := by
    refine integral_congr_ae ?_
    filter_upwards [(measurePreserving_sub_left_space3 x).quasiMeasurePreserving.ae (Lp.coeFn_sub u v)]
      with z hz
    have hz' : (u - v : L2Field) (x - z) = u (x - z) - v (x - z) := hz
    rw [hz', smul_sub]
  rw [hsub]
  have h1 : ‖∫ z : Space3, mollKerScaled ker h z • ((u - v : L2Field) (x - z))‖ ≤
      ∫ z : Space3, ‖mollKerScaled ker h z‖ * ‖(u - v : L2Field) (x - z)‖ := by
    calc ‖∫ z : Space3, mollKerScaled ker h z • ((u - v : L2Field) (x - z))‖
        ≤ ∫ z : Space3, ‖mollKerScaled ker h z • ((u - v : L2Field) (x - z))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ z : Space3, ‖mollKerScaled ker h z‖ * ‖(u - v : L2Field) (x - z)‖ := by
          congr 1; ext z; rw [norm_smul]
  have hw_mem : MemLp (fun z : Space3 => ‖(u - v : L2Field) (x - z)‖) 2 volume :=
    ((Lp.memLp (u - v)).comp_measurePreserving (measurePreserving_sub_left_space3 x)).norm
  have hcs := integral_mul_le_l2_real hk_mem.norm hw_mem (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hu_shift : ∫ z : Space3, ‖(u - v : L2Field) (x - z)‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [MeasureTheory.integral_sub_left_eq_self (fun y : Space3 => ‖(u - v : L2Field) y‖ ^ 2) volume x,
      l2_norm_sq_eq_integral]
  rw [hu_shift, Real.sqrt_sq (norm_nonneg _)] at hcs
  calc ‖∫ z : Space3, mollKerScaled ker h z • ((u - v : L2Field) (x - z))‖
      ≤ Real.sqrt (∫ z : Space3, ‖mollKerScaled ker h z‖ ^ 2) * ‖u - v‖ := le_trans h1 hcs
    _ ≤ C_h * ‖u - v‖ := by dsimp [C_h]; nlinarith [norm_nonneg (u - v)]

private lemma mollify_continuous (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u : L2Field) :
    Continuous (mollify ker h u) := by
  rw [continuous_iff_continuousAt]
  intro x0
  rcases mollKerScaled_bounded ker hh with ⟨M, hM_pos, hM⟩
  let K : Set Space3 := Metric.closedBall x0 (h + 1)
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  let bound : Space3 → ℝ := Set.indicator K (fun y => M * ‖u y‖)
  have hbound_int : Integrable bound := by
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x0 (h + 1)).measure_lt_top⟩
    have hmem_u : MemLp (fun y : Space3 => ‖u y‖) 2 (volume.restrict K) :=
      (Lp.memLp u).norm.restrict K
    have hmem_1 : MemLp (fun _ : Space3 => (1 : ℝ)) 2 (volume.restrict K) := memLp_const (1 : ℝ)
    have hu1 : IntegrableOn (fun y : Space3 => ‖u y‖) K :=
      (hmem_u.integrable_mul hmem_1).congr (Filter.Eventually.of_forall fun y => by simp [Pi.mul_apply])
    exact IntegrableOn.integrable_indicator (hu1.const_mul M) hK_meas
  have hcont_at : ContinuousAt (fun x : Space3 => ∫ y : Space3, mollKerScaled ker h (x - y) • u y) x0 := by
    refine MeasureTheory.continuousAt_of_dominated
      (F := fun x y => mollKerScaled ker h (x - y) • u y)
      (bound := bound) ?_ ?_ hbound_int ?_
    · filter_upwards with x
      have hk : MemLp (fun y : Space3 => mollKerScaled ker h (x - y)) 2 volume :=
        ((mollKerScaled_contDiff ker h).continuous.memLp_of_hasCompactSupport
          (mollKerScaled_hasCompactSupport ker hh)).comp_measurePreserving
          (measurePreserving_sub_left_space3 x)
      exact hk.aestronglyMeasurable.smul (Lp.memLp u).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x0 zero_lt_one] with x hx
      filter_upwards with y
      rw [norm_smul, Real.norm_of_nonneg (mollKerScaled_nonneg ker hh (x - y))]
      by_cases hy : y ∈ K
      · simp only [bound, Set.indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_right (hM (x - y)) (norm_nonneg _)
      · have hnot : x - y ∉ tsupport (mollKerScaled ker h) := by
          intro hmem
          have hlt : ‖x - y‖ < h := by
            simpa [Metric.mem_ball, dist_zero_right] using mollKerScaled_tsupport_subset ker hh hmem
          have hlt1 : ‖x - x0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have hle : ‖y - x0‖ ≤ h + 1 := by
            calc ‖y - x0‖ = ‖(x - x0) - (x - y)‖ := by congr 1; abel
              _ ≤ ‖x - x0‖ + ‖x - y‖ := norm_sub_le _ _
              _ ≤ 1 + h := by linarith
              _ = h + 1 := by ring
          exact hy (by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hle)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
        simp only [bound, Set.indicator_of_notMem hy, le_refl]
    · filter_upwards with y
      exact (((mollKerScaled_contDiff ker h).continuous.comp
        (continuous_id.sub continuous_const)).smul continuous_const).continuousAt
  exact hcont_at

private lemma aestronglyMeasurable_sub_prod (u : L2Field) :
    AEStronglyMeasurable (fun p : Space3 × Space3 => u (p.1 - p.2))
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
  let u_rep : Space3 → Space3 := (Lp.aestronglyMeasurable u).mk u
  have hsm : StronglyMeasurable (fun p : Space3 × Space3 => u_rep (p.1 - p.2)) :=
    (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.comp_measurable
      (continuous_fst.sub continuous_snd).measurable
  refine hsm.aestronglyMeasurable.congr ?_
  have hnull : volume {y : Space3 | u_rep y ≠ u y} = 0 :=
    ae_iff.mp (Lp.aestronglyMeasurable u).ae_eq_mk.symm
  rcases exists_measurable_superset_of_null hnull with ⟨S, hSub, hS_meas, hS_zero⟩
  have hS'_meas : MeasurableSet ((fun p : Space3 × Space3 => p.1 - p.2) ⁻¹' S) :=
    hS_meas.preimage (continuous_fst.sub continuous_snd).measurable
  have hS'_zero : ((volume : Measure Space3).prod (volume : Measure Space3))
      ((fun p : Space3 × Space3 => p.1 - p.2) ⁻¹' S) = 0 := by
    rw [Measure.prod_apply hS'_meas]
    have hslice : ∀ x : Space3, volume (Prod.mk x ⁻¹' ((fun p : Space3 × Space3 => p.1 - p.2) ⁻¹' S)) = 0 := by
      intro x
      change volume ((fun z : Space3 => x - z) ⁻¹' S) = 0
      rw [(measurePreserving_sub_left_space3 x).measure_preimage hS_meas.nullMeasurableSet, hS_zero]
    simp [hslice]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp => hSub hp) hS'_zero

private lemma mollify_prod_sq_integrable (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u : L2Field) :
    Integrable (fun p : Space3 × Space3 => mollKerScaled ker h p.2 * ‖u (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun p : Space3 × Space3 => mollKerScaled ker h p.2 * ‖u (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) :=
    ((mollKerScaled_contDiff ker h).continuous.comp continuous_snd).aestronglyMeasurable.mul
      ((aestronglyMeasurable_sub_prod u).norm.pow 2)
  rw [integrable_prod_iff' hmeas]
  have hu2_int : Integrable (fun y : Space3 => ‖u y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
  · exact (hu2_int.comp_sub_right z).const_mul (mollKerScaled ker h z)
  · have hfn : (fun z : Space3 => ∫ x : Space3, ‖mollKerScaled ker h z * ‖u (x - z)‖ ^ 2‖) =
        fun z => mollKerScaled ker h z * (∫ y : Space3, ‖u y‖ ^ 2) := by
      ext z
      have h1 : (fun x : Space3 => ‖mollKerScaled ker h z * ‖u (x - z)‖ ^ 2‖) =
          fun x => mollKerScaled ker h z * ‖u (x - z)‖ ^ 2 := by
        ext x; exact Real.norm_of_nonneg (mul_nonneg (mollKerScaled_nonneg ker hh z) (sq_nonneg _))
      rw [h1, integral_const_mul, integral_sub_right_eq_self (fun y => ‖u y‖ ^ 2) z]
    rw [hfn]
    exact ((mollKerScaled_contDiff ker h).continuous.integrable_of_hasCompactSupport
      (mollKerScaled_hasCompactSupport ker hh)).mul_const _

private lemma mollify_memLp2_and_norm_le (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u : L2Field) :
    MemLp (mollify ker h u) 2 volume ∧
    ∫ x : Space3, ‖mollify ker h u x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hprod := mollify_prod_sq_integrable ker hh u
  have houter : Integrable (fun x : Space3 => ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2) :=
    hprod.integral_prod_left
  have hcont := mollify_continuous ker hh u
  have hsq_int : Integrable (fun x : Space3 => ‖mollify ker h u x‖ ^ 2) := by
    refine houter.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact mollify_norm_sq_le_conv ker hh u x
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hsq_int, ?_⟩
  calc ∫ x : Space3, ‖mollify ker h u x‖ ^ 2
      ≤ ∫ x : Space3, ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2 :=
        integral_mono hsq_int houter (mollify_norm_sq_le_conv ker hh u)
    _ = ∫ z : Space3, ∫ x : Space3, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2 :=
        integral_integral_swap hprod
    _ = ∫ z : Space3, mollKerScaled ker h z * (∫ y : Space3, ‖u y‖ ^ 2) := by
        congr 1; ext z
        rw [integral_const_mul, integral_sub_right_eq_self (fun y => ‖u y‖ ^ 2) z]
    _ = (∫ z : Space3, mollKerScaled ker h z) * (∫ y : Space3, ‖u y‖ ^ 2) := integral_mul_const _ _
    _ = ‖u‖ ^ 2 := by rw [mollKerScaled_integral_one ker hh, one_mul, l2_norm_sq_eq_integral]

private lemma mollify_ball_L2_le (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u : L2Field)
    (x0 : Space3) {R : ℝ} (_hR : 0 ≤ R) :
    ∫ x in Metric.ball x0 R, ‖mollify ker h u x‖ ^ 2 ≤
      ∫ y in Metric.ball x0 (R + h), ‖u y‖ ^ 2 := by
  have hprod : Integrable
      (fun p : Space3 × Space3 => mollKerScaled ker h p.2 * ‖u (p.1 - p.2)‖ ^ 2)
      ((volume.restrict (Metric.ball x0 R)).prod volume) :=
    (mollify_prod_sq_integrable ker hh u).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have houter : IntegrableOn
      (fun x : Space3 => ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2)
      (Metric.ball x0 R) := hprod.integral_prod_left
  have hsq_int : IntegrableOn (fun x : Space3 => ‖mollify ker h u x‖ ^ 2) (Metric.ball x0 R) :=
    ((memLp_two_iff_integrable_sq_norm (mollify_continuous ker hh u).aestronglyMeasurable).mp
      (mollify_memLp2_and_norm_le ker hh u).1).integrableOn
  have hu2_int : Integrable (fun y : Space3 => ‖u y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  calc ∫ x in Metric.ball x0 R, ‖mollify ker h u x‖ ^ 2
      ≤ ∫ x in Metric.ball x0 R, ∫ z : Space3, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2 :=
        setIntegral_mono_on hsq_int houter measurableSet_ball
          fun x _ => mollify_norm_sq_le_conv ker hh u x
    _ = ∫ z : Space3, ∫ x in Metric.ball x0 R, mollKerScaled ker h z * ‖u (x - z)‖ ^ 2 :=
        integral_integral_swap hprod
    _ ≤ ∫ z : Space3, mollKerScaled ker h z * ∫ y in Metric.ball x0 (R + h), ‖u y‖ ^ 2 := by
        refine integral_mono hprod.integral_prod_right
          (((mollKerScaled_contDiff ker h).continuous.integrable_of_hasCompactSupport
            (mollKerScaled_hasCompactSupport ker hh)).mul_const _) fun z => ?_
        rw [integral_const_mul]
        by_cases hz : z ∈ Metric.ball (0 : Space3) h
        · refine mul_le_mul_of_nonneg_left ?_ (mollKerScaled_nonneg ker hh z)
          have hsub_eq : ∫ x in Metric.ball x0 R, ‖u (x - z)‖ ^ 2 =
              ∫ y in Metric.ball (x0 - z) R, ‖u y‖ ^ 2 := by
            have hmp := measurePreserving_sub_right (volume : Measure Space3) z
            have hpre : (fun x : Space3 => x - z) ⁻¹' Metric.ball (x0 - z) R = Metric.ball x0 R := by
              ext x; simp [Metric.mem_ball, dist_eq_norm, sub_sub_sub_cancel_right]
            rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_subRight z)
              (fun y => ‖u y‖ ^ 2) (Metric.ball (x0 - z) R), hpre]
          rw [hsub_eq]
          refine setIntegral_mono_set hu2_int.integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall ?_)
          intro y hy
          rw [Metric.mem_ball, dist_eq_norm] at hy hz ⊢
          have hz' : ‖z‖ < h := by simpa using hz
          calc ‖y - x0‖ = ‖(y - (x0 - z)) - z‖ := by congr 1; abel
            _ ≤ ‖y - (x0 - z)‖ + ‖z‖ := norm_sub_le _ _
            _ < R + h := add_lt_add hy hz'
        · have hnot : z ∉ tsupport (mollKerScaled ker h) := fun hmem =>
            hz (mollKerScaled_tsupport_subset ker hh hmem)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]
    _ = (∫ z : Space3, mollKerScaled ker h z) * ∫ y in Metric.ball x0 (R + h), ‖u y‖ ^ 2 :=
        integral_mul_const _ _
    _ = ∫ y in Metric.ball x0 (R + h), ‖u y‖ ^ 2 := by
        rw [mollKerScaled_integral_one ker hh, one_mul]

private noncomputable def mollifyEnergy (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    (g : EnergySpace) : EnergySpace :=
  ⟨(mollify_memLp2_and_norm_le ker hh g.1).1.toLp (mollify ker h g.1), by
    intro φ hφ
    have hae : (fun x : Space3 => inner ℝ
        (((mollify_memLp2_and_norm_le ker hh g.1).1.toLp (mollify ker h g.1)) x)
        (gradScalar φ x)) =ᵐ[volume]
        (fun x : Space3 => inner ℝ (mollify ker h g.1 x) (gradScalar φ x)) := by
      filter_upwards [(mollify_memLp2_and_norm_le ker hh g.1).1.coeFn_toLp] with x hx
      rw [hx]
    rw [integral_congr_ae hae]
    have hgrad_mem : MemLp (gradScalar φ) 2 volume :=
      (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport
        (hasCompactSupport_gradScalar hφ)
    have hgrad_cont := continuous_gradScalar_of_smooth hφ.1
    have hprod_int : Integrable
        (fun p : Space3 × Space3 =>
          mollKerScaled ker h p.2 * inner ℝ (g.1 (p.1 - p.2)) (gradScalar φ p.1))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun p : Space3 × Space3 =>
            mollKerScaled ker h p.2 * inner ℝ (g.1 (p.1 - p.2)) (gradScalar φ p.1))
          (volume.prod volume) := by
        have h1 : AEStronglyMeasurable (fun p : Space3 × Space3 => mollKerScaled ker h p.2)
            (volume.prod volume) :=
          ((mollKerScaled_contDiff ker h).continuous.comp continuous_snd).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun p : Space3 × Space3 => g.1 (p.1 - p.2))
            (volume.prod volume) := aestronglyMeasurable_sub_prod g.1
        have h3 : AEStronglyMeasurable (fun p : Space3 × Space3 => gradScalar φ p.1)
            (volume.prod volume) :=
          (hgrad_cont.comp continuous_fst).aestronglyMeasurable
        exact h1.mul (h2.inner h3)
      rw [integrable_prod_iff' hmeas]
      refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
      · have htz : Integrable (fun x : Space3 => inner ℝ (g.1 (x - z)) (gradScalar φ x)) := by
          have h1 := integrable_inner_gradScalar (tauL2 z g.1) hφ
          refine h1.congr ?_
          filter_upwards [tauL2_ae z g.1] with x hx; rw [hx]
        exact htz.const_mul (mollKerScaled ker h z)
      · refine (((mollKerScaled_contDiff ker h).continuous.integrable_of_hasCompactSupport
            (mollKerScaled_hasCompactSupport ker hh)).mul_const
            (‖g.1‖ * Real.sqrt (∫ x : Space3, ‖gradScalar φ x‖ ^ 2))).mono'
            ((hmeas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right') ?_
        filter_upwards with z
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have h1 : ∫ x : Space3, ‖mollKerScaled ker h z * inner ℝ (g.1 (x - z)) (gradScalar φ x)‖ =
            mollKerScaled ker h z * ∫ x : Space3, |inner ℝ (g.1 (x - z)) (gradScalar φ x)| := by
          simp_rw [norm_mul, Real.norm_of_nonneg (mollKerScaled_nonneg ker hh z), Real.norm_eq_abs,
            integral_const_mul]
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (mollKerScaled_nonneg ker hh z)
        have hcs : ∫ x : Space3, |inner ℝ (g.1 (x - z)) (gradScalar φ x)| ≤
            ∫ x : Space3, ‖g.1 (x - z)‖ * ‖gradScalar φ x‖ := by
          have htz_mem : MemLp (fun x : Space3 => g.1 (x - z)) 2 volume :=
            (Lp.memLp g.1).comp_measurePreserving (measurePreserving_sub_right volume z)
          refine integral_mono ?_ (htz_mem.norm.integrable_mul hgrad_mem.norm)
            fun x => abs_real_inner_le_norm _ _
          have h1' := integrable_inner_gradScalar (tauL2 z g.1) hφ
          have h2' : Integrable (fun x : Space3 => inner ℝ (g.1 (x - z)) (gradScalar φ x)) :=
            h1'.congr (by filter_upwards [tauL2_ae z g.1] with x hx; rw [hx])
          simpa [Real.norm_eq_abs] using h2'.norm
        refine le_trans hcs ?_
        have htz_mem : MemLp (fun x : Space3 => ‖g.1 (x - z)‖) 2 volume :=
          ((Lp.memLp g.1).comp_measurePreserving (measurePreserving_sub_right volume z)).norm
        have h2 := integral_mul_le_l2_real htz_mem hgrad_mem.norm
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have hshift_g : ∫ x : Space3, ‖g.1 (x - z)‖ ^ 2 = ‖g.1‖ ^ 2 := by
          rw [integral_sub_right_eq_self (fun y : Space3 => ‖g.1 y‖ ^ 2) z, l2_norm_sq_eq_integral]
        rwa [hshift_g, Real.sqrt_sq (norm_nonneg _)] at h2
    have hpull : ∀ x : Space3,
        inner ℝ (mollify ker h g.1 x) (gradScalar φ x) =
          ∫ z : Space3, mollKerScaled ker h z * inner ℝ (g.1 (x - z)) (gradScalar φ x) := by
      intro x
      rw [mollify_eq_conv_sub]
      let L : Space3 →L[ℝ] ℝ := (innerSL ℝ (gradScalar φ x))
      have hcomm := L.integral_comp_comm (mollify_integrable_slice ker hh g.1 x)
      have hL : ∀ v : Space3, L v = inner ℝ v (gradScalar φ x) := fun v => by
        simp [L, innerSL_apply_apply, real_inner_comm]
      rw [← hL, ← hcomm]
      congr 1; ext z
      rw [hL, real_inner_smul_left]
    simp_rw [hpull]
    rw [integral_integral_swap hprod_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [integral_const_mul]
    have hdivz : ∫ x : Space3, inner ℝ (g.1 (x - z)) (gradScalar φ x) = 0 := by
      have h1 := isWeaklyDivFree_tauL2 z g.2 φ hφ
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [tauL2_ae z g.1] with x hx; rw [hx]
    rw [hdivz, mul_zero]; rfl⟩

private lemma mollifyEnergy_ae (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (g : EnergySpace) :
    ((mollifyEnergy ker hh g).1 : Space3 → Space3) =ᵐ[volume] mollify ker h g.1 :=
  (mollify_memLp2_and_norm_le ker hh g.1).1.coeFn_toLp

/-! ### Part 3: Rescaled Modes `rescaledMode` and Initial Datum Map `w0Map` -/

private lemma rescaledMode_memLp (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x0 : Space3) (u : L2Field) :
    MemLp (fun x : Space3 => ε ^ (a - (1 / 2 : ℝ)) • u ((Real.sqrt ε)⁻¹ • (x - x0))) 2 volume := by
  have h1 : MemLp (fun y : Space3 => u ((Real.sqrt ε)⁻¹ • y)) 2 volume :=
    memLp_comp_smul_space3 (inv_pos.mpr (Real.sqrt_pos.mpr hε)) (Lp.memLp u)
  have h2 : MemLp (fun x : Space3 => u ((Real.sqrt ε)⁻¹ • (x - x0))) 2 volume :=
    h1.comp_measurePreserving (measurePreserving_sub_right volume x0)
  exact h2.const_smul (ε ^ (a - (1 / 2 : ℝ)))

private noncomputable def rescaledMode (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x0 : Space3)
    (u : EnergySpace) : EnergySpace :=
  ⟨(rescaledMode_memLp a hε x0 u.1).toLp _, by
    intro φ hφ
    have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hae : (fun x : Space3 => inner ℝ
        (((rescaledMode_memLp a hε x0 u.1).toLp _) x) (gradScalar φ x)) =ᵐ[volume]
        (fun x : Space3 => ε ^ (a - (1 / 2 : ℝ)) *
          inner ℝ (u.1 ((Real.sqrt ε)⁻¹ • (x - x0))) (gradScalar φ x)) := by
      filter_upwards [(rescaledMode_memLp a hε x0 u.1).coeFn_toLp] with x hx
      rw [hx, real_inner_smul_left]
    rw [integral_congr_ae hae, integral_const_mul]
    have hshift : ∫ x : Space3, inner ℝ (u.1 ((Real.sqrt ε)⁻¹ • (x - x0))) (gradScalar φ x) =
        ∫ z : Space3, inner ℝ (u.1 ((Real.sqrt ε)⁻¹ • z)) (gradScalar φ (z + x0)) := by
      simpa [sub_eq_add_neg, add_assoc] using
        (integral_sub_right_eq_self (μ := (volume : Measure Space3))
          (fun x : Space3 => inner ℝ (u.1 ((Real.sqrt ε)⁻¹ • (x - x0))) (gradScalar φ x))
          (-x0)).symm
    rw [hshift]
    have hscale := space3_smul_integral_eq (Real.sqrt ε) hse
      (fun z : Space3 => inner ℝ (u.1 ((Real.sqrt ε)⁻¹ • z)) (gradScalar φ (z + x0)))
    have hscale' : ∫ z : Space3, inner ℝ (u.1 ((Real.sqrt ε)⁻¹ • z)) (gradScalar φ (z + x0)) =
        (Real.sqrt ε) ^ (3 : ℝ) *
          ∫ y : Space3, inner ℝ (u.1 y) (gradScalar φ (Real.sqrt ε • y + x0)) := by
      have hsm : ∀ y : Space3, (Real.sqrt ε)⁻¹ • (Real.sqrt ε • y) = y := fun y => by
        rw [smul_smul, inv_mul_cancel₀ hse.ne', one_smul]
      simp_rw [hsm] at hscale
      rw [smul_eq_mul, Real.rpow_neg hse.le] at hscale
      have hpos : (Real.sqrt ε) ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hse 3).ne'
      field_simp [hpos] at hscale ⊢
      linarith
    rw [hscale']
    let ψ : Space3 → ℝ := fun y => (Real.sqrt ε)⁻¹ * φ (Real.sqrt ε • y + x0)
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      contDiff_const.mul (hφ.1.comp ((contDiff_id.const_smul (Real.sqrt ε)).add contDiff_const))
    have hψ_supp : HasCompactSupport ψ := by
      let e : Space3 ≃ₜ Space3 :=
        (Homeomorph.smulOfNeZero (Real.sqrt ε) hse.ne').trans (Homeomorph.addRight x0)
      have h1 : HasCompactSupport (φ ∘ e) := hφ.2.comp_homeomorph e
      exact h1.mul_left
    have hgrad_eq : ∀ y : Space3, gradScalar φ (Real.sqrt ε • y + x0) = gradScalar ψ y := by
      intro y
      ext i
      change fderiv ℝ φ (Real.sqrt ε • y + x0) (basis3 i) = fderiv ℝ ψ y (basis3 i)
      have hd1 : HasFDerivAt (fun w : Space3 => Real.sqrt ε • w + x0)
          (Real.sqrt ε • ContinuousLinearMap.id ℝ Space3) y :=
        ((Real.sqrt ε • ContinuousLinearMap.id ℝ Space3).hasFDerivAt).add_const x0
      have hd2 : HasFDerivAt φ (fderiv ℝ φ (Real.sqrt ε • y + x0)) (Real.sqrt ε • y + x0) :=
        (hφ.1.differentiable (by simp) _).hasFDerivAt
      have hcomp := ((hd2.comp y hd1).const_mul (Real.sqrt ε)⁻¹).fderiv
      have hfun : ψ = fun w => (Real.sqrt ε)⁻¹ * (φ ∘ fun z : Space3 => Real.sqrt ε • z + x0) w := rfl
      rw [hfun, hcomp]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      field_simp [hse.ne']
    simp_rw [hgrad_eq]
    rw [u.2 ψ ⟨hψ_smooth, hψ_supp⟩, mul_zero, mul_zero]⟩

private lemma rescaledMode_ae (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x0 : Space3) (u : EnergySpace) :
    ((rescaledMode a hε x0 u).1 : Space3 → Space3) =ᵐ[volume]
      fun x => ε ^ (a - (1 / 2 : ℝ)) • u.1 ((Real.sqrt ε)⁻¹ • (x - x0)) :=
  (rescaledMode_memLp a hε x0 u.1).coeFn_toLp

private lemma rescaledMode_norm_sq (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x0 : Space3) (u : EnergySpace) :
    ‖rescaledMode a hε x0 u‖ ^ 2 = ε ^ ((1 : ℝ) / 2 + 2 * a) * ‖u‖ ^ 2 := by
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  change ‖(rescaledMode a hε x0 u).1‖ ^ 2 = ε ^ ((1 : ℝ) / 2 + 2 * a) * ‖u.1‖ ^ 2
  rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
  have hae : (fun x : Space3 => ‖(rescaledMode a hε x0 u).1 x‖ ^ 2) =ᵐ[volume]
      (fun x : Space3 => (ε ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖u.1 ((Real.sqrt ε)⁻¹ • (x - x0))‖ ^ 2) := by
    filter_upwards [rescaledMode_ae a hε x0 u] with x hx
    rw [hx, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _), mul_pow]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sub_right_eq_self (fun z => ‖u.1 ((Real.sqrt ε)⁻¹ • z)‖ ^ 2) x0,
    space3_smul_integral_eq (Real.sqrt ε)⁻¹ (inv_pos.mpr hse) (fun y => ‖u.1 y‖ ^ 2),
    smul_eq_mul, Real.inv_rpow hse.le, Real.rpow_neg hse.le, inv_inv, ← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le,
    ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
  congr 1; norm_num; ring

private lemma rescaledMode_sub (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x0 : Space3) (u v : EnergySpace) :
    rescaledMode a hε x0 u - rescaledMode a hε x0 v = rescaledMode a hε x0 (u - v) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (rescaledMode a hε x0 u).1 (rescaledMode a hε x0 v).1,
    rescaledMode_ae a hε x0 u, rescaledMode_ae a hε x0 v, rescaledMode_ae a hε x0 (u - v),
    ae_comp_sub_smul_space3 (inv_pos.mpr (Real.sqrt_pos.mpr hε)).ne' x0 (Lp.coeFn_sub u.1 v.1)]
    with x hsub hu hv huv hcomp
  change ((rescaledMode a hε x0 u).1 - (rescaledMode a hε x0 v).1) x = _
  rw [hsub, Pi.sub_apply, hu, hv, huv]
  have hcomp' : ((u - v : EnergySpace).1 : Space3 → Space3) ((Real.sqrt ε)⁻¹ • (x - x0)) =
      u.1 ((Real.sqrt ε)⁻¹ • (x - x0)) - v.1 ((Real.sqrt ε)⁻¹ • (x - x0)) := hcomp
  rw [hcomp']
  exact (smul_sub (ε ^ (a - (1 / 2 : ℝ))) _ _).symm

private noncomputable def w0Map
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (ker : MollifierKernel) {m : ℕ} (cfg : SeparatedCenters m)
    (g : EnergySpace) {ε : ℝ} (hε : 0 < ε) (f : Fin m → sp.F) : EnergySpace :=
  mollifyEnergy ker hε g +
    ∑ k : Fin m, rescaledMode a hε (cfg.centers k) (sp.embed (f k))

private lemma w0Map_ae
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (ker : MollifierKernel) {m : ℕ} (cfg : SeparatedCenters m)
    (g : EnergySpace) {ε : ℝ} (hε : 0 < ε) (f : Fin m → sp.F) :
    ((w0Map sp ker cfg g hε f).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker ε g.1 x +
        ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k)) := by
  have hsum_ae : ∀ (s : Finset (Fin m)),
      ((∑ k ∈ s, rescaledMode a hε (cfg.centers k) (sp.embed (f k))).1 : Space3 → Space3) =ᵐ[volume]
        fun x => ∑ k ∈ s, ε ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x hx
      simp
    | cons k s hk ih =>
      rw [Finset.sum_cons]
      have hadd := Lp.coeFn_add (rescaledMode a hε (cfg.centers k) (sp.embed (f k))).1
        (∑ j ∈ s, rescaledMode a hε (cfg.centers j) (sp.embed (f j))).1
      filter_upwards [hadd, rescaledMode_ae a hε (cfg.centers k) (sp.embed (f k)), ih]
        with x hx hk_eq hs_eq
      change ((rescaledMode a hε (cfg.centers k) (sp.embed (f k))).1 +
        (∑ j ∈ s, rescaledMode a hε (cfg.centers j) (sp.embed (f j))).1) x = _
      rw [hx, Pi.add_apply, hk_eq, hs_eq, Finset.sum_cons]
  have hadd := Lp.coeFn_add (mollifyEnergy ker hε g).1
    (∑ k : Fin m, rescaledMode a hε (cfg.centers k) (sp.embed (f k))).1
  filter_upwards [hadd, mollifyEnergy_ae ker hε g, hsum_ae Finset.univ] with x hx hg_eq hsum_eq
  change ((mollifyEnergy ker hε g).1 +
    (∑ k : Fin m, rescaledMode a hε (cfg.centers k) (sp.embed (f k))).1) x = _
  rw [hx, Pi.add_apply, hg_eq, hsum_eq]

private lemma w0Map_continuous
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (ker : MollifierKernel) {m : ℕ} (cfg : SeparatedCenters m)
    (g : EnergySpace) {ε : ℝ} (hε : 0 < ε) :
    Continuous (w0Map sp ker cfg g hε) := by
  unfold w0Map
  refine continuous_const.add (continuous_finsetSum _ fun k _ => ?_)
  have hlip : ∀ u v : sp.F,
      ‖rescaledMode a hε (cfg.centers k) (sp.embed u) -
        rescaledMode a hε (cfg.centers k) (sp.embed v)‖ =
        Real.sqrt (ε ^ ((1 : ℝ) / 2 + 2 * a)) * ‖u - v‖ := by
    intro u v
    rw [rescaledMode_sub, ← map_sub]
    have hsq := rescaledMode_norm_sq a hε (cfg.centers k) (sp.embed (u - v))
    rw [sp.embed.norm_map] at hsq
    have h1 := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Real.rpow_nonneg hε.le _),
      Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1
  refine Metric.continuous_iff.mpr fun f δ hδ => ?_
  let C := Real.sqrt (ε ^ ((1 : ℝ) / 2 + 2 * a)) + 1
  refine ⟨δ / C, div_pos hδ (by positivity), fun f' hf' => ?_⟩
  rw [dist_eq_norm] at hf' ⊢
  have hk_lt : ‖f' k - f k‖ < δ / C := lt_of_le_of_lt (norm_le_pi_norm (f' - f) k) hf'
  rw [hlip (f' k) (f k)]
  have hle : Real.sqrt (ε ^ ((1 : ℝ) / 2 + 2 * a)) * ‖f' k - f k‖ ≤ C * ‖f' k - f k‖ := by
    dsimp [C]; nlinarith [norm_nonneg (f' k - f k)]
  have hlt : C * ‖f' k - f k‖ < C * (δ / C) := mul_lt_mul_of_pos_left hk_lt (by positivity)
  rw [mul_div_cancel₀ _ (by positivity : C ≠ 0)] at hlt
  linarith

/-! ### Part 4: Initial Coordinate Inversion (`A_ε⁻¹ (ξ - r_ε)`) for Small `ε` -/

private lemma compactTestProj_congr_ae
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {u v : Space3 → Space3} (huv : u =ᵐ[volume] v) :
    sp.P u = sp.P v := by
  unfold SpectralSplitAt.P CompactTestProjection.apply
  congr 1; ext l
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [huv] with y hy
  rw [hy]

private lemma compactTestProj_add
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {u v : Space3 → Space3} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    sp.P (fun y => u y + v y) = sp.P u + sp.P v := by
  unfold SpectralSplitAt.P CompactTestProjection.apply
  rw [← Finset.sum_add_distrib]
  congr 1; ext l
  rw [← add_smul]
  congr 1
  have h1 : Integrable (fun y : Space3 => inner ℝ (u y) (sp.proj.tests l y)) := by
    have h := integrable_inner_smooth_compact (hu.toLp u) (sp.proj.tests_solenoidal l).1
    exact h.congr (by filter_upwards [hu.coeFn_toLp] with y hy; rw [hy])
  have h2 : Integrable (fun y : Space3 => inner ℝ (v y) (sp.proj.tests l y)) := by
    have h := integrable_inner_smooth_compact (hv.toLp v) (sp.proj.tests_solenoidal l).1
    exact h.congr (by filter_upwards [hv.coeFn_toLp] with y hy; rw [hy])
  simp_rw [inner_add_left]
  exact integral_add h1 h2

private lemma compactTestProj_smul
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (r : ℝ) (u : Space3 → Space3) :
    sp.P (fun y => r • u y) = r • sp.P u := by
  unfold SpectralSplitAt.P CompactTestProjection.apply
  rw [Finset.smul_sum]
  congr 1; ext l
  simp_rw [real_inner_smul_left, integral_const_mul, smul_smul]

private lemma compactTestProj_finset_sum
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {ι : Type*} (s : Finset ι) (u : ι → Space3 → Space3)
    (hu : ∀ k ∈ s, MemLp (u k) 2 volume) :
    sp.P (fun y => ∑ k ∈ s, u k y) = ∑ k ∈ s, sp.P (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold SpectralSplitAt.P CompactTestProjection.apply
    simp
  | insert k s hk ih =>
    have hmem_k : MemLp (u k) 2 volume := hu k (Finset.mem_insert_self k s)
    have hmem_s : MemLp (fun y => ∑ j ∈ s, u j y) 2 volume :=
      MeasureTheory.memLp_finsetSum s fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hfn : (fun y => ∑ j ∈ insert k s, u j y) = fun y => u k y + ∑ j ∈ s, u j y := by
      funext y; exact Finset.sum_insert hk
    rw [hfn, compactTestProj_add sp hmem_k hmem_s, ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hk]

private lemma exists_test_ball_radius
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ l : Fin sp.proj.dim, tsupport (sp.proj.tests l) ⊆ Metric.ball (0 : Space3) R := by
  have hex : ∀ l : Fin sp.proj.dim, ∃ R : ℝ, tsupport (sp.proj.tests l) ⊆ Metric.ball (0 : Space3) R :=
    fun l => (sp.proj.tests_solenoidal l).1.2.isCompact.isBounded.subset_ball 0
  choose Rl hRl using hex
  let R : ℝ := (∑ l : Fin sp.proj.dim, max (Rl l) 0) + 1
  have hsum_nn : 0 ≤ ∑ l : Fin sp.proj.dim, max (Rl l) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨R, by dsimp [R]; linarith, fun l => ?_⟩
  refine Set.Subset.trans (hRl l) (Metric.ball_subset_ball ?_)
  have hle : max (Rl l) 0 ≤ ∑ j : Fin sp.proj.dim, max (Rl j) 0 :=
    Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ l)
  dsimp [R]; linarith [le_max_left (Rl l) 0]

private lemma tail_L2_tendsto_zero (u : L2Field) :
    Filter.Tendsto (fun R : ℝ => ∫ z in (Metric.ball (0 : Space3) R)ᶜ, ‖u z‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hu2 : Integrable (fun z : Space3 => ‖u z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hrew : (fun R : ℝ => ∫ z in (Metric.ball (0 : Space3) R)ᶜ, ‖u z‖ ^ 2) =
      fun R => ∫ z : Space3, (Metric.ball (0 : Space3) R)ᶜ.indicator (fun y => ‖u y‖ ^ 2) z := by
    ext R; exact (integral_indicator measurableSet_ball.compl).symm
  rw [hrew]
  have h0 : (0 : ℝ) = ∫ _ : Space3, (0 : ℝ) := by simp
  rw [h0]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun z => ‖u z‖ ^ 2) ?_ ?_ hu2 ?_
  · exact Filter.Eventually.of_forall fun R =>
      (hu2.aestronglyMeasurable.indicator measurableSet_ball.compl)
  · exact Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ (Metric.ball (0 : Space3) R)ᶜ
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz]
  · filter_upwards with z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ‖z‖] with R hR
    have hmem : z ∈ Metric.ball (0 : Space3) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hR
    simp [Set.indicator_of_notMem (show z ∉ (Metric.ball (0 : Space3) R)ᶜ by simpa using hmem)]

private lemma lyapNorm_P_le_ball
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {R_test : ℝ} (hR_supp : ∀ l : Fin sp.proj.dim, tsupport (sp.proj.tests l) ⊆ Metric.ball (0 : Space3) R_test)
    (u : Space3 → Space3) (hu : MemLp u 2 volume) :
    sp.lyapNorm (sp.P u) ≤
      (∑ l : Fin sp.proj.dim,
        Real.sqrt (∫ y : Space3, ‖sp.proj.tests l y‖ ^ 2) * sp.lyapNorm (sp.proj.basis l)) *
        Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test, ‖u y‖ ^ 2) := by
  unfold SpectralSplitAt.P CompactTestProjection.apply
  have htri : ∀ (s : Finset (Fin sp.proj.dim)) (v : Fin sp.proj.dim → sp.F),
      sp.lyapNorm (∑ l ∈ s, v l) ≤ ∑ l ∈ s, sp.lyapNorm (v l) := by
    intro s v
    classical
    induction s using Finset.induction_on with
    | empty => simp [LyapVec.lyapNorm_zero]
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl]
      exact le_trans (LyapVec.lyapNorm_add_le _ _) (add_le_add le_rfl ih)
  refine le_trans (htri _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [LyapVec.lyapNorm_smul]
  have hcoeff : |∫ y : Space3, inner ℝ (u y) (sp.proj.tests l y)| ≤
      Real.sqrt (∫ y : Space3, ‖sp.proj.tests l y‖ ^ 2) *
        Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test, ‖u y‖ ^ 2) := by
    let u_cut : Space3 → Space3 := (Metric.ball (0 : Space3) R_test).indicator u
    have hu_cut_mem : MemLp u_cut 2 volume :=
      hu.mono (hu.aestronglyMeasurable.indicator measurableSet_ball)
        (Filter.Eventually.of_forall fun y => by
          by_cases hy : y ∈ Metric.ball (0 : Space3) R_test <;> simp [u_cut, hy])
    have h_eq : ∫ y : Space3, inner ℝ (u y) (sp.proj.tests l y) =
        ∫ y : Space3, inner ℝ (u_cut y) (sp.proj.tests l y) := by
      congr 1; ext y
      by_cases hy : y ∈ Metric.ball (0 : Space3) R_test
      · simp [u_cut, Set.indicator_of_mem hy]
      · have hnot : y ∉ tsupport (sp.proj.tests l) := fun hm => hy (hR_supp l hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right, inner_zero_right]
    rw [h_eq]
    have htest_mem : MemLp (sp.proj.tests l) 2 volume :=
      (sp.proj.tests_solenoidal l).1.1.continuous.memLp_of_hasCompactSupport
        (sp.proj.tests_solenoidal l).1.2
    have h1 := norm_integral_inner_le_l2 (hu_cut_mem.toLp u_cut) htest_mem
    have h2 : ∫ y : Space3, inner ℝ (u_cut y) (sp.proj.tests l y) =
        ∫ y : Space3, inner ℝ ((hu_cut_mem.toLp u_cut) y) (sp.proj.tests l y) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_cut_mem.coeFn_toLp] with y hy; rw [hy]
    rw [h2]
    have hn : ‖hu_cut_mem.toLp u_cut‖ = Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test, ‖u y‖ ^ 2) := by
      have hsq : ‖hu_cut_mem.toLp u_cut‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R_test, ‖u y‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral, ← integral_indicator measurableSet_ball]
        refine integral_congr_ae ?_
        filter_upwards [hu_cut_mem.coeFn_toLp] with y hy
        rw [hy]
        by_cases hy' : y ∈ Metric.ball (0 : Space3) R_test
        · simp [u_cut, Set.indicator_of_mem hy']
        · simp [u_cut, Set.indicator_of_notMem hy']
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hn, mul_comm] at h1
    exact h1
  calc |∫ y : Space3, inner ℝ (u y) (sp.proj.tests l y)| * sp.lyapNorm (sp.proj.basis l)
      ≤ (Real.sqrt (∫ y : Space3, ‖sp.proj.tests l y‖ ^ 2) *
          Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test, ‖u y‖ ^ 2)) *
        sp.lyapNorm (sp.proj.basis l) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
    _ = Real.sqrt (∫ y : Space3, ‖sp.proj.tests l y‖ ^ 2) * sp.lyapNorm (sp.proj.basis l) *
          Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test, ‖u y‖ ^ 2) := by ring

set_option maxHeartbeats 400000 in
private lemma exists_initial_inversion
    {c : CIJPProfileData} {a : ℝ} (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (ker : MollifierKernel) {m : ℕ} (cfg : SeparatedCenters m)
    (g : EnergySpace) (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) :
    ∃ T0 : ℝ, 0 < T0 ∧ T0 ≤ (1 / 4 : ℝ) ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ T0 →
        ∃ fOfXi : (Fin m → sp.F) → (Fin m → sp.F),
          Continuous fOfXi ∧
          (∀ ξ : Fin m → sp.F, (∀ k : Fin m, sp.lyapNorm (ξ k) ≤ 1) →
            ∀ k : Fin m, sp.lyapNorm (fOfXi ξ k) ≤ 2) ∧
          (∀ ξ : Fin m → sp.F, ∀ i : Fin m,
            rescaledProjCoord sp (fun _ => w0Map sp ker cfg g hε (fOfXi ξ)) (cfg.centers i) ε = ξ i) := by
  rcases lyapNorm_equiv sp with ⟨c1, c2, hc1, hc2, hlyap_eq⟩
  rcases exists_test_ball_radius sp with ⟨R_test, hR_ge1, hR_supp⟩
  have hR_pos : 0 < R_test := by linarith
  let C_tests : ℝ := ∑ l : Fin sp.proj.dim,
    Real.sqrt (∫ y : Space3, ‖sp.proj.tests l y‖ ^ 2) * sp.lyapNorm (sp.proj.basis l)
  have hC_tests_nn : 0 ≤ C_tests :=
    Finset.sum_nonneg fun l _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hP_ball_le : ∀ (u : Space3 → Space3), MemLp u 2 volume →
      sp.lyapNorm (sp.P u) ≤ C_tests * Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test, ‖u y‖ ^ 2) :=
    fun u hu => lyapNorm_P_le_ball sp hR_supp u hu
  -- Part A: Uniform smallness of background remainder `r_ε(i)` for small `ε`.
  choose Cg hCg using hg
  let Cg_max : ℝ := ∑ i : Fin m, max (Cg i) 0
  have hCg_le : ∀ i : Fin m, Cg i ≤ Cg_max := fun i =>
    le_trans (le_max_left _ _) (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  have hCg_max_nn : 0 ≤ Cg_max := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h_exp_pos : 0 < (1 : ℝ) / 2 - a := by linarith
  -- Choose `T_r ∈ (0, 1/4]` so that `(R_test + 1) * √ε ≤ 1` and `r_ε` has lyapNorm ≤ 1/4.
  let M_r : ℝ := C_tests * Real.sqrt (Cg_max * (R_test + 1) ^ 3) + 1
  have hM_r_pos : 0 < M_r := by positivity
  have hTr_ex : ∃ T_r : ℝ, 0 < T_r ∧ T_r ≤ (1 / 4 : ℝ) ∧
      (R_test + 1) * Real.sqrt T_r ≤ 1 ∧
      M_r * T_r ^ ((1 : ℝ) / 2 - a) ≤ (1 / 4 : ℝ) := by
    have htend : Filter.Tendsto (fun ε : ℝ => M_r * ε ^ ((1 : ℝ) / 2 - a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 := (Real.continuousAt_rpow_const (0 : ℝ) ((1 : ℝ) / 2 - a) (Or.inr h_exp_pos.le)).tendsto
      rw [Real.zero_rpow h_exp_pos.ne'] at h1
      simpa [mul_zero] using (h1.mono_left nhdsWithin_le_nhds).const_mul M_r
    have hev := htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    let T_r := min (min (δ / 2) (1 / 4 : ℝ)) (((R_test + 1) ^ 2)⁻¹)
    have hTr_pos : 0 < T_r := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
    refine ⟨T_r, hTr_pos, le_trans (min_le_left _ _) (min_le_right _ _), ?_, ?_⟩
    · have hle : T_r ≤ ((R_test + 1) ^ 2)⁻¹ := min_le_right _ _
      have hsq : Real.sqrt T_r ≤ (R_test + 1)⁻¹ := by
        calc Real.sqrt T_r ≤ Real.sqrt (((R_test + 1) ^ 2)⁻¹) := Real.sqrt_le_sqrt hle
          _ = (Real.sqrt ((R_test + 1) ^ 2))⁻¹ := Real.sqrt_inv _
          _ = (R_test + 1)⁻¹ := by rw [Real.sqrt_sq (by positivity)]
      calc (R_test + 1) * Real.sqrt T_r ≤ (R_test + 1) * (R_test + 1)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (by positivity)
    · have hdist : dist T_r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hTr_pos]
        exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
      exact (hball hdist hTr_pos).le
  rcases hTr_ex with ⟨T_r, hTr_pos, hTr_le, hTr_rad, hTr_small⟩
  -- Part B: Uniform smallness of off-diagonal interaction `E_ε` for small `ε`.
  let C_coord : ℝ := ∑ r : Fin sp.proj.dim,
    c1⁻¹ * Real.sqrt (∫ y : Space3, ‖sp.proj.tests r y‖ ^ 2)
  have hC_coord_nn : 0 ≤ C_coord :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr hc1.le) (Real.sqrt_nonneg _)
  -- Tail threshold `R_tail` so that `∫_{B_{R_tail}ᶜ} ‖embed(basis r)‖²` is tiny for every `r`.
  let denom : ℝ := (m : ℝ) * (C_tests + 1) * (C_coord + 1) + 1
  have hdenom_pos : 0 < denom := by positivity
  let η_tail : ℝ := (1 / (4 * denom)) ^ 2
  have hη_tail_pos : 0 < η_tail := by positivity
  have hR_tail_each : ∀ r : Fin sp.proj.dim, ∃ R : ℝ, 0 < R ∧
      ∀ R' : ℝ, R ≤ R' → ∫ z in (Metric.ball (0 : Space3) R')ᶜ, ‖(sp.embed (sp.proj.basis r)).1 z‖ ^ 2 ≤ η_tail := by
    intro r
    have htend := tail_L2_tendsto_zero (sp.embed (sp.proj.basis r)).1
    have hev := htend.eventually (Iio_mem_nhds hη_tail_pos)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨R0, hR0⟩
    refine ⟨max R0 1, by positivity, fun R' hR' => (hR0 R' (le_trans (le_max_left _ _) hR')).le⟩
  choose R_tail_r hR_tail_r_pos hR_tail_r using hR_tail_each
  let R_tail : ℝ := (∑ r : Fin sp.proj.dim, R_tail_r r) + 1
  have hR_tail_pos : 0 < R_tail := by
    dsimp [R_tail]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := R_tail_r) (fun r _ => (hR_tail_r_pos r).le)]
  -- Positive pairwise separation lower bound among distinct centers (diagonal capped at 1).
  have hsep_pair : ∀ i k : Fin m, i ≠ k → 0 < ‖cfg.centers i - cfg.centers k‖ := by
    intro i k hne
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => ?_)
    have hdisj := cfg.disjoint_balls i k hne
    have hmem_i : cfg.centers i ∈ Metric.closedBall (cfg.centers i) (cfg.radii i) :=
      Metric.mem_closedBall_self (cfg.radii_pos i).le
    have hmem_k : cfg.centers i ∈ Metric.closedBall (cfg.centers k) (cfg.radii k) := by
      rw [heq]; exact Metric.mem_closedBall_self (cfg.radii_pos k).le
    exact Set.disjoint_left.mp hdisj hmem_i hmem_k
  have hT_off_ex : ∃ T_off : ℝ, 0 < T_off ∧ T_off ≤ (1 / 4 : ℝ) ∧
      ∀ (i k : Fin m), i ≠ k → (R_tail + R_test) * Real.sqrt T_off ≤ ‖cfg.centers i - cfg.centers k‖ := by
    by_cases hm : 0 < m
    · let d_pair : Fin m × Fin m → ℝ := fun p =>
        if h : p.1 = p.2 then 1 else ‖cfg.centers p.1 - cfg.centers p.2‖
      have hd_pos : ∀ p : Fin m × Fin m, 0 < d_pair p := fun p => by
        dsimp [d_pair]; split_ifs with h
        · exact zero_lt_one
        · exact hsep_pair p.1 p.2 h
      have hne_univ : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
        ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
      let d_min := Finset.univ.inf' hne_univ d_pair
      have hd_min_pos : 0 < d_min :=
        (Finset.lt_inf'_iff hne_univ).mpr fun p _ => hd_pos p
      let T_off := min (1 / 4 : ℝ) ((d_min / (R_tail + R_test)) ^ 2)
      refine ⟨T_off, lt_min (by norm_num) (by positivity), min_le_left _ _, fun i k hne => ?_⟩
      have hle : T_off ≤ (d_min / (R_tail + R_test)) ^ 2 := min_le_right _ _
      have hsq : Real.sqrt T_off ≤ d_min / (R_tail + R_test) := by
        calc Real.sqrt T_off ≤ Real.sqrt ((d_min / (R_tail + R_test)) ^ 2) := Real.sqrt_le_sqrt hle
          _ = d_min / (R_tail + R_test) := Real.sqrt_sq (by positivity)
      have hd_le : d_min ≤ ‖cfg.centers i - cfg.centers k‖ := by
        have h1 : d_min ≤ d_pair (i, k) := Finset.inf'_le d_pair (Finset.mem_univ (i, k))
        simpa [d_pair, hne] using h1
      calc (R_tail + R_test) * Real.sqrt T_off
          ≤ (R_tail + R_test) * (d_min / (R_tail + R_test)) := by gcongr
        _ = d_min := mul_div_cancel₀ _ (by positivity)
        _ ≤ ‖cfg.centers i - cfg.centers k‖ := hd_le
    · refine ⟨1 / 4, by norm_num, le_rfl, fun i => ?_⟩
      exact absurd i.isLt (by omega)
  rcases hT_off_ex with ⟨T_off, hT_off_pos, hT_off_le, hT_off_sep⟩
  -- Take `T0 = min T_r T_off`.
  let T0 : ℝ := min T_r T_off
  have hT0_pos : 0 < T0 := lt_min hTr_pos hT_off_pos
  have hT0_le : T0 ≤ 1 / 4 := le_trans (min_le_left _ _) hTr_le
  refine ⟨T0, hT0_pos, hT0_le, fun ε hε hε_le => ?_⟩
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hε_le_Tr : ε ≤ T_r := le_trans hε_le (min_le_left _ _)
  have hε_le_Toff : ε ≤ T_off := le_trans hε_le (min_le_right _ _)
  have hε_le_1 : ε ≤ 1 := by linarith
  -- Define background remainder `r_eps : Fin m → sp.F` and off-diagonal linear map `E_eps`.
  let r_eps : Fin m → sp.F := fun i =>
    sp.P (fun y : Space3 => ε ^ ((1 : ℝ) / 2 - a) • mollify ker ε g.1 (cfg.centers i + Real.sqrt ε • y))
  let E_eps_fun : (Fin m → sp.F) → (Fin m → sp.F) := fun f i =>
    ∑ k : Fin m, if k = i then (0 : sp.F) else
      sp.P (fun y : Space3 => (sp.embed (f k)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k)))
  -- Bound `r_eps i`: `sp.lyapNorm (r_eps i) ≤ 1/4`.
  have hr_eps_bd : ∀ i : Fin m, sp.lyapNorm (r_eps i) ≤ (1 / 4 : ℝ) := by
    intro i
    let u_bg : Space3 → Space3 := fun y =>
      ε ^ ((1 : ℝ) / 2 - a) • mollify ker ε g.1 (cfg.centers i + Real.sqrt ε • y)
    have hu_bg_mem : MemLp u_bg 2 volume := by
      have hm1 : MemLp (fun z : Space3 => mollify ker ε g.1 (cfg.centers i + z)) 2 volume :=
        (mollify_memLp2_and_norm_le ker hε g.1).1.comp_measurePreserving
          (measurePreserving_add_left volume (cfg.centers i))
      exact ((memLp_comp_smul_space3 hse hm1).const_smul (ε ^ ((1 : ℝ) / 2 - a)))
    have h1 := hP_ball_le u_bg hu_bg_mem
    have hball_eq : ∫ y in Metric.ball (0 : Space3) R_test, ‖u_bg y‖ ^ 2 =
        (ε ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Real.sqrt ε) ^ (-(3 : ℝ)) *
          ∫ x in Metric.ball (cfg.centers i) (R_test * Real.sqrt ε), ‖mollify ker ε g.1 x‖ ^ 2 := by
      have hfn : ∀ y : Space3, ‖u_bg y‖ ^ 2 =
          (ε ^ ((1 : ℝ) / 2 - a)) ^ 2 * ‖mollify ker ε g.1 (cfg.centers i + Real.sqrt ε • y)‖ ^ 2 := by
        intro y; dsimp [u_bg]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _), mul_pow]
      simp_rw [hfn, integral_const_mul]
      rw [mul_assoc]
      congr 1
      have hpre : (fun y : Space3 => cfg.centers i + Real.sqrt ε • y) ⁻¹'
          Metric.ball (cfg.centers i) (R_test * Real.sqrt ε) = Metric.ball (0 : Space3) R_test := by
        ext y
        simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
          sub_zero, norm_smul, Real.norm_of_nonneg hse.le]
        rw [mul_comm (Real.sqrt ε) ‖y‖, mul_lt_mul_iff_left₀ hse]
      have hstep1 : ∫ y in Metric.ball (0 : Space3) R_test,
          ‖mollify ker ε g.1 (cfg.centers i + Real.sqrt ε • y)‖ ^ 2 =
          ∫ y : Space3,
            (Metric.ball (cfg.centers i) (R_test * Real.sqrt ε)).indicator
              (fun x => ‖mollify ker ε g.1 x‖ ^ 2) (cfg.centers i + Real.sqrt ε • y) := by
        rw [← integral_indicator measurableSet_ball]
        congr 1; ext y
        by_cases hy : y ∈ Metric.ball (0 : Space3) R_test
        · have hy' : cfg.centers i + Real.sqrt ε • y ∈ Metric.ball (cfg.centers i) (R_test * Real.sqrt ε) := by
            rw [← hpre] at hy; exact hy
          simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        · have hy' : cfg.centers i + Real.sqrt ε • y ∉ Metric.ball (cfg.centers i) (R_test * Real.sqrt ε) := by
            intro hm; exact hy (by rw [← hpre]; exact hm)
          simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
      rw [hstep1,
        space3_smul_integral_eq (Real.sqrt ε) hse
          (fun z => (Metric.ball (cfg.centers i) (R_test * Real.sqrt ε)).indicator
            (fun x => ‖mollify ker ε g.1 x‖ ^ 2) (cfg.centers i + z)),
        smul_eq_mul, integral_add_left_eq_self _ (cfg.centers i),
        integral_indicator measurableSet_ball]
    have hball_le : ∫ x in Metric.ball (cfg.centers i) (R_test * Real.sqrt ε), ‖mollify ker ε g.1 x‖ ^ 2 ≤
        Cg_max * ((R_test + 1) * Real.sqrt ε) ^ 3 := by
      have h1' := mollify_ball_L2_le ker hε g.1 (cfg.centers i) (by positivity : 0 ≤ R_test * Real.sqrt ε)
      let r1 : ℝ := R_test * Real.sqrt ε + ε
      have hr1_pos : 0 < r1 := by positivity
      have hr1_le_scaled : r1 ≤ (R_test + 1) * Real.sqrt ε := by
        have hε_le_sq : ε ≤ Real.sqrt ε := by
          have : ε ^ 2 ≤ ε := by nlinarith
          have := Real.sqrt_le_sqrt this
          rwa [Real.sqrt_sq hε.le] at this
        dsimp [r1]; linarith
      have hr1_le1 : r1 ≤ 1 := le_trans hr1_le_scaled
        (le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε_le_Tr) (by positivity)) hTr_rad)
      have hcg := hCg i r1 hr1_pos hr1_le1
      have h2' : ∫ y in Metric.ball (cfg.centers i) r1, ‖g.1 y‖ ^ 2 ≤ Cg i * r1 ^ 3 := by
        rw [Real.rpow_neg hr1_pos.le] at hcg
        have h3 : r1 ^ (3 : ℝ) = r1 ^ (3 : ℕ) := by norm_cast
        rw [h3] at hcg
        have hpos3 : 0 < r1 ^ 3 := pow_pos hr1_pos 3
        rw [inv_mul_le_iff₀ hpos3] at hcg
        linarith
      have hcg_nn : 0 ≤ Cg i := by
        have hnn : 0 ≤ ∫ y in Metric.ball (cfg.centers i) r1, ‖g.1 y‖ ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        have hpos3 : 0 < r1 ^ 3 := pow_pos hr1_pos 3
        nlinarith
      calc ∫ x in Metric.ball (cfg.centers i) (R_test * Real.sqrt ε), ‖mollify ker ε g.1 x‖ ^ 2
          ≤ ∫ y in Metric.ball (cfg.centers i) r1, ‖g.1 y‖ ^ 2 := h1'
        _ ≤ Cg i * r1 ^ 3 := h2'
        _ ≤ Cg_max * ((R_test + 1) * Real.sqrt ε) ^ 3 :=
            mul_le_mul (hCg_le i) (pow_le_pow_left₀ hr1_pos.le hr1_le_scaled 3) (by positivity) hCg_max_nn
    have hball_comb : ∫ y in Metric.ball (0 : Space3) R_test, ‖u_bg y‖ ^ 2 ≤
        (ε ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Cg_max * (R_test + 1) ^ 3) := by
      rw [hball_eq]
      have hcancel : (Real.sqrt ε) ^ (-(3 : ℝ)) * ((R_test + 1) * Real.sqrt ε) ^ 3 = (R_test + 1) ^ 3 := by
        rw [mul_pow, Real.rpow_neg hse.le]
        have h3 : (Real.sqrt ε) ^ (3 : ℝ) = (Real.sqrt ε) ^ (3 : ℕ) := by norm_cast
        rw [h3]
        have hpos3 : (Real.sqrt ε) ^ 3 ≠ 0 := (pow_pos hse 3).ne'
        field_simp [hpos3]
      calc (ε ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Real.sqrt ε) ^ (-(3 : ℝ)) *
            ∫ x in Metric.ball (cfg.centers i) (R_test * Real.sqrt ε), ‖mollify ker ε g.1 x‖ ^ 2
          ≤ (ε ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Real.sqrt ε) ^ (-(3 : ℝ)) *
              (Cg_max * ((R_test + 1) * Real.sqrt ε) ^ 3) := by gcongr
        _ = (ε ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Cg_max * ((Real.sqrt ε) ^ (-(3 : ℝ)) *
              ((R_test + 1) * Real.sqrt ε) ^ 3)) := by ring
        _ = (ε ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Cg_max * (R_test + 1) ^ 3) := by rw [hcancel]
    have hsqrt_le : Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test, ‖u_bg y‖ ^ 2) ≤
        ε ^ ((1 : ℝ) / 2 - a) * Real.sqrt (Cg_max * (R_test + 1) ^ 3) := by
      calc Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test, ‖u_bg y‖ ^ 2)
          ≤ Real.sqrt ((ε ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Cg_max * (R_test + 1) ^ 3)) :=
            Real.sqrt_le_sqrt hball_comb
        _ = ε ^ ((1 : ℝ) / 2 - a) * Real.sqrt (Cg_max * (R_test + 1) ^ 3) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hε.le _)]
    have hpow_le : ε ^ ((1 : ℝ) / 2 - a) ≤ T_r ^ ((1 : ℝ) / 2 - a) :=
      Real.rpow_le_rpow hε.le hε_le_Tr h_exp_pos.le
    calc sp.lyapNorm (r_eps i)
        ≤ C_tests * (ε ^ ((1 : ℝ) / 2 - a) * Real.sqrt (Cg_max * (R_test + 1) ^ 3)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hsqrt_le hC_tests_nn)
      _ = (C_tests * Real.sqrt (Cg_max * (R_test + 1) ^ 3)) * ε ^ ((1 : ℝ) / 2 - a) := by ring
      _ ≤ M_r * T_r ^ ((1 : ℝ) / 2 - a) := by
          refine mul_le_mul (by dsimp [M_r]; linarith) hpow_le (Real.rpow_nonneg hε.le _) hM_r_pos.le
      _ ≤ 1 / 4 := hTr_small
  -- Linear map `A_L : (Fin m → LyapVec sp) →ₗ[ℝ] (Fin m → LyapVec sp)` for `I + E_eps`.
  have hE_add : ∀ f1 f2 : Fin m → sp.F, E_eps_fun (f1 + f2) = E_eps_fun f1 + E_eps_fun f2 := by
    intro f1 f2; ext i; dsimp [E_eps_fun]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hki
    · simp
    · let shift : Space3 := (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k)
      have hae : (fun y : Space3 => (sp.embed (f1 k + f2 k)).1 (y + shift)) =ᵐ[volume]
          (fun y : Space3 => (sp.embed (f1 k)).1 (y + shift) + (sp.embed (f2 k)).1 (y + shift)) := by
        have hmap : (sp.embed (f1 k + f2 k)).1 = (sp.embed (f1 k)).1 + (sp.embed (f2 k)).1 := by simp
        rw [hmap]
        exact (measurePreserving_add_right volume shift).quasiMeasurePreserving.ae
          (Lp.coeFn_add (sp.embed (f1 k)).1 (sp.embed (f2 k)).1)
      rw [compactTestProj_congr_ae sp hae]
      exact compactTestProj_add sp
        ((Lp.memLp (sp.embed (f1 k)).1).comp_measurePreserving (measurePreserving_add_right volume shift))
        ((Lp.memLp (sp.embed (f2 k)).1).comp_measurePreserving (measurePreserving_add_right volume shift))
  have hE_smul : ∀ (r : ℝ) (f : Fin m → sp.F), E_eps_fun (r • f) = r • E_eps_fun f := by
    intro r f; ext i; dsimp [E_eps_fun]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hki
    · simp
    · let shift : Space3 := (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k)
      have hae : (fun y : Space3 => (sp.embed (r • f k)).1 (y + shift)) =ᵐ[volume]
          (fun y : Space3 => r • (sp.embed (f k)).1 (y + shift)) := by
        have hmap : (sp.embed (r • f k)).1 = r • (sp.embed (f k)).1 := by simp
        rw [hmap]
        exact (measurePreserving_add_right volume shift).quasiMeasurePreserving.ae
          (Lp.coeFn_smul r (sp.embed (f k)).1)
      rw [compactTestProj_congr_ae sp hae, compactTestProj_smul]
  -- Contraction bound `∀ x : Fin m → LyapVec sp, ‖toL (E_eps_fun (fromL x))‖ ≤ (1/4) * ‖x‖`.
  let fromL : (Fin m → LyapVec sp) → (Fin m → sp.F) := fun x k => (x k).val
  let toL : (Fin m → sp.F) → (Fin m → LyapVec sp) := fun f k => ⟨f k⟩
  have hE_bound : ∀ (f : Fin m → sp.F) (M_f : ℝ), 0 ≤ M_f →
      (∀ k : Fin m, sp.lyapNorm (f k) ≤ M_f) →
      ∀ i : Fin m, sp.lyapNorm (E_eps_fun f i) ≤ (1 / 4 : ℝ) * M_f := by
    intro f M_f hMf_nn hMf i
    have htri : ∀ (s : Finset (Fin m)) (v : Fin m → sp.F),
        sp.lyapNorm (∑ k ∈ s, v k) ≤ ∑ k ∈ s, sp.lyapNorm (v k) := by
      intro s v
      classical
      induction s using Finset.induction_on with
      | empty => simp [LyapVec.lyapNorm_zero]
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact le_trans (LyapVec.lyapNorm_add_le _ _) (add_le_add le_rfl ih)
    refine le_trans (htri _ _) ?_
    have hterm_le : ∀ k : Fin m,
        sp.lyapNorm (if k = i then (0 : sp.F) else
          sp.P (fun y : Space3 => (sp.embed (f k)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k)))) ≤
        (1 / (4 * denom)) * C_tests * C_coord * M_f := by
      intro k
      split_ifs with hki
      · rw [LyapVec.lyapNorm_zero]; positivity
      · have hki' : i ≠ k := Ne.symm hki
        let shift : Space3 := (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k)
        -- Expand `f k = ∑ r, α_r • basis r` via `compactTestProj_apply_embed`.
        let α : Fin sp.proj.dim → ℝ := fun r =>
          ∫ z : Space3, inner ℝ ((sp.embed (f k)).1 z) (sp.proj.tests r z)
        have hfk_eq : f k = ∑ r : Fin sp.proj.dim, α r • sp.proj.basis r :=
          (compactTestProj_apply_embed sp.proj (f k)).symm
        have hα_le : ∀ r : Fin sp.proj.dim,
            |α r| ≤ c1⁻¹ * Real.sqrt (∫ z : Space3, ‖sp.proj.tests r z‖ ^ 2) * M_f := by
          intro r
          have htest_mem : MemLp (sp.proj.tests r) 2 volume :=
            (sp.proj.tests_solenoidal r).1.1.continuous.memLp_of_hasCompactSupport
              (sp.proj.tests_solenoidal r).1.2
          have h1 := norm_integral_inner_le_l2 (sp.embed (f k)).1 htest_mem
          have hnorm_fk : ‖(sp.embed (f k)).1‖ ≤ c1⁻¹ * M_f := by
            have hn : ‖(sp.embed (f k)).1‖ = ‖f k‖ := sp.embed.norm_map (f k)
            rw [hn]
            have hle := (hlyap_eq (f k)).1
            have hle2 := hMf k
            rw [inv_mul_eq_div, le_div_iff₀ hc1]
            linarith
          calc |α r| ≤ ‖(sp.embed (f k)).1‖ * Real.sqrt (∫ z : Space3, ‖sp.proj.tests r z‖ ^ 2) := h1
            _ ≤ (c1⁻¹ * M_f) * Real.sqrt (∫ z : Space3, ‖sp.proj.tests r z‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hnorm_fk (Real.sqrt_nonneg _)
            _ = c1⁻¹ * Real.sqrt (∫ z : Space3, ‖sp.proj.tests r z‖ ^ 2) * M_f := by ring
        -- Expand `embed (f k)` as linear combination of `embed (basis r)`.
        have hae_exp : (fun y : Space3 => (sp.embed (f k)).1 (y + shift)) =ᵐ[volume]
            (fun y : Space3 => ∑ r : Fin sp.proj.dim, α r • (sp.embed (sp.proj.basis r)).1 (y + shift)) := by
          have hsum_lp : ∀ (s : Finset (Fin sp.proj.dim)),
              ((sp.embed (∑ r ∈ s, α r • sp.proj.basis r)).1 : Space3 → Space3) =ᵐ[volume]
                fun z => ∑ r ∈ s, α r • (sp.embed (sp.proj.basis r)).1 z := by
            intro s
            induction s using Finset.cons_induction with
            | empty =>
              filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with z hz
              simp
            | cons r s hr ih =>
              rw [Finset.sum_cons, map_add, map_smul]
              have hadd := Lp.coeFn_add (α r • (sp.embed (sp.proj.basis r)).1)
                (sp.embed (∑ j ∈ s, α j • sp.proj.basis j)).1
              have hsm := Lp.coeFn_smul (α r) (sp.embed (sp.proj.basis r)).1
              filter_upwards [hadd, hsm, ih] with z hz1 hz2 hz3
              change ((α r • (sp.embed (sp.proj.basis r)).1) +
                (sp.embed (∑ j ∈ s, α j • sp.proj.basis j)).1) z = _
              rw [hz1, Pi.add_apply, hz2, Pi.smul_apply, hz3, Finset.sum_cons]
          rw [hfk_eq]
          exact (measurePreserving_add_right volume shift).quasiMeasurePreserving.ae
            (hsum_lp Finset.univ)
        rw [compactTestProj_congr_ae sp hae_exp,
          compactTestProj_finset_sum sp Finset.univ
            (fun r y => α r • (sp.embed (sp.proj.basis r)).1 (y + shift)) fun r _ => by
              have hm : MemLp (fun y : Space3 => (sp.embed (sp.proj.basis r)).1 (y + shift)) 2 volume :=
                (Lp.memLp (sp.embed (sp.proj.basis r)).1).comp_measurePreserving
                  (measurePreserving_add_right volume shift)
              exact hm.const_smul (α r)]
        have htri_r : ∀ (s : Finset (Fin sp.proj.dim)) (v : Fin sp.proj.dim → sp.F),
            sp.lyapNorm (∑ r ∈ s, v r) ≤ ∑ r ∈ s, sp.lyapNorm (v r) := by
          intro s v
          classical
          induction s using Finset.induction_on with
          | empty => simp [LyapVec.lyapNorm_zero]
          | insert r s hr ih =>
            rw [Finset.sum_insert hr, Finset.sum_insert hr]
            exact le_trans (LyapVec.lyapNorm_add_le _ _) (add_le_add le_rfl ih)
        refine le_trans (htri_r _ _) ?_
        have hbasis_bd : ∀ r : Fin sp.proj.dim,
            sp.lyapNorm (sp.P (fun y : Space3 => (sp.embed (sp.proj.basis r)).1 (y + shift))) ≤
              C_tests * (1 / (4 * denom)) := by
          intro r
          have hmem_r : MemLp (fun y : Space3 => (sp.embed (sp.proj.basis r)).1 (y + shift)) 2 volume :=
            (Lp.memLp (sp.embed (sp.proj.basis r)).1).comp_measurePreserving
              (measurePreserving_add_right volume shift)
          refine le_trans (hP_ball_le _ hmem_r) (mul_le_mul_of_nonneg_left ?_ hC_tests_nn)
          have hshift_norm : R_tail + R_test ≤ ‖shift‖ := by
            dsimp [shift]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hse.le), le_inv_mul_iff₀ hse, mul_comm]
            exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε_le_Toff) (by positivity))
              (hT_off_sep i k hki')
          have hball_sub : ∫ y in Metric.ball (0 : Space3) R_test,
              ‖(sp.embed (sp.proj.basis r)).1 (y + shift)‖ ^ 2 ≤ η_tail := by
            have hmp := measurePreserving_add_right (volume : Measure Space3) shift
            have hpre : (fun y : Space3 => y + shift) ⁻¹' Metric.ball shift R_test =
                Metric.ball (0 : Space3) R_test := by
              ext y; simp [Metric.mem_ball, dist_eq_norm]
            rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_addRight shift)
              (fun z => ‖(sp.embed (sp.proj.basis r)).1 z‖ ^ 2) (Metric.ball shift R_test)]
            have hu2 : Integrable (fun z : Space3 => ‖(sp.embed (sp.proj.basis r)).1 z‖ ^ 2) :=
              (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
            have hsub_compl : Metric.ball shift R_test ⊆ (Metric.ball (0 : Space3) R_tail)ᶜ := by
              intro z hz hmem
              rw [Metric.mem_ball, dist_eq_norm] at hz hmem
              rw [sub_zero] at hmem
              have hle : ‖shift‖ ≤ ‖z - shift‖ + ‖z‖ := by
                calc ‖shift‖ = ‖z - (z - shift)‖ := by congr 1; abel
                  _ ≤ ‖z‖ + ‖z - shift‖ := norm_sub_le _ _
                  _ = ‖z - shift‖ + ‖z‖ := add_comm _ _
              linarith
            refine le_trans (setIntegral_mono_set hu2.integrableOn
              (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall hsub_compl)) ?_
            have hRr_le : R_tail_r r ≤ R_tail := by
              dsimp [R_tail]
              have h1 := Finset.single_le_sum (f := R_tail_r)
                (fun j _ => (hR_tail_r_pos j).le) (Finset.mem_univ r)
              linarith
            exact hR_tail_r r R_tail hRr_le
          calc Real.sqrt (∫ y in Metric.ball (0 : Space3) R_test,
                ‖(sp.embed (sp.proj.basis r)).1 (y + shift)‖ ^ 2)
              ≤ Real.sqrt η_tail := Real.sqrt_le_sqrt hball_sub
            _ = 1 / (4 * denom) := Real.sqrt_sq (by positivity)
        calc ∑ r : Fin sp.proj.dim, sp.lyapNorm (sp.P (fun y => α r • (sp.embed (sp.proj.basis r)).1 (y + shift)))
            = ∑ r : Fin sp.proj.dim, |α r| *
                sp.lyapNorm (sp.P (fun y => (sp.embed (sp.proj.basis r)).1 (y + shift))) := by
              congr 1; ext r; rw [compactTestProj_smul, LyapVec.lyapNorm_smul]
          _ ≤ ∑ r : Fin sp.proj.dim,
                (c1⁻¹ * Real.sqrt (∫ z : Space3, ‖sp.proj.tests r z‖ ^ 2) * M_f) *
                  (C_tests * (1 / (4 * denom))) := by
              refine Finset.sum_le_sum fun r _ =>
                mul_le_mul (hα_le r) (hbasis_bd r) (Real.sqrt_nonneg _) (by positivity)
          _ = (1 / (4 * denom)) * C_tests * C_coord * M_f := by
              have hrw : ∀ r : Fin sp.proj.dim,
                  c1⁻¹ * Real.sqrt (∫ z : Space3, ‖sp.proj.tests r z‖ ^ 2) * M_f * (C_tests * (1 / (4 * denom))) =
                  (c1⁻¹ * Real.sqrt (∫ z : Space3, ‖sp.proj.tests r z‖ ^ 2)) * (1 / (4 * denom) * C_tests * M_f) :=
                fun _ => by ring
              simp_rw [hrw, ← Finset.sum_mul]
              dsimp [C_coord]; ring
    calc ∑ k : Fin m, sp.lyapNorm (if k = i then (0 : sp.F) else
          sp.P (fun y : Space3 => (sp.embed (f k)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k))))
        ≤ ∑ _k : Fin m, (1 / (4 * denom)) * C_tests * C_coord * M_f :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = ((m : ℝ) * C_tests * C_coord / (4 * denom)) * M_f := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 / 4 : ℝ) * M_f := by
          refine mul_le_mul_of_nonneg_right ?_ hMf_nn
          have hnum : (m : ℝ) * C_tests * C_coord ≤ denom := by
            dsimp [denom]
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
          rw [div_le_iff₀ (by positivity)]
          linarith
  -- Construct invertible linear endomorphism `A_L = id + E_L` on `Fin m → LyapVec sp`.
  let A_L : (Fin m → LyapVec sp) →ₗ[ℝ] (Fin m → LyapVec sp) :=
    { toFun := fun x => x + toL (E_eps_fun (fromL x))
      map_add' := fun x y => by
        ext i; change (x i).val + (y i).val + E_eps_fun (fromL x + fromL y) i =
          ((x i).val + E_eps_fun (fromL x) i) + ((y i).val + E_eps_fun (fromL y) i)
        rw [hE_add, Pi.add_apply]; abel
      map_smul' := fun r x => by
        ext i; change r • (x i).val + E_eps_fun (r • fromL x) i =
          r • ((x i).val + E_eps_fun (fromL x) i)
        rw [hE_smul, Pi.smul_apply, smul_add] }
  have hE_norm_le : ∀ x : Fin m → LyapVec sp, ‖A_L x - x‖ ≤ (1 / 4 : ℝ) * ‖x‖ := by
    intro x
    have hsub : A_L x - x = toL (E_eps_fun (fromL x)) := by simp [A_L]
    rw [hsub, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    exact hE_bound (fromL x) ‖x‖ (norm_nonneg x) (fun k => norm_le_pi_norm x k) i
  have hA_inj : Function.Injective A_L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := hE_norm_le x
    rw [hx, zero_sub, norm_neg] at h1
    exact norm_le_zero_iff.mp (by linarith)
  let A_equiv : (Fin m → LyapVec sp) ≃ₗ[ℝ] (Fin m → LyapVec sp) :=
    LinearEquiv.ofInjectiveEndo A_L hA_inj
  have hA_inv_bound : ∀ y : Fin m → LyapVec sp, ‖A_equiv.symm y‖ ≤ (4 / 3 : ℝ) * ‖y‖ := by
    intro y
    let x := A_equiv.symm y
    have hAx : A_L x = y := A_equiv.apply_symm_apply y
    have h1 : ‖x‖ ≤ ‖A_L x‖ + ‖A_L x - x‖ := by
      calc ‖x‖ = ‖A_L x - (A_L x - x)‖ := by congr 1; abel
        _ ≤ ‖A_L x‖ + ‖A_L x - x‖ := norm_sub_le _ _
    have h2 := hE_norm_le x
    rw [hAx] at h1 h2
    linarith
  let fOfXi : (Fin m → sp.F) → (Fin m → sp.F) :=
    fun ξ => fromL (A_equiv.symm (toL ξ - toL r_eps))
  have hfOfXi_cont : Continuous fOfXi := by
    have hfromL_cont : Continuous fromL :=
      continuous_pi fun k => LyapVec.continuous_val.comp (continuous_apply k)
    have htoL_cont : Continuous toL :=
      continuous_pi fun k => LyapVec.continuous_mk.comp (continuous_apply k)
    have hsymm_cont : Continuous (A_equiv.symm : (Fin m → LyapVec sp) → (Fin m → LyapVec sp)) :=
      A_equiv.symm.toLinearMap.continuous_of_finiteDimensional
    exact hfromL_cont.comp (hsymm_cont.comp (htoL_cont.sub continuous_const))
  refine ⟨fOfXi, hfOfXi_cont, ?_, ?_⟩
  · intro ξ hξ k
    have hξ_norm : ‖toL ξ‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; exact hξ
    have hr_norm : ‖toL r_eps‖ ≤ 1 / 4 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]; exact hr_eps_bd
    have hsub_norm : ‖toL ξ - toL r_eps‖ ≤ 5 / 4 := by
      calc ‖toL ξ - toL r_eps‖ ≤ ‖toL ξ‖ + ‖toL r_eps‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 4 := add_le_add hξ_norm hr_norm
        _ = 5 / 4 := by norm_num
    have hle : sp.lyapNorm (fOfXi ξ k) ≤ ‖A_equiv.symm (toL ξ - toL r_eps)‖ :=
      norm_le_pi_norm (A_equiv.symm (toL ξ - toL r_eps)) k
    have hinv := hA_inv_bound (toL ξ - toL r_eps)
    linarith
  · intro ξ i
    let f := fOfXi ξ
    have hAf : toL f + toL (E_eps_fun f) = toL ξ - toL r_eps := by
      change A_L (A_equiv.symm (toL ξ - toL r_eps)) = toL ξ - toL r_eps
      exact A_equiv.apply_symm_apply _
    have hAfi : f i + E_eps_fun f i = ξ i - r_eps i := by
      have h := congrArg (fun v : Fin m → LyapVec sp => (v i).val) hAf
      exact h
    -- Evaluate `rescaledProjCoord` at `ε`.
    unfold rescaledProjCoord
    have hae_res : (fun y : Space3 =>
        ε ^ ((1 : ℝ) / 2 - a) • (w0Map sp ker cfg g hε f).1 (cfg.centers i + Real.sqrt ε • y)) =ᵐ[volume]
        (fun y : Space3 =>
          ε ^ ((1 : ℝ) / 2 - a) • mollify ker ε g.1 (cfg.centers i + Real.sqrt ε • y) +
          ∑ k : Fin m, (sp.embed (f k)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k))) := by
      filter_upwards [ae_comp_affine_space3 hse.ne' (cfg.centers i) (w0Map_ae sp ker cfg g hε f)] with y hy
      rw [hy, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, ← Real.rpow_add hε]
      have hexp0 : ((1 : ℝ) / 2 - a) + (a - (1 / 2 : ℝ)) = 0 := by ring
      rw [hexp0, Real.rpow_zero, one_smul]
      congr 1
      have harg : (Real.sqrt ε)⁻¹ • (cfg.centers i + Real.sqrt ε • y - cfg.centers k) =
          y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k) := by
        rw [show cfg.centers i + Real.sqrt ε • y - cfg.centers k =
          Real.sqrt ε • y + (cfg.centers i - cfg.centers k) by abel,
          smul_add, smul_smul, inv_mul_cancel₀ hse.ne', one_smul]
      rw [harg]
    rw [compactTestProj_congr_ae sp hae_res]
    have hmem_bg : MemLp (fun y : Space3 =>
        ε ^ ((1 : ℝ) / 2 - a) • mollify ker ε g.1 (cfg.centers i + Real.sqrt ε • y)) 2 volume :=
      (memLp_comp_smul_space3 hse
        ((mollify_memLp2_and_norm_le ker hε g.1).1.comp_measurePreserving
          (measurePreserving_add_left volume (cfg.centers i)))).const_smul (ε ^ ((1 : ℝ) / 2 - a))
    have hmem_k : ∀ k : Fin m, MemLp (fun y : Space3 =>
        (sp.embed (f k)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k))) 2 volume := fun k =>
      (Lp.memLp (sp.embed (f k)).1).comp_measurePreserving (measurePreserving_add_right volume _)
    have hmem_sum : MemLp (fun y : Space3 =>
        ∑ k : Fin m, (sp.embed (f k)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k))) 2 volume :=
      MeasureTheory.memLp_finsetSum (Finset.univ : Finset (Fin m)) fun k _ => hmem_k k
    rw [compactTestProj_add sp hmem_bg hmem_sum,
      compactTestProj_finset_sum sp Finset.univ
        (fun k y => (sp.embed (f k)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k)))
        (fun k _ => hmem_k k)]
    have hsplit : ∑ k : Fin m, sp.P (fun y : Space3 =>
        (sp.embed (f k)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers k))) =
        f i + E_eps_fun f i := by
      dsimp [E_eps_fun]
      have hdiag : sp.P (fun y : Space3 =>
          (sp.embed (f i)).1 (y + (Real.sqrt ε)⁻¹ • (cfg.centers i - cfg.centers i))) = f i := by
        simp only [sub_self, smul_zero, add_zero]
        exact compactTestProj_apply_embed sp.proj (f i)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [Finset.ne_of_mem_erase hk]
    rw [hsplit]
    change r_eps i + (f i + E_eps_fun f i) = ξ i
    rw [hAfi, add_sub_cancel]

/-! ### Part 5: Uniform Initial Centered Energy Bound `C_init` -/

private lemma initial_supCenteredEnergy_bound
    {c : CIJPProfileData} {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) :
    ∃ C_init : ℝ, 0 < C_init ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ (1 / 4 : ℝ) →
        ∀ (f : Fin m → sp.F), (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) →
        ∀ (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3),
          w ε = w0Map sp ker cfg g hε f →
          ∀ i : Fin m, supCenteredEnergy w gradW (cfg.centers i) a ε ε ≤ C_init := by
  rcases lyapNorm_equiv sp with ⟨c1, _, hc1, _, hlyap_eq⟩
  choose Cg hCg using hg
  let Cg_max : ℝ := ∑ i : Fin m, max (Cg i) 0
  have hCg_le : ∀ i : Fin m, Cg i ≤ Cg_max := fun i =>
    le_trans (le_max_left _ _) (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  have hCg_max_nn : 0 ≤ Cg_max := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hd_pos : 0 < (1 : ℝ) / 2 + 2 * a := by linarith [c.lam_bounds.1]
  have hd_lt1 : (1 : ℝ) / 2 + 2 * a < 1 := by linarith
  let C_init : ℝ := 16 * Cg_max + 8 * ‖g‖ ^ 2 + 2 * ((m : ℝ) * (2 / c1)) ^ 2 + 1
  refine ⟨C_init, by positivity, fun ε hε hε_le f hf w gradW hw_init i => ?_⟩
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  -- Bound `centeredEnergy w gradW (cfg.centers i) a ε r ε ≤ C_init` for every `r ≥ √ε`.
  have hE_le : ∀ r : ℝ, Real.sqrt ε ≤ r →
      centeredEnergy w gradW (cfg.centers i) a ε r ε ≤ C_init := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hse hr
    unfold centeredEnergy
    have hIoo : Set.Ioo ε ε = ∅ := Set.Ioo_self ε
    have hIcc : Set.Icc ε ε = {ε} := Set.Icc_self ε
    rw [hIoo, Measure.restrict_empty, integral_zero_measure, add_zero]
    have hset : { val : ℝ | ∃ q ∈ Set.Icc ε ε,
        val = ∫ y in Metric.ball (cfg.centers i) r, ‖(w q).1 y‖ ^ 2 } =
        { ∫ y in Metric.ball (cfg.centers i) r, ‖(w0Map sp ker cfg g hε f).1 y‖ ^ 2 } := by
      ext v; simp [hw_init]
    rw [hset, csSup_singleton]
    -- Split `w0Map = mollifyEnergy + ∑ rescaledMode`.
    let S_modes : EnergySpace := ∑ k : Fin m, rescaledMode a hε (cfg.centers k) (sp.embed (f k))
    have hpt_le : (fun y : Space3 => ‖(w0Map sp ker cfg g hε f).1 y‖ ^ 2) ≤ᵐ[volume]
        (fun y : Space3 => 2 * ‖mollify ker ε g.1 y‖ ^ 2 + 2 * ‖S_modes.1 y‖ ^ 2) := by
      filter_upwards [Lp.coeFn_add (mollifyEnergy ker hε g).1 S_modes.1,
        mollifyEnergy_ae ker hε g] with y hadd hmol
      change ‖((mollifyEnergy ker hε g).1 + S_modes.1) y‖ ^ 2 ≤ _
      rw [hadd, Pi.add_apply, hmol]
      have htri := norm_add_le (mollify ker ε g.1 y) (S_modes.1 y)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖mollify ker ε g.1 y‖ - ‖S_modes.1 y‖)]
    have hm_int : Integrable (fun y : Space3 => ‖mollify ker ε g.1 y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (mollify_continuous ker hε g.1).aestronglyMeasurable).mp
        (mollify_memLp2_and_norm_le ker hε g.1).1
    have hS_int : Integrable (fun y : Space3 => ‖S_modes.1 y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp S_modes.1).aestronglyMeasurable).mp (Lp.memLp S_modes.1)
    have hw0_int : Integrable (fun y : Space3 => ‖(w0Map sp ker cfg g hε f).1 y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
    have hsplit_int : ∫ y in Metric.ball (cfg.centers i) r, ‖(w0Map sp ker cfg g hε f).1 y‖ ^ 2 ≤
        2 * (∫ y in Metric.ball (cfg.centers i) r, ‖mollify ker ε g.1 y‖ ^ 2) +
        2 * (∫ y : Space3, ‖S_modes.1 y‖ ^ 2) := by
      have h1 : ∫ y in Metric.ball (cfg.centers i) r, ‖(w0Map sp ker cfg g hε f).1 y‖ ^ 2 ≤
          ∫ y in Metric.ball (cfg.centers i) r,
            (2 * ‖mollify ker ε g.1 y‖ ^ 2 + 2 * ‖S_modes.1 y‖ ^ 2) :=
        integral_mono_ae hw0_int.integrableOn ((hm_int.const_mul 2).add (hS_int.const_mul 2)).integrableOn
          (ae_restrict_of_ae hpt_le)
      rw [integral_add (hm_int.const_mul 2).integrableOn (hS_int.const_mul 2).integrableOn,
        integral_const_mul, integral_const_mul] at h1
      have h2 : ∫ y in Metric.ball (cfg.centers i) r, ‖S_modes.1 y‖ ^ 2 ≤
          ∫ y : Space3, ‖S_modes.1 y‖ ^ 2 :=
        setIntegral_le_integral hS_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      linarith
    -- Bound modes integral: `r^(-2d) * (2 * ‖S_modes‖²) ≤ 2 * (m * (2/c1))²`.
    have hS_norm_le : ‖S_modes‖ ≤ Real.sqrt (ε ^ ((1 : ℝ) / 2 + 2 * a)) * ((m : ℝ) * (2 / c1)) := by
      calc ‖S_modes‖
          ≤ ∑ k : Fin m, ‖rescaledMode a hε (cfg.centers k) (sp.embed (f k))‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin m, Real.sqrt (ε ^ ((1 : ℝ) / 2 + 2 * a)) * (2 / c1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsq := rescaledMode_norm_sq a hε (cfg.centers k) (sp.embed (f k))
            rw [sp.embed.norm_map] at hsq
            have h1 := congrArg Real.sqrt hsq
            rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Real.rpow_nonneg hε.le _),
              Real.sqrt_sq (norm_nonneg _)] at h1
            rw [h1]
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            have hle := (hlyap_eq (f k)).1
            have hf2 := hf k
            rw [le_div_iff₀ hc1]; linarith
        _ = Real.sqrt (ε ^ ((1 : ℝ) / 2 + 2 * a)) * ((m : ℝ) * (2 / c1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hS_term : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * (2 * ∫ y : Space3, ‖S_modes.1 y‖ ^ 2) ≤
        2 * ((m : ℝ) * (2 / c1)) ^ 2 := by
      rw [← l2_norm_sq_eq_integral]
      have hsq : ‖S_modes‖ ^ 2 ≤ ε ^ ((1 : ℝ) / 2 + 2 * a) * ((m : ℝ) * (2 / c1)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hS_norm_le 2
        rwa [mul_pow, Real.sq_sqrt (Real.rpow_nonneg hε.le _)] at h1
      have hr_pow : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * ε ^ ((1 : ℝ) / 2 + 2 * a) ≤ 1 := by
        have hε_eq : ε ^ ((1 : ℝ) / 2 + 2 * a) = (Real.sqrt ε) ^ (2 * ((1 : ℝ) / 2 + 2 * a)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
        rw [hε_eq, Real.rpow_neg hr_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr_pos _), mul_one]
        exact Real.rpow_le_rpow hse.le hr (by linarith)
      calc r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * (2 * ‖S_modes‖ ^ 2)
          ≤ r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) *
              (2 * (ε ^ ((1 : ℝ) / 2 + 2 * a) * ((m : ℝ) * (2 / c1)) ^ 2)) := by
            gcongr
        _ = (r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * ε ^ ((1 : ℝ) / 2 + 2 * a)) *
              (2 * ((m : ℝ) * (2 / c1)) ^ 2) := by ring
        _ ≤ 1 * (2 * ((m : ℝ) * (2 / c1)) ^ 2) := by
            exact mul_le_mul_of_nonneg_right hr_pow (by positivity)
        _ = 2 * ((m : ℝ) * (2 / c1)) ^ 2 := one_mul _
    -- Bound mollified background integral: case `r ≤ 1/2` vs `1/2 < r`.
    have hbg_term : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) *
        (2 * ∫ y in Metric.ball (cfg.centers i) r, ‖mollify ker ε g.1 y‖ ^ 2) ≤
        16 * Cg_max + 8 * ‖g‖ ^ 2 := by
      by_cases hr_half : r ≤ (1 / 2 : ℝ)
      · have hε_le_r : ε ≤ r := by
          have h1 : ε ≤ Real.sqrt ε := by
            have : ε ^ 2 ≤ ε := by nlinarith
            have h2 := Real.sqrt_le_sqrt this
            rwa [Real.sqrt_sq hε.le] at h2
          linarith
        have hr_eps_le1 : r + ε ≤ 1 := by linarith
        have hr_eps_pos : 0 < r + ε := by linarith
        have h1 := mollify_ball_L2_le ker hε g.1 (cfg.centers i) hr_pos.le
        have hcg := hCg i (r + ε) hr_eps_pos hr_eps_le1
        rw [Real.rpow_neg hr_eps_pos.le] at hcg
        have h3 : (r + ε) ^ (3 : ℝ) = (r + ε) ^ (3 : ℕ) := by norm_cast
        rw [h3, inv_mul_le_iff₀ (pow_pos hr_eps_pos 3)] at hcg
        have h2 : ∫ y in Metric.ball (cfg.centers i) r, ‖mollify ker ε g.1 y‖ ^ 2 ≤
            8 * Cg_max * r ^ 3 := by
          have hnn : 0 ≤ Cg i := by
            have h0 : 0 ≤ ∫ y in Metric.ball (cfg.centers i) (r + ε), ‖g.1 y‖ ^ 2 :=
              integral_nonneg fun _ => sq_nonneg _
            nlinarith [pow_pos hr_eps_pos 3]
          calc ∫ y in Metric.ball (cfg.centers i) r, ‖mollify ker ε g.1 y‖ ^ 2
              ≤ ∫ y in Metric.ball (cfg.centers i) (r + ε), ‖g.1 y‖ ^ 2 := h1
            _ ≤ Cg i * (r + ε) ^ 3 := by linarith
            _ ≤ Cg_max * (2 * r) ^ 3 :=
                mul_le_mul (hCg_le i) (pow_le_pow_left₀ hr_eps_pos.le (by linarith) 3)
                  (by positivity) hCg_max_nn
            _ = 8 * Cg_max * r ^ 3 := by ring
        have hpow_le1 : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * r ^ 3 ≤ 1 := by
          rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr_pos]
          exact Real.rpow_le_one hr_pos.le (by linarith) (by norm_num; linarith)
        calc r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) *
              (2 * ∫ y in Metric.ball (cfg.centers i) r, ‖mollify ker ε g.1 y‖ ^ 2)
            ≤ r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * (2 * (8 * Cg_max * r ^ 3)) := by gcongr
          _ = 16 * Cg_max * (r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * r ^ 3) := by ring
          _ ≤ 16 * Cg_max * 1 := by gcongr
          _ ≤ 16 * Cg_max + 8 * ‖g‖ ^ 2 := by nlinarith [sq_nonneg ‖g‖]
      · push Not at hr_half
        have h1 : ∫ y in Metric.ball (cfg.centers i) r, ‖mollify ker ε g.1 y‖ ^ 2 ≤ ‖g‖ ^ 2 :=
          le_trans (setIntegral_le_integral hm_int (Filter.Eventually.of_forall fun _ => sq_nonneg _))
            (mollify_memLp2_and_norm_le ker hε g.1).2
        have hpow_le4 : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤ 4 := by
          have hstep1 : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤
              ((1 / 2 : ℝ)) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
            rw [Real.rpow_neg hr_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hr_half.le (by linarith))
          have hstep2 : ((1 / 2 : ℝ)) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) =
              (2 : ℝ) ^ (2 * ((1 : ℝ) / 2 + 2 * a)) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          have hstep3 : (2 : ℝ) ^ (2 * ((1 : ℝ) / 2 + 2 * a)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hstep4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
          linarith
        calc r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) *
              (2 * ∫ y in Metric.ball (cfg.centers i) r, ‖mollify ker ε g.1 y‖ ^ 2)
            ≤ 4 * (2 * ‖g‖ ^ 2) :=
              mul_le_mul hpow_le4 (by linarith) (by positivity) (by norm_num)
          _ ≤ 16 * Cg_max + 8 * ‖g‖ ^ 2 := by linarith
    have hcomb := mul_le_mul_of_nonneg_left hsplit_int
      (Real.rpow_nonneg hr_pos.le (-(2 * ((1 : ℝ) / 2 + 2 * a))))
    rw [mul_add (r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))))] at hcomb
    have hg_norm_eq : ‖(g : EnergySpace)‖ = ‖g.1‖ := rfl
    dsimp [C_init]
    rw [hg_norm_eq] at hbg_term
    linarith
  unfold supCenteredEnergy
  refine csSup_le ⟨centeredEnergy w gradW (cfg.centers i) a ε (Real.sqrt ε) ε, Real.sqrt ε, le_rfl, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hE_le r hr

/-! ### Part 6: Outward Derivative Cutoff `T_out` from `hL41b` -/

private lemma lyapInner_continuous {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) :
    Continuous (fun p : sp.F × sp.F => sp.lyapInner p.1 p.2) := by
  rcases lyapNorm_equiv sp with ⟨_, c2, _, hc2, hlyap_eq⟩
  have hbilin_sub : ∀ x1 x2 y1 y2 : sp.F,
      sp.lyapInner x1 y1 - sp.lyapInner x2 y2 =
        sp.lyapInner (x1 - x2) y1 + sp.lyapInner x2 (y1 - y2) := by
    intro x1 x2 y1 y2
    unfold SpectralSplitAt.lyapInner
    rw [← integral_sub (integrableOn_lyap_integrand_pub sp x1 y1)
      (integrableOn_lyap_integrand_pub sp x2 y2),
      ← integral_add (integrableOn_lyap_integrand_pub sp (x1 - x2) y1)
      (integrableOn_lyap_integrand_pub sp x2 (y1 - y2))]
    congr 1; ext r
    rw [map_sub, map_sub, inner_sub_left, inner_sub_right]
    ring
  refine Metric.continuous_iff.mpr fun p δ hδ => ?_
  let K : ℝ := c2 ^ 2 * (‖p.1‖ + ‖p.2‖ + 2)
  have hK_pos : 0 < K := by positivity
  let η : ℝ := min 1 (δ / (2 * K))
  refine ⟨η, lt_min zero_lt_one (by positivity), fun q hq => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  rw [Real.dist_eq, hbilin_sub]
  have h1 : |sp.lyapInner (q.1 - p.1) q.2| ≤ c2 ^ 2 * ‖q.1 - p.1‖ * ‖q.2‖ := by
    calc |sp.lyapInner (q.1 - p.1) q.2|
        ≤ sp.lyapNorm (q.1 - p.1) * sp.lyapNorm q.2 := abs_lyapInner_le sp _ _
      _ ≤ (c2 * ‖q.1 - p.1‖) * (c2 * ‖q.2‖) :=
          mul_le_mul (hlyap_eq _).2 (hlyap_eq _).2 (Real.sqrt_nonneg _) (by positivity)
      _ = c2 ^ 2 * ‖q.1 - p.1‖ * ‖q.2‖ := by ring
  have h2 : |sp.lyapInner p.1 (q.2 - p.2)| ≤ c2 ^ 2 * ‖p.1‖ * ‖q.2 - p.2‖ := by
    calc |sp.lyapInner p.1 (q.2 - p.2)|
        ≤ sp.lyapNorm p.1 * sp.lyapNorm (q.2 - p.2) := abs_lyapInner_le sp _ _
      _ ≤ (c2 * ‖p.1‖) * (c2 * ‖q.2 - p.2‖) :=
          mul_le_mul (hlyap_eq _).2 (hlyap_eq _).2 (Real.sqrt_nonneg _) (by positivity)
      _ = c2 ^ 2 * ‖p.1‖ * ‖q.2 - p.2‖ := by ring
  have hq1_norm : ‖q.1 - p.1‖ < η := by rw [← dist_eq_norm]; exact hq.1
  have hq2_norm : ‖q.2 - p.2‖ < η := by rw [← dist_eq_norm]; exact hq.2
  have hq2_le : ‖q.2‖ ≤ ‖p.2‖ + 1 := by
    have hlt : ‖q.2 - p.2‖ < 1 := lt_of_lt_of_le hq2_norm (min_le_left _ _)
    calc ‖q.2‖ = ‖(q.2 - p.2) + p.2‖ := by congr 1; abel
      _ ≤ ‖q.2 - p.2‖ + ‖p.2‖ := norm_add_le _ _
      _ ≤ ‖p.2‖ + 1 := by linarith
  have hq1_lt : ‖q.1 - p.1‖ < δ / (2 * K) := lt_of_lt_of_le hq1_norm (min_le_right _ _)
  have hq2_lt : ‖q.2 - p.2‖ < δ / (2 * K) := lt_of_lt_of_le hq2_norm (min_le_right _ _)
  calc |sp.lyapInner (q.1 - p.1) q.2 + sp.lyapInner p.1 (q.2 - p.2)|
      ≤ |sp.lyapInner (q.1 - p.1) q.2| + |sp.lyapInner p.1 (q.2 - p.2)| := abs_add_le _ _
    _ ≤ c2 ^ 2 * ‖q.1 - p.1‖ * ‖q.2‖ + c2 ^ 2 * ‖p.1‖ * ‖q.2 - p.2‖ := add_le_add h1 h2
    _ ≤ c2 ^ 2 * ‖q.1 - p.1‖ * (‖p.2‖ + 1) + c2 ^ 2 * ‖p.1‖ * ‖q.2 - p.2‖ := by
        gcongr
    _ < c2 ^ 2 * (δ / (2 * K)) * (‖p.2‖ + 1) + c2 ^ 2 * (‖p.1‖ + 1) * (δ / (2 * K)) := by
        have ht1 : c2 ^ 2 * ‖q.1 - p.1‖ * (‖p.2‖ + 1) < c2 ^ 2 * (δ / (2 * K)) * (‖p.2‖ + 1) := by
          have : 0 < c2 ^ 2 * (‖p.2‖ + 1) := by positivity
          nlinarith
        have ht2 : c2 ^ 2 * ‖p.1‖ * ‖q.2 - p.2‖ ≤ c2 ^ 2 * (‖p.1‖ + 1) * (δ / (2 * K)) := by
          have h1' : ‖p.1‖ ≤ ‖p.1‖ + 1 := by linarith
          have h2' : ‖q.2 - p.2‖ ≤ δ / (2 * K) := hq2_lt.le
          have h3' := mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
          nlinarith [sq_nonneg c2]
        linarith
    _ = K * (δ / (2 * K)) := by dsimp [K]; ring
    _ = δ / 2 := by field_simp [hK_pos.ne']
    _ < δ := by linarith

private lemma lyapInner_smul_right {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (r : ℝ) (f g : sp.F) :
    sp.lyapInner f (r • g) = r * sp.lyapInner f g := by
  unfold SpectralSplitAt.lyapInner
  simp_rw [map_smul, real_inner_smul_right, integral_const_mul]

private lemma exists_outward_time
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    {M : ℝ} (hM : 0 < M)
    (hL41b :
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
                Filter.atTop (nhds (sp.A v))) :
    ∃ T_out : ℝ, 0 < T_out ∧ T_out < 1 ∧
      ∀ (i : Fin m) (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ) (f : Fin m → sp.F)
        (w0 : EnergySpace) (w : ℝ → EnergySpace)
        (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        0 < ε → ε ≤ t → t ≤ T_out → 0 < h → h ≤ Real.sqrt ε →
        (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) →
        ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
          mollify ker ε g.1 x +
            ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) →
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
          w0 ε h w gradW p →
        (∀ k : Fin m, ∀ q ∈ Set.Icc ε t,
          supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2 ∧
          sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) q) ≤ 1) →
        sp.lyapNorm (rescaledProjCoord sp w (cfg.centers i) t) = 1 →
        ∃ d : sp.F,
          HasDerivWithinAt (fun q => rescaledProjCoord sp w (cfg.centers i) q) d (Set.Icc ε 1) t ∧
          0 < sp.lyapInner (rescaledProjCoord sp w (cfg.centers i) t) d := by
  -- Prove for each fixed `i : Fin m` first, then take finite minimum.
  have h_each : ∀ i : Fin m, ∃ T_i : ℝ, 0 < T_i ∧ T_i < 1 ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ) (f : Fin m → sp.F)
        (w0 : EnergySpace) (w : ℝ → EnergySpace)
        (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        0 < ε → ε ≤ t → t ≤ T_i → 0 < h → h ≤ Real.sqrt ε →
        (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) →
        ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
          mollify ker ε g.1 x +
            ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) →
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
          w0 ε h w gradW p →
        (∀ k : Fin m, ∀ q ∈ Set.Icc ε t,
          supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2 ∧
          sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) q) ≤ 1) →
        sp.lyapNorm (rescaledProjCoord sp w (cfg.centers i) t) = 1 →
        ∃ d : sp.F,
          HasDerivWithinAt (fun q => rescaledProjCoord sp w (cfg.centers i) q) d (Set.Icc ε 1) t ∧
          0 < sp.lyapInner (rescaledProjCoord sp w (cfg.centers i) t) d := by
    intro i
    by_contra hno
    push Not at hno
    have hex_j : ∀ j : ℕ, ∃ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ) (f : Fin m → sp.F)
        (w0 : EnergySpace) (w : ℝ → EnergySpace)
        (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        0 < ε ∧ ε ≤ t ∧ t ≤ 1 / ((j : ℝ) + 2) ∧ 0 < h ∧ h ≤ Real.sqrt ε ∧
        (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) ∧
        ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
          mollify ker ε g.1 x +
            ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) ∧
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
          w0 ε h w gradW p ∧
        (∀ k : Fin m, ∀ q ∈ Set.Icc ε t,
          supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2 ∧
          sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) q) ≤ 1) ∧
        sp.lyapNorm (rescaledProjCoord sp w (cfg.centers i) t) = 1 ∧
        (∀ d : sp.F,
          HasDerivWithinAt (fun q => rescaledProjCoord sp w (cfg.centers i) q) d (Set.Icc ε 1) t →
          sp.lyapInner (rescaledProjCoord sp w (cfg.centers i) t) d ≤ 0) := by
      intro j
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
      have hlt1 : 1 / ((j : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
      rcases hno (1 / ((j : ℝ) + 2)) hpos hlt1 with
        ⟨b, ε, h, t, f, w0, w, gradW, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨b, ε, h, t, f, w0, w, gradW, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    choose b ε h t f w0 w gradW p hprop using hex_j
    have ht_tend : Filter.Tendsto t Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) ?_
        (Filter.Eventually.of_forall fun j => le_trans (hprop j).1.le (hprop j).2.1)
        (Filter.Eventually.of_forall fun j => (hprop j).2.2.1)
      have h1 : Filter.Tendsto (fun j : ℕ => (j : ℝ) + 2) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    rcases hL41b M hM b ε h t f w0 w gradW p i
      (fun j => ⟨(hprop j).1, (hprop j).2.1, le_trans (hprop j).2.2.1
        (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]),
        (hprop j).2.2.2.1, (hprop j).2.2.2.2.1⟩)
      ht_tend
      (fun j => (hprop j).2.2.2.2.2.1)
      (fun j => (hprop j).2.2.2.2.2.2.1)
      (fun j => (hprop j).2.2.2.2.2.2.2.1)
      (fun j => (hprop j).2.2.2.2.2.2.2.2.1) with
      ⟨φ, _, v, d_seq, hderiv, hv_tend, hd_tend⟩
    -- `sp.lyapNorm v = 1`, hence `v ≠ 0`, hence `sp.lyapInner v (sp.A v) > 0`.
    have hlyap_cont : Continuous (fun x : sp.F => sp.lyapNorm x) :=
      continuous_norm.comp LyapVec.continuous_mk
    have hv_norm1 : sp.lyapNorm v = 1 := by
      have h1 : Filter.Tendsto (fun j => sp.lyapNorm (rescaledProjCoord sp (w (φ j)) (cfg.centers i) (t (φ j))))
          Filter.atTop (nhds (sp.lyapNorm v)) := (hlyap_cont.tendsto v).comp hv_tend
      have h2 : (fun j => sp.lyapNorm (rescaledProjCoord sp (w (φ j)) (cfg.centers i) (t (φ j)))) =
          fun _ => (1 : ℝ) := by
        ext j; exact (hprop (φ j)).2.2.2.2.2.2.2.2.2.1
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hv_ne0 : v ≠ 0 := by
      intro h0; rw [h0, LyapVec.lyapNorm_zero] at hv_norm1; norm_num at hv_norm1
    have hinner_pos : 0 < sp.lyapInner v (sp.A v) := by
      have hid := lyapInner_self_A sp v
      have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne0)
      linarith
    have hinner_tend : Filter.Tendsto
        (fun j => sp.lyapInner (rescaledProjCoord sp (w (φ j)) (cfg.centers i) (t (φ j)))
          (t (φ j) • d_seq j))
        Filter.atTop (nhds (sp.lyapInner v (sp.A v))) :=
      ((lyapInner_continuous sp).tendsto (v, sp.A v)).comp (hv_tend.prodMk_nhds hd_tend)
    rcases Filter.eventually_atTop.mp (hinner_tend.eventually (Ioi_mem_nhds hinner_pos)) with ⟨N, hN⟩
    have hpos_N := hN N le_rfl
    rw [lyapInner_smul_right] at hpos_N
    have ht_pos : 0 < t (φ N) := lt_of_lt_of_le (hprop (φ N)).1 (hprop (φ N)).2.1
    have hd_pos : 0 < sp.lyapInner (rescaledProjCoord sp (w (φ N)) (cfg.centers i) (t (φ N))) (d_seq N) :=
      pos_of_mul_pos_right hpos_N ht_pos.le
    have hle0 := (hprop (φ N)).2.2.2.2.2.2.2.2.2.2 (d_seq N) (hderiv N)
    linarith
  by_cases hm : 0 < m
  · choose Ti hTi_pos hTi_lt1 hTi using h_each
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let T_out := Finset.univ.inf' hne Ti
    have hTout_pos : 0 < T_out := (Finset.lt_inf'_iff hne).mpr fun i _ => hTi_pos i
    have hTout_lt1 : T_out < 1 := lt_of_le_of_lt (Finset.inf'_le Ti (Finset.mem_univ ⟨0, hm⟩)) (hTi_lt1 ⟨0, hm⟩)
    refine ⟨T_out, hTout_pos, hTout_lt1, fun i b ε h t f w0 w gradW p h1 h2 h3 =>
      hTi i b ε h t f w0 w gradW p h1 h2 (le_trans h3 (Finset.inf'_le Ti (Finset.mem_univ i)))⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, fun i => absurd i.isLt (by omega)⟩

/-! ### Part 7: Regularity & `L²` Bounds of `multiApproxProfile` and `multiDefectTensor` on `[ε, 1] × ℝ³` -/

private lemma cutoffPotential_contDiff (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < ρ / 2
  · have hopen : IsOpen (Metric.ball (0 : Space3) (ρ / 2)) := Metric.isOpen_ball
    have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 x] (fun _ => (0 : Space3)) := by
      filter_upwards [hopen.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)]
        with y hy
      have hy_le : ‖ρ⁻¹ • y‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ]
        have hlt : ‖y‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        linarith
      simp [SmoothRadialCutoff.dilate, θ.zero_inner _ hy_le]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; exact hx (by positivity)
    have hθ : ContDiffAt ℝ ∞ (θ.dilate ρ) x :=
      (θ.smooth.comp ((ρ⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff)).contDiffAt
    have hcr : ContDiffOn ℝ ∞ (fun y => cross3 (c.U0 y) y) ({(0 : Space3)}ᶜ) :=
      cross3_contDiffOn c.U0_smooth_off_zero contDiffOn_id
    exact hθ.smul (hcr.contDiffAt (isOpen_compl_singleton.mem_nhds hx0))

private lemma cutoffTail_smooth (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate ρ)) :=
  curlVec_contDiff (cutoffPotential_contDiff c θ hρ)

private lemma cutoffTail_eq_U0_outer (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Space3} (hx : ρ < ‖x‖) :
    cutoffTail c.U0 (θ.dilate ρ) x = c.U0 x := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
  have hopen : IsOpen {y : Space3 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 x]
      (fun y => cross3 (c.U0 y) y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy_ge : 1 ≤ ‖ρ⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), le_inv_mul_iff₀ hρ]
      linarith
    simp [SmoothRadialCutoff.dilate, θ.one_outer _ hy_ge]
  have hpart : ∀ (k j : Fin 3),
      partialDerivScalar k (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) x =
        partialDerivScalar k (fun y => cross3 (c.U0 y) y j) x := by
    intro k j
    have heqj : (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) =ᶠ[𝓝 x]
        (fun y => cross3 (c.U0 y) y j) := by
      filter_upwards [heq] with y hy
      have h := congrArg (fun v : Space3 => v j) hy
      simpa [PiLp.smul_apply, smul_eq_mul] using h
    unfold partialDerivScalar; rw [heqj.fderiv_eq]
  have hcurl_eq : cutoffTail c.U0 (θ.dilate ρ) x = curlVec (fun y => cross3 (c.U0 y) y) x := by
    ext i; fin_cases i <;> simp [cutoffTail, curlVec, hpart]
  rw [hcurl_eq]
  exact sec2_curl_cross_eq_self_proof c.U0 c.U0_smooth_off_zero c.U0_div_free_off_zero
    c.U0_homog_neg_one x hx0

private lemma U0_grad_bound (c : CIJPProfileData) :
    ∃ C_grad : ℝ, 0 < C_grad ∧ ∀ (k i : Fin 3) (x : Space3), x ≠ 0 →
      |partialDerivScalar k (fun y => c.U0 y i) x| ≤ C_grad * (‖x‖ ^ 2)⁻¹ := by
  have hcont_fd : ContinuousOn (fderiv ℝ c.U0) (Metric.sphere (0 : Space3) 1) := by
    have hsub : Metric.sphere (0 : Space3) 1 ⊆ ({(0 : Space3)}ᶜ : Set Space3) := by
      intro x hx h0; rw [h0, Metric.mem_sphere, dist_self] at hx; norm_num at hx
    have hcont_compl : ContinuousOn (fderiv ℝ c.U0) ({(0 : Space3)}ᶜ) := fun x hx =>
      ((c.U0_smooth_off_zero.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).fderiv_right
        (m := ∞) (by simp)).continuousAt.continuousWithinAt
    exact hcont_compl.mono hsub
  rcases (isCompact_sphere (0 : Space3) 1).exists_bound_of_continuousOn hcont_fd with ⟨M, hM⟩
  refine ⟨max M 0 + 1, by positivity, fun k i x hx => ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
  have hu_mem : u ∈ Metric.sphere (0 : Space3) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hfd_scale : fderiv ℝ c.U0 x = (‖x‖ ^ 2)⁻¹ • fderiv ℝ c.U0 u := by
    have heq : c.U0 =ᶠ[𝓝 x] fun y => ‖x‖⁻¹ • c.U0 (‖x‖⁻¹ • y) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      have h1 := c.U0_homog_neg_one ‖x‖⁻¹ (inv_pos.mpr hnx) y hy
      rw [h1, inv_inv, smul_smul, inv_mul_cancel₀ hnx.ne', one_smul]
    rw [heq.fderiv_eq]
    have hd_U0 : DifferentiableAt ℝ c.U0 u :=
      (c.U0_smooth_off_zero.contDiffAt (isOpen_compl_singleton.mem_nhds hu0)).differentiableAt (by simp)
    have hlin : HasFDerivAt (fun y : Space3 => ‖x‖⁻¹ • y)
        (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
    have hcomp := ((hd_U0.hasFDerivAt.comp x hlin).const_smul ‖x‖⁻¹).fderiv
    change fderiv ℝ (‖x‖⁻¹ • (c.U0 ∘ fun y : Space3 => ‖x‖⁻¹ • y)) x = _
    rw [hcomp]
    apply ContinuousLinearMap.ext; intro v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
    congr 1; rw [← inv_pow]; ring
  have hcoord : partialDerivScalar k (fun y => c.U0 y i) x = (fderiv ℝ c.U0 x (basis3 k)) i := by
    unfold partialDerivScalar
    have hd : DifferentiableAt ℝ c.U0 x :=
      (c.U0_smooth_off_zero.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
    have hcomp := ((EuclideanSpace.proj i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    change (fderiv ℝ ((EuclideanSpace.proj i) ∘ c.U0) x) (basis3 k) = _
    rw [hcomp]; rfl
  rw [hcoord, hfd_scale]
  have hbi : ‖basis3 k‖ = 1 := by
    dsimp [basis3]; rw [PiLp.norm_eq_of_L2]; simp [EuclideanSpace.single]
  calc |(((‖x‖ ^ 2)⁻¹ • fderiv ℝ c.U0 u) (basis3 k)) i|
      ≤ ‖((‖x‖ ^ 2)⁻¹ • fderiv ℝ c.U0 u) (basis3 k)‖ := by
        have h := PiLp.norm_apply_le (((‖x‖ ^ 2)⁻¹ • fderiv ℝ c.U0 u) (basis3 k)) i
        rwa [Real.norm_eq_abs] at h
    _ = (‖x‖ ^ 2)⁻¹ * ‖fderiv ℝ c.U0 u (basis3 k)‖ := by
        rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (‖x‖ ^ 2)⁻¹ * (‖fderiv ℝ c.U0 u‖ * ‖basis3 k‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖x‖ ^ 2)⁻¹ * ((max M 0 + 1) * 1) := by
        rw [hbi]; have hle := hM u hu_mem; gcongr; linarith [le_max_left M 0]
    _ = (max M 0 + 1) * (‖x‖ ^ 2)⁻¹ := by ring

private lemma approxProfile_decay_on_Icc (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (_hε1 : ε ≤ 1) {b : ℝ} (hb : |b| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc ε 1, ∀ y : Space3,
      ‖approxProfile c (θ.dilate ρ) b t y‖ ≤ C / (1 + ‖y‖) := by
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  rcases c.Phi_decay with ⟨CPhi_dec, hCPhi_dec, hPhi_dec⟩
  rcases c.U0_bound with ⟨C0, hC0, hU0_bd⟩
  rcases (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn
    c.Phi_smooth.continuous.continuousOn with ⟨MPhi0, hMPhi0⟩
  let CPhi : ℝ := 2 * (max (max MPhi0 0) CPhi_dec + 1)
  have hCPhi_pos : 0 < CPhi := by positivity
  have hPhi_all : ∀ z : Space3, ‖c.Phi z‖ ≤ CPhi / (1 + ‖z‖) := by
    intro z
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖z‖)]
    by_cases hz : ‖z‖ ≤ 1
    · have h1 := hMPhi0 z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      have h2 : ‖c.Phi z‖ ≤ max (max MPhi0 0) CPhi_dec + 1 := by
        linarith [le_max_left MPhi0 0, le_max_left (max MPhi0 0) CPhi_dec]
      have h3 : 1 + ‖z‖ ≤ 2 := by linarith
      have := mul_le_mul h2 h3 (by positivity) (by positivity)
      dsimp [CPhi]; linarith
    · push Not at hz
      have h1 := hPhi_dec z hz.le
      have hpow : ‖z‖ ^ (-(4 : ℝ)) ≤ ‖z‖ ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hz.le (by norm_num)
      have hinv : ‖z‖ ^ (-(1 : ℝ)) = ‖z‖⁻¹ := Real.rpow_neg_one ‖z‖
      have hle : ‖c.Phi z‖ ≤ CPhi_dec * ‖z‖⁻¹ := by
        calc ‖c.Phi z‖ ≤ CPhi_dec * ‖z‖ ^ (-(4 : ℝ)) := h1
          _ ≤ CPhi_dec * ‖z‖ ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hpow hCPhi_dec.le
          _ = CPhi_dec * ‖z‖⁻¹ := by rw [hinv]
      have hden : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
      have hnz : 0 < ‖z‖ := by linarith
      calc ‖c.Phi z‖ * (1 + ‖z‖)
          ≤ (CPhi_dec * ‖z‖⁻¹) * (2 * ‖z‖) :=
            mul_le_mul hle hden (by positivity) (by positivity)
        _ = 2 * CPhi_dec := by field_simp [hnz.ne']
        _ ≤ CPhi := by dsimp [CPhi]; linarith [le_max_right (max MPhi0 0) CPhi_dec]
  let W := cutoffTail c.U0 (θ.dilate ρ)
  have hW_smooth : ContDiff ℝ ∞ W := cutoffTail_smooth c θ hρ
  rcases (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn
    hW_smooth.continuous.continuousOn with ⟨MW0, hMW0⟩
  let CW : ℝ := max (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹)) + 1
  have hCW_pos : 0 < CW := by positivity
  have hW_all : ∀ y : Space3, ‖W y‖ ≤ CW / (1 + ‖y‖) := by
    intro y
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖y‖)]
    by_cases hy : ‖y‖ ≤ 2 * ρ
    · have h1 := hMW0 y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      have h2 : ‖W y‖ ≤ max MW0 0 := le_trans h1 (le_max_left _ _)
      have h3 : 1 + ‖y‖ ≤ 1 + 2 * ρ := by linarith
      calc ‖W y‖ * (1 + ‖y‖) ≤ max MW0 0 * (1 + 2 * ρ) :=
            mul_le_mul h2 h3 (by positivity) (le_max_right _ _)
        _ ≤ CW := by dsimp [CW]; linarith [le_max_left (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹))]
    · push Not at hy
      have hgt : ρ < ‖y‖ := by linarith
      have hy0 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      change ‖W y‖ * (1 + ‖y‖) ≤ CW
      rw [show W y = c.U0 y from cutoffTail_eq_U0_outer c θ hρ hgt]
      have h1 := hU0_bd y hy0
      have hinv : ‖y‖⁻¹ ≤ (2 * ρ)⁻¹ := inv_anti₀ (by positivity) hy.le
      calc ‖c.U0 y‖ * (1 + ‖y‖)
          ≤ (C0 * ‖y‖⁻¹) * (1 + ‖y‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C0 * (1 + ‖y‖⁻¹) := by field_simp [hny.ne']; ring
        _ ≤ C0 * (1 + (2 * ρ)⁻¹) := by gcongr
        _ ≤ CW := by dsimp [CW]; linarith [le_max_right (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹))]
  let C : ℝ := (Real.sqrt ε)⁻¹ * CU + ε ^ (c.lam - (1 / 2 : ℝ)) * CPhi + CW
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine ⟨C, by positivity, fun t ht y => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hst_le1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht.2
  have hst_ge : Real.sqrt ε ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1
  have hden_le : 1 + ‖y‖ ≤ 1 + ‖(Real.sqrt t)⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
    have h1 : 1 ≤ (Real.sqrt t)⁻¹ := (one_le_inv₀ hst).mpr hst_le1
    nlinarith [norm_nonneg y]
  have hu_le : ‖uStar c t y‖ ≤ ((Real.sqrt ε)⁻¹ * CU) / (1 + ‖y‖) := by
    unfold uStar
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
    have h1 := hU_bd ((Real.sqrt t)⁻¹ • y)
    have h2 : CU / (1 + ‖(Real.sqrt t)⁻¹ • y‖) ≤ CU / (1 + ‖y‖) :=
      div_le_div_of_nonneg_left hCU.le (by positivity) hden_le
    have hinv : (Real.sqrt t)⁻¹ ≤ (Real.sqrt ε)⁻¹ := inv_anti₀ hse hst_ge
    calc (Real.sqrt t)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • y)‖
        ≤ (Real.sqrt t)⁻¹ * (CU / (1 + ‖y‖)) := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
      _ ≤ (Real.sqrt ε)⁻¹ * (CU / (1 + ‖y‖)) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = ((Real.sqrt ε)⁻¹ * CU) / (1 + ‖y‖) := by ring
  have hX_le : ‖XMode c b t y‖ ≤ (ε ^ (c.lam - (1 / 2 : ℝ)) * CPhi) / (1 + ‖y‖) := by
    unfold XMode
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have h1 := hPhi_all ((Real.sqrt t)⁻¹ • y)
    have h2 : CPhi / (1 + ‖(Real.sqrt t)⁻¹ • y‖) ≤ CPhi / (1 + ‖y‖) :=
      div_le_div_of_nonneg_left hCPhi_pos.le (by positivity) hden_le
    have hpow : t ^ (c.lam - (1 / 2 : ℝ)) ≤ ε ^ (c.lam - (1 / 2 : ℝ)) := by
      have hneg : c.lam - (1 / 2 : ℝ) ≤ 0 := by linarith [c.lam_bounds.2]
      exact Real.rpow_le_rpow_of_nonpos hε ht.1 hneg
    have hcoeff : |b| * t ^ (c.lam - (1 / 2 : ℝ)) ≤ ε ^ (c.lam - (1 / 2 : ℝ)) := by
      calc |b| * t ^ (c.lam - (1 / 2 : ℝ)) ≤ 1 * ε ^ (c.lam - (1 / 2 : ℝ)) :=
            mul_le_mul hb hpow (Real.rpow_nonneg ht_pos.le _) zero_le_one
        _ = ε ^ (c.lam - (1 / 2 : ℝ)) := one_mul _
    calc |b| * t ^ (c.lam - (1 / 2 : ℝ)) * ‖c.Phi ((Real.sqrt t)⁻¹ • y)‖
        ≤ ε ^ (c.lam - (1 / 2 : ℝ)) * (CPhi / (1 + ‖y‖)) :=
          mul_le_mul hcoeff (le_trans h1 h2) (norm_nonneg _) (Real.rpow_nonneg hε.le _)
      _ = (ε ^ (c.lam - (1 / 2 : ℝ)) * CPhi) / (1 + ‖y‖) := by ring
  have hW_le : ‖W y‖ ≤ CW / (1 + ‖y‖) := hW_all y
  unfold approxProfile
  calc ‖uStar c t y + XMode c b t y - W y‖
      ≤ ‖uStar c t y + XMode c b t y‖ + ‖W y‖ := norm_sub_le _ _
    _ ≤ ‖uStar c t y‖ + ‖XMode c b t y‖ + ‖W y‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((Real.sqrt ε)⁻¹ * CU) / (1 + ‖y‖) + (ε ^ (c.lam - (1 / 2 : ℝ)) * CPhi) / (1 + ‖y‖) +
          CW / (1 + ‖y‖) := by linarith
    _ = C / (1 + ‖y‖) := by dsimp [C]; ring

private lemma decay_pair_outerProd_memLp2 {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {A B : ℝ → Space3 → Space3} {xA xB : Space3} {CA CB : ℝ}
    (hCA : 0 < CA) (hCB : 0 < CB)
    (hA_cont : ContinuousOn (fun tx : ℝ × Space3 => A tx.1 tx.2) (Set.Ioo ε 1 ×ˢ Set.univ))
    (hB_cont : ContinuousOn (fun tx : ℝ × Space3 => B tx.1 tx.2) (Set.Ioo ε 1 ×ˢ Set.univ))
    (hA_bd : ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖A t x‖ ≤ CA / (1 + ‖x - xA‖))
    (hB_bd : ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖B t x‖ ≤ CB / (1 + ‖x - xB‖))
    (p q : Fin 3) :
    MemLp (fun tx : ℝ × Space3 => outerProd (A tx.1 tx.2) (B tx.1 tx.2) p q) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
  classical
  let μ := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
  have hcont : ContinuousOn (fun tx : ℝ × Space3 => outerProd (A tx.1 tx.2) (B tx.1 tx.2) p q)
      (Set.Ioo ε 1 ×ˢ Set.univ) :=
    ((EuclideanSpace.proj p).continuous.comp_continuousOn hA_cont).mul
      ((EuclideanSpace.proj q).continuous.comp_continuousOn hB_cont)
  have hmeas : AEStronglyMeasurable
      (fun tx : ℝ × Space3 => outerProd (A tx.1 tx.2) (B tx.1 tx.2) p q) μ :=
    aestronglyMeasurable_prod_Ioo_of_continuousOn hcont
  rw [memLp_two_iff_integrable_sq hmeas]
  let R : ℝ := 2 * max ‖xA‖ ‖xB‖ + 1
  have hR_pos : 0 < R := by positivity
  let domX : Space3 → ℝ := fun x =>
    if x ∈ Metric.ball (0 : Space3) R then (CA * CB) ^ 2 else (4 * CA * CB) ^ 2 * (‖x‖ ^ 4)⁻¹
  have hdomX_int : Integrable domX volume := by
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) R ∪ (Metric.ball (0 : Space3) R)ᶜ := by
      ext x; simp
    rw [hunion, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine (integrableOn_const (C := (CA * CB) ^ 2) (hs := measure_ball_lt_top.ne)).congr_fun ?_
        measurableSet_ball
      intro x hx; simp only [domX, hx, ↓reduceIte]
    · refine IntegrableOn.congr_fun
        ((integrableOn_inv_norm_pow4_compl_ball hR_pos).const_mul ((4 * CA * CB) ^ 2)) ?_
        measurableSet_ball.compl
      intro x hx
      have hnot : x ∉ Metric.ball (0 : Space3) R := hx
      simp only [domX, hnot, ↓reduceIte]
  have hdom_prod : Integrable (fun tx : ℝ × Space3 => domX tx.2) μ := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo ε 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    simpa [one_mul] using h1.mul_prod hdomX_int
  refine hdom_prod.mono' (hmeas.pow 2) ?_
  have hae_mem : ∀ᵐ tx ∂μ, tx.1 ∈ Set.Ioo ε 1 := by
    have hmeas_eq : μ = ((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε 1 ×ˢ Set.univ) := by
      dsimp [μ]; rw [Measure.restrict_prod_eq_prod_univ]
    rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    exact htx.1
  filter_upwards [hae_mem] with ⟨t, x⟩ ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have houter : (outerProd (A t x) (B t x) p q) ^ 2 ≤ (‖A t x‖ * ‖B t x‖) ^ 2 := by
    unfold outerProd
    rw [mul_pow, mul_pow]
    have h1 : (A t x p) ^ 2 ≤ ‖A t x‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (A t x) p) 2
    have h2 : (B t x q) ^ 2 ≤ ‖B t x‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (B t x) q) 2
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  have ht_Icc : t ∈ Set.Icc ε 1 := Set.Ioo_subset_Icc_self ht
  have hA1 := hA_bd t ht_Icc x
  have hB1 := hB_bd t ht_Icc x
  by_cases hx : x ∈ Metric.ball (0 : Space3) R
  · simp only [domX, hx, ↓reduceIte]
    have hA2 : ‖A t x‖ ≤ CA := le_trans hA1 (div_le_self hCA.le (by linarith [norm_nonneg (x - xA)]))
    have hB2 : ‖B t x‖ ≤ CB := le_trans hB1 (div_le_self hCB.le (by linarith [norm_nonneg (x - xB)]))
    exact le_trans houter (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hA2 hB2 (norm_nonneg _) hCA.le) 2)
  · simp only [domX, hx, ↓reduceIte]
    have hge : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hnx : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hge
    have hxa : ‖x‖ / 2 ≤ ‖x - xA‖ := by
      have h1 : ‖x‖ ≤ ‖x - xA‖ + ‖xA‖ := by
        calc ‖x‖ = ‖(x - xA) + xA‖ := by congr 1; abel
          _ ≤ ‖x - xA‖ + ‖xA‖ := norm_add_le _ _
      have h2 : 2 * ‖xA‖ ≤ ‖x‖ := by dsimp [R] at hge; linarith [le_max_left ‖xA‖ ‖xB‖]
      linarith
    have hxb : ‖x‖ / 2 ≤ ‖x - xB‖ := by
      have h1 : ‖x‖ ≤ ‖x - xB‖ + ‖xB‖ := by
        calc ‖x‖ = ‖(x - xB) + xB‖ := by congr 1; abel
          _ ≤ ‖x - xB‖ + ‖xB‖ := norm_add_le _ _
      have h2 : 2 * ‖xB‖ ≤ ‖x‖ := by dsimp [R] at hge; linarith [le_max_right ‖xA‖ ‖xB‖]
      linarith
    have hA2 : ‖A t x‖ ≤ 2 * CA * ‖x‖⁻¹ := by
      calc ‖A t x‖ ≤ CA / (1 + ‖x - xA‖) := hA1
        _ ≤ CA / (‖x‖ / 2) := div_le_div_of_nonneg_left hCA.le (by positivity) (by linarith)
        _ = 2 * CA * ‖x‖⁻¹ := by field_simp [hnx.ne']
    have hB2 : ‖B t x‖ ≤ 2 * CB * ‖x‖⁻¹ := by
      calc ‖B t x‖ ≤ CB / (1 + ‖x - xB‖) := hB1
        _ ≤ CB / (‖x‖ / 2) := div_le_div_of_nonneg_left hCB.le (by positivity) (by linarith)
        _ = 2 * CB * ‖x‖⁻¹ := by field_simp [hnx.ne']
    have hprod : ‖A t x‖ * ‖B t x‖ ≤ (4 * CA * CB) * (‖x‖ ^ 2)⁻¹ := by
      calc ‖A t x‖ * ‖B t x‖ ≤ (2 * CA * ‖x‖⁻¹) * (2 * CB * ‖x‖⁻¹) :=
            mul_le_mul hA2 hB2 (norm_nonneg _) (by positivity)
        _ = (4 * CA * CB) * (‖x‖ ^ 2)⁻¹ := by rw [← inv_pow]; ring
    calc (outerProd (A t x) (B t x) p q) ^ 2
        ≤ (‖A t x‖ * ‖B t x‖) ^ 2 := houter
      _ ≤ ((4 * CA * CB) * (‖x‖ ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
      _ = (4 * CA * CB) ^ 2 * (‖x‖ ^ 4)⁻¹ := by rw [mul_pow, inv_pow, ← pow_mul]

private lemma multiApproxProfile_continuousOn_and_bounded
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContinuousOn (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    (∃ C_V : ℝ, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3, ‖multiApproxProfile c θ cfg b t x‖ ≤ C_V) := by
  have hcont_i : ∀ i : Fin m, ContinuousOn
      (fun tx : ℝ × Space3 => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 tx.1 (tx.2 - cfg.centers i))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    intro i
    have hinv_sqrt : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀
        fun tx htx => (Real.sqrt_pos.mpr htx.1).ne'
    have harg : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹ • (tx.2 - cfg.centers i))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      hinv_sqrt.smul (continuous_snd.sub continuous_const).continuousOn
    have hu : ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - cfg.centers i))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      hinv_sqrt.smul (c.U_smooth.continuous.comp_continuousOn harg)
    have hpow : ContinuousOn (fun tx : ℝ × Space3 => (b i).1 * tx.1 ^ (c.lam - (1 / 2 : ℝ)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_fst fun tx htx => Or.inl htx.1.ne')
    have hX : ContinuousOn (fun tx : ℝ × Space3 => XMode c (b i).1 tx.1 (tx.2 - cfg.centers i))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      hpow.smul (c.Phi_smooth.continuous.comp_continuousOn harg)
    have hW : ContinuousOn (fun tx : ℝ × Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (tx.2 - cfg.centers i))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      ((cutoffTail_smooth c θ (cfg.radii_pos i)).continuous.comp
        (continuous_snd.sub continuous_const)).continuousOn
    exact (hu.add hX).sub hW
  have hcont : ContinuousOn (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    continuousOn_finsetSum Finset.univ fun i _ => hcont_i i
  have hdec : ∀ i : Fin m, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc ε 1, ∀ y : Space3,
      ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t y‖ ≤ C / (1 + ‖y‖) := fun i =>
    approxProfile_decay_on_Icc c θ (cfg.radii_pos i) hε hε1 (abs_le.mpr (b i).2)
  choose Ci hCi_pos hCi using hdec
  refine ⟨hcont, ∑ i : Fin m, Ci i, fun t ht x => ?_⟩
  unfold multiApproxProfile
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  exact le_trans (hCi i t ht (x - cfg.centers i))
    (div_le_self (hCi_pos i).le (by linarith [norm_nonneg (x - cfg.centers i)]))

private lemma multiDefectTensor_continuousOn_and_memLp2
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (∀ p q : Fin 3, ContinuousOn (fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 p q)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
    (∀ p q : Fin 3, MemLp (fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 p q) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) := by
  let μ := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
  have hinv_sqrt : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀
      fun tx htx => (Real.sqrt_pos.mpr htx.1).ne'
  -- Decay bounds for `uStar`, `XMode`, `W`, `approxProfile` shifted by `cfg.centers i`.
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  rcases c.Phi_decay with ⟨CPhi_dec, hCPhi_dec, hPhi_dec⟩
  rcases c.U0_bound with ⟨C0, hC0, hU0_bd⟩
  rcases U0_grad_bound c with ⟨C_grad, hC_grad, hU0_grad⟩
  rcases (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn
    c.Phi_smooth.continuous.continuousOn with ⟨MPhi0, hMPhi0⟩
  let CPhi : ℝ := 2 * (max (max MPhi0 0) CPhi_dec + 1)
  have hCPhi_pos : 0 < CPhi := by positivity
  have hPhi_all : ∀ z : Space3, ‖c.Phi z‖ ≤ CPhi / (1 + ‖z‖) := by
    intro z
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖z‖)]
    by_cases hz : ‖z‖ ≤ 1
    · have h1 := hMPhi0 z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      have h2 : ‖c.Phi z‖ ≤ max (max MPhi0 0) CPhi_dec + 1 := by
        linarith [le_max_left MPhi0 0, le_max_left (max MPhi0 0) CPhi_dec]
      have := mul_le_mul h2 (by linarith : 1 + ‖z‖ ≤ 2) (by positivity) (by positivity)
      dsimp [CPhi]; linarith
    · push Not at hz
      have h1 := hPhi_dec z hz.le
      have hpow : ‖z‖ ^ (-(4 : ℝ)) ≤ ‖z‖ ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hz.le (by norm_num)
      have hle : ‖c.Phi z‖ ≤ CPhi_dec * ‖z‖⁻¹ := by
        calc ‖c.Phi z‖ ≤ CPhi_dec * ‖z‖ ^ (-(4 : ℝ)) := h1
          _ ≤ CPhi_dec * ‖z‖ ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hpow hCPhi_dec.le
          _ = CPhi_dec * ‖z‖⁻¹ := by rw [Real.rpow_neg_one]
      have hnz : 0 < ‖z‖ := by linarith
      calc ‖c.Phi z‖ * (1 + ‖z‖) ≤ (CPhi_dec * ‖z‖⁻¹) * (2 * ‖z‖) :=
            mul_le_mul hle (by linarith) (by positivity) (by positivity)
        _ = 2 * CPhi_dec := by field_simp [hnz.ne']
        _ ≤ CPhi := by dsimp [CPhi]; linarith [le_max_right (max MPhi0 0) CPhi_dec]
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hu_cont : ∀ i : Fin m, ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - cfg.centers i))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun i =>
    hinv_sqrt.smul (c.U_smooth.continuous.comp_continuousOn
      (hinv_sqrt.smul (continuous_snd.sub continuous_const).continuousOn))
  have hX_cont : ∀ i : Fin m, ContinuousOn
      (fun tx : ℝ × Space3 => XMode c (b i).1 tx.1 (tx.2 - cfg.centers i))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun i =>
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_fst fun tx htx => Or.inl htx.1.ne')).smul
      (c.Phi_smooth.continuous.comp_continuousOn
        (hinv_sqrt.smul (continuous_snd.sub continuous_const).continuousOn))
  have hW_cont : ∀ i : Fin m, ContinuousOn
      (fun tx : ℝ × Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii i)) (tx.2 - cfg.centers i))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun i =>
    ((cutoffTail_smooth c θ (cfg.radii_pos i)).continuous.comp
      (continuous_snd.sub continuous_const)).continuousOn
  have hV_cont : ∀ i : Fin m, ContinuousOn
      (fun tx : ℝ × Space3 => approxProfile c (θ.dilate (cfg.radii i)) (b i).1 tx.1 (tx.2 - cfg.centers i))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun i => ((hu_cont i).add (hX_cont i)).sub (hW_cont i)
  have hgradW_cont : ∀ (i : Fin m) (p q : Fin 3), ContinuousOn
      (fun tx : ℝ × Space3 =>
        partialDerivScalar q (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii i)) y p) (tx.2 - cfg.centers i))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun i p q =>
    ((partialDerivScalar_contDiff ((proj_contDiff p).comp (cutoffTail_smooth c θ (cfg.radii_pos i))) q).continuous.comp
      (continuous_snd.sub continuous_const)).continuousOn
  have hcont_all : ∀ p q : Fin 3, ContinuousOn
      (fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 p q)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    intro p q
    have hcomp : ∀ (F : ℝ × Space3 → Space3) (k : Fin 3),
        ContinuousOn F (Set.Ioi (0 : ℝ) ×ˢ Set.univ) →
        ContinuousOn (fun tx => F tx k) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      fun _ k hF => (EuclideanSpace.proj k).continuous.comp_continuousOn hF
    refine (continuousOn_finsetSum Finset.univ fun i _ => ?_).add
      (continuousOn_finsetSum Finset.univ fun i _ =>
        continuousOn_finsetSum Finset.univ fun j _ => ?_)
    · unfold defectTensor outerProd
      exact ((((hgradW_cont i p q).add
        ((hcomp _ p (hX_cont i)).mul (hcomp _ q (hX_cont i)))).sub
        ((hcomp _ p ((hu_cont i).add (hX_cont i))).mul (hcomp _ q (hW_cont i)))).sub
        ((hcomp _ p (hW_cont i)).mul (hcomp _ q ((hu_cont i).add (hX_cont i))))).add
        ((hcomp _ p (hW_cont i)).mul (hcomp _ q (hW_cont i)))
    · by_cases hij : i = j
      · simp [hij]; exact continuousOn_const
      · simp only [hij, ↓reduceIte]
        exact (hcomp _ p (hV_cont i)).mul (hcomp _ q (hV_cont j))
  refine ⟨hcont_all, fun p q => ?_⟩
  -- Prove `MemLp 2` on `(ε, 1) × ℝ³`.
  have hsub_oo : Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    Set.prod_mono_left (fun t ht => lt_trans hε ht.1)
  have hu_bd : ∀ i : Fin m, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3,
      ‖uStar c t (x - cfg.centers i)‖ ≤ ((Real.sqrt ε)⁻¹ * CU) / (1 + ‖x - cfg.centers i‖) := by
    intro i t ht x
    have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hst_le1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht.2
    have hden_le : 1 + ‖x - cfg.centers i‖ ≤ 1 + ‖(Real.sqrt t)⁻¹ • (x - cfg.centers i)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
      have h1 : 1 ≤ (Real.sqrt t)⁻¹ := (one_le_inv₀ hst).mpr hst_le1
      nlinarith [norm_nonneg (x - cfg.centers i)]
    unfold uStar
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
    calc (Real.sqrt t)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖
        ≤ (Real.sqrt t)⁻¹ * (CU / (1 + ‖x - cfg.centers i‖)) :=
          mul_le_mul_of_nonneg_left (le_trans (hU_bd _) (div_le_div_of_nonneg_left hCU.le (by positivity) hden_le))
            (by positivity)
      _ ≤ (Real.sqrt ε)⁻¹ * (CU / (1 + ‖x - cfg.centers i‖)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hse (Real.sqrt_le_sqrt ht.1)) (by positivity)
      _ = ((Real.sqrt ε)⁻¹ * CU) / (1 + ‖x - cfg.centers i‖) := by ring
  have hX_bd : ∀ i : Fin m, ∀ t ∈ Set.Icc ε 1, ∀ x : Space3,
      ‖XMode c (b i).1 t (x - cfg.centers i)‖ ≤
        (ε ^ (c.lam - (1 / 2 : ℝ)) * CPhi) / (1 + ‖x - cfg.centers i‖) := by
    intro i t ht x
    have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hst_le1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht.2
    have hden_le : 1 + ‖x - cfg.centers i‖ ≤ 1 + ‖(Real.sqrt t)⁻¹ • (x - cfg.centers i)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
      have h1 : 1 ≤ (Real.sqrt t)⁻¹ := (one_le_inv₀ hst).mpr hst_le1
      nlinarith [norm_nonneg (x - cfg.centers i)]
    unfold XMode
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hpow : t ^ (c.lam - (1 / 2 : ℝ)) ≤ ε ^ (c.lam - (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hε ht.1 (by linarith [c.lam_bounds.2])
    have hb_le : |(b i).1| ≤ 1 := abs_le.mpr (b i).2
    have hcoeff : |(b i).1| * t ^ (c.lam - (1 / 2 : ℝ)) ≤ ε ^ (c.lam - (1 / 2 : ℝ)) := by
      calc |(b i).1| * t ^ (c.lam - (1 / 2 : ℝ)) ≤ 1 * ε ^ (c.lam - (1 / 2 : ℝ)) :=
            mul_le_mul hb_le hpow (Real.rpow_nonneg ht_pos.le _) zero_le_one
        _ = ε ^ (c.lam - (1 / 2 : ℝ)) := one_mul _
    calc |(b i).1| * t ^ (c.lam - (1 / 2 : ℝ)) * ‖c.Phi ((Real.sqrt t)⁻¹ • (x - cfg.centers i))‖
        ≤ ε ^ (c.lam - (1 / 2 : ℝ)) * (CPhi / (1 + ‖x - cfg.centers i‖)) :=
          mul_le_mul hcoeff (le_trans (hPhi_all _) (div_le_div_of_nonneg_left hCPhi_pos.le (by positivity) hden_le))
            (norm_nonneg _) (Real.rpow_nonneg hε.le _)
      _ = (ε ^ (c.lam - (1 / 2 : ℝ)) * CPhi) / (1 + ‖x - cfg.centers i‖) := by ring
  have hW_bd_ex : ∀ i : Fin m, ∃ CW : ℝ, 0 < CW ∧ ∀ t ∈ Set.Icc ε 1, ∀ x : Space3,
      ‖cutoffTail c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i)‖ ≤ CW / (1 + ‖x - cfg.centers i‖) := by
    intro i
    let ρ := cfg.radii i
    have hρ : 0 < ρ := cfg.radii_pos i
    let W := cutoffTail c.U0 (θ.dilate ρ)
    rcases (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn
      (cutoffTail_smooth c θ hρ).continuous.continuousOn with ⟨MW0, hMW0⟩
    let CW : ℝ := max (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹)) + 1
    refine ⟨CW, by positivity, fun _ _ x => ?_⟩
    let y := x - cfg.centers i
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖y‖)]
    by_cases hy : ‖y‖ ≤ 2 * ρ
    · have h1 := hMW0 y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      calc ‖W y‖ * (1 + ‖y‖) ≤ max MW0 0 * (1 + 2 * ρ) :=
            mul_le_mul (le_trans h1 (le_max_left _ _)) (by linarith) (by positivity) (le_max_right _ _)
        _ ≤ CW := by dsimp [CW]; linarith [le_max_left (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹))]
    · push Not at hy
      have hgt : ρ < ‖y‖ := by linarith
      have hy0 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      change ‖W y‖ * (1 + ‖y‖) ≤ CW
      rw [show W y = c.U0 y from cutoffTail_eq_U0_outer c θ hρ hgt]
      calc ‖c.U0 y‖ * (1 + ‖y‖) ≤ (C0 * ‖y‖⁻¹) * (1 + ‖y‖) :=
            mul_le_mul_of_nonneg_right (hU0_bd y hy0) (by positivity)
        _ = C0 * (1 + ‖y‖⁻¹) := by field_simp [hny.ne']; ring
        _ ≤ C0 * (1 + (2 * ρ)⁻¹) := by gcongr
        _ ≤ CW := by dsimp [CW]; linarith [le_max_right (max MW0 0 * (1 + 2 * ρ)) (C0 * (1 + (2 * ρ)⁻¹))]
  choose CWi hCWi_pos hCWi using hW_bd_ex
  have hV_bd_ex : ∀ i : Fin m, ∃ CV : ℝ, 0 < CV ∧ ∀ t ∈ Set.Icc ε 1, ∀ x : Space3,
      ‖approxProfile c (θ.dilate (cfg.radii i)) (b i).1 t (x - cfg.centers i)‖ ≤
        CV / (1 + ‖x - cfg.centers i‖) := fun i =>
    let ⟨CV, hCV_pos, hCV⟩ := approxProfile_decay_on_Icc c θ (cfg.radii_pos i) hε hε1.le (abs_le.mpr (b i).2)
    ⟨CV, hCV_pos, fun t ht x => hCV t ht (x - cfg.centers i)⟩
  choose CVi hCVi_pos hCVi using hV_bd_ex
  have hgradW_memLp : ∀ i : Fin m, MemLp
      (fun tx : ℝ × Space3 =>
        partialDerivScalar q (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii i)) y p) (tx.2 - cfg.centers i))
      2 μ := by
    intro i
    let ρ := cfg.radii i
    have hρ : 0 < ρ := cfg.radii_pos i
    let W := cutoffTail c.U0 (θ.dilate ρ)
    have hpart_cont : Continuous (fun y : Space3 => partialDerivScalar q (fun z => W z p) y) :=
      (partialDerivScalar_contDiff ((proj_contDiff p).comp (cutoffTail_smooth c θ hρ)) q).continuous
    rcases (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn
      hpart_cont.continuousOn with ⟨MdW, hMdW⟩
    have hint_y : Integrable (fun y : Space3 => (partialDerivScalar q (fun z => W z p) y) ^ 2) volume := by
      rw [← integrableOn_univ]
      have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) (2 * ρ) ∪ (Metric.ball (0 : Space3) (2 * ρ))ᶜ := by
        ext y; simp
      rw [hunion, integrableOn_union]
      refine ⟨?_, ?_⟩
      · refine (integrableOn_const (C := (max MdW 0) ^ 2) (hs := measure_ball_lt_top.ne)).mono'
          (hpart_cont.pow 2).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : |partialDerivScalar q (fun z => W z p) y| ≤ max MdW 0 :=
          le_trans (hMdW y (Metric.ball_subset_closedBall hy)) (le_max_left _ _)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      · refine ((integrableOn_inv_norm_pow4_compl_ball (by positivity : 0 < 2 * ρ)).const_mul (C_grad ^ 2)).mono'
          (hpart_cont.pow 2).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hge : 2 * ρ ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy
        have hgt : ρ < ‖y‖ := by linarith
        have hy0 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        have heq : (fun z => W z p) =ᶠ[𝓝 y] (fun z => c.U0 z p) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
          exact congrArg (fun v : Space3 => v p) (cutoffTail_eq_U0_outer c θ hρ hz)
        have hpd : partialDerivScalar q (fun z => W z p) y = partialDerivScalar q (fun z => c.U0 z p) y := by
          unfold partialDerivScalar; rw [heq.fderiv_eq]
        rw [hpd]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (hU0_grad q p y hy0) 2
        rw [sq_abs, mul_pow, inv_pow, ← pow_mul] at h2
        exact h2
    have hmeas : AEStronglyMeasurable
        (fun tx : ℝ × Space3 => partialDerivScalar q (fun z => W z p) (tx.2 - cfg.centers i)) μ :=
      (hpart_cont.comp (continuous_snd.sub continuous_const)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo ε 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    simpa [one_mul] using h1.mul_prod (hint_y.comp_sub_right (cfg.centers i))
  -- Combine all terms in `multiDefectTensor`.
  unfold multiDefectTensor
  have hpart1 : MemLp (fun tx : ℝ × Space3 =>
      ∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 tx.1 (tx.2 - cfg.centers i) p q) 2 μ :=
    MeasureTheory.memLp_finsetSum (Finset.univ : Finset (Fin m)) (μ := μ) (p := 2)
      (f := fun i (tx : ℝ × Space3) =>
        defectTensor c (θ.dilate (cfg.radii i)) (b i).1 tx.1 (tx.2 - cfg.centers i) p q)
      fun i _ => by
        unfold defectTensor
        have hUX_bd : ∀ t ∈ Set.Icc ε 1, ∀ x : Space3,
            ‖uStar c t (x - cfg.centers i) + XMode c (b i).1 t (x - cfg.centers i)‖ ≤
              ((Real.sqrt ε)⁻¹ * CU + ε ^ (c.lam - (1 / 2 : ℝ)) * CPhi) / (1 + ‖x - cfg.centers i‖) := by
          intro t ht x
          calc ‖uStar c t (x - cfg.centers i) + XMode c (b i).1 t (x - cfg.centers i)‖
              ≤ ‖uStar c t (x - cfg.centers i)‖ + ‖XMode c (b i).1 t (x - cfg.centers i)‖ := norm_add_le _ _
            _ ≤ ((Real.sqrt ε)⁻¹ * CU) / (1 + ‖x - cfg.centers i‖) +
                (ε ^ (c.lam - (1 / 2 : ℝ)) * CPhi) / (1 + ‖x - cfg.centers i‖) :=
                add_le_add (hu_bd i t ht x) (hX_bd i t ht x)
            _ = _ := by ring
        have hXX := decay_pair_outerProd_memLp2 hε hε1
          (by positivity) (by positivity)
          ((hX_cont i).mono hsub_oo) ((hX_cont i).mono hsub_oo) (hX_bd i) (hX_bd i) p q
        have hUXW := decay_pair_outerProd_memLp2 hε hε1
          (by positivity) (hCWi_pos i)
          (((hu_cont i).add (hX_cont i)).mono hsub_oo) ((hW_cont i).mono hsub_oo) hUX_bd (hCWi i) p q
        have hWUX := decay_pair_outerProd_memLp2 hε hε1
          (hCWi_pos i) (by positivity)
          ((hW_cont i).mono hsub_oo) (((hu_cont i).add (hX_cont i)).mono hsub_oo) (hCWi i) hUX_bd p q
        have hWW := decay_pair_outerProd_memLp2 hε hε1
          (hCWi_pos i) (hCWi_pos i)
          ((hW_cont i).mono hsub_oo) ((hW_cont i).mono hsub_oo) (hCWi i) (hCWi i) p q
        exact ((((hgradW_memLp i).add hXX).sub hUXW).sub hWUX).add hWW
  have hpart2 : MemLp (fun tx : ℝ × Space3 =>
      ∑ i : Fin m, ∑ j : Fin m,
        if i = j then (0 : ℝ)
        else outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 tx.1 (tx.2 - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 tx.1 (tx.2 - cfg.centers j)) p q) 2 μ :=
    MeasureTheory.memLp_finsetSum (Finset.univ : Finset (Fin m)) (μ := μ) (p := 2)
      (f := fun i (tx : ℝ × Space3) => ∑ j : Fin m,
        if i = j then (0 : ℝ)
        else outerProd
          (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 tx.1 (tx.2 - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 tx.1 (tx.2 - cfg.centers j)) p q)
      fun i _ =>
        MeasureTheory.memLp_finsetSum (Finset.univ : Finset (Fin m)) (μ := μ) (p := 2)
          (f := fun j (tx : ℝ × Space3) =>
            if i = j then (0 : ℝ)
            else outerProd
              (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 tx.1 (tx.2 - cfg.centers i))
              (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 tx.1 (tx.2 - cfg.centers j)) p q)
          fun j _ => by
            by_cases hij : i = j
            · simp [hij]
            · simp only [hij, ↓reduceIte]
              exact decay_pair_outerProd_memLp2 hε hε1 (hCVi_pos i) (hCVi_pos j)
                ((hV_cont i).mono hsub_oo) ((hV_cont j).mono hsub_oo) (hCVi i) (hCVi j) p q
  exact hpart1.add hpart2

/-! ### Part 8: Time Differentiability of `q ↦ rescaledProjCoord sp w x0 q` on `[ε, 1]` -/

/-- 1D du Bois--Reymond lemma on `[ε, 1]`: a continuous function `f` with `f ε = 0` whose
distributional derivative vanishes on `(ε, 1)` is identically `0` on `[ε, 1]`. -/
private lemma du_bois_reymond_1d {ε : ℝ} (hε1 : ε < 1) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc ε 1)) (hf_init : f ε = 0)
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo ε 1 →
      ∫ t in Set.Ioo ε 1, deriv φ t * f t = 0) :
    ∀ t ∈ Set.Icc ε 1, f t = 0 := by
  have hconst_oo : ∀ x y : ℝ, x ∈ Set.Ioo ε 1 → y ∈ Set.Ioo ε 1 → f x = f y := by
    suffices hle : ∀ x y : ℝ, x ∈ Set.Ioo ε 1 → y ∈ Set.Ioo ε 1 → f x ≤ f y by
      intro x y hx hy; exact le_antisymm (hle x y hx hy) (hle y x hy hx)
    intro x y hx hy
    by_contra hlt
    push Not at hlt
    -- `f y < f x`: let `my < mx` strictly between `f y` and `f x`.
    let my : ℝ := (2 * f y + f x) / 3
    let mx : ℝ := (f y + 2 * f x) / 3
    have hmy_gt : f y < my := by dsimp [my]; linarith
    have hmx_lt : mx < f x := by dsimp [mx]; linarith
    have hmy_lt_mx : my < mx := by dsimp [my, mx]; linarith
    have hx_ev : ∀ᶠ t in nhds x, mx < f t :=
      (hf_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually (Ioi_mem_nhds hmx_lt)
    have hy_ev : ∀ᶠ t in nhds y, f t < my :=
      (hf_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)).eventually (Iio_mem_nhds hmy_gt)
    rcases Metric.eventually_nhds_iff.mp hx_ev with ⟨δx, hδx, hball_x⟩
    rcases Metric.eventually_nhds_iff.mp hy_ev with ⟨δy, hδy, hball_y⟩
    let δ : ℝ := min (min (δx / 2) (δy / 2))
      (min (min ((x - ε) / 2) ((1 - x) / 2)) (min ((y - ε) / 2) ((1 - y) / 2)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      refine lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
          (lt_min (by linarith [hy.1]) (by linarith [hy.2])))
    let bx : ContDiffBump x := ⟨δ / 2, δ, by positivity, by linarith⟩
    let by_ : ContDiffBump y := ⟨δ / 2, δ, by positivity, by linarith⟩
    have hbx_supp : tsupport (bx : ℝ → ℝ) ⊆ Set.Ioo ε 1 := by
      rw [bx.tsupport_eq]
      intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      have h1 : δ ≤ (x - ε) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have h2 : δ ≤ (1 - x) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    have hby_supp : tsupport (by_ : ℝ → ℝ) ⊆ Set.Ioo ε 1 := by
      rw [by_.tsupport_eq]
      intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      have h1 : δ ≤ (y - ε) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : δ ≤ (1 - y) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    -- Positive integrals `Ix, Iy > 0`.
    have hbump_pos : ∀ (c0 : ℝ) (b : ContDiffBump c0),
        tsupport (b : ℝ → ℝ) ⊆ Set.Ioo ε 1 → 0 < ∫ t in Set.Ioo ε 1, b t := by
      intro c0 b hb_supp
      have hint : IntegrableOn (b : ℝ → ℝ) (Set.Ioo ε 1) :=
        b.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hsub : Metric.ball c0 b.rIn ⊆ Set.Ioo ε 1 :=
        Set.Subset.trans (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le)) (by rw [← b.tsupport_eq]; exact hb_supp)
      have hmono := setIntegral_mono_set hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ => b.nonneg' t)
        (Filter.Eventually.of_forall hsub)
      have h1 : ∫ t in Metric.ball c0 b.rIn, (b t : ℝ) = ∫ _ in Metric.ball c0 b.rIn, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_ball fun t ht =>
          b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
      rw [h1, setIntegral_const, Measure.real, smul_eq_mul, mul_one, Real.volume_ball,
        ENNReal.toReal_ofReal (by linarith [b.rIn_pos])] at hmono
      linarith [b.rIn_pos]
    let Ix : ℝ := ∫ t in Set.Ioo ε 1, bx t
    let Iy : ℝ := ∫ t in Set.Ioo ε 1, by_ t
    have hIx_pos : 0 < Ix := hbump_pos x bx hbx_supp
    have hIy_pos : 0 < Iy := hbump_pos y by_ hby_supp
    let ψ : ℝ → ℝ := fun t => Ix⁻¹ * bx t - Iy⁻¹ * by_ t
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      (contDiff_const.mul (bx.contDiff (n := (⊤ : ℕ∞)))).sub
        (contDiff_const.mul (by_.contDiff (n := (⊤ : ℕ∞))))
    let L : ℝ := min (x - δ) (y - δ)
    let R : ℝ := max (x + δ) (y + δ)
    have hL_gt : ε < L := by
      have h1 : δ ≤ (x - ε) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have h2 : δ ≤ (y - ε) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      exact lt_min (by linarith) (by linarith)
    have hR_lt : R < 1 := by
      have h1 : δ ≤ (1 - x) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have h2 : δ ≤ (1 - y) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      exact max_lt (by linarith) (by linarith)
    have hψ_zero_out : ∀ t : ℝ, t ∉ Set.Icc L R → ψ t = 0 := by
      intro t ht
      have hbx0 : bx t = 0 := by
        apply bx.zero_of_le_dist
        rw [Real.dist_eq]
        by_contra hlt'
        push Not at hlt'
        have habs := abs_lt.mp hlt'
        exact ht ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
      have hby0 : by_ t = 0 := by
        apply by_.zero_of_le_dist
        rw [Real.dist_eq]
        by_contra hlt'
        push Not at hlt'
        have habs := abs_lt.mp hlt'
        exact ht ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
      simp [ψ, hbx0, hby0]
    let φ : ℝ → ℝ := fun t => ∫ s in ε..t, ψ s
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right
        (hψ_smooth.continuous.intervalIntegrable ε t)
        (hψ_smooth.continuous.stronglyMeasurableAtFilter volume (nhds t))
        hψ_smooth.continuous.continuousAt
    have hφ_deriv_eq : deriv φ = ψ := funext fun t => (hφ_deriv t).deriv
    have hφ_smooth : ContDiff ℝ ∞ φ := by
      rw [contDiff_infty]
      intro n
      cases n with
      | zero =>
        rw [Nat.cast_zero, contDiff_zero]
        exact (show Differentiable ℝ φ from fun t => (hφ_deriv t).differentiableAt).continuous
      | succ k =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        exact ⟨fun t => (hφ_deriv t).differentiableAt,
          ⟨fun h => by simp at h, by rw [hφ_deriv_eq]; exact hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)⟩⟩
    have hψ_int_zero : ∫ s in ε..1, ψ s = 0 := by
      rw [intervalIntegral.integral_of_le hε1.le, integral_Ioc_eq_integral_Ioo]
      have hbx_int : IntegrableOn (bx : ℝ → ℝ) (Set.Ioo ε 1) :=
        bx.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hby_int : IntegrableOn (by_ : ℝ → ℝ) (Set.Ioo ε 1) :=
        by_.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [integral_sub (hbx_int.const_mul _) (hby_int.const_mul _),
        integral_const_mul, integral_const_mul]
      change Ix⁻¹ * Ix - Iy⁻¹ * Iy = 0
      rw [inv_mul_cancel₀ hIx_pos.ne', inv_mul_cancel₀ hIy_pos.ne', sub_self]
    have hφ_zero_out : ∀ t : ℝ, t ∉ Set.Icc L R → φ t = 0 := by
      intro t ht
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with htL | htR
      · dsimp [φ]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
          intervalIntegral.integral_zero]
        apply hψ_zero_out s
        intro hs_Icc
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨_, hs_le⟩ | ⟨_, hs_le⟩ <;> linarith [hs_Icc.1]
      · have hsplit : ∫ s in ε..t, ψ s = (∫ s in ε..1, ψ s) + ∫ s in (1 : ℝ)..t, ψ s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hψ_smooth.continuous.intervalIntegrable ε 1)
            (hψ_smooth.continuous.intervalIntegrable 1 t)).symm
        dsimp [φ]
        rw [hsplit, hψ_int_zero, zero_add]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
          intervalIntegral.integral_zero]
        apply hψ_zero_out s
        intro hs_Icc
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨hs_ge, _⟩ | ⟨hs_ge, _⟩ <;> linarith [hs_Icc.2]
    have hφ_tsupp : tsupport φ ⊆ Set.Icc L R :=
      closure_minimal (fun t ht => by_contra fun hnot => ht (hφ_zero_out t hnot)) isClosed_Icc
    have hφ_supp_oo : tsupport φ ⊆ Set.Ioo ε 1 :=
      Set.Subset.trans hφ_tsupp fun t ht => ⟨lt_of_lt_of_le hL_gt ht.1, lt_of_le_of_lt ht.2 hR_lt⟩
    have hφ_comp : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc (Set.Subset.trans (subset_tsupport φ) hφ_tsupp)
    have h0 := hzero φ hφ_smooth hφ_comp hφ_supp_oo
    rw [hφ_deriv_eq] at h0
    have hbx_f : IntegrableOn (fun t => bx t * f t) (Set.Ioo ε 1) :=
      (bx.continuous.continuousOn.mul hf_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hby_f : IntegrableOn (fun t => by_ t * f t) (Set.Ioo ε 1) :=
      (by_.continuous.continuousOn.mul hf_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hbx_int : IntegrableOn (bx : ℝ → ℝ) (Set.Ioo ε 1) :=
      bx.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hby_int : IntegrableOn (by_ : ℝ → ℝ) (Set.Ioo ε 1) :=
      by_.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hrew : (fun t => ψ t * f t) = fun t => Ix⁻¹ * (bx t * f t) - Iy⁻¹ * (by_ t * f t) := by
      ext t; dsimp [ψ]; ring
    rw [hrew, integral_sub (hbx_f.const_mul _) (hby_f.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    have hge_mx : mx * Ix ≤ ∫ t in Set.Ioo ε 1, bx t * f t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hbx_int.const_mul mx) hbx_f measurableSet_Ioo fun t _ => ?_
      by_cases hmem : t ∈ Metric.ball x δ
      · have hdist : dist t x < δx :=
          lt_of_lt_of_le (Metric.mem_ball.mp hmem) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith)))
        have hft : mx < f t := hball_x hdist
        have h1 := mul_le_mul_of_nonneg_left hft.le (bx.nonneg' t)
        linarith
      · have hbz : bx t = 0 := bx.zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball] using hmem))
        simp [hbz]
    have hle_my : ∫ t in Set.Ioo ε 1, by_ t * f t ≤ my * Iy := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hby_f (hby_int.const_mul my) measurableSet_Ioo fun t _ => ?_
      by_cases hmem : t ∈ Metric.ball y δ
      · have hdist : dist t y < δy :=
          lt_of_lt_of_le (Metric.mem_ball.mp hmem) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith)))
        have hft : f t < my := hball_y hdist
        have h1 := mul_le_mul_of_nonneg_left hft.le (by_.nonneg' t)
        linarith
      · have hbz : by_ t = 0 := by_.zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball] using hmem))
        simp [hbz]
    have h1 : mx ≤ Ix⁻¹ * ∫ t in Set.Ioo ε 1, bx t * f t := by
      rw [inv_mul_eq_div, le_div_iff₀ hIx_pos]; exact hge_mx
    have h2 : Iy⁻¹ * ∫ t in Set.Ioo ε 1, by_ t * f t ≤ my := by
      rw [inv_mul_eq_div, div_le_iff₀ hIy_pos]; exact hle_my
    linarith
  -- Now `f` is constant on `Set.Ioo ε 1`; extend to `Set.Icc ε 1` by continuity.
  let tmid : ℝ := (ε + 1) / 2
  have htmid : tmid ∈ Set.Ioo ε 1 := ⟨by dsimp [tmid]; linarith, by dsimp [tmid]; linarith⟩
  have hval_oo : ∀ t ∈ Set.Ioo ε 1, f t = f tmid := fun t ht => hconst_oo t tmid ht htmid
  have h_eq_c : ∀ t ∈ Set.Icc ε 1, f t = f tmid := by
    intro t ht
    have htend1 : Filter.Tendsto f (nhdsWithin t (Set.Ioo ε 1)) (nhds (f t)) :=
      (hf_cont t ht).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
    have htend2 : Filter.Tendsto f (nhdsWithin t (Set.Ioo ε 1)) (nhds (f tmid)) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hval_oo s hs).symm)
    have hne : (nhdsWithin t (Set.Ioo ε 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hε1.ne]; exact ht)
    exact tendsto_nhds_unique htend1 htend2
  have hcmid : f tmid = 0 := by rw [← h_eq_c ε ⟨le_rfl, hε1.le⟩, hf_init]
  intro t ht
  rw [h_eq_c t ht, hcmid]

/-- Rescaled compact solenoidal test `η_res(q, x) = q^(-1 - a) • η((√q)⁻¹ • (x - x0))`. -/
private noncomputable def rescaledTest (a : ℝ) (x0 : Space3) (η : Space3 → Space3)
    (q : ℝ) (x : Space3) : Space3 :=
  q ^ (-(1 : ℝ) - a) • η ((Real.sqrt q)⁻¹ • (x - x0))

private lemma rescaledTest_contDiffOn (a : ℝ) (x0 : Space3) {η : Space3 → Space3}
    (hη : ContDiff ℝ ∞ η) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => rescaledTest a x0 η p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro p hp
  have hp_pos : 0 < p.1 := hp.1
  have hpow : ContDiffAt ℝ ∞ (fun q : ℝ => q ^ (-(1 : ℝ) - a)) p.1 :=
    Real.contDiffAt_rpow_const_of_ne hp_pos.ne'
  have hsqrt_inv : ContDiffAt ℝ ∞ (fun q : ℝ => (Real.sqrt q)⁻¹) p.1 :=
    ((Real.contDiffAt_rpow_const_of_ne (p := (1 : ℝ) / 2) hp_pos.ne').congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds hp_pos] with q _; exact Real.sqrt_eq_rpow q)).inv
      (Real.sqrt_pos.mpr hp_pos).ne'
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Space3 => q.1 ^ (-(1 : ℝ) - a)) p :=
    hpow.comp p contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × Space3 => (Real.sqrt q.1)⁻¹ • (q.2 - x0)) p :=
    (hsqrt_inv.comp p contDiffAt_fst).smul (contDiffAt_snd.sub contDiffAt_const)
  exact (h1.smul (hη.contDiffAt.comp p h2)).contDiffWithinAt

private lemma rescaledTest_div_zero (a : ℝ) (x0 : Space3) {η : Space3 → Space3}
    (hη : IsSmoothCompactSolenoidal η) {q : ℝ} (hq : 0 < q) (x : Space3) :
    divVec (fun y => rescaledTest a x0 η q y) x = 0 := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  unfold divVec
  have hpart : ∀ i : Fin 3,
      partialDerivScalar i (fun y => rescaledTest a x0 η q y i) x =
        q ^ (-(1 : ℝ) - a) * (Real.sqrt q)⁻¹ *
          partialDerivScalar i (fun z => η z i) ((Real.sqrt q)⁻¹ • (x - x0)) := by
    intro i
    unfold partialDerivScalar rescaledTest
    have hd1 : HasFDerivAt (fun y : Space3 => (Real.sqrt q)⁻¹ • (y - x0))
        ((Real.sqrt q)⁻¹ • ContinuousLinearMap.id ℝ Space3) x := by
      have hsub : HasFDerivAt (fun y : Space3 => y - x0) (ContinuousLinearMap.id ℝ Space3) x :=
        (hasFDerivAt_id x).sub_const x0
      exact hsub.const_smul (Real.sqrt q)⁻¹
    have hd2 : HasFDerivAt (fun z : Space3 => η z i)
        (fderiv ℝ (fun z : Space3 => η z i) ((Real.sqrt q)⁻¹ • (x - x0)))
        ((Real.sqrt q)⁻¹ • (x - x0)) :=
      (((proj_contDiff i).comp hη.1.1).differentiable (by simp) _).hasFDerivAt
    have hcomp := ((hd2.comp x hd1).const_mul (q ^ (-(1 : ℝ) - a))).fderiv
    have hfun : (fun y : Space3 => (q ^ (-(1 : ℝ) - a) • η ((Real.sqrt q)⁻¹ • (y - x0))) i) =
        fun y : Space3 => q ^ (-(1 : ℝ) - a) * ((fun z : Space3 => η z i) ∘
          fun y : Space3 => (Real.sqrt q)⁻¹ • (y - x0)) y := by
      ext y; simp [PiLp.smul_apply, smul_eq_mul]
    rw [hfun, hcomp]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, smul_apply]
    ring
  simp_rw [hpart, ← Finset.mul_sum]
  change q ^ (-(1 : ℝ) - a) * (Real.sqrt q)⁻¹ * divVec η ((Real.sqrt q)⁻¹ • (x - x0)) = 0
  rw [hη.2, mul_zero]

private lemma rescaledTest_pairing_eq (a : ℝ) (x0 : Space3) (η : Space3 → Space3)
    {q : ℝ} (hq : 0 < q) (u : Space3 → Space3) :
    ∫ y : Space3, inner ℝ (q ^ ((1 : ℝ) / 2 - a) • u (x0 + Real.sqrt q • y)) (η y) =
      ∫ x : Space3, inner ℝ (u x) (rescaledTest a x0 η q x) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hstep1 := space3_smul_integral_eq (Real.sqrt q)⁻¹ (inv_pos.mpr hsq)
    (fun z : Space3 => inner ℝ (q ^ ((1 : ℝ) / 2 - a) • u (x0 + Real.sqrt q • z)) (η z))
  -- Change variables `x = x0 + √q • y` on the RHS instead.
  have hshift : ∫ x : Space3, inner ℝ (u x) (rescaledTest a x0 η q x) =
      ∫ z : Space3, inner ℝ (u (x0 + z)) (rescaledTest a x0 η q (x0 + z)) := by
    exact (integral_add_left_eq_self (fun x => inner ℝ (u x) (rescaledTest a x0 η q x)) x0).symm
  rw [hshift]
  have hscale := space3_smul_integral_eq (Real.sqrt q) hsq
    (fun z : Space3 => inner ℝ (u (x0 + z)) (rescaledTest a x0 η q (x0 + z)))
  rw [smul_eq_mul, Real.rpow_neg hsq.le] at hscale
  have hpos3 : (Real.sqrt q) ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hsq 3).ne'
  have hrhs : ∫ z : Space3, inner ℝ (u (x0 + z)) (rescaledTest a x0 η q (x0 + z)) =
      (Real.sqrt q) ^ (3 : ℝ) *
        ∫ y : Space3, inner ℝ (u (x0 + Real.sqrt q • y))
          (rescaledTest a x0 η q (x0 + Real.sqrt q • y)) := by
    field_simp [hpos3] at hscale ⊢
    linarith
  rw [hrhs, ← integral_const_mul]
  congr 1; ext y
  unfold rescaledTest
  have harg : (Real.sqrt q)⁻¹ • (x0 + Real.sqrt q • y - x0) = y := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsq.ne', one_smul]
  rw [harg, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  congr 1; ring

private lemma continuousOn_toLp_of_compact {ε T : ℝ} {K : Set Space3} (hK : IsCompact K)
    {F : ℝ × Space3 → Space3}
    (hcont : ContinuousOn F (Set.Icc ε T ×ˢ Set.univ))
    (hsupp : ∀ t ∈ Set.Icc ε T, ∀ x ∉ K, F (t, x) = 0)
    (hmem : ∀ t ∈ Set.Icc ε T, MemLp (fun x => F (t, x)) 2 volume) :
    ContinuousOn (fun t : ℝ => if ht : t ∈ Set.Icc ε T then (hmem t ht).toLp (fun x => F (t, x)) else 0)
      (Set.Icc ε T) := by
  classical
  intro t0 ht0
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  have hvol_nn : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  let η : ℝ := δ / (Real.sqrt ((volume K).toReal) + 1)
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  -- Uniform continuity on compact `[ε, T] × K` via tube lemma around `t0`.
  have hball_each : ∀ x ∈ K, ∃ U ∈ nhdsWithin t0 (Set.Icc ε T), ∃ V ∈ nhds x, IsOpen V ∧
      ∀ t ∈ U, ∀ y ∈ V, ‖F (t, y) - F (t0, y)‖ < η := by
    intro x _
    have hc1 := hcont (t0, x) ⟨ht0, trivial⟩
    have hc2 := hcont (t0, x) ⟨ht0, trivial⟩
    have hdiff_cont : ContinuousWithinAt (fun p : ℝ × Space3 => F p - F (t0, p.2))
        (Set.Icc ε T ×ˢ Set.univ) (t0, x) :=
      hc1.sub ((hcont.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun p _ => ⟨ht0, trivial⟩)) (t0, x) ⟨ht0, trivial⟩)
    have h0 : ‖F (t0, x) - F (t0, x)‖ < η := by simpa using hη_pos
    have hev := (hdiff_cont.norm).eventually (Iio_mem_nhds h0)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.eventually_prod_iff] at hev
    rcases hev with ⟨pt, hpt, px, hpx, hprod⟩
    refine ⟨{t | pt t}, hpt, interior {y | px y}, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hpx),
      isOpen_interior, fun t ht y hy => hprod ht (interior_subset hy)⟩
  choose U hU V hV hV_open hUV using hball_each
  let V' : Space3 → Set Space3 := fun x => if hx : x ∈ K then V x hx else ∅
  have hV'_open : ∀ x ∈ K, IsOpen (V' x) := fun x hx => by dsimp [V']; simp only [hx, ↓reduceDIte]; exact hV_open x hx
  have hcov : K ⊆ ⋃ x ∈ K, V' x := fun x hx =>
    Set.mem_biUnion hx (by dsimp [V']; simp only [hx, ↓reduceDIte]; exact mem_of_mem_nhds (hV x hx))
  rcases hK.elim_finite_subcover_image hV'_open hcov with ⟨S, hS_sub, hS_fin, hS_cov⟩
  have hU_mem : (⋂ x ∈ hS_fin.toFinset, if hx : x ∈ K then U x hx else Set.univ) ∈ nhdsWithin t0 (Set.Icc ε T) :=
    (Filter.biInter_finset_mem hS_fin.toFinset).mpr fun x hx => by
      have hxK : x ∈ K := hS_sub (hS_fin.mem_toFinset.mp hx)
      simp only [hxK, ↓reduceDIte]; exact hU x hxK
  rw [Metric.mem_nhdsWithin_iff] at hU_mem
  rcases hU_mem with ⟨ρ, hρ_pos, hρ_sub⟩
  refine ⟨ρ, hρ_pos, fun t ht hdist => ?_⟩
  simp only [ht, ht0, ↓reduceDIte]
  rw [dist_eq_norm]
  have hsq : ‖(hmem t ht).toLp (fun x => F (t, x)) - (hmem t0 ht0).toLp (fun x => F (t0, x))‖ ^ 2 ≤
      η ^ 2 * (volume K).toReal := by
    rw [l2_norm_sq_eq_integral]
    have hae : (fun x : Space3 =>
        ‖((hmem t ht).toLp (fun y => F (t, y)) - (hmem t0 ht0).toLp (fun y => F (t0, y))) x‖ ^ 2) =ᵐ[volume]
        (fun x : Space3 => ‖F (t, x) - F (t0, x)‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub ((hmem t ht).toLp _) ((hmem t0 ht0).toLp _),
        (hmem t ht).coeFn_toLp, (hmem t0 ht0).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [integral_congr_ae hae]
    have hpt : ∀ x : Space3, ‖F (t, x) - F (t0, x)‖ ^ 2 ≤ K.indicator (fun _ => η ^ 2) x := by
      intro x
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx]
        rcases Set.mem_iUnion₂.mp (hS_cov hx) with ⟨x0, hx0S, hxV⟩
        have hx0K : x0 ∈ K := hS_sub hx0S
        have htU : t ∈ U x0 hx0K := by
          have hmem_inter := hρ_sub ⟨hdist, ht⟩
          have h1 := Set.mem_iInter₂.mp hmem_inter x0 (hS_fin.mem_toFinset.mpr hx0S)
          simpa [hx0K] using h1
        have hxV' : x ∈ V x0 hx0K := by simpa [V', hx0K] using hxV
        exact pow_le_pow_left₀ (norm_nonneg _) (hUV x0 hx0K t htU x hxV').le 2
      · rw [hsupp t ht x hx, hsupp t0 ht0 x hx, sub_self, norm_zero]
        simp [Set.indicator_of_notMem hx]
    have hint_lhs : Integrable (fun x : Space3 => ‖F (t, x) - F (t0, x)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm ((hmem t ht).sub (hmem t0 ht0)).aestronglyMeasurable).mp
        ((hmem t ht).sub (hmem t0 ht0))
    have hint_rhs : Integrable (K.indicator (fun _ : Space3 => η ^ 2)) volume :=
      (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
    calc ∫ x : Space3, ‖F (t, x) - F (t0, x)‖ ^ 2
        ≤ ∫ x : Space3, K.indicator (fun _ => η ^ 2) x := integral_mono hint_lhs hint_rhs hpt
      _ = (volume K).toReal * η ^ 2 := by
          rw [integral_indicator hK.measurableSet, setIntegral_const, Measure.real, smul_eq_mul]
      _ = η ^ 2 * (volume K).toReal := mul_comm _ _
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη_pos.le] at hsqrt
  have hlt : η * Real.sqrt (volume K).toReal < δ := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hsqrt hlt

private lemma rescaledTest_derivs_contOn_and_supp
    (a : ℝ) (x0 : Space3) {ε R_test : ℝ} (hε : 0 < ε) (hR_ge1 : 1 ≤ R_test)
    {ηl : Space3 → Space3} (hηl_sm : ContDiff ℝ ∞ ηl)
    (hηl_supp : tsupport ηl ⊆ Metric.ball (0 : Space3) R_test) :
    let H : ℝ × Space3 → Space3 := fun p => rescaledTest a x0 ηl p.1 p.2
    let K : Set Space3 := Metric.closedBall x0 R_test
    ContDiffOn ℝ ∞ H (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc ε 1, ∀ x ∉ K, H (t, x) = 0) ∧
    ContinuousOn (fun p : ℝ × Space3 => timeDerivVec H p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    (∀ k i : Fin 3, ContinuousOn (fun p : ℝ × Space3 => partialDerivScalar k (fun y => H (p.1, y) i) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
    ContinuousOn (fun p : ℝ × Space3 => laplacianVec (fun y => H (p.1, y)) p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc ε 1, ∀ x ∉ K, timeDerivVec H t x = 0) ∧
    (∀ k i : Fin 3, ∀ t ∈ Set.Icc ε 1, ∀ x ∉ K, partialDerivScalar k (fun y => H (t, y) i) x = 0) ∧
    (∀ t ∈ Set.Icc ε 1, ∀ x ∉ K, laplacianVec (fun y => H (t, y)) x = 0) ∧
    (∀ k i : Fin 3, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : Space3,
      partialDerivScalar k (fun y => H (t, y) i) x = fderiv ℝ (fun p : ℝ × Space3 => H p i) (t, x) (0, basis3 k)) := by
  dsimp only
  let H : ℝ × Space3 → Space3 := fun p => rescaledTest a x0 ηl p.1 p.2
  let K : Set Space3 := Metric.closedBall x0 R_test
  have hH_smooth : ContDiffOn ℝ ∞ H (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := rescaledTest_contDiffOn a x0 hηl_sm
  have hopenU : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  have hH_supp : ∀ t ∈ Set.Icc ε 1, ∀ x ∉ K, H (t, x) = 0 := by
    intro t ht x hx
    dsimp [H, rescaledTest]
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr (lt_of_lt_of_le hε ht.1)
    have hst_le1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht.2
    have hnot : (Real.sqrt t)⁻¹ • (x - x0) ∉ tsupport ηl := by
      intro hmem
      have hlt : ‖(Real.sqrt t)⁻¹ • (x - x0)‖ < R_test := by
        simpa [Metric.mem_ball, dist_zero_right] using hηl_supp hmem
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le), inv_mul_lt_iff₀ hst] at hlt
      have hle : ‖x - x0‖ ≤ R_test := by nlinarith [hR_ge1]
      exact hx (by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hle)
    rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
  have hdt_eq : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : Space3,
      timeDerivVec H t x = fderiv ℝ H (t, x) (1, 0) := by
    intro t ht x; unfold timeDerivVec
    have hdH : HasFDerivAt H (fderiv ℝ H (t, x)) (t, x) :=
      ((hH_smooth.contDiffAt (hopenU.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasDerivAt (fun s : ℝ => (s, x)) (1, (0 : Space3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hdH.comp_hasDerivAt t hlin).deriv
  have hdx_eq : ∀ (k i : Fin 3) (t : ℝ), t ∈ Set.Ioi (0 : ℝ) → ∀ x : Space3,
      partialDerivScalar k (fun y => H (t, y) i) x =
        fderiv ℝ (fun p : ℝ × Space3 => H p i) (t, x) (0, basis3 k) := by
    intro k i t ht x; unfold partialDerivScalar
    have hHi : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => H p i) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (proj_contDiff i).comp_contDiffOn hH_smooth
    have hdHi : HasFDerivAt (fun p : ℝ × Space3 => H p i)
        (fderiv ℝ (fun p : ℝ × Space3 => H p i) (t, x)) (t, x) :=
      ((hHi.contDiffAt (hopenU.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasFDerivAt (fun y : Space3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ Space3) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp := (hdHi.comp x hlin).fderiv
    change fderiv ℝ ((fun p : ℝ × Space3 => H p i) ∘ fun y : Space3 => (t, y)) x (basis3 k) = _
    rw [hcomp]; rfl
  have hdt_cont : ContinuousOn (fun p : ℝ × Space3 => timeDerivVec H p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have hfd : ContinuousOn (fun p : ℝ × Space3 => fderiv ℝ H p (1, 0))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun p hp =>
      ((ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).continuous.continuousAt.comp
        (((hH_smooth.contDiffAt (hopenU.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).continuousAt)).continuousWithinAt
    exact hfd.congr fun p hp => hdt_eq p.1 hp.1 p.2
  have hdx_cont : ∀ (k i : Fin 3), ContinuousOn
      (fun p : ℝ × Space3 => partialDerivScalar k (fun y => H (p.1, y) i) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    intro k i
    have hHi : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => H p i) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (proj_contDiff i).comp_contDiffOn hH_smooth
    have hfd : ContinuousOn (fun p : ℝ × Space3 => fderiv ℝ (fun q => H q i) p (0, basis3 k))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun p hp =>
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).continuous.continuousAt.comp
        (((hHi.contDiffAt (hopenU.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).continuousAt)).continuousWithinAt
    exact hfd.congr fun p hp => hdx_eq k i p.1 hp.1 p.2
  have hlap_cont : ContinuousOn (fun p : ℝ × Space3 => laplacianVec (fun y => H (p.1, y)) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    unfold laplacianVec laplacianScalar divVec gradScalar
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => continuousOn_finsetSum Finset.univ fun k _ => ?_)
    have hHi : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => H p i) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (proj_contDiff i).comp_contDiffOn hH_smooth
    have hdk : ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => fderiv ℝ (fun q => H q i) p (0, basis3 k))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun p hp =>
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).contDiff.contDiffAt.comp p
        ((hHi.contDiffAt (hopenU.mem_nhds hp)).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
    have hfd2 : ContinuousOn (fun p : ℝ × Space3 =>
        fderiv ℝ (fun r => fderiv ℝ (fun q => H q i) r (0, basis3 k)) p (0, basis3 k))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun p hp =>
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).continuous.continuousAt.comp
        (((hdk.contDiffAt (hopenU.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).continuousAt)).continuousWithinAt
    refine hfd2.congr fun p hp => ?_
    change partialDerivScalar k (fun y => partialDerivScalar k (fun z => H (p.1, z) i) y) p.2 = _
    have heq_fn : (fun y : Space3 => partialDerivScalar k (fun z => H (p.1, z) i) y) =
        fun y => fderiv ℝ (fun q => H q i) (p.1, y) (0, basis3 k) := funext fun y => hdx_eq k i p.1 hp.1 y
    rw [heq_fn]
    unfold partialDerivScalar
    have hd1 : HasFDerivAt (fun r : ℝ × Space3 => fderiv ℝ (fun q => H q i) r (0, basis3 k))
        (fderiv ℝ (fun r => fderiv ℝ (fun q => H q i) r (0, basis3 k)) p) p :=
      ((hdk.contDiffAt (hopenU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasFDerivAt (fun y : Space3 => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ Space3) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := (hd1.comp p.2 hlin).fderiv
    change fderiv ℝ ((fun r => fderiv ℝ (fun q => H q i) r (0, basis3 k)) ∘ fun y => (p.1, y)) p.2 (basis3 k) = _
    rw [hcomp]; rfl
  have hdx_supp : ∀ (k i : Fin 3) (t : ℝ), t ∈ Set.Icc ε 1 → ∀ x ∉ K,
      partialDerivScalar k (fun y => H (t, y) i) x = 0 := by
    intro k i t ht x hx
    have heq : (fun y : Space3 => H (t, y) i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(Metric.isClosed_closedBall (x := x0) (ε := R_test)).isOpen_compl.mem_nhds hx] with y hy
      simp [hH_supp t ht y hy]
    unfold partialDerivScalar; rw [heq.fderiv_eq, fderiv_const_apply]; simp
  have hlap_supp : ∀ t ∈ Set.Icc ε 1, ∀ x ∉ K, laplacianVec (fun y => H (t, y)) x = 0 := by
    intro t ht x hx
    ext i
    change ∑ k : Fin 3, partialDerivScalar k (fun y => partialDerivScalar k (fun z => H (t, z) i) y) x = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    have heq : (fun y : Space3 => partialDerivScalar k (fun z => H (t, z) i) y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(Metric.isClosed_closedBall (x := x0) (ε := R_test)).isOpen_compl.mem_nhds hx] with y hy
      exact hdx_supp k i t ht y hy
    change fderiv ℝ (fun y : Space3 => partialDerivScalar k (fun z => H (t, z) i) y) x (basis3 k) = 0
    rw [heq.fderiv_eq, fderiv_const_apply]; simp
  have hdt_supp : ∀ t ∈ Set.Icc ε 1, ∀ x ∉ K, timeDerivVec H t x = 0 := by
    intro t ht x hx
    have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
    have hgt : R_test < ‖x - x0‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm, not_le] using hx
    have hne : (fun s : ℝ => H (s, x)) =ᶠ[𝓝 t] (fun _ => (0 : Space3)) := by
      have hopen_s : IsOpen {s : ℝ | 0 < s ∧ Real.sqrt s * R_test < ‖x - x0‖} :=
        isOpen_Ioi.inter (isOpen_lt (Real.continuous_sqrt.mul continuous_const) continuous_const)
      have ht_in : t ∈ {s : ℝ | 0 < s ∧ Real.sqrt s * R_test < ‖x - x0‖} := by
        refine ⟨ht_pos, ?_⟩
        have hst_le1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht.2
        nlinarith [hR_ge1]
      filter_upwards [hopen_s.mem_nhds ht_in] with s hs
      dsimp [H, rescaledTest]
      have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
      have hnot : (Real.sqrt s)⁻¹ • (x - x0) ∉ tsupport ηl := by
        intro hmem
        have hlt : ‖(Real.sqrt s)⁻¹ • (x - x0)‖ < R_test := by
          simpa [Metric.mem_ball, dist_zero_right] using hηl_supp hmem
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hss.le), inv_mul_lt_iff₀ hss] at hlt
        linarith [hs.2]
      rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
    unfold timeDerivVec; rw [hne.deriv_eq, deriv_const]
  exact ⟨hH_smooth, hH_supp, hdt_cont, hdx_cont, hlap_cont, hdt_supp, hdx_supp, hlap_supp, hdx_eq⟩

private lemma continuous_slice_of_continuousOn {E : Type*} [TopologicalSpace E]
    {f : ℝ → Space3 → E} {s : Set ℝ} {q : ℝ} (hq : q ∈ s)
    (hf : ContinuousOn (fun tx : ℝ × Space3 => f tx.1 tx.2) (s ×ˢ Set.univ)) :
    Continuous (fun x : Space3 => f q x) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hq, trivial⟩)

set_option maxHeartbeats 400000 in
private lemma rescaledProjCoord_comp_hasDerivWithinAt
    (c : CIJPProfileData) (a : ℝ)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    {w0 : EnergySpace} {ε h : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hh : 0 < h)
    {w : ℝ → EnergySpace} {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hsol : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p)
    (x0 : Space3) {R_test : ℝ} (hR_ge1 : 1 ≤ R_test)
    (ηl : Space3 → Space3) (hηl_sol : IsSmoothCompactSolenoidal ηl)
    (hηl_supp : tsupport ηl ⊆ Metric.ball (0 : Space3) R_test) :
    ∃ g_l : ℝ → ℝ, ∀ t ∈ Set.Icc ε 1,
      HasDerivWithinAt
        (fun q : ℝ => ∫ y : Space3, inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
          (ηl y))
        (g_l t) (Set.Icc ε 1) t := by
  let V := multiApproxProfile c θ cfg b
  let D := multiDefectTensor c θ cfg b
  rcases multiApproxProfile_continuousOn_and_bounded c θ cfg b hε hε1.le with ⟨hV_cont, _, _⟩
  rcases multiDefectTensor_continuousOn_and_memLp2 c θ cfg b hε hε1 with ⟨hD_cont, _⟩
  rcases mollify_sup_dist_le ker hh with ⟨Ch, hCh_pos, hCh⟩
  let K : Set Space3 := Metric.closedBall x0 R_test
  have hK_comp : IsCompact K := isCompact_closedBall x0 R_test
  have hsub_Icc : Set.Icc ε 1 ×ˢ (Set.univ : Set Space3) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    Set.prod_mono_left fun t ht => lt_of_lt_of_le hε ht.1
  have hopenU : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  let H : ℝ × Space3 → Space3 := fun p => rescaledTest a x0 ηl p.1 p.2
  rcases rescaledTest_derivs_contOn_and_supp a x0 hε hR_ge1 hηl_sol.1.1 hηl_supp with
    ⟨hH_smooth, hH_supp, hdt_cont, hdx_cont, hlap_cont, hdt_supp, hdx_supp, hlap_supp, hdx_eq⟩
  -- Define `F_l(q)` and `G_l(q)` on `[ε, 1]`.
  let F_l : ℝ → ℝ := fun q => ∫ x : Space3, inner ℝ ((w q).1 x) (H (q, x))
  let G_l : ℝ → ℝ := fun q =>
    -(∫ x : Space3, inner ℝ ((w q).1 x) (timeDerivVec H q x + laplacianVec (fun y => H (q, y)) x)) -
    ∑ i : Fin 3, ∑ k : Fin 3,
      ∫ x : Space3,
        (outerProd ((w q).1 x) (mollify ker h (w q).1 x) i k
          + outerProd ((w q).1 x) (V q x) i k
          + outerProd (V q x) ((w q).1 x) i k
          + D q x i k) * partialDerivScalar k (fun y => H (q, y) i) x
  -- Continuity of `F_l` on `[ε, 1]`.
  have hH_mem : ∀ q ∈ Set.Icc ε 1, MemLp (fun x => H (q, x)) 2 volume := fun q hq => by
    have hc : Continuous (fun x => H (q, x)) := by
      rw [← continuousOn_univ]
      exact (hH_smooth.continuousOn.mono hsub_Icc).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hq, trivial⟩)
    exact hc.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => hx (hH_supp q hq x hnot))
  have hF_cont : ContinuousOn F_l (Set.Icc ε 1) := by
    have hH_lp := continuousOn_toLp_of_compact hK_comp (hH_smooth.continuousOn.mono hsub_Icc) hH_supp hH_mem
    have hw_lp : ContinuousOn (fun q : ℝ => (w q).1) (Set.Icc ε 1) :=
      continuous_subtype_val.comp_continuousOn hsol.continuous_H
    have hinner_cont : ContinuousOn
        (fun q : ℝ => inner ℝ (w q).1 (if hq : q ∈ Set.Icc ε 1 then (hH_mem q hq).toLp (fun x => H (q, x)) else 0))
        (Set.Icc ε 1) := hw_lp.inner hH_lp
    refine hinner_cont.congr fun q hq => ?_
    simp only [hq, ↓reduceDIte]
    dsimp [F_l]
    rw [← integral_inner_eq_l2_inner]
    refine integral_congr_ae ?_
    filter_upwards [(hH_mem q hq).coeFn_toLp] with x hx; rw [hx]
  -- Continuity of `G_l` on `[ε, 1]`.
  have hG_cont : ContinuousOn G_l (Set.Icc ε 1) := by
    let T1 : ℝ × Space3 → Space3 := fun p => timeDerivVec H p.1 p.2 + laplacianVec (fun y => H (p.1, y)) p.2
    have hT1_cont : ContinuousOn T1 (Set.Icc ε 1 ×ˢ Set.univ) :=
      (hdt_cont.mono hsub_Icc).add (hlap_cont.mono hsub_Icc)
    have hT1_supp : ∀ q ∈ Set.Icc ε 1, ∀ x ∉ K, T1 (q, x) = 0 := fun q hq x hx => by
      dsimp [T1]; rw [hdt_supp q hq x hx, hlap_supp q hq x hx, add_zero]
    have hT1_mem : ∀ q ∈ Set.Icc ε 1, MemLp (fun x => T1 (q, x)) 2 volume := fun q hq => by
      have hc : Continuous (fun x => T1 (q, x)) := by
        rw [← continuousOn_univ]
        exact hT1_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hq, trivial⟩)
      exact hc.memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => hx (hT1_supp q hq x hnot))
    have hterm1 : ContinuousOn (fun q : ℝ => ∫ x : Space3, inner ℝ ((w q).1 x) (T1 (q, x))) (Set.Icc ε 1) := by
      have hlp := continuousOn_toLp_of_compact hK_comp hT1_cont hT1_supp hT1_mem
      have hw_lp : ContinuousOn (fun q : ℝ => (w q).1) (Set.Icc ε 1) :=
        continuous_subtype_val.comp_continuousOn hsol.continuous_H
      refine (hw_lp.inner hlp).congr fun q hq => ?_
      simp only [hq, ↓reduceDIte]
      rw [← integral_inner_eq_l2_inner]
      refine integral_congr_ae ?_
      filter_upwards [(hT1_mem q hq).coeFn_toLp] with x hx; rw [hx]
    have hpair_w : ∀ (j : Fin 3) (ψ : ℝ × Space3 → ℝ),
        ContinuousOn ψ (Set.Icc ε 1 ×ˢ Set.univ) →
        (∀ q ∈ Set.Icc ε 1, ∀ x ∉ K, ψ (q, x) = 0) →
        ContinuousOn (fun q : ℝ => ∫ x : Space3, ((w q).1 x j) * ψ (q, x)) (Set.Icc ε 1) := by
      intro j ψ hψ_cont hψ_supp
      let Ψ : ℝ × Space3 → Space3 := fun p => ψ p • basis3 j
      have hΨ_cont : ContinuousOn Ψ (Set.Icc ε 1 ×ˢ Set.univ) := hψ_cont.smul continuousOn_const
      have hΨ_supp : ∀ q ∈ Set.Icc ε 1, ∀ x ∉ K, Ψ (q, x) = 0 := fun q hq x hx => by
        dsimp [Ψ]; rw [hψ_supp q hq x hx, zero_smul]
      have hΨ_mem : ∀ q ∈ Set.Icc ε 1, MemLp (fun x => Ψ (q, x)) 2 volume := fun q hq => by
        have hc : Continuous (fun x => Ψ (q, x)) := by
          rw [← continuousOn_univ]
          exact hΨ_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hq, trivial⟩)
        exact hc.memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => hx (hΨ_supp q hq x hnot))
      have hlp := continuousOn_toLp_of_compact hK_comp hΨ_cont hΨ_supp hΨ_mem
      have hw_lp : ContinuousOn (fun q : ℝ => (w q).1) (Set.Icc ε 1) :=
        continuous_subtype_val.comp_continuousOn hsol.continuous_H
      refine (hw_lp.inner hlp).congr fun q hq => ?_
      simp only [hq, ↓reduceDIte]
      rw [← integral_inner_eq_l2_inner]
      refine integral_congr_ae ?_
      filter_upwards [(hΨ_mem q hq).coeFn_toLp] with x hx
      rw [hx]; dsimp [Ψ]; rw [real_inner_smul_right]
      have hb_inner : inner ℝ ((w q).1 x) (basis3 j) = (w q).1 x j := by
        simp [basis3, EuclideanSpace.inner_single_right]
      rw [hb_inner, mul_comm]
    have hmol_cont : ContinuousOn (fun p : ℝ × Space3 => mollify ker h (w p.1).1 p.2)
        (Set.Icc ε 1 ×ˢ Set.univ) := by
      intro p0 hp0
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      have hcont_x : ContinuousAt (mollify ker h (w p0.1).1) p0.2 :=
        (mollify_continuous ker hh (w p0.1).1).continuousAt
      rcases Metric.continuousAt_iff.mp hcont_x (δ / 2) (by positivity) with ⟨ρx, hρx, hball_x⟩
      have hcont_w := Metric.continuousWithinAt_iff.mp (hsol.continuous_H p0.1 hp0.1) (δ / (2 * Ch)) (by positivity)
      rcases hcont_w with ⟨ρt, hρt, hball_t⟩
      refine ⟨min ρt ρx, lt_min hρt hρx, fun p hp hdist => ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hdist
      have ht_lt : dist p.1 p0.1 < ρt := lt_of_lt_of_le hdist.1 (min_le_left _ _)
      have hx_lt : dist p.2 p0.2 < ρx := lt_of_lt_of_le hdist.2 (min_le_right _ _)
      rw [dist_eq_norm]
      calc ‖mollify ker h (w p.1).1 p.2 - mollify ker h (w p0.1).1 p0.2‖
          ≤ ‖mollify ker h (w p.1).1 p.2 - mollify ker h (w p0.1).1 p.2‖ +
            ‖mollify ker h (w p0.1).1 p.2 - mollify ker h (w p0.1).1 p0.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Ch * ‖(w p.1).1 - (w p0.1).1‖ + dist (mollify ker h (w p0.1).1 p.2) (mollify ker h (w p0.1).1 p0.2) := by
            rw [dist_eq_norm]; exact add_le_add (hCh _ _ p.2) le_rfl
        _ < Ch * (δ / (2 * Ch)) + δ / 2 := by
            have h1 : ‖(w p.1).1 - (w p0.1).1‖ < δ / (2 * Ch) := by
              simpa [dist_eq_norm] using hball_t hp.1 ht_lt
            have h2 : dist (mollify ker h (w p0.1).1 p.2) (mollify ker h (w p0.1).1 p0.2) < δ / 2 :=
              hball_x hx_lt
            have h3 : Ch * ‖(w p.1).1 - (w p0.1).1‖ < Ch * (δ / (2 * Ch)) :=
              mul_lt_mul_of_pos_left h1 hCh_pos
            linarith
        _ = δ := by field_simp [hCh_pos.ne']; ring
    refine hterm1.neg.sub (continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun k _ => ?_)
    let dH : ℝ × Space3 → ℝ := fun p => partialDerivScalar k (fun y => H (p.1, y) i) p.2
    have hdH_cont : ContinuousOn dH (Set.Icc ε 1 ×ˢ Set.univ) := (hdx_cont k i).mono hsub_Icc
    have hdH_supp : ∀ q ∈ Set.Icc ε 1, ∀ x ∉ K, dH (q, x) = 0 := fun q hq x hx => hdx_supp k i q hq x hx
    have hc_a : ContinuousOn (fun q : ℝ =>
        ∫ x : Space3, ((w q).1 x i) * (mollify ker h (w q).1 x k * dH (q, x))) (Set.Icc ε 1) :=
      hpair_w i (fun p => mollify ker h (w p.1).1 p.2 k * dH p)
        (((EuclideanSpace.proj k).continuous.comp_continuousOn hmol_cont).mul hdH_cont)
        (fun q hq x hx => by rw [hdH_supp q hq x hx, mul_zero])
    have hc_b : ContinuousOn (fun q : ℝ =>
        ∫ x : Space3, ((w q).1 x i) * (V q x k * dH (q, x))) (Set.Icc ε 1) :=
      hpair_w i (fun p => V p.1 p.2 k * dH p)
        (((EuclideanSpace.proj k).continuous.comp_continuousOn (hV_cont.mono hsub_Icc)).mul hdH_cont)
        (fun q hq x hx => by rw [hdH_supp q hq x hx, mul_zero])
    have hc_c : ContinuousOn (fun q : ℝ =>
        ∫ x : Space3, ((w q).1 x k) * (V q x i * dH (q, x))) (Set.Icc ε 1) :=
      hpair_w k (fun p => V p.1 p.2 i * dH p)
        (((EuclideanSpace.proj i).continuous.comp_continuousOn (hV_cont.mono hsub_Icc)).mul hdH_cont)
        (fun q hq x hx => by rw [hdH_supp q hq x hx, mul_zero])
    have hc_d : ContinuousOn (fun q : ℝ => ∫ x : Space3, D q x i k * dH (q, x)) (Set.Icc ε 1) :=
      continuousOn_setIntegral_compact hK_comp
        (F := fun p : ℝ × Space3 => D p.1 p.2 i k * dH p)
        (((hD_cont i k).mono hsub_Icc).mul hdH_cont)
        (fun q hq x hx => by dsimp only; rw [hdH_supp q hq x hx, mul_zero])
    refine (((hc_a.add hc_b).add hc_c).add hc_d).congr fun q hq => ?_
    have hint_pair : ∀ (j : Fin 3) (ψ : Space3 → ℝ), Continuous ψ → (∀ x ∉ K, ψ x = 0) →
        Integrable (fun x : Space3 => (w q).1 x j * ψ x) volume := by
      intro j ψ hψc hψs
      have hψc' : Continuous (fun x : Space3 => ψ x • basis3 j) := hψc.smul continuous_const
      have hψm : MemLp (fun x : Space3 => ψ x • basis3 j) 2 volume :=
        hψc'.memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => by
            apply hx; dsimp only; rw [hψs x hnot, zero_smul])
      exact (L2.integrable_inner (w q).1 (hψm.toLp _)).congr (by
        filter_upwards [hψm.coeFn_toLp] with x hx
        rw [hx, real_inner_smul_right,
          show inner ℝ ((w q).1 x) (basis3 j) = (w q).1 x j by simp [basis3, EuclideanSpace.inner_single_right],
          mul_comm])
    have hdH_qc : Continuous (fun x => dH (q, x)) :=
      continuous_slice_of_continuousOn (f := fun t x => dH (t, x)) hq hdH_cont
    have hV_qc : Continuous (fun x => V q x) :=
      continuous_slice_of_continuousOn (f := V) (lt_of_lt_of_le hε hq.1) hV_cont
    have hD_qc : Continuous (fun x => D q x i k) :=
      continuous_slice_of_continuousOn (f := fun t x => D t x i k) (lt_of_lt_of_le hε hq.1) (hD_cont i k)
    have ha_int : Integrable (fun x => (w q).1 x i * (mollify ker h (w q).1 x k * dH (q, x))) volume :=
      hint_pair i (fun x => mollify ker h (w q).1 x k * dH (q, x))
        (((EuclideanSpace.proj k).continuous.comp (mollify_continuous ker hh (w q).1)).mul hdH_qc)
        (fun x hx => by rw [hdH_supp q hq x hx, mul_zero])
    have hb_int : Integrable (fun x => (w q).1 x i * (V q x k * dH (q, x))) volume :=
      hint_pair i (fun x => V q x k * dH (q, x))
        (((EuclideanSpace.proj k).continuous.comp hV_qc).mul hdH_qc)
        (fun x hx => by rw [hdH_supp q hq x hx, mul_zero])
    have hc_int : Integrable (fun x => (w q).1 x k * (V q x i * dH (q, x))) volume :=
      hint_pair k (fun x => V q x i * dH (q, x))
        (((EuclideanSpace.proj i).continuous.comp hV_qc).mul hdH_qc)
        (fun x hx => by rw [hdH_supp q hq x hx, mul_zero])
    have hd_int : Integrable (fun x => D q x i k * dH (q, x)) volume := by
      have hDc : Continuous (fun x => D q x i k * dH (q, x)) := hD_qc.mul hdH_qc
      exact hDc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => by
          apply hx; dsimp only; rw [hdH_supp q hq x hnot, mul_zero])
    have hfun_eq : (fun x =>
        (outerProd ((w q).1 x) (mollify ker h (w q).1 x) i k
          + outerProd ((w q).1 x) (V q x) i k
          + outerProd (V q x) ((w q).1 x) i k
          + D q x i k) * dH (q, x)) =
        fun x =>
          (((w q).1 x i * (mollify ker h (w q).1 x k * dH (q, x)) +
            (w q).1 x i * (V q x k * dH (q, x))) +
            (w q).1 x k * (V q x i * dH (q, x))) +
            D q x i k * dH (q, x) := by
      ext x; unfold outerProd; ring
    have hab_int : Integrable (fun x =>
        (w q).1 x i * (mollify ker h (w q).1 x k * dH (q, x)) +
        (w q).1 x i * (V q x k * dH (q, x))) volume := ha_int.add hb_int
    have habc_int : Integrable (fun x =>
        ((w q).1 x i * (mollify ker h (w q).1 x k * dH (q, x)) +
          (w q).1 x i * (V q x k * dH (q, x))) +
        (w q).1 x k * (V q x i * dH (q, x))) volume := hab_int.add hc_int
    change ∫ x, (_ + _ + _ + _) * dH (q, x) = _
    dsimp only [Pi.add_apply]
    rw [hfun_eq, integral_add habc_int hd_int, integral_add hab_int hc_int, integral_add ha_int hb_int]
  -- Define `H_l(q) := F_l(ε) + ∫ s in ε..q, G_ext s` via continuous extension `G_ext` of `-G_l`.
  let G_ext : ℝ → ℝ := fun s => -G_l (max ε (min 1 s))
  have hG_ext_cont : Continuous G_ext := by
    refine hG_cont.neg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun s => ?_
    exact ⟨le_max_left _ _, max_le hε1.le (min_le_left _ _)⟩
  have hG_ext_eq : ∀ s ∈ Set.Icc ε 1, G_ext s = -G_l s := fun s hs => by
    dsimp [G_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let H_l : ℝ → ℝ := fun q => F_l ε + ∫ s in ε..q, G_ext s
  have hH_l_deriv : ∀ q ∈ Set.Icc ε 1, HasDerivWithinAt H_l (-G_l q) (Set.Icc ε 1) q := by
    intro q hq
    have h1 : HasDerivAt (fun t => ∫ s in ε..t, G_ext s) (G_ext q) q :=
      intervalIntegral.integral_hasDerivAt_right (hG_ext_cont.intervalIntegrable ε q)
        (hG_ext_cont.stronglyMeasurableAtFilter volume (nhds q)) hG_ext_cont.continuousAt
    rw [hG_ext_eq q hq] at h1
    simpa [H_l] using (h1.const_add (F_l ε)).hasDerivWithinAt
  have hH_l_cont : ContinuousOn H_l (Set.Icc ε 1) :=
    fun q hq => (hH_l_deriv q hq).continuousWithinAt
  have hFH_eq : ∀ q ∈ Set.Icc ε 1, F_l q = H_l q := by
    have hdiff_zero := du_bois_reymond_1d hε1 (hF_cont.sub hH_l_cont)
      (by dsimp [H_l]; simp) fun φ hφ_sm hφ_comp hφ_sub => ?_
    · intro q hq
      have h0 : F_l q - H_l q = 0 := hdiff_zero q hq
      linarith
    · let η_st : ℝ × Space3 → Space3 := fun p => φ p.1 • H p
      have hη_st_sm : ContDiff ℝ ∞ η_st := by
        rw [contDiff_iff_contDiffAt]
        intro p
        by_cases hp : 0 < p.1
        · exact (hφ_sm.contDiffAt.comp p contDiffAt_fst).smul
            (hH_smooth.contDiffAt (hopenU.mem_nhds ⟨hp, trivial⟩))
        · have hnot : p.1 ∉ tsupport φ := fun hm => hp (lt_trans hε (hφ_sub hm).1)
          have heq : η_st =ᶠ[𝓝 p] (fun _ => (0 : Space3)) := by
            have hopen : IsOpen ((tsupport φ)ᶜ ×ˢ (Set.univ : Set Space3)) :=
              (isClosed_tsupport φ).isOpen_compl.prod isOpen_univ
            filter_upwards [hopen.mem_nhds ⟨hnot, trivial⟩] with q hq
            dsimp [η_st]
            rw [image_eq_zero_of_notMem_tsupport hq.1, zero_smul]
          exact contDiffAt_const.congr_of_eventuallyEq heq
      have hη_st_tsupp : tsupport η_st ⊆ tsupport φ ×ˢ K := by
        refine closure_minimal ?_ ((isClosed_tsupport φ).prod hK_comp.isClosed)
        intro p hp
        have h1 : p.1 ∈ tsupport φ := by
          by_contra hnot
          apply hp; dsimp [η_st]; rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
        have h2 : p.2 ∈ K := by
          by_contra hnot
          apply hp; dsimp [η_st]
          have hHp : H p = 0 := hH_supp p.1 (Set.Ioo_subset_Icc_self (hφ_sub h1)) p.2 hnot
          rw [hHp, smul_zero]
        exact ⟨h1, h2⟩
      have hη_st_comp : HasCompactSupport η_st :=
        HasCompactSupport.of_support_subset_isCompact (hφ_comp.isCompact.prod hK_comp)
          (Set.Subset.trans (subset_tsupport _) hη_st_tsupp)
      have hη_st_oo : tsupport η_st ⊆ Set.Ioo ε 1 ×ˢ Set.univ :=
        Set.Subset.trans hη_st_tsupp (Set.prod_mono hφ_sub (Set.subset_univ _))
      have hdist := hsol.distributional_eq η_st hη_st_sm hη_st_comp hη_st_oo
      have hslice : ∀ t ∈ Set.Ioo ε 1,
          (∫ x : Space3,
            (-inner ℝ ((w t).1 x) (timeDerivVec η_st t x + laplacianVec (fun y => η_st (t, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                    + outerProd ((w t).1 x) (V t x) i k
                    + outerProd (V t x) ((w t).1 x) i k
                    + D t x i k) *
                    partialDerivScalar k (fun y => η_st (t, y) i) x
              - p t x * divVec (fun y => η_st (t, y)) x)) =
          -(deriv φ t * F_l t) + φ t * G_l t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hε ht.1
        have ht_Icc : t ∈ Set.Icc ε 1 := Set.Ioo_subset_Icc_self ht
        have hdt_η : ∀ x : Space3,
            timeDerivVec η_st t x = deriv φ t • H (t, x) + φ t • timeDerivVec H t x := by
          intro x; unfold timeDerivVec
          have hd1 : HasDerivAt φ (deriv φ t) t := (hφ_sm.differentiable (by simp) t).hasDerivAt
          have hd2 : HasDerivAt (fun s => H (s, x)) (timeDerivVec H t x) t := by
            have hds : DifferentiableAt ℝ (fun s => H (s, x)) t := by
              have hdH : HasFDerivAt H (fderiv ℝ H (t, x)) (t, x) :=
                ((hH_smooth.contDiffAt (hopenU.mem_nhds (x := (t, x)) ⟨ht_pos, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
              have hlin : HasDerivAt (fun s : ℝ => (s, x)) (1, (0 : Space3)) t :=
                (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
              exact (hdH.comp_hasDerivAt t hlin).differentiableAt
            exact hds.hasDerivAt
          have h1 := (hd1.smul hd2).deriv
          change deriv (fun s => φ s • H (s, x)) t = deriv φ t • H (t, x) + φ t • timeDerivVec H t x
          rw [add_comm]; exact h1
        have hdx_η : ∀ (k i : Fin 3) (x : Space3),
            partialDerivScalar k (fun y => η_st (t, y) i) x =
              φ t * partialDerivScalar k (fun y => H (t, y) i) x := by
          intro k i x; unfold partialDerivScalar
          have hd : DifferentiableAt ℝ (fun y : Space3 => H (t, y) i) x := by
            have hdH := (hH_smooth.contDiffAt (hopenU.mem_nhds (x := (t, x)) ⟨ht_pos, trivial⟩)).differentiableAt (by simp)
            exact ((EuclideanSpace.proj i).differentiableAt.comp (t, x) hdH).comp x
              ((differentiableAt_const t).prodMk differentiableAt_id)
          have hcomp := (hd.hasFDerivAt.const_mul (φ t)).fderiv
          have hfun : (fun y : Space3 => η_st (t, y) i) = fun y => φ t * H (t, y) i := by
            ext y; simp [η_st, PiLp.smul_apply, smul_eq_mul]
          rw [hfun, hcomp]; simp [smul_eq_mul]
        have hdiv_η : ∀ x : Space3, divVec (fun y => η_st (t, y)) x = 0 := by
          intro x; unfold divVec
          simp_rw [hdx_η, ← Finset.mul_sum]
          change φ t * divVec (fun y => rescaledTest a x0 ηl t y) x = 0
          rw [rescaledTest_div_zero a x0 hηl_sol ht_pos x, mul_zero]
        have hlap_η : ∀ x : Space3,
            laplacianVec (fun y => η_st (t, y)) x = φ t • laplacianVec (fun y => H (t, y)) x := by
          intro x; ext i
          change ∑ k : Fin 3, partialDerivScalar k (fun y => partialDerivScalar k (fun z => η_st (t, z) i) y) x =
            φ t * ∑ k : Fin 3, partialDerivScalar k (fun y => partialDerivScalar k (fun z => H (t, z) i) y) x
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have heq : (fun y : Space3 => partialDerivScalar k (fun z => η_st (t, z) i) y) =
              fun y => φ t * partialDerivScalar k (fun z => H (t, z) i) y := funext (hdx_η k i)
          rw [heq]
          have hHi : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => H q i) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
            (proj_contDiff i).comp_contDiffOn hH_smooth
          have hdk : ContDiffOn ℝ ∞ (fun q : ℝ × Space3 => fderiv ℝ (fun r => H r i) q (0, basis3 k))
              (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun q hq =>
            ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).contDiff.contDiffAt.comp q
              ((hHi.contDiffAt (hopenU.mem_nhds hq)).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
          have hd : DifferentiableAt ℝ (fun y : Space3 => partialDerivScalar k (fun z => H (t, z) i) y) x := by
            have heq2 : (fun y : Space3 => partialDerivScalar k (fun z => H (t, z) i) y) =
                fun y => fderiv ℝ (fun r => H r i) (t, y) (0, basis3 k) := funext fun y => hdx_eq k i t ht_pos y
            rw [heq2]
            exact ((hdk.contDiffAt (hopenU.mem_nhds (x := (t, x)) ⟨ht_pos, trivial⟩)).differentiableAt (by simp)).comp x
              ((differentiableAt_const t).prodMk differentiableAt_id)
          change fderiv ℝ (fun y : Space3 => φ t * partialDerivScalar k (fun z => H (t, z) i) y) x (basis3 k) =
            φ t * fderiv ℝ (fun y : Space3 => partialDerivScalar k (fun z => H (t, z) i) y) x (basis3 k)
          rw [(hd.hasFDerivAt.const_mul (φ t)).fderiv]; simp [smul_eq_mul]
        have hrew : (fun x : Space3 =>
            (-inner ℝ ((w t).1 x) (timeDerivVec η_st t x + laplacianVec (fun y => η_st (t, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                    + outerProd ((w t).1 x) (V t x) i k
                    + outerProd (V t x) ((w t).1 x) i k
                    + D t x i k) *
                    partialDerivScalar k (fun y => η_st (t, y) i) x
              - p t x * divVec (fun y => η_st (t, y)) x)) =
            fun x =>
              (-(deriv φ t) * inner ℝ ((w t).1 x) (H (t, x))) +
              (-(φ t) * inner ℝ ((w t).1 x) (timeDerivVec H t x + laplacianVec (fun y => H (t, y)) x)) +
              ∑ i : Fin 3, ∑ k : Fin 3,
                (-(φ t)) * ((outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                  + outerProd ((w t).1 x) (V t x) i k
                  + outerProd (V t x) ((w t).1 x) i k
                  + D t x i k) * partialDerivScalar k (fun y => H (t, y) i) x) := by
          ext x
          rw [hdt_η x, hlap_η x, hdiv_η x, mul_zero, sub_zero]
          simp_rw [hdx_η]
          rw [show deriv φ t • H (t, x) + φ t • timeDerivVec H t x + φ t • laplacianVec (fun y => H (t, y)) x =
              deriv φ t • H (t, x) + φ t • (timeDerivVec H t x + laplacianVec (fun y => H (t, y)) x) by
                rw [smul_add]; abel,
            inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hsum_neg : -(∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                + outerProd ((w t).1 x) (V t x) i k
                + outerProd (V t x) ((w t).1 x) i k
                + D t x i k) * (φ t * partialDerivScalar k (fun y => H (t, y) i) x)) =
              ∑ i : Fin 3, ∑ k : Fin 3,
                (-(φ t)) * ((outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                  + outerProd ((w t).1 x) (V t x) i k
                  + outerProd (V t x) ((w t).1 x) i k
                  + D t x i k) * partialDerivScalar k (fun y => H (t, y) i) x) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          linarith
        rw [hrew]
        have hint1 : Integrable (fun x : Space3 => inner ℝ ((w t).1 x) (H (t, x))) volume := by
          have h1 := L2.integrable_inner (𝕜 := ℝ) (w t).1 ((hH_mem t ht_Icc).toLp (fun x => H (t, x)))
          exact h1.congr (by filter_upwards [(hH_mem t ht_Icc).coeFn_toLp] with x hx; rw [hx])
        have hT1_m : MemLp (fun x : Space3 => timeDerivVec H t x + laplacianVec (fun y => H (t, y)) x) 2 volume := by
          have hc : Continuous (fun x => timeDerivVec H t x + laplacianVec (fun y => H (t, y)) x) :=
            (continuous_slice_of_continuousOn (f := fun s x => timeDerivVec H s x) ht_pos hdt_cont).add
              (continuous_slice_of_continuousOn (f := fun s x => laplacianVec (fun y => H (s, y)) x) ht_pos hlap_cont)
          exact hc.memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => by
              apply hx; dsimp only; rw [hdt_supp t ht_Icc x hnot, hlap_supp t ht_Icc x hnot, add_zero])
        have hint2 : Integrable (fun x : Space3 =>
            inner ℝ ((w t).1 x) (timeDerivVec H t x + laplacianVec (fun y => H (t, y)) x)) volume := by
          have h1 := L2.integrable_inner (𝕜 := ℝ) (w t).1 (hT1_m.toLp _)
          exact h1.congr (by filter_upwards [hT1_m.coeFn_toLp] with x hx; rw [hx])
        have hint3 : ∀ i k : Fin 3, Integrable (fun x : Space3 =>
            (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
              + outerProd ((w t).1 x) (V t x) i k
              + outerProd (V t x) ((w t).1 x) i k
              + D t x i k) * partialDerivScalar k (fun y => H (t, y) i) x) volume := by
          intro i k
          have hdH_qc : Continuous (fun x => partialDerivScalar k (fun y => H (t, y) i) x) :=
            continuous_slice_of_continuousOn (f := fun s x => partialDerivScalar k (fun y => H (s, y) i) x) ht_pos (hdx_cont k i)
          have hV_qc : Continuous (fun x => V t x) :=
            continuous_slice_of_continuousOn (f := V) ht_pos hV_cont
          have hD_qc : Continuous (fun x => D t x i k) :=
            continuous_slice_of_continuousOn (f := fun s x => D s x i k) ht_pos (hD_cont i k)
          have hint_p : ∀ (j : Fin 3) (ψ : Space3 → ℝ), Continuous ψ → (∀ x ∉ K, ψ x = 0) →
              Integrable (fun x : Space3 => (w t).1 x j * ψ x) volume := by
            intro j ψ hψc hψs
            have hψc' : Continuous (fun x : Space3 => ψ x • basis3 j) := hψc.smul continuous_const
            have hψm : MemLp (fun x : Space3 => ψ x • basis3 j) 2 volume :=
              hψc'.memLp_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => by
                  apply hx; dsimp only; rw [hψs x hnot, zero_smul])
            exact (L2.integrable_inner (w t).1 (hψm.toLp _)).congr (by
              filter_upwards [hψm.coeFn_toLp] with x hx
              rw [hx, real_inner_smul_right,
                show inner ℝ ((w t).1 x) (basis3 j) = (w t).1 x j by simp [basis3, EuclideanSpace.inner_single_right],
                mul_comm])
          have ha_i := hint_p i (fun x => mollify ker h (w t).1 x k * partialDerivScalar k (fun y => H (t, y) i) x)
            (((EuclideanSpace.proj k).continuous.comp (mollify_continuous ker hh (w t).1)).mul hdH_qc)
            (fun x hx => by rw [hdx_supp k i t ht_Icc x hx, mul_zero])
          have hb_i := hint_p i (fun x => V t x k * partialDerivScalar k (fun y => H (t, y) i) x)
            (((EuclideanSpace.proj k).continuous.comp hV_qc).mul hdH_qc)
            (fun x hx => by rw [hdx_supp k i t ht_Icc x hx, mul_zero])
          have hc_i := hint_p k (fun x => V t x i * partialDerivScalar k (fun y => H (t, y) i) x)
            (((EuclideanSpace.proj i).continuous.comp hV_qc).mul hdH_qc)
            (fun x hx => by rw [hdx_supp k i t ht_Icc x hx, mul_zero])
          have hd_i : Integrable (fun x => D t x i k * partialDerivScalar k (fun y => H (t, y) i) x) volume := by
            have hDc : Continuous (fun x => D t x i k * partialDerivScalar k (fun y => H (t, y) i) x) :=
              hD_qc.mul hdH_qc
            exact hDc.integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => by
                apply hx; dsimp only; rw [hdx_supp k i t ht_Icc x hnot, mul_zero])
          have heq_f : (fun x =>
              (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                + outerProd ((w t).1 x) (V t x) i k
                + outerProd (V t x) ((w t).1 x) i k
                + D t x i k) * partialDerivScalar k (fun y => H (t, y) i) x) =
              fun x =>
                (((w t).1 x i * (mollify ker h (w t).1 x k * partialDerivScalar k (fun y => H (t, y) i) x) +
                  (w t).1 x i * (V t x k * partialDerivScalar k (fun y => H (t, y) i) x)) +
                  (w t).1 x k * (V t x i * partialDerivScalar k (fun y => H (t, y) i) x)) +
                  D t x i k * partialDerivScalar k (fun y => H (t, y) i) x := by
            ext x; unfold outerProd; ring
          rw [heq_f]; exact ((ha_i.add hb_i).add hc_i).add hd_i
        have hint3_sum : Integrable (fun x : Space3 =>
            ∑ i : Fin 3, ∑ k : Fin 3, (-(φ t)) * ((outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
              + outerProd ((w t).1 x) (V t x) i k
              + outerProd (V t x) ((w t).1 x) i k
              + D t x i k) * partialDerivScalar k (fun y => H (t, y) i) x)) volume :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint3 i k).const_mul _
        have hint12 : Integrable (fun x : Space3 =>
            (-(deriv φ t) * inner ℝ ((w t).1 x) (H (t, x))) +
            (-(φ t) * inner ℝ ((w t).1 x) (timeDerivVec H t x + laplacianVec (fun y => H (t, y)) x))) volume :=
          (hint1.const_mul _).add (hint2.const_mul _)
        rw [integral_add hint12 hint3_sum,
          integral_add (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint3 i k).const_mul _]
        have hsum_eq : ∑ i : Fin 3, ∫ x : Space3, ∑ k : Fin 3,
            (-(φ t)) * ((outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
              + outerProd ((w t).1 x) (V t x) i k
              + outerProd (V t x) ((w t).1 x) i k
              + D t x i k) * partialDerivScalar k (fun y => H (t, y) i) x) =
            (-(φ t)) * ∑ i : Fin 3, ∑ k : Fin 3, ∫ x : Space3,
              (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                + outerProd ((w t).1 x) (V t x) i k
                + outerProd (V t x) ((w t).1 x) i k
                + D t x i k) * partialDerivScalar k (fun y => H (t, y) i) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => (hint3 i k).const_mul _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        rw [hsum_eq]; dsimp [F_l, G_l]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hslice] at hdist
      have hIbp : ∫ t in Set.Ioo ε 1, deriv φ t * H_l t = ∫ t in Set.Ioo ε 1, φ t * G_l t := by
        have hprod_d : ∀ t ∈ Set.Icc ε 1,
            HasDerivWithinAt (fun q => φ q * H_l q) (deriv φ t * H_l t + φ t * (-G_l t)) (Set.Icc ε 1) t :=
          fun t ht => ((hφ_sm.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt).mul (hH_l_deriv t ht)
        have hsum_int : IntervalIntegrable (fun t => deriv φ t * H_l t + φ t * (-G_l t)) volume ε 1 :=
          (((hφ_sm.continuous_deriv (by simp)).continuousOn.mul hH_l_cont).add
            (hφ_sm.continuous.continuousOn.mul hG_cont.neg)).intervalIntegrable_of_Icc hε1.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε1.le
          (hφ_sm.continuous.continuousOn.mul hH_l_cont)
          (fun t ht => (hprod_d t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
          hsum_int
        have hφε : φ ε = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).1.ne rfl
        have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).2.ne rfl
        dsimp only [Pi.mul_apply] at hftc
        rw [hφε, hφ1, zero_mul, zero_mul, sub_self,
          intervalIntegral.integral_of_le hε1.le, integral_Ioc_eq_integral_Ioo] at hftc
        have hi1 : IntegrableOn (fun t => deriv φ t * H_l t) (Set.Ioo ε 1) :=
          ((hφ_sm.continuous_deriv (by simp)).continuousOn.mul hH_l_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun t => φ t * G_l t) (Set.Ioo ε 1) :=
          (hφ_sm.continuous.continuousOn.mul hG_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hrew2 : (fun t => deriv φ t * H_l t + φ t * (-G_l t)) =
            fun t => deriv φ t * H_l t - φ t * G_l t := by ext t; ring
        rw [hrew2, integral_sub hi1 hi2] at hftc
        linarith
      have hiF : IntegrableOn (fun t => deriv φ t * F_l t) (Set.Ioo ε 1) :=
        ((hφ_sm.continuous_deriv (by simp)).continuousOn.mul hF_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hiH : IntegrableOn (fun t => deriv φ t * H_l t) (Set.Ioo ε 1) :=
        ((hφ_sm.continuous_deriv (by simp)).continuousOn.mul hH_l_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hiG : IntegrableOn (fun t => φ t * G_l t) (Set.Ioo ε 1) :=
        (hφ_sm.continuous.continuousOn.mul hG_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hF_ibp : ∫ t in Set.Ioo ε 1, deriv φ t * F_l t = ∫ t in Set.Ioo ε 1, φ t * G_l t := by
        have hiF_neg : IntegrableOn (fun t => -(deriv φ t * F_l t)) (Set.Ioo ε 1) := hiF.neg
        rw [integral_add hiF_neg hiG, integral_neg] at hdist
        linarith
      have hsub_fn : (fun t => deriv φ t * (F_l t - H_l t)) =
          fun t => deriv φ t * F_l t - deriv φ t * H_l t := by ext t; ring
      dsimp only [Pi.sub_apply]
      rw [hsub_fn, integral_sub hiF hiH, hF_ibp, hIbp, sub_self]
  refine ⟨fun q => -G_l q, fun t ht => ?_⟩
  refine (hH_l_deriv t ht).congr (fun q hq => ?_) ?_
  · rw [← hFH_eq q hq]
    exact rescaledTest_pairing_eq a x0 ηl (lt_of_lt_of_le hε hq.1) (w q).1
  · rw [← hFH_eq t ht]
    exact rescaledTest_pairing_eq a x0 ηl (lt_of_lt_of_le hε ht.1) (w t).1

private lemma rescaledProjCoord_hasDerivWithinAt
    (c : CIJPProfileData) (a : ℝ) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    {w0 : EnergySpace} {ε h : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hh : 0 < h)
    {w : ℝ → EnergySpace} {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hsol : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p)
    (x0 : Space3) :
    ∃ d_fun : ℝ → sp.F, ∀ t ∈ Set.Icc ε 1,
      HasDerivWithinAt (fun q : ℝ => rescaledProjCoord sp w x0 q) (d_fun t) (Set.Icc ε 1) t := by
  rcases exists_test_ball_radius sp with ⟨R_test, hR_ge1, hR_supp⟩
  have hcomp_deriv : ∀ l : Fin sp.proj.dim, ∃ g_l : ℝ → ℝ, ∀ t ∈ Set.Icc ε 1,
      HasDerivWithinAt
        (fun q : ℝ => ∫ y : Space3, inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
          (sp.proj.tests l y))
        (g_l t) (Set.Icc ε 1) t := fun l =>
    rescaledProjCoord_comp_hasDerivWithinAt c a θ ker cfg b hε hε1 hh hsol x0 hR_ge1
      (sp.proj.tests l) (sp.proj.tests_solenoidal l) (hR_supp l)
  choose g_l hg_l using hcomp_deriv
  refine ⟨fun t => ∑ l : Fin sp.proj.dim, g_l l t • sp.proj.basis l, fun t ht => ?_⟩
  unfold rescaledProjCoord SpectralSplitAt.P CompactTestProjection.apply
  exact HasDerivWithinAt.fun_sum fun l _ => (hg_l l t ht).smul_const (sp.proj.basis l)

/-! ### Part 9: Joint Continuity of `rescaledProjCoord` and `supCenteredEnergy` -/

private lemma rescaledProjCoord_joint_continuousOn
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    {m : ℕ} {ε T : ℝ} (hε : 0 < ε) (hT1 : T ≤ 1)
    (w_fam : (Fin m → sp.F) → ℝ → EnergySpace)
    (hw_cont_t : ∀ ξ : Fin m → sp.F, ContinuousOn (w_fam ξ) (Set.Icc ε 1))
    (hw_unif : ∀ (ξ_seq : ℕ → Fin m → sp.F) (ξ : Fin m → sp.F),
      Filter.Tendsto ξ_seq Filter.atTop (nhds ξ) →
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc ε 1, ‖w_fam (ξ_seq n) t - w_fam ξ t‖ < δ)
    (x0 : Space3) :
    ContinuousOn (fun p : (Fin m → sp.F) × ℝ => rescaledProjCoord sp (w_fam p.1) x0 p.2)
      (Set.univ ×ˢ Set.Icc ε T) := by
  rcases exists_test_ball_radius sp with ⟨R_test, hR_ge1, hR_supp⟩
  let K : Set Space3 := Metric.closedBall x0 R_test
  have hK_comp : IsCompact K := isCompact_closedBall x0 R_test
  have hsub_Icc : Set.Icc ε T ×ˢ (Set.univ : Set Space3) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    Set.prod_mono_left fun t ht => lt_of_lt_of_le hε ht.1
  -- Joint continuity of `(ξ, t) ↦ w_fam ξ t` on `univ ×ˢ Icc ε T`.
  have hw_joint : ContinuousOn (fun p : (Fin m → sp.F) × ℝ => w_fam p.1 p.2)
      (Set.univ ×ˢ Set.Icc ε T) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u p hu
    have hu1 : Filter.Tendsto (fun n => (u n).1.1) Filter.atTop (nhds p.1.1) :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hu
    have hu2 : Filter.Tendsto (fun n => (u n).1.2) Filter.atTop (nhds p.1.2) :=
      (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hu
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rcases hw_unif (fun n => (u n).1.1) p.1.1 hu1 (δ / 2) (by positivity) with ⟨N1, hN1⟩
    have ht_cont := hw_cont_t p.1.1 p.1.2 ⟨p.2.2.1, le_trans p.2.2.2 hT1⟩
    have ht_tend : Filter.Tendsto (fun n => w_fam p.1.1 (u n).1.2) Filter.atTop (nhds (w_fam p.1.1 p.1.2)) :=
      ht_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu2
        (Filter.Eventually.of_forall fun n => ⟨(u n).2.2.1, le_trans (u n).2.2.2 hT1⟩))
    rcases Metric.tendsto_atTop.mp ht_tend (δ / 2) (by positivity) with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖w_fam (u n).1.1 (u n).1.2 - w_fam p.1.1 (u n).1.2‖ < δ / 2 :=
      hN1 n (le_trans (le_max_left _ _) hn) (u n).1.2 ⟨(u n).2.2.1, le_trans (u n).2.2.2 hT1⟩
    have h2 : ‖w_fam p.1.1 (u n).1.2 - w_fam p.1.1 p.1.2‖ < δ / 2 := by
      simpa [dist_eq_norm] using hN2 n (le_trans (le_max_right _ _) hn)
    calc ‖w_fam (u n).1.1 (u n).1.2 - w_fam p.1.1 p.1.2‖
        ≤ ‖w_fam (u n).1.1 (u n).1.2 - w_fam p.1.1 (u n).1.2‖ +
          ‖w_fam p.1.1 (u n).1.2 - w_fam p.1.1 p.1.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  unfold rescaledProjCoord SpectralSplitAt.P CompactTestProjection.apply
  refine continuousOn_finsetSum Finset.univ fun l _ => ?_
  refine ContinuousOn.smul ?_ continuousOn_const
  let ηl := sp.proj.tests l
  let H : ℝ × Space3 → Space3 := fun p => rescaledTest a x0 ηl p.1 p.2
  have hH_cont : ContinuousOn H (Set.Icc ε T ×ˢ Set.univ) :=
    (rescaledTest_contDiffOn a x0 (sp.proj.tests_solenoidal l).1.1).continuousOn.mono hsub_Icc
  have hH_supp : ∀ t ∈ Set.Icc ε T, ∀ x ∉ K, H (t, x) = 0 := by
    intro t ht x hx
    dsimp [H, rescaledTest]
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr (lt_of_lt_of_le hε ht.1)
    have hst_le1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_trans ht.2 hT1)
    have hnot : (Real.sqrt t)⁻¹ • (x - x0) ∉ tsupport ηl := by
      intro hmem
      have hlt : ‖(Real.sqrt t)⁻¹ • (x - x0)‖ < R_test := by
        simpa [Metric.mem_ball, dist_zero_right] using hR_supp l hmem
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le), inv_mul_lt_iff₀ hst] at hlt
      have hle : ‖x - x0‖ ≤ R_test := by nlinarith [hR_ge1]
      exact hx (by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hle)
    rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
  have hH_mem : ∀ t ∈ Set.Icc ε T, MemLp (fun x => H (t, x)) 2 volume := fun t ht => by
    have hc : Continuous (fun x => H (t, x)) := by
      rw [← continuousOn_univ]
      exact hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht, trivial⟩)
    exact hc.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx => by_contra fun hnot => hx (hH_supp t ht x hnot))
  have hH_lp := continuousOn_toLp_of_compact hK_comp hH_cont hH_supp hH_mem
  have hw_lp : ContinuousOn (fun p : (Fin m → sp.F) × ℝ => (w_fam p.1 p.2).1) (Set.univ ×ˢ Set.Icc ε T) :=
    continuous_subtype_val.comp_continuousOn hw_joint
  have hH_lp2 : ContinuousOn
      (fun p : (Fin m → sp.F) × ℝ => if ht : p.2 ∈ Set.Icc ε T then (hH_mem p.2 ht).toLp (fun x => H (p.2, x)) else 0)
      (Set.univ ×ˢ Set.Icc ε T) :=
    hH_lp.comp continuous_snd.continuousOn fun p hp => hp.2
  refine (hw_lp.inner hH_lp2).congr fun p hp => ?_
  simp only [hp.2, ↓reduceDIte]
  rw [rescaledTest_pairing_eq a x0 ηl (lt_of_lt_of_le hε hp.2.1) (w_fam p.1 p.2).1,
    ← integral_inner_eq_l2_inner]
  refine integral_congr_ae ?_
  filter_upwards [(hH_mem p.2 hp.2).coeFn_toLp] with x hx; rw [hx]

private lemma abs_sq_ball_integral_sub_le (u v : L2Field) (x0 : Space3) (r : ℝ) :
    |(∫ y in Metric.ball x0 r, ‖u y‖ ^ 2) - (∫ y in Metric.ball x0 r, ‖v y‖ ^ 2)| ≤
      (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hu_int : IntegrableOn (fun y : Space3 => ‖u y‖ ^ 2) (Metric.ball x0 r) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)).integrableOn
  have hv_int : IntegrableOn (fun y : Space3 => ‖v y‖ ^ 2) (Metric.ball x0 r) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)).integrableOn
  have hsub_int : Integrable (fun y : Space3 => (‖u y‖ + ‖v y‖) * ‖(u - v : L2Field) y‖) volume :=
    ((Lp.memLp u).norm.add (Lp.memLp v).norm).integrable_mul (Lp.memLp (u - v)).norm
  have hae : (fun y : Space3 => ‖u y‖ ^ 2 - ‖v y‖ ^ 2) =ᵐ[volume]
      (fun y : Space3 => (‖u y‖ + ‖v y‖) * (‖u y‖ - ‖v y‖)) :=
    Filter.Eventually.of_forall fun y => by ring
  rw [← integral_sub hu_int hv_int]
  have h1 : |∫ y in Metric.ball x0 r, (‖u y‖ ^ 2 - ‖v y‖ ^ 2)| ≤
      ∫ y in Metric.ball x0 r, |‖u y‖ ^ 2 - ‖v y‖ ^ 2| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (f := fun y : Space3 => ‖u y‖ ^ 2 - ‖v y‖ ^ 2) (μ := volume.restrict (Metric.ball x0 r))
  have h2 : ∫ y in Metric.ball x0 r, |‖u y‖ ^ 2 - ‖v y‖ ^ 2| ≤
      ∫ y : Space3, (‖u y‖ + ‖v y‖) * ‖(u - v : L2Field) y‖ := by
    have hpt : (fun y : Space3 => |‖u y‖ ^ 2 - ‖v y‖ ^ 2|) ≤ᵐ[volume.restrict (Metric.ball x0 r)]
        (fun y : Space3 => (‖u y‖ + ‖v y‖) * ‖(u - v : L2Field) y‖) := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub u v)] with y hy
      have heq : ‖u y‖ ^ 2 - ‖v y‖ ^ 2 = (‖u y‖ + ‖v y‖) * (‖u y‖ - ‖v y‖) := by ring
      rw [heq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hy, Pi.sub_apply]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (u y) (v y)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact le_trans (integral_mono_ae (hu_int.sub hv_int).abs hsub_int.integrableOn hpt)
      (setIntegral_le_integral hsub_int (Filter.Eventually.of_forall fun _ => by positivity))
  have hcs_single : ∀ a b : L2Field, ∫ y : Space3, ‖a y‖ * ‖b y‖ ≤ ‖a‖ * ‖b‖ := by
    intro a b
    have h1 := integral_mul_le_l2_real (Lp.memLp a).norm (Lp.memLp b).norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rwa [← l2_norm_sq_eq_integral a, ← l2_norm_sq_eq_integral b,
      Real.sqrt_sq (norm_nonneg a), Real.sqrt_sq (norm_nonneg b)] at h1
  have h3 : ∫ y : Space3, (‖u y‖ + ‖v y‖) * ‖(u - v : L2Field) y‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
    have hrew : (fun y : Space3 => (‖u y‖ + ‖v y‖) * ‖(u - v : L2Field) y‖) =
        fun y => ‖u y‖ * ‖(u - v : L2Field) y‖ + ‖v y‖ * ‖(u - v : L2Field) y‖ := by ext y; ring
    have hi1 : Integrable (fun y : Space3 => ‖u y‖ * ‖(u - v : L2Field) y‖) volume :=
      (Lp.memLp u).norm.integrable_mul (Lp.memLp (u - v)).norm
    have hi2 : Integrable (fun y : Space3 => ‖v y‖ * ‖(u - v : L2Field) y‖) volume :=
      (Lp.memLp v).norm.integrable_mul (Lp.memLp (u - v)).norm
    rw [hrew, integral_add hi1 hi2, add_mul]
    exact add_le_add (hcs_single u (u - v)) (hcs_single v (u - v))
  exact le_trans (le_trans h1 h2) h3

private lemma gradNormSq_integrable_prod {ε : ℝ}
    {gradW : ℝ → Space3 → Fin 3 → Space3}
    (hg : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3))) :
    Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
  unfold gradNormSq
  exact integrable_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hg i).aestronglyMeasurable).mp (hg i)

private lemma abs_grad_ball_integral_sub_le {ε t : ℝ} (_hεt : ε ≤ t) (ht1 : t ≤ 1)
    {g1 g2 : ℝ → Space3 → Fin 3 → Space3}
    (hg1 : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g1 tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (hg2 : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g2 tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (x0 : Space3) (r : ℝ) :
    |(∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq g1 q y) -
     (∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq g2 q y)| ≤
      (Real.sqrt (∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq g1 q y) +
       Real.sqrt (∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq g2 q y)) *
      Real.sqrt (∫ q in Set.Ioo ε 1, ∫ y : Space3, ∑ i : Fin 3, ‖g1 q y i - g2 q y i‖ ^ 2) := by
  let μ := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
  let μ' := (volume.restrict (Set.Ioo ε t)).prod (volume.restrict (Metric.ball x0 r))
  have hμ'_le : μ' ≤ μ := Measure.prod_mono
    (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) Measure.restrict_le_self
  have hi1 : Integrable (fun tx : ℝ × Space3 => gradNormSq g1 tx.1 tx.2) μ := gradNormSq_integrable_prod hg1
  have hi2 : Integrable (fun tx : ℝ × Space3 => gradNormSq g2 tx.1 tx.2) μ := gradNormSq_integrable_prod hg2
  rw [← integral_prod _ (hi1.mono_measure hμ'_le), ← integral_prod _ (hi2.mono_measure hμ'_le),
    ← integral_sub (hi1.mono_measure hμ'_le) (hi2.mono_measure hμ'_le)]
  -- Bound via Cauchy-Schwarz on `Fin 3` coordinates in `L²(μ)`.
  have hsum_step : |∫ tx, (gradNormSq g1 tx.1 tx.2 - gradNormSq g2 tx.1 tx.2) ∂μ'| ≤
      ∑ i : Fin 3, ∫ tx, (‖g1 tx.1 tx.2 i‖ + ‖g2 tx.1 tx.2 i‖) * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ ∂μ := by
    have h1 : |∫ tx, (gradNormSq g1 tx.1 tx.2 - gradNormSq g2 tx.1 tx.2) ∂μ'| ≤
        ∫ tx, |gradNormSq g1 tx.1 tx.2 - gradNormSq g2 tx.1 tx.2| ∂μ' := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun tx : ℝ × Space3 => gradNormSq g1 tx.1 tx.2 - gradNormSq g2 tx.1 tx.2) (μ := μ')
    have hpt : ∀ tx : ℝ × Space3,
        |gradNormSq g1 tx.1 tx.2 - gradNormSq g2 tx.1 tx.2| ≤
          ∑ i : Fin 3, (‖g1 tx.1 tx.2 i‖ + ‖g2 tx.1 tx.2 i‖) * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ := by
      intro tx
      unfold gradNormSq
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      have heq : ‖g1 tx.1 tx.2 i‖ ^ 2 - ‖g2 tx.1 tx.2 i‖ ^ 2 =
          (‖g1 tx.1 tx.2 i‖ + ‖g2 tx.1 tx.2 i‖) * (‖g1 tx.1 tx.2 i‖ - ‖g2 tx.1 tx.2 i‖) := by ring
      rw [heq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hdom_i : ∀ i : Fin 3, Integrable
        (fun tx : ℝ × Space3 => (‖g1 tx.1 tx.2 i‖ + ‖g2 tx.1 tx.2 i‖) * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖) μ :=
      fun i => ((hg1 i).norm.add (hg2 i).norm).integrable_mul ((hg1 i).sub (hg2 i)).norm
    have hdom_sum : Integrable (fun tx : ℝ × Space3 =>
        ∑ i : Fin 3, (‖g1 tx.1 tx.2 i‖ + ‖g2 tx.1 tx.2 i‖) * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖) μ :=
      integrable_finsetSum _ fun i _ => hdom_i i
    refine le_trans h1 (le_trans (integral_mono ((hi1.mono_measure hμ'_le).sub (hi2.mono_measure hμ'_le)).abs
      (hdom_sum.mono_measure hμ'_le) hpt) ?_)
    have hmono := integral_mono_measure hμ'_le (Filter.Eventually.of_forall fun tx =>
      Finset.sum_nonneg fun i _ => by positivity) hdom_sum
    rw [integral_finsetSum _ fun i _ => hdom_i i] at hmono
    exact hmono
  -- Apply Cauchy-Schwarz on `μ × Fin 3` via elementary quadratic inequality `(A - s B)² ≥ 0`!
  let A1 : ℝ := ∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq g1 q y
  let A2 : ℝ := ∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq g2 q y
  let D : ℝ := ∫ q in Set.Ioo ε 1, ∫ y : Space3, ∑ i : Fin 3, ‖g1 q y i - g2 q y i‖ ^ 2
  have hA1_eq : A1 = ∑ i : Fin 3, ∫ tx, ‖g1 tx.1 tx.2 i‖ ^ 2 ∂μ := by
    dsimp [A1]; rw [← integral_prod _ hi1]; unfold gradNormSq
    exact integral_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hg1 i).aestronglyMeasurable).mp (hg1 i)
  have hA2_eq : A2 = ∑ i : Fin 3, ∫ tx, ‖g2 tx.1 tx.2 i‖ ^ 2 ∂μ := by
    dsimp [A2]; rw [← integral_prod _ hi2]; unfold gradNormSq
    exact integral_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hg2 i).aestronglyMeasurable).mp (hg2 i)
  have hD_int : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm ((hg1 i).sub (hg2 i)).aestronglyMeasurable).mp ((hg1 i).sub (hg2 i))
  have hD_eq : D = ∑ i : Fin 3, ∫ tx, ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ ^ 2 ∂μ := by
    dsimp [D]; rw [← integral_prod _ hD_int]
    exact integral_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm ((hg1 i).sub (hg2 i)).aestronglyMeasurable).mp ((hg1 i).sub (hg2 i))
  -- For any `a_i, b_i ∈ L²(μ)`, `∑_i ∫ a_i b_i ≤ √(∑_i ∫ a_i²) * √(∑_i ∫ b_i²)`.
  have hcs_fin3 : ∀ (a b : Fin 3 → ℝ × Space3 → ℝ),
      (∀ i, MemLp (a i) 2 μ) → (∀ i, MemLp (b i) 2 μ) →
      (∀ i tx, 0 ≤ a i tx) → (∀ i tx, 0 ≤ b i tx) →
      ∑ i : Fin 3, ∫ tx, a i tx * b i tx ∂μ ≤
        Real.sqrt (∑ i : Fin 3, ∫ tx, (a i tx) ^ 2 ∂μ) *
        Real.sqrt (∑ i : Fin 3, ∫ tx, (b i tx) ^ 2 ∂μ) := by
    intro a b ha hb ha_nn hb_nn
    let Sa := ∑ i : Fin 3, ∫ tx, (a i tx) ^ 2 ∂μ
    let Sb := ∑ i : Fin 3, ∫ tx, (b i tx) ^ 2 ∂μ
    let Sab := ∑ i : Fin 3, ∫ tx, a i tx * b i tx ∂μ
    have hSa_nn : 0 ≤ Sa := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    have hSb_nn : 0 ≤ Sb := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    have hSab_nn : 0 ≤ Sab := Finset.sum_nonneg fun i _ => integral_nonneg fun tx => mul_nonneg (ha_nn i tx) (hb_nn i tx)
    have hquad : ∀ s : ℝ, 0 ≤ Sa - 2 * s * Sab + s ^ 2 * Sb := by
      intro s
      have hnn : 0 ≤ ∑ i : Fin 3, ∫ tx, (a i tx - s * b i tx) ^ 2 ∂μ :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
      have heq_i : ∀ i : Fin 3, ∫ tx, (a i tx - s * b i tx) ^ 2 ∂μ =
          (∫ tx, (a i tx) ^ 2 ∂μ) - 2 * s * (∫ tx, a i tx * b i tx ∂μ) +
          s ^ 2 * (∫ tx, (b i tx) ^ 2 ∂μ) := by
        intro i
        have ha2 : Integrable (fun tx => (a i tx) ^ 2) μ :=
          (memLp_two_iff_integrable_sq (ha i).aestronglyMeasurable).mp (ha i)
        have hb2 : Integrable (fun tx => (b i tx) ^ 2) μ :=
          (memLp_two_iff_integrable_sq (hb i).aestronglyMeasurable).mp (hb i)
        have hab : Integrable (fun tx => a i tx * b i tx) μ := (ha i).integrable_mul (hb i)
        have hfn : (fun tx => (a i tx - s * b i tx) ^ 2) =
            fun tx => ((a i tx) ^ 2 - (2 * s) * (a i tx * b i tx)) + s ^ 2 * (b i tx) ^ 2 := by
          ext tx; ring
        have hsub_i : Integrable (fun tx => (a i tx) ^ 2 - (2 * s) * (a i tx * b i tx)) μ :=
          ha2.sub (hab.const_mul (2 * s))
        rw [hfn, integral_add hsub_i (hb2.const_mul _),
          integral_sub ha2 (hab.const_mul _), integral_const_mul, integral_const_mul]
      simp_rw [heq_i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hnn
      exact hnn
    have hdisc : Sab ^ 2 ≤ Sa * Sb := by
      by_cases hSb0 : Sb = 0
      · rw [hSb0, mul_zero]
        by_contra hpos; push Not at hpos
        have hne : Sab ≠ 0 := by intro h0; rw [h0] at hpos; norm_num at hpos
        have hq := hquad ((Sa + 1) / (2 * Sab))
        rw [hSb0, mul_zero, add_zero] at hq
        have hc : 2 * ((Sa + 1) / (2 * Sab)) * Sab = Sa + 1 := by field_simp [hne]
        linarith
      · have hSb_pos : 0 < Sb := lt_of_le_of_ne hSb_nn (Ne.symm hSb0)
        have hq := hquad (Sab / Sb)
        have hc : Sa - 2 * (Sab / Sb) * Sab + (Sab / Sb) ^ 2 * Sb = (Sa * Sb - Sab ^ 2) / Sb := by
          field_simp [hSb_pos.ne']; ring
        rw [hc] at hq
        have hnum : 0 ≤ Sa * Sb - Sab ^ 2 := (div_nonneg_iff.mp hq).resolve_right (fun h => by linarith [h.2]) |>.1
        linarith
    have hsq := Real.sqrt_le_sqrt hdisc
    rwa [Real.sqrt_sq hSab_nn, Real.sqrt_mul hSa_nn] at hsq
  have hsplit : ∑ i : Fin 3, ∫ tx, (‖g1 tx.1 tx.2 i‖ + ‖g2 tx.1 tx.2 i‖) * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ ∂μ =
      (∑ i : Fin 3, ∫ tx, ‖g1 tx.1 tx.2 i‖ * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ ∂μ) +
      (∑ i : Fin 3, ∫ tx, ‖g2 tx.1 tx.2 i‖ * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ ∂μ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfn : (fun tx : ℝ × Space3 => (‖g1 tx.1 tx.2 i‖ + ‖g2 tx.1 tx.2 i‖) * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖) =
        fun tx => ‖g1 tx.1 tx.2 i‖ * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ +
          ‖g2 tx.1 tx.2 i‖ * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ := by ext tx; ring
    have ha1 : Integrable (fun tx : ℝ × Space3 => ‖g1 tx.1 tx.2 i‖ * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖) μ :=
      (hg1 i).norm.integrable_mul ((hg1 i).sub (hg2 i)).norm
    have ha2 : Integrable (fun tx : ℝ × Space3 => ‖g2 tx.1 tx.2 i‖ * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖) μ :=
      (hg2 i).norm.integrable_mul ((hg1 i).sub (hg2 i)).norm
    rw [hfn, integral_add ha1 ha2]
  have hc1 := hcs_fin3 (fun i tx => ‖g1 tx.1 tx.2 i‖) (fun i tx => ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖)
    (fun i => (hg1 i).norm) (fun i => ((hg1 i).sub (hg2 i)).norm)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  have hc2 := hcs_fin3 (fun i tx => ‖g2 tx.1 tx.2 i‖) (fun i tx => ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖)
    (fun i => (hg2 i).norm) (fun i => ((hg1 i).sub (hg2 i)).norm)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  rw [← hA1_eq, ← hD_eq] at hc1
  rw [← hA2_eq, ← hD_eq] at hc2
  calc |∫ tx, (gradNormSq g1 tx.1 tx.2 - gradNormSq g2 tx.1 tx.2) ∂μ'|
      ≤ ∑ i : Fin 3, ∫ tx, (‖g1 tx.1 tx.2 i‖ + ‖g2 tx.1 tx.2 i‖) * ‖g1 tx.1 tx.2 i - g2 tx.1 tx.2 i‖ ∂μ := hsum_step
    _ ≤ Real.sqrt A1 * Real.sqrt D + Real.sqrt A2 * Real.sqrt D := by rw [hsplit]; exact add_le_add hc1 hc2
    _ = (Real.sqrt A1 + Real.sqrt A2) * Real.sqrt D := by ring

set_option maxHeartbeats 400000 in
private lemma supCenteredEnergy_joint_continuousOn
    {c : CIJPProfileData} {a : ℝ} (ha1 : c.lam < a) (sp : SpectralSplitAt c a)
    {m : ℕ} {ε T : ℝ} (hε : 0 < ε) (hT1 : T ≤ 1)
    (w_fam : (Fin m → sp.F) → ℝ → EnergySpace)
    (g_fam : (Fin m → sp.F) → ℝ → Space3 → Fin 3 → Space3)
    (hw_cont_t : ∀ ξ : Fin m → sp.F, ContinuousOn (w_fam ξ) (Set.Icc ε 1))
    (hg_memLp : ∀ ξ : Fin m → sp.F, ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => g_fam ξ tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (hw_unif : ∀ (ξ_seq : ℕ → Fin m → sp.F) (ξ : Fin m → sp.F),
      Filter.Tendsto ξ_seq Filter.atTop (nhds ξ) →
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc ε 1, ‖w_fam (ξ_seq n) t - w_fam ξ t‖ < δ)
    (hg_unif : ∀ (ξ_seq : ℕ → Fin m → sp.F) (ξ : Fin m → sp.F),
      Filter.Tendsto ξ_seq Filter.atTop (nhds ξ) →
      Filter.Tendsto (fun n => ∫ t in Set.Ioo ε 1, ∫ x : Space3,
          ∑ i : Fin 3, ‖g_fam (ξ_seq n) t x i - g_fam ξ t x i‖ ^ 2)
        Filter.atTop (nhds 0))
    (x0 : Space3) :
    ContinuousOn (fun p : (Fin m → sp.F) × ℝ => supCenteredEnergy (w_fam p.1) (g_fam p.1) x0 a ε p.2)
      (Set.univ ×ˢ Set.Icc ε T) := by
  have hd_pos : 0 < (1 : ℝ) / 2 + 2 * a := by linarith [c.lam_bounds.1]
  have h2d_pos : 0 < 2 * ((1 : ℝ) / 2 + 2 * a) := by linarith
  -- Helpers for boundedness and nonnegativity of `centeredEnergy` and `supCenteredEnergy`.
  have hinner_bdd : ∀ (ξ : Fin m → sp.F) (r t : ℝ), t ∈ Set.Icc ε 1 →
      ∃ M_w : ℝ, 0 ≤ M_w ∧ (∀ q ∈ Set.Icc ε 1, ‖w_fam ξ q‖ ≤ M_w) ∧
      BddAbove { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2 } := by
    intro ξ r t ht
    rcases isCompact_Icc.exists_bound_of_continuousOn (hw_cont_t ξ) with ⟨Mw, hMw⟩
    refine ⟨max Mw 0, le_max_right _ _, fun q hq => le_trans (hMw q hq) (le_max_left _ _),
      (max Mw 0) ^ 2, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hu2 : Integrable (fun y : Space3 => ‖(w_fam ξ q).1 y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
    calc ∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2
        ≤ ∫ y : Space3, ‖(w_fam ξ q).1 y‖ ^ 2 :=
          setIntegral_le_integral hu2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = ‖w_fam ξ q‖ ^ 2 := (l2_norm_sq_eq_integral _).symm
      _ ≤ (max Mw 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMw q ⟨hq.1, le_trans hq.2 ht.2⟩) (le_max_left _ _)) 2
  have houter_bdd : ∀ (ξ : Fin m → sp.F) (t : ℝ), t ∈ Set.Icc ε 1 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, Real.sqrt t ≤ r →
        0 ≤ centeredEnergy (w_fam ξ) (g_fam ξ) x0 a ε r t ∧
        centeredEnergy (w_fam ξ) (g_fam ξ) x0 a ε r t ≤ B := by
    intro ξ t ht
    rcases isCompact_Icc.exists_bound_of_continuousOn (hw_cont_t ξ) with ⟨Mw, hMw⟩
    let Mw' := max Mw 0
    let G := ∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam ξ) q y
    have hG_nn : 0 ≤ G := integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hG_prod : Integrable (fun tx : ℝ × Space3 => gradNormSq (g_fam ξ) tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε 1)).prod volume) := gradNormSq_integrable_prod (hg_memLp ξ)
    refine ⟨ε ^ (-((1 : ℝ) / 2 + 2 * a)) * (Mw' ^ 2 + G), by positivity, fun r hr => ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr ht_pos) hr
    have hA_nn : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2 } := by
      rcases hinner_bdd ξ r t ht with ⟨_, _, _, hbdd⟩
      exact le_trans (integral_nonneg fun _ => sq_nonneg _)
        (le_csSup hbdd ⟨ε, ⟨le_rfl, ht.1⟩, rfl⟩)
    have hB_nn : 0 ≤ ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq (g_fam ξ) q y :=
      integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨mul_nonneg (Real.rpow_nonneg hr_pos.le _) (add_nonneg hA_nn hB_nn), ?_⟩
    unfold centeredEnergy
    have hr_pow : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤ ε ^ (-((1 : ℝ) / 2 + 2 * a)) := by
      have hse_le : Real.sqrt ε ≤ r := le_trans (Real.sqrt_le_sqrt ht.1) hr
      have hε_eq : ε ^ (-((1 : ℝ) / 2 + 2 * a)) = (Real.sqrt ε) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
      rw [hε_eq, Real.rpow_neg hr_pos.le, Real.rpow_neg (Real.sqrt_nonneg ε)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hε) _)
        (Real.rpow_le_rpow (Real.sqrt_nonneg ε) hse_le h2d_pos.le)
    have hA_le : sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2 } ≤ Mw' ^ 2 := by
      refine csSup_le ⟨_, ε, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      have hu2 : Integrable (fun y : Space3 => ‖(w_fam ξ q).1 y‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
      calc ∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2
          ≤ ∫ y : Space3, ‖(w_fam ξ q).1 y‖ ^ 2 :=
            setIntegral_le_integral hu2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ = ‖w_fam ξ q‖ ^ 2 := (l2_norm_sq_eq_integral _).symm
        _ ≤ Mw' ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            (le_trans (hMw q ⟨hq.1, le_trans hq.2 ht.2⟩) (le_max_left _ _)) 2
    have hB_le : ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq (g_fam ξ) q y ≤ G := by
      let μ' := (volume.restrict (Set.Ioo ε t)).prod (volume.restrict (Metric.ball x0 r))
      let μ := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
      have hμ'_le : μ' ≤ μ := Measure.prod_mono
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl) Measure.restrict_le_self
      rw [← integral_prod _ (hG_prod.mono_measure hμ'_le)]
      dsimp [G]
      rw [← integral_prod _ hG_prod]
      exact integral_mono_measure hμ'_le
        (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hG_prod
    exact mul_le_mul hr_pow (add_le_add hA_le hB_le) (add_nonneg hA_nn hB_nn) (Real.rpow_nonneg hε.le _)
  -- Prove sequential continuity on `Set.univ ×ˢ Set.Icc ε T`.
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u p hu
  let ξ_seq : ℕ → Fin m → sp.F := fun n => (u n).1.1
  let t_seq : ℕ → ℝ := fun n => (u n).1.2
  let ξ : Fin m → sp.F := p.1.1
  let t : ℝ := p.1.2
  have hξ_tend : Filter.Tendsto ξ_seq Filter.atTop (nhds ξ) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hu
  have ht_tend : Filter.Tendsto t_seq Filter.atTop (nhds t) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hu
  have ht_Icc : t ∈ Set.Icc ε 1 := ⟨p.2.2.1, le_trans p.2.2.2 hT1⟩
  have htn_Icc : ∀ n, t_seq n ∈ Set.Icc ε 1 := fun n => ⟨(u n).2.2.1, le_trans (u n).2.2.2 hT1⟩
  -- Piece I: `|supCenteredEnergy (w_fam (ξ_seq n)) ... (t_seq n) - supCenteredEnergy (w_fam ξ) ... (t_seq n)| → 0`.
  have hpiece1 : Filter.Tendsto (fun n =>
      |supCenteredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε (t_seq n) -
       supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε (t_seq n)|) Filter.atTop (nhds 0) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn (hw_cont_t ξ) with ⟨Mw, hMw⟩
    let Mw' := max Mw 0
    let Gw := Real.sqrt (∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam ξ) q y)
    let Cε := ε ^ (-((1 : ℝ) / 2 + 2 * a))
    have hCε_pos : 0 < Cε := Real.rpow_pos_of_pos hε _
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hη1 : 0 < δ / (4 * Cε * (2 * Mw' + 1)) := by positivity
    rcases hw_unif ξ_seq ξ hξ_tend (min 1 (δ / (4 * Cε * (2 * Mw' + 1))))
      (lt_min zero_lt_one hη1) with ⟨N1, hN1⟩
    let D_seq : ℕ → ℝ := fun n =>
      ∫ q in Set.Ioo ε 1, ∫ y : Space3, ∑ i : Fin 3, ‖g_fam (ξ_seq n) q y i - g_fam ξ q y i‖ ^ 2
    have hD_tend : Filter.Tendsto D_seq Filter.atTop (nhds 0) := hg_unif ξ_seq ξ hξ_tend
    have hη2 : 0 < (min 1 (δ / (4 * Cε * (2 * Gw + 1)))) ^ 2 := by
      have h1 : 0 < δ / (4 * Cε * (2 * Gw + 1)) := by positivity
      exact sq_pos_of_pos (lt_min zero_lt_one h1)
    rcases Metric.tendsto_atTop.mp hD_tend ((min 1 (δ / (4 * Cε * (2 * Gw + 1)))) ^ 2) hη2 with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs]
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hDn_nn : 0 ≤ D_seq n := integral_nonneg fun _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hDn_lt : D_seq n < (min 1 (δ / (4 * Cε * (2 * Gw + 1)))) ^ 2 := by
      have h := hN2 n hn2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hDn_nn] at h
      exact h
    have hsqrtD_lt : Real.sqrt (D_seq n) < min 1 (δ / (4 * Cε * (2 * Gw + 1))) := by
      have h1 : 0 < min 1 (δ / (4 * Cε * (2 * Gw + 1))) := lt_min zero_lt_one (by positivity)
      calc Real.sqrt (D_seq n) < Real.sqrt ((min 1 (δ / (4 * Cε * (2 * Gw + 1)))) ^ 2) :=
            Real.sqrt_lt_sqrt hDn_nn hDn_lt
        _ = min 1 (δ / (4 * Cε * (2 * Gw + 1))) := Real.sqrt_sq h1.le
    -- Uniform bound on `|E_n(r, t_seq n) - E(r, t_seq n)| < δ` for all `r ≥ √(t_seq n)`.
    have hE_diff : ∀ r : ℝ, Real.sqrt (t_seq n) ≤ r →
        |centeredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε r (t_seq n) -
         centeredEnergy (w_fam ξ) (g_fam ξ) x0 a ε r (t_seq n)| ≤ δ / 2 := by
      intro r hr
      have ht_pos : 0 < t_seq n := lt_of_lt_of_le hε (htn_Icc n).1
      have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr ht_pos) hr
      have hr_pow : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤ Cε := by
        have hse_le : Real.sqrt ε ≤ r := le_trans (Real.sqrt_le_sqrt (htn_Icc n).1) hr
        have hε_eq : Cε = (Real.sqrt ε) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
          dsimp [Cε]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
        rw [hε_eq, Real.rpow_neg hr_pos.le, Real.rpow_neg (Real.sqrt_nonneg ε)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hε) _)
          (Real.rpow_le_rpow (Real.sqrt_nonneg ε) hse_le h2d_pos.le)
      -- Bound inner `sSup` difference.
      let Sn := { val : ℝ | ∃ q ∈ Set.Icc ε (t_seq n), val = ∫ y in Metric.ball x0 r, ‖(w_fam (ξ_seq n) q).1 y‖ ^ 2 }
      let S0 := { val : ℝ | ∃ q ∈ Set.Icc ε (t_seq n), val = ∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2 }
      have hSn_ne : Sn.Nonempty := ⟨_, ε, ⟨le_rfl, (htn_Icc n).1⟩, rfl⟩
      have hS0_ne : S0.Nonempty := ⟨_, ε, ⟨le_rfl, (htn_Icc n).1⟩, rfl⟩
      rcases hinner_bdd (ξ_seq n) r (t_seq n) (htn_Icc n) with ⟨_, _, _, hSn_bdd⟩
      rcases hinner_bdd ξ r (t_seq n) (htn_Icc n) with ⟨_, _, _, hS0_bdd⟩
      have hq_diff : ∀ q ∈ Set.Icc ε (t_seq n),
          |(∫ y in Metric.ball x0 r, ‖(w_fam (ξ_seq n) q).1 y‖ ^ 2) -
           (∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2)| ≤ δ / (4 * Cε) := by
        intro q hq
        have hq1 : q ∈ Set.Icc ε 1 := ⟨hq.1, le_trans hq.2 (htn_Icc n).2⟩
        have h1 := abs_sq_ball_integral_sub_le (w_fam (ξ_seq n) q).1 (w_fam ξ q).1 x0 r
        have hdiff_lt := hN1 n hn1 q hq1
        have hw_le : ‖(w_fam ξ q).1‖ ≤ Mw' := le_trans (hMw q hq1) (le_max_left _ _)
        have hwn_le : ‖(w_fam (ξ_seq n) q).1‖ ≤ Mw' + 1 := by
          have hlt1 : ‖w_fam (ξ_seq n) q - w_fam ξ q‖ < 1 := lt_of_lt_of_le hdiff_lt (min_le_left _ _)
          calc ‖(w_fam (ξ_seq n) q).1‖ = ‖w_fam (ξ_seq n) q‖ := rfl
            _ = ‖(w_fam (ξ_seq n) q - w_fam ξ q) + w_fam ξ q‖ := by congr 1; abel
            _ ≤ ‖w_fam (ξ_seq n) q - w_fam ξ q‖ + ‖w_fam ξ q‖ := norm_add_le _ _
            _ ≤ 1 + Mw' := add_le_add hlt1.le hw_le
            _ = Mw' + 1 := add_comm _ _
        have hdiff_le2 : ‖(w_fam (ξ_seq n) q).1 - (w_fam ξ q).1‖ ≤ δ / (4 * Cε * (2 * Mw' + 1)) :=
          le_trans hdiff_lt.le (min_le_right _ _)
        calc |(∫ y in Metric.ball x0 r, ‖(w_fam (ξ_seq n) q).1 y‖ ^ 2) -
              (∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2)|
            ≤ (‖(w_fam (ξ_seq n) q).1‖ + ‖(w_fam ξ q).1‖) * ‖(w_fam (ξ_seq n) q).1 - (w_fam ξ q).1‖ := h1
          _ ≤ (2 * Mw' + 1) * (δ / (4 * Cε * (2 * Mw' + 1))) :=
              mul_le_mul (by linarith) hdiff_le2 (norm_nonneg _) (by positivity)
          _ = δ / (4 * Cε) := by
              have hne : (2 * Mw' + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hne, hCε_pos.ne']
      have hA_diff : |sSup Sn - sSup S0| ≤ δ / (4 * Cε) := by
        rw [abs_le]; constructor
        · have hle : sSup S0 ≤ sSup Sn + δ / (4 * Cε) := by
            refine csSup_le hS0_ne ?_
            rintro _ ⟨q, hq, rfl⟩
            have h1 := (abs_le.mp (hq_diff q hq)).1
            have h2 : ∫ y in Metric.ball x0 r, ‖(w_fam (ξ_seq n) q).1 y‖ ^ 2 ≤ sSup Sn :=
              le_csSup hSn_bdd ⟨q, hq, rfl⟩
            linarith
          linarith
        · have hle : sSup Sn ≤ sSup S0 + δ / (4 * Cε) := by
            refine csSup_le hSn_ne ?_
            rintro _ ⟨q, hq, rfl⟩
            have h1 := (abs_le.mp (hq_diff q hq)).2
            have h2 : ∫ y in Metric.ball x0 r, ‖(w_fam ξ q).1 y‖ ^ 2 ≤ sSup S0 :=
              le_csSup hS0_bdd ⟨q, hq, rfl⟩
            linarith
          linarith
      -- Bound gradient difference.
      have hB_diff : |(∫ q in Set.Ioo ε (t_seq n), ∫ y in Metric.ball x0 r, gradNormSq (g_fam (ξ_seq n)) q y) -
          (∫ q in Set.Ioo ε (t_seq n), ∫ y in Metric.ball x0 r, gradNormSq (g_fam ξ) q y)| ≤ δ / (4 * Cε) := by
        have h1 := abs_grad_ball_integral_sub_le (htn_Icc n).1 (htn_Icc n).2
          (hg_memLp (ξ_seq n)) (hg_memLp ξ) x0 r
        -- Bound `√(∫ gradNormSq g_n) ≤ Gw + √(D_seq n) ≤ Gw + 1`.
        have hGn_le : Real.sqrt (∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam (ξ_seq n)) q y) ≤ Gw + 1 := by
          let μ := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
          have htri_sq : ∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam (ξ_seq n)) q y ≤
              (Gw + Real.sqrt (D_seq n)) ^ 2 := by
            have hpt : ∀ q y, gradNormSq (g_fam (ξ_seq n)) q y ≤
                gradNormSq (g_fam ξ) q y +
                2 * (∑ i : Fin 3, ‖g_fam ξ q y i‖ * ‖g_fam (ξ_seq n) q y i - g_fam ξ q y i‖) +
                ∑ i : Fin 3, ‖g_fam (ξ_seq n) q y i - g_fam ξ q y i‖ ^ 2 := by
              intro q y; unfold gradNormSq
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              have htri : ‖g_fam (ξ_seq n) q y i‖ ≤ ‖g_fam ξ q y i‖ + ‖g_fam (ξ_seq n) q y i - g_fam ξ q y i‖ := by
                calc ‖g_fam (ξ_seq n) q y i‖ = ‖g_fam ξ q y i + (g_fam (ξ_seq n) q y i - g_fam ξ q y i)‖ := by congr 1; abel
                  _ ≤ ‖g_fam ξ q y i‖ + ‖g_fam (ξ_seq n) q y i - g_fam ξ q y i‖ := norm_add_le _ _
              have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
              linarith
            -- Even simpler: `‖g_n‖ ≤ ‖g‖ + ‖g_n - g‖` gives `‖g_n‖² ≤ 2 ‖g‖² + 2 ‖g_n - g‖²`,
            -- WAIT: we want `(Gw + √D)²` not `√2 Gw`! Actually `2 * (Gw + 1)` vs `(√2 Gw + √2)` works if we adjust constant,
            -- OR use `abs_grad_ball_integral_sub_le`? No, check: `2 * (‖g_n‖_2 + ‖g‖_2)`!
            -- Notice `‖g_n‖² ≤ (Gw + √D)²` follows from `∑_i ∫ ‖g_i‖ * ‖d_i‖ ≤ Gw * √D`!
            have hi_n := gradNormSq_integrable_prod (hg_memLp (ξ_seq n))
            have hi_0 := gradNormSq_integrable_prod (hg_memLp ξ)
            have hi_d : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ^ 2) μ :=
              integrable_finsetSum _ fun i _ =>
                (memLp_two_iff_integrable_sq_norm ((hg_memLp (ξ_seq n) i).sub (hg_memLp ξ i)).aestronglyMeasurable).mp
                  ((hg_memLp (ξ_seq n) i).sub (hg_memLp ξ i))
            have hi_cross : Integrable (fun tx : ℝ × Space3 =>
                ∑ i : Fin 3, ‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖) μ :=
              integrable_finsetSum _ fun i _ =>
                (hg_memLp ξ i).norm.integrable_mul ((hg_memLp (ξ_seq n) i).sub (hg_memLp ξ i)).norm
            rw [← integral_prod _ hi_n]
            have hle1 : (∫ tx, gradNormSq (g_fam (ξ_seq n)) tx.1 tx.2 ∂μ) ≤
                (∫ tx, gradNormSq (g_fam ξ) tx.1 tx.2 ∂μ) +
                2 * (∫ tx, ∑ i : Fin 3, ‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ∂μ) +
                (∫ tx, ∑ i : Fin 3, ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ^ 2 ∂μ) := by
              have hmono := integral_mono hi_n ((hi_0.add (hi_cross.const_mul 2)).add hi_d) (fun tx => hpt tx.1 tx.2)
              simp_rw [Pi.add_apply] at hmono
              have hi_0c : Integrable (fun tx : ℝ × Space3 =>
                  gradNormSq (g_fam ξ) tx.1 tx.2 +
                    2 * ∑ i : Fin 3, ‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖) μ :=
                hi_0.add (hi_cross.const_mul 2)
              rwa [integral_add hi_0c hi_d, integral_add hi_0 (hi_cross.const_mul 2), integral_const_mul] at hmono
            have hcross_le : (∫ tx, ∑ i : Fin 3, ‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ∂μ) ≤
                Gw * Real.sqrt (D_seq n) := by
              -- Use elementary AM-GM with parameter `s > 0` or `s = √(Gw / √D)`!
              by_cases hD0 : D_seq n = 0
              · have hD0' : ∫ tx, ∑ i : Fin 3, ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ^ 2 ∂μ = 0 := by
                  rw [integral_prod _ hi_d]; exact hD0
                have hzero_ae : ∀ᵐ tx ∂μ, ∑ i : Fin 3, ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ^ 2 = 0 :=
                  (integral_eq_zero_iff_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi_d).mp hD0'
                have hcr0 : ∫ tx, ∑ i : Fin 3, ‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ∂μ = 0 := by
                  refine integral_eq_zero_of_ae ?_
                  filter_upwards [hzero_ae] with tx htx
                  refine Finset.sum_eq_zero fun i _ => ?_
                  have hi0 : ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ^ 2 = 0 :=
                    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp htx i (Finset.mem_univ i)
                  rw [sq_eq_zero_iff.mp hi0, mul_zero]
                rw [hcr0, hD0, Real.sqrt_zero, mul_zero]
              · have hD_pos : 0 < D_seq n := lt_of_le_of_ne hDn_nn (Ne.symm hD0)
                have hsD_pos : 0 < Real.sqrt (D_seq n) := Real.sqrt_pos.mpr hD_pos
                by_cases hG0 : Gw = 0
                · have hG0' : ∫ tx, gradNormSq (g_fam ξ) tx.1 tx.2 ∂μ = 0 := by
                    rw [integral_prod _ hi_0]
                    have hnn : 0 ≤ ∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam ξ) q y :=
                      integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                    have hsq := congrArg (· ^ 2) hG0
                    dsimp [Gw] at hsq; rwa [Real.sq_sqrt hnn, zero_pow two_ne_zero] at hsq
                  have hzero_ae : ∀ᵐ tx ∂μ, gradNormSq (g_fam ξ) tx.1 tx.2 = 0 :=
                    (integral_eq_zero_iff_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi_0).mp hG0'
                  have hcr0 : ∫ tx, ∑ i : Fin 3, ‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ∂μ = 0 := by
                    refine integral_eq_zero_of_ae ?_
                    filter_upwards [hzero_ae] with tx htx
                    refine Finset.sum_eq_zero fun i _ => ?_
                    have hi0 : ‖g_fam ξ tx.1 tx.2 i‖ ^ 2 = 0 :=
                      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp htx i (Finset.mem_univ i)
                    rw [sq_eq_zero_iff.mp hi0, zero_mul]
                  rw [hcr0, hG0, zero_mul]
                · have hGw_pos : 0 < Gw := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hG0)
                  let s := Real.sqrt (D_seq n) / Gw
                  have hs_pos : 0 < s := div_pos hsD_pos hGw_pos
                  have hpt_am : ∀ tx : ℝ × Space3,
                      ∑ i : Fin 3, ‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ≤
                        (s / 2) * gradNormSq (g_fam ξ) tx.1 tx.2 +
                        (1 / (2 * s)) * ∑ i : Fin 3, ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ^ 2 := by
                    intro tx; unfold gradNormSq
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun i _ => ?_
                    have hsq : 0 ≤ (Real.sqrt s * ‖g_fam ξ tx.1 tx.2 i‖ -
                        (Real.sqrt s)⁻¹ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖) ^ 2 := sq_nonneg _
                    have hmul : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne'
                    have hsq1 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
                    have hsq2 : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, hsq1]
                    have hexp : (Real.sqrt s * ‖g_fam ξ tx.1 tx.2 i‖ -
                        (Real.sqrt s)⁻¹ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖) ^ 2 =
                        s * ‖g_fam ξ tx.1 tx.2 i‖ ^ 2 -
                        2 * (‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖) +
                        s⁻¹ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ^ 2 := by
                      calc _ = (Real.sqrt s) ^ 2 * ‖g_fam ξ tx.1 tx.2 i‖ ^ 2 -
                            2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * (‖g_fam ξ tx.1 tx.2 i‖ * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖) +
                            ((Real.sqrt s)⁻¹) ^ 2 * ‖g_fam (ξ_seq n) tx.1 tx.2 i - g_fam ξ tx.1 tx.2 i‖ ^ 2 := by ring
                        _ = _ := by rw [hsq1, hmul, hsq2]; ring
                    rw [hexp] at hsq
                    have hdiv : 1 / (2 * s) = s⁻¹ / 2 := by field_simp [hs_pos.ne']
                    rw [hdiv]; linarith
                  have hmono := integral_mono hi_cross ((hi_0.const_mul (s / 2)).add (hi_d.const_mul (1 / (2 * s)))) hpt_am
                  simp_rw [Pi.add_apply] at hmono
                  rw [integral_add (hi_0.const_mul _) (hi_d.const_mul _),
                    integral_const_mul, integral_const_mul,
                    integral_prod _ hi_0, integral_prod _ hi_d] at hmono
                  have hGw2 : ∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam ξ) q y = Gw ^ 2 :=
                    (Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ =>
                      Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
                  have hD2 : ∫ q in Set.Ioo ε 1, ∫ y : Space3, ∑ i : Fin 3, ‖g_fam (ξ_seq n) q y i - g_fam ξ q y i‖ ^ 2 =
                      (Real.sqrt (D_seq n)) ^ 2 := (Real.sq_sqrt hDn_nn).symm
                  rw [hGw2, hD2] at hmono
                  have hsimp : s / 2 * Gw ^ 2 + 1 / (2 * s) * Real.sqrt (D_seq n) ^ 2 = Gw * Real.sqrt (D_seq n) := by
                    dsimp [s]; field_simp [hGw_pos.ne', hsD_pos.ne']; ring
                  linarith
            rw [integral_prod _ hi_0, integral_prod _ hi_d] at hle1
            have hGw2 : ∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam ξ) q y = Gw ^ 2 :=
              (Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
            have hD2 : ∫ q in Set.Ioo ε 1, ∫ y : Space3, ∑ i : Fin 3, ‖g_fam (ξ_seq n) q y i - g_fam ξ q y i‖ ^ 2 =
                (Real.sqrt (D_seq n)) ^ 2 := (Real.sq_sqrt hDn_nn).symm
            rw [hGw2, hD2] at hle1
            nlinarith
          calc Real.sqrt (∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam (ξ_seq n)) q y)
              ≤ Real.sqrt ((Gw + Real.sqrt (D_seq n)) ^ 2) := Real.sqrt_le_sqrt htri_sq
            _ = Gw + Real.sqrt (D_seq n) := Real.sqrt_sq (by positivity)
            _ ≤ Gw + 1 := by linarith [le_trans hsqrtD_lt.le (min_le_left _ _)]
        have hsqrtD_le : Real.sqrt (D_seq n) ≤ δ / (4 * Cε * (2 * Gw + 1)) :=
          le_trans hsqrtD_lt.le (min_le_right _ _)
        calc |(∫ q in Set.Ioo ε (t_seq n), ∫ y in Metric.ball x0 r, gradNormSq (g_fam (ξ_seq n)) q y) -
              (∫ q in Set.Ioo ε (t_seq n), ∫ y in Metric.ball x0 r, gradNormSq (g_fam ξ) q y)|
            ≤ (Real.sqrt (∫ q in Set.Ioo ε 1, ∫ y : Space3, gradNormSq (g_fam (ξ_seq n)) q y) + Gw) *
                Real.sqrt (D_seq n) := h1
          _ ≤ (2 * Gw + 1) * (δ / (4 * Cε * (2 * Gw + 1))) :=
              mul_le_mul (by linarith) hsqrtD_le (Real.sqrt_nonneg _) (by positivity)
          _ = δ / (4 * Cε) := by
              have hne : (2 * Gw + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hne, hCε_pos.ne']
      unfold centeredEnergy
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
      have hcomb : |(sSup Sn + ∫ q in Set.Ioo ε (t_seq n), ∫ y in Metric.ball x0 r, gradNormSq (g_fam (ξ_seq n)) q y) -
          (sSup S0 + ∫ q in Set.Ioo ε (t_seq n), ∫ y in Metric.ball x0 r, gradNormSq (g_fam ξ) q y)| ≤ δ / (2 * Cε) := by
        calc |(sSup Sn + _) - (sSup S0 + _)|
            = |(sSup Sn - sSup S0) + ((∫ q in Set.Ioo ε (t_seq n), ∫ y in Metric.ball x0 r, gradNormSq (g_fam (ξ_seq n)) q y) -
                (∫ q in Set.Ioo ε (t_seq n), ∫ y in Metric.ball x0 r, gradNormSq (g_fam ξ) q y))| := by
              congr 1; ring
          _ ≤ |sSup Sn - sSup S0| + |_ - _| := abs_add_le _ _
          _ ≤ δ / (4 * Cε) + δ / (4 * Cε) := add_le_add hA_diff hB_diff
          _ = δ / (2 * Cε) := by ring
      calc r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * |(sSup Sn + _) - (sSup S0 + _)|
          ≤ Cε * (δ / (2 * Cε)) := mul_le_mul hr_pow hcomb (abs_nonneg _) hCε_pos.le
        _ = δ / 2 := by field_simp [hCε_pos.ne']
    -- Take `sSup` over `r ≥ √(t_seq n)`.
    rcases houter_bdd (ξ_seq n) (t_seq n) (htn_Icc n) with ⟨Bn, _, hBn⟩
    rcases houter_bdd ξ (t_seq n) (htn_Icc n) with ⟨B0, _, hB0⟩
    have hSn_bdd : BddAbove { val : ℝ | ∃ r : ℝ, Real.sqrt (t_seq n) ≤ r ∧
        val = centeredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε r (t_seq n) } :=
      ⟨Bn, by rintro _ ⟨r, hr, rfl⟩; exact (hBn r hr).2⟩
    have hS0_bdd : BddAbove { val : ℝ | ∃ r : ℝ, Real.sqrt (t_seq n) ≤ r ∧
        val = centeredEnergy (w_fam ξ) (g_fam ξ) x0 a ε r (t_seq n) } :=
      ⟨B0, by rintro _ ⟨r, hr, rfl⟩; exact (hB0 r hr).2⟩
    have hsup_le : |supCenteredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε (t_seq n) -
        supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε (t_seq n)| ≤ δ / 2 := by
      unfold supCenteredEnergy
      rw [abs_le]; constructor
      · have hle : sSup { val : ℝ | ∃ r : ℝ, Real.sqrt (t_seq n) ≤ r ∧
            val = centeredEnergy (w_fam ξ) (g_fam ξ) x0 a ε r (t_seq n) } ≤
            sSup { val : ℝ | ∃ r : ℝ, Real.sqrt (t_seq n) ≤ r ∧
            val = centeredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε r (t_seq n) } + δ / 2 := by
          refine csSup_le ⟨_, Real.sqrt (t_seq n), le_rfl, rfl⟩ ?_
          rintro _ ⟨r, hr, rfl⟩
          have h1 := (abs_le.mp (hE_diff r hr)).1
          have h2 : centeredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε r (t_seq n) ≤
              sSup { val : ℝ | ∃ r : ℝ, Real.sqrt (t_seq n) ≤ r ∧
              val = centeredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε r (t_seq n) } :=
            le_csSup hSn_bdd ⟨r, hr, rfl⟩
          linarith
        linarith
      · have hle : sSup { val : ℝ | ∃ r : ℝ, Real.sqrt (t_seq n) ≤ r ∧
            val = centeredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε r (t_seq n) } ≤
            sSup { val : ℝ | ∃ r : ℝ, Real.sqrt (t_seq n) ≤ r ∧
            val = centeredEnergy (w_fam ξ) (g_fam ξ) x0 a ε r (t_seq n) } + δ / 2 := by
          refine csSup_le ⟨_, Real.sqrt (t_seq n), le_rfl, rfl⟩ ?_
          rintro _ ⟨r, hr, rfl⟩
          have h1 := (abs_le.mp (hE_diff r hr)).2
          have h2 : centeredEnergy (w_fam ξ) (g_fam ξ) x0 a ε r (t_seq n) ≤
              sSup { val : ℝ | ∃ r : ℝ, Real.sqrt (t_seq n) ≤ r ∧
              val = centeredEnergy (w_fam ξ) (g_fam ξ) x0 a ε r (t_seq n) } :=
            le_csSup hS0_bdd ⟨r, hr, rfl⟩
          linarith
        linarith
    linarith
  -- Piece II: continuity in `t` for fixed `ξ`: `supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε (t_seq n) → ... t`.
  have hpiece2 : Filter.Tendsto (fun n => supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε (t_seq n))
      Filter.atTop (nhds (supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε t)) := by
    let w := w_fam ξ
    let g := g_fam ξ
    rcases isCompact_Icc.exists_bound_of_continuousOn (hw_cont_t ξ) with ⟨Mw, hMw⟩
    let Mw' := max Mw 0
    have hG_prod : Integrable (fun tx : ℝ × Space3 => gradNormSq g tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε 1)).prod volume) := gradNormSq_integrable_prod (hg_memLp ξ)
    let gradSlice : ℝ → ℝ := fun q => ∫ y : Space3, gradNormSq g q y
    have hgradSlice_int : IntegrableOn gradSlice (Set.Ioo ε 1) := hG_prod.integral_prod_left
    let Gtot : ℝ := ∫ q in Set.Ioo ε 1, gradSlice q
    have hGtot_nn : 0 ≤ Gtot := integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    let Cε := ε ^ (-((1 : ℝ) / 2 + 2 * a))
    have hCε_pos : 0 < Cε := Real.rpow_pos_of_pos hε _
    let Bmax : ℝ := Cε * (Mw' ^ 2 + Gtot)
    have hBmax_nn : 0 ≤ Bmax := by positivity
    -- Key monotonicity comparison for any `ε ≤ t1 ≤ t2 ≤ 1`:
    -- (1) `S(t1) ≤ (t2 / t1)^d * S(t2)`
    -- (2) `S(t2) ≤ S(t1) + Cε * (2 Mw' * sup_{q ∈ [t1, t2]} ‖w q - w t1‖ + ∫_{t1}^{t2} gradSlice)`.
    have hcomp_t : ∀ t1 t2 : ℝ, ε ≤ t1 → t1 ≤ t2 → t2 ≤ 1 → ∀ w_mod : ℝ, 0 ≤ w_mod →
        (∀ q ∈ Set.Icc t1 t2, ‖w q - w t1‖ ≤ w_mod) →
        supCenteredEnergy w g x0 a ε t1 ≤ (t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) * supCenteredEnergy w g x0 a ε t2 ∧
        supCenteredEnergy w g x0 a ε t2 ≤ supCenteredEnergy w g x0 a ε t1 +
          Cε * (2 * Mw' * w_mod + ∫ q in t1..t2, gradSlice q) := by
      intro t1 t2 hε1 h12 h21 w_mod hw_mod_nn hw_mod
      have ht1_pos : 0 < t1 := lt_of_lt_of_le hε hε1
      have ht2_pos : 0 < t2 := lt_of_lt_of_le ht1_pos h12
      rcases houter_bdd ξ t1 ⟨hε1, le_trans h12 h21⟩ with ⟨B1, _, hB1⟩
      rcases houter_bdd ξ t2 ⟨le_trans hε1 h12, h21⟩ with ⟨B2, _, hB2⟩
      have hS1_bdd : BddAbove { val : ℝ | ∃ r : ℝ, Real.sqrt t1 ≤ r ∧ val = centeredEnergy w g x0 a ε r t1 } :=
        ⟨B1, by rintro _ ⟨r, hr, rfl⟩; exact (hB1 r hr).2⟩
      have hS2_bdd : BddAbove { val : ℝ | ∃ r : ℝ, Real.sqrt t2 ≤ r ∧ val = centeredEnergy w g x0 a ε r t2 } :=
        ⟨B2, by rintro _ ⟨r, hr, rfl⟩; exact (hB2 r hr).2⟩
      have hS2_nn : 0 ≤ supCenteredEnergy w g x0 a ε t2 :=
        le_trans (hB2 (Real.sqrt t2) le_rfl).1 (le_csSup hS2_bdd ⟨Real.sqrt t2, le_rfl, rfl⟩)
      -- Monotonicity of numerator `N(r, t)` in `r` and `t`.
      have hN_mono : ∀ r1 r2 : ℝ, r1 ≤ r2 →
          (sSup { val : ℝ | ∃ q ∈ Set.Icc ε t1, val = ∫ y in Metric.ball x0 r1, ‖(w q).1 y‖ ^ 2 } +
            ∫ q in Set.Ioo ε t1, ∫ y in Metric.ball x0 r1, gradNormSq g q y) ≤
          (sSup { val : ℝ | ∃ q ∈ Set.Icc ε t2, val = ∫ y in Metric.ball x0 r2, ‖(w q).1 y‖ ^ 2 } +
            ∫ q in Set.Ioo ε t2, ∫ y in Metric.ball x0 r2, gradNormSq g q y) := by
        intro r1 r2 hr12
        rcases hinner_bdd ξ r2 t2 ⟨le_trans hε1 h12, h21⟩ with ⟨_, _, _, hA2_bdd⟩
        refine add_le_add ?_ ?_
        · refine csSup_le ⟨_, ε, ⟨le_rfl, hε1⟩, rfl⟩ ?_
          rintro _ ⟨q, hq, rfl⟩
          have hu2 : Integrable (fun y : Space3 => ‖(w q).1 y‖ ^ 2) volume :=
            (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
          have hball_m : ∫ y in Metric.ball x0 r1, ‖(w q).1 y‖ ^ 2 ≤
              ∫ y in Metric.ball x0 r2, ‖(w q).1 y‖ ^ 2 :=
            setIntegral_mono_set hu2.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall (Metric.ball_subset_ball hr12))
          exact le_trans hball_m (le_csSup hA2_bdd ⟨q, ⟨hq.1, le_trans hq.2 h12⟩, rfl⟩)
        · let μ1 := (volume.restrict (Set.Ioo ε t1)).prod (volume.restrict (Metric.ball x0 r1))
          let μ2 := (volume.restrict (Set.Ioo ε t2)).prod (volume.restrict (Metric.ball x0 r2))
          let μ := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
          have h12_m : μ1 ≤ μ2 := Measure.prod_mono
            (Measure.restrict_mono (Set.Ioo_subset_Ioo_right h12) le_rfl)
            (Measure.restrict_mono (Metric.ball_subset_ball hr12) le_rfl)
          have h2_m : μ2 ≤ μ := Measure.prod_mono
            (Measure.restrict_mono (Set.Ioo_subset_Ioo_right h21) le_rfl) Measure.restrict_le_self
          rw [← integral_prod _ (hG_prod.mono_measure (le_trans h12_m h2_m)),
            ← integral_prod _ (hG_prod.mono_measure h2_m)]
          exact integral_mono_measure h12_m
            (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (hG_prod.mono_measure h2_m)
      constructor
      · -- (1) `S(t1) ≤ (t2 / t1)^d * S(t2)`
        unfold supCenteredEnergy
        refine csSup_le ⟨_, Real.sqrt t1, le_rfl, rfl⟩ ?_
        rintro _ ⟨r, hr, rfl⟩
        by_cases hr2 : Real.sqrt t2 ≤ r
        · have hmono : centeredEnergy w g x0 a ε r t1 ≤ centeredEnergy w g x0 a ε r t2 := by
            unfold centeredEnergy
            exact mul_le_mul_of_nonneg_left (hN_mono r r le_rfl)
              (Real.rpow_nonneg (lt_of_lt_of_le (Real.sqrt_pos.mpr ht1_pos) hr).le _)
          have hge1 : 1 ≤ (t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) :=
            Real.one_le_rpow ((one_le_div ht1_pos).mpr h12) hd_pos.le
          calc centeredEnergy w g x0 a ε r t1
              ≤ centeredEnergy w g x0 a ε r t2 := hmono
            _ ≤ supCenteredEnergy w g x0 a ε t2 := le_csSup hS2_bdd ⟨r, hr2, rfl⟩
            _ = 1 * supCenteredEnergy w g x0 a ε t2 := (one_mul _).symm
            _ ≤ (t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) * supCenteredEnergy w g x0 a ε t2 :=
                mul_le_mul_of_nonneg_right hge1 hS2_nn
        · push Not at hr2
          have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr ht1_pos) hr
          have hpow_le : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤
              (t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) * (Real.sqrt t2) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
            have h1 : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤ (Real.sqrt t1) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
              rw [Real.rpow_neg hr_pos.le, Real.rpow_neg (Real.sqrt_nonneg t1)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr ht1_pos) _)
                (Real.rpow_le_rpow (Real.sqrt_nonneg t1) hr h2d_pos.le)
            have h2 : (Real.sqrt t1) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) = t1 ^ (-((1 : ℝ) / 2 + 2 * a)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht1_pos.le]; congr 1; ring
            have h3 : (Real.sqrt t2) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) = t2 ^ (-((1 : ℝ) / 2 + 2 * a)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht2_pos.le]; congr 1; ring
            rw [h2, Real.rpow_neg ht1_pos.le] at h1
            have hrhs : (t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) * (Real.sqrt t2) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) =
                (t1 ^ ((1 : ℝ) / 2 + 2 * a))⁻¹ := by
              rw [h3, Real.div_rpow ht2_pos.le ht1_pos.le, Real.rpow_neg ht2_pos.le]
              field_simp [(Real.rpow_pos_of_pos ht1_pos _).ne', (Real.rpow_pos_of_pos ht2_pos _).ne']
            rw [hrhs]
            exact h1
          have hN_nn : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t1, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } +
              ∫ q in Set.Ioo ε t1, ∫ y in Metric.ball x0 r, gradNormSq g q y := by
            rcases hinner_bdd ξ r t1 ⟨hε1, le_trans h12 h21⟩ with ⟨_, _, _, hbdd⟩
            exact add_nonneg (le_trans (integral_nonneg fun _ => sq_nonneg _) (le_csSup hbdd ⟨ε, ⟨le_rfl, hε1⟩, rfl⟩))
              (integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hE_le : centeredEnergy w g x0 a ε r t1 ≤
              (t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) * centeredEnergy w g x0 a ε (Real.sqrt t2) t2 := by
            unfold centeredEnergy
            rw [← mul_assoc]
            exact mul_le_mul hpow_le (hN_mono r (Real.sqrt t2) hr2.le) hN_nn (by positivity)
          exact le_trans hE_le (mul_le_mul_of_nonneg_left
            (le_csSup hS2_bdd ⟨Real.sqrt t2, le_rfl, rfl⟩) (by positivity))
      · -- (2) `S(t2) ≤ S(t1) + Cε * (2 Mw' * w_mod + ∫_{t1}^{t2} gradSlice)`
        unfold supCenteredEnergy
        refine csSup_le ⟨_, Real.sqrt t2, le_rfl, rfl⟩ ?_
        rintro _ ⟨r, hr, rfl⟩
        have hr1 : Real.sqrt t1 ≤ r := le_trans (Real.sqrt_le_sqrt h12) hr
        have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr ht2_pos) hr
        have hr_pow : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤ Cε := by
          have hse_le : Real.sqrt ε ≤ r := le_trans (Real.sqrt_le_sqrt hε1) hr1
          have hε_eq : Cε = (Real.sqrt ε) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
            dsimp [Cε]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
          rw [hε_eq, Real.rpow_neg hr_pos.le, Real.rpow_neg (Real.sqrt_nonneg ε)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hε) _)
            (Real.rpow_le_rpow (Real.sqrt_nonneg ε) hse_le h2d_pos.le)
        -- Inner `sSup` bound.
        rcases hinner_bdd ξ r t1 ⟨hε1, le_trans h12 h21⟩ with ⟨_, _, _, hA1_bdd⟩
        have hA_le : sSup { val : ℝ | ∃ q ∈ Set.Icc ε t2, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } ≤
            sSup { val : ℝ | ∃ q ∈ Set.Icc ε t1, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } + 2 * Mw' * w_mod := by
          refine csSup_le ⟨_, ε, ⟨le_rfl, le_trans hε1 h12⟩, rfl⟩ ?_
          rintro _ ⟨q, hq, rfl⟩
          by_cases hqt1 : q ≤ t1
          · have h1 : ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 ≤
                sSup { val : ℝ | ∃ q' ∈ Set.Icc ε t1, val = ∫ y in Metric.ball x0 r, ‖(w q').1 y‖ ^ 2 } :=
              le_csSup hA1_bdd ⟨q, ⟨hq.1, hqt1⟩, rfl⟩
            have hnn : 0 ≤ 2 * Mw' * w_mod := by positivity
            linarith
          · push Not at hqt1
            have h1 := (abs_le.mp (abs_sq_ball_integral_sub_le (w q).1 (w t1).1 x0 r)).2
            have h2 : ∫ y in Metric.ball x0 r, ‖(w t1).1 y‖ ^ 2 ≤
                sSup { val : ℝ | ∃ q' ∈ Set.Icc ε t1, val = ∫ y in Metric.ball x0 r, ‖(w q').1 y‖ ^ 2 } :=
              le_csSup hA1_bdd ⟨t1, ⟨hε1, le_rfl⟩, rfl⟩
            have hnorm_sum : ‖(w q).1‖ + ‖(w t1).1‖ ≤ 2 * Mw' := by
              have ha : ‖w q‖ ≤ Mw' := le_trans (hMw q ⟨hq.1, le_trans hq.2 h21⟩) (le_max_left Mw 0)
              have hb : ‖w t1‖ ≤ Mw' := le_trans (hMw t1 ⟨hε1, le_trans h12 h21⟩) (le_max_left Mw 0)
              change ‖w q‖ + ‖w t1‖ ≤ 2 * Mw'
              linarith
            have hdiff_le : ‖(w q).1 - (w t1).1‖ ≤ w_mod := hw_mod q ⟨hqt1.le, hq.2⟩
            have hprod := mul_le_mul hnorm_sum hdiff_le (norm_nonneg _) (by positivity)
            linarith
        -- Gradient integral bound via `intervalIntegral.integral_add_adjacent_intervals`.
        have hB_le : ∫ q in Set.Ioo ε t2, ∫ y in Metric.ball x0 r, gradNormSq g q y ≤
            (∫ q in Set.Ioo ε t1, ∫ y in Metric.ball x0 r, gradNormSq g q y) +
            ∫ q in t1..t2, gradSlice q := by
          let f_r : ℝ → ℝ := fun q => ∫ y in Metric.ball x0 r, gradNormSq g q y
          have hf_r_int : IntegrableOn f_r (Set.Ioo ε 1) :=
            (hG_prod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
          have h1 : ∫ q in Set.Ioo ε t2, f_r q = ∫ q in ε..t2, f_r q := by
            rw [intervalIntegral.integral_of_le (le_trans hε1 h12), integral_Ioc_eq_integral_Ioo]
          have h2 : ∫ q in Set.Ioo ε t1, f_r q = ∫ q in ε..t1, f_r q := by
            rw [intervalIntegral.integral_of_le hε1, integral_Ioc_eq_integral_Ioo]
          have hint_a : IntervalIntegrable f_r volume ε t1 := by
            rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hε1]
            exact hf_r_int.mono_set (Set.Ioo_subset_Ioo_right (le_trans h12 h21))
          have hint_b : IntervalIntegrable f_r volume t1 t2 := by
            rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h12]
            exact hf_r_int.mono_set (Set.Ioo_subset_Ioo hε1 h21)
          have hint_g : IntervalIntegrable gradSlice volume t1 t2 := by
            rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h12]
            exact hgradSlice_int.mono_set (Set.Ioo_subset_Ioo hε1 h21)
          rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b]
          refine add_le_add le_rfl ?_
          rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_mono_ae_restrict (hf_r_int.mono_set (Set.Ioo_subset_Ioo hε1 h21))
            (hgradSlice_int.mono_set (Set.Ioo_subset_Ioo hε1 h21)) ?_
          have hae_slice : ∀ᵐ q ∂(volume.restrict (Set.Ioo ε 1)), Integrable (fun y => gradNormSq g q y) volume :=
            hG_prod.prod_right_ae
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo hε1 h21) hae_slice] with q hq
          exact setIntegral_le_integral hq (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hdiff_nn : 0 ≤ 2 * Mw' * w_mod + ∫ q in t1..t2, gradSlice q := by
          refine add_nonneg (by positivity) ?_
          rw [intervalIntegral.integral_of_le h12]
          exact integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hE_le : centeredEnergy w g x0 a ε r t2 ≤
            centeredEnergy w g x0 a ε r t1 + Cε * (2 * Mw' * w_mod + ∫ q in t1..t2, gradSlice q) := by
          unfold centeredEnergy
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le)
            (Real.rpow_nonneg hr_pos.le (-(2 * ((1 : ℝ) / 2 + 2 * a))))
          have h2 : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * (2 * Mw' * w_mod + ∫ q in t1..t2, gradSlice q) ≤
              Cε * (2 * Mw' * w_mod + ∫ q in t1..t2, gradSlice q) :=
            mul_le_mul_of_nonneg_right hr_pow hdiff_nn
          linarith
        exact le_trans hE_le (add_le_add (le_csSup hS1_bdd ⟨r, hr1, rfl⟩) le_rfl)
    -- Apply `hcomp_t` to `t1 = min (t_seq n) t`, `t2 = max (t_seq n) t` to prove `tendsto`.
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have ht_pos : 0 < t := lt_of_lt_of_le hε ht_Icc.1
    -- 1) Continuity of `s ↦ ∫ q in ε..s, gradSlice q` at `t` on `Icc ε 1`.
    have hprim_cont : ContinuousOn (fun s : ℝ => ∫ q in ε..s, gradSlice q) (Set.Icc ε 1) := by
      have hint_all : IntervalIntegrable gradSlice volume ε 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_trans ht_Icc.1 ht_Icc.2)]
        exact hgradSlice_int
      have h1 := intervalIntegral.continuousOn_primitive_interval' hint_all (Set.left_mem_uIcc)
      simpa [Set.uIcc_of_le (le_trans ht_Icc.1 ht_Icc.2)] using h1
    rcases Metric.continuousWithinAt_iff.mp (hprim_cont t ht_Icc) (δ / (4 * Cε)) (by positivity) with ⟨ρ1, hρ1, hball1⟩
    -- 2) Continuity of `w` at `t` on `Icc ε 1`.
    rcases Metric.continuousWithinAt_iff.mp (hw_cont_t ξ t ht_Icc) (δ / (8 * Cε * (Mw' + 1))) (by positivity)
      with ⟨ρ2, hρ2, hball2⟩
    -- 3) Continuity of `s ↦ (max s t / min s t)^d` at `t`.
    have hratio_cont : ContinuousAt (fun s : ℝ => (max s t / min s t) ^ ((1 : ℝ) / 2 + 2 * a)) t := by
      have h1 : ContinuousAt (fun s : ℝ => max s t / min s t) t :=
        (continuous_id.max continuous_const).continuousAt.div
          (continuous_id.min continuous_const).continuousAt (by simp [ht_pos.ne'])
      exact h1.rpow_const (Or.inl (by simp [ht_pos.ne']))
    have hratio_t : (max t t / min t t) ^ ((1 : ℝ) / 2 + 2 * a) = 1 := by
      simp [div_self ht_pos.ne']
    rcases Metric.continuousAt_iff.mp hratio_cont (δ / (2 * (Bmax + 1))) (by positivity) with ⟨ρ3, hρ3, hball3⟩
    let ρ := min ρ1 (min ρ2 ρ3)
    have hρ_pos : 0 < ρ := lt_min hρ1 (lt_min hρ2 hρ3)
    rcases Metric.tendsto_atTop.mp ht_tend ρ hρ_pos with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hdist : dist (t_seq n) t < ρ := hN n hn
    let t1 := min (t_seq n) t
    let t2 := max (t_seq n) t
    have hε1 : ε ≤ t1 := le_min (htn_Icc n).1 ht_Icc.1
    have h12 : t1 ≤ t2 := min_le_max
    have h21 : t2 ≤ 1 := max_le (htn_Icc n).2 ht_Icc.2
    have hω_bd : ∀ q ∈ Set.Icc t1 t2, ‖w q - w t1‖ ≤ δ / (4 * Cε * (Mw' + 1)) := by
      intro q hq
      have hqt_lt : dist q t < ρ2 := by
        rw [Real.dist_eq] at hdist ⊢
        have hlt2 : |t_seq n - t| < ρ2 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
        rw [abs_lt] at hlt2 ⊢
        have h1 : t1 ≤ q := hq.1
        have h2 : q ≤ t2 := hq.2
        have hlo : t - ρ2 < t1 := lt_min (by linarith) (by linarith)
        have hhi : t2 < t + ρ2 := max_lt (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
      have ht1t_lt : dist t1 t < ρ2 := by
        rw [Real.dist_eq] at hdist ⊢
        have hlt2 : |t_seq n - t| < ρ2 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
        rw [abs_lt] at hlt2 ⊢
        have hlo : t - ρ2 < t1 := lt_min (by linarith) (by linarith)
        have hhi : t1 ≤ t := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      have hq_Icc : q ∈ Set.Icc ε 1 := ⟨le_trans hε1 hq.1, le_trans hq.2 h21⟩
      have ht1_Icc : t1 ∈ Set.Icc ε 1 := ⟨hε1, le_trans h12 h21⟩
      have h1 : ‖w q - w t‖ < δ / (8 * Cε * (Mw' + 1)) := by simpa [dist_eq_norm] using hball2 hq_Icc hqt_lt
      have h2 : ‖w t1 - w t‖ < δ / (8 * Cε * (Mw' + 1)) := by simpa [dist_eq_norm] using hball2 ht1_Icc ht1t_lt
      calc ‖w q - w t1‖ ≤ ‖w q - w t‖ + ‖w t - w t1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖w q - w t‖ + ‖w t1 - w t‖ := by rw [norm_sub_rev (w t) (w t1)]
        _ ≤ δ / (8 * Cε * (Mw' + 1)) + δ / (8 * Cε * (Mw' + 1)) := add_le_add h1.le h2.le
        _ = δ / (4 * Cε * (Mw' + 1)) := by
            have hne : (Mw' + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hne, hCε_pos.ne']; ring
    rcases hcomp_t t1 t2 hε1 h12 h21 (δ / (4 * Cε * (Mw' + 1))) (by positivity) hω_bd with ⟨hup1, hup2⟩
    have hgrad_small : ∫ q in t1..t2, gradSlice q < δ / (4 * Cε) := by
      have hint1 : IntervalIntegrable gradSlice volume ε t1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hε1]
        exact hgradSlice_int.mono_set (Set.Ioo_subset_Ioo_right (le_trans h12 h21))
      have hint2 : IntervalIntegrable gradSlice volume t1 t2 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h12]
        exact hgradSlice_int.mono_set (Set.Ioo_subset_Ioo hε1 h21)
      have hsub_eq : ∫ q in t1..t2, gradSlice q =
          (∫ q in ε..t2, gradSlice q) - (∫ q in ε..t1, gradSlice q) := by
        linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      rw [hsub_eq]
      have hdist1 : dist (t_seq n) t < ρ1 := lt_of_lt_of_le hdist (min_le_left _ _)
      have hlt_prim := hball1 (htn_Icc n) hdist1
      rw [Real.dist_eq] at hlt_prim
      by_cases hle : t_seq n ≤ t
      · have ht1e : t1 = t_seq n := min_eq_left hle
        have ht2e : t2 = t := max_eq_right hle
        rw [ht1e, ht2e]
        have := (abs_lt.mp hlt_prim).1
        linarith
      · push Not at hle
        have ht1e : t1 = t := min_eq_right hle.le
        have ht2e : t2 = t_seq n := max_eq_left hle.le
        rw [ht1e, ht2e]
        exact (abs_lt.mp hlt_prim).2
    have hS2_le_Bmax : supCenteredEnergy w g x0 a ε t2 ≤ Bmax := by
      unfold supCenteredEnergy
      refine csSup_le ⟨_, Real.sqrt t2, le_rfl, rfl⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      have h2 := houter_bdd ξ t2 ⟨le_trans hε1 h12, h21⟩
      -- Directly bound `centeredEnergy ... ≤ Bmax`.
      have ht2_pos : 0 < t2 := lt_of_lt_of_le hε (le_trans hε1 h12)
      have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr ht2_pos) hr
      have hr_pow : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤ Cε := by
        have hse_le : Real.sqrt ε ≤ r := le_trans (Real.sqrt_le_sqrt (le_trans hε1 h12)) hr
        have hε_eq : Cε = (Real.sqrt ε) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) := by
          dsimp [Cε]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
        rw [hε_eq, Real.rpow_neg hr_pos.le, Real.rpow_neg (Real.sqrt_nonneg ε)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hε) _)
          (Real.rpow_le_rpow (Real.sqrt_nonneg ε) hse_le h2d_pos.le)
      unfold centeredEnergy
      have hA_le : sSup { val : ℝ | ∃ q ∈ Set.Icc ε t2, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } ≤ Mw' ^ 2 := by
        refine csSup_le ⟨_, ε, ⟨le_rfl, le_trans hε1 h12⟩, rfl⟩ ?_
        rintro _ ⟨q, hq, rfl⟩
        have hu2 : Integrable (fun y : Space3 => ‖(w q).1 y‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
        calc ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2
            ≤ ∫ y : Space3, ‖(w q).1 y‖ ^ 2 := setIntegral_le_integral hu2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          _ = ‖w q‖ ^ 2 := (l2_norm_sq_eq_integral _).symm
          _ ≤ Mw' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMw q ⟨hq.1, le_trans hq.2 h21⟩) (le_max_left _ _)) 2
      have hB_le : ∫ q in Set.Ioo ε t2, ∫ y in Metric.ball x0 r, gradNormSq g q y ≤ Gtot := by
        let μ' := (volume.restrict (Set.Ioo ε t2)).prod (volume.restrict (Metric.ball x0 r))
        let μ := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
        have hμ'_le : μ' ≤ μ := Measure.prod_mono
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_right h21) le_rfl) Measure.restrict_le_self
        rw [← integral_prod _ (hG_prod.mono_measure hμ'_le)]
        dsimp [Gtot, gradSlice]; rw [← integral_prod _ hG_prod]
        exact integral_mono_measure hμ'_le (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hG_prod
      have hnn_sum : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t2, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } +
          ∫ q in Set.Ioo ε t2, ∫ y in Metric.ball x0 r, gradNormSq g q y := by
        rcases hinner_bdd ξ r t2 ⟨le_trans hε1 h12, h21⟩ with ⟨_, _, _, hbdd⟩
        exact add_nonneg (le_trans (integral_nonneg fun _ => sq_nonneg _) (le_csSup hbdd ⟨ε, ⟨le_rfl, le_trans hε1 h12⟩, rfl⟩))
          (integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact mul_le_mul hr_pow (add_le_add hA_le hB_le) hnn_sum hCε_pos.le
    have hdiff1 : supCenteredEnergy w g x0 a ε t1 - supCenteredEnergy w g x0 a ε t2 < δ := by
      have hdist3 : dist (t_seq n) t < ρ3 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
      have hlt3 := hball3 hdist3
      rw [hratio_t, Real.dist_eq] at hlt3
      have hrat_sub : (t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) - 1 < δ / (2 * (Bmax + 1)) := (abs_lt.mp hlt3).2
      have hS2_nn : 0 ≤ supCenteredEnergy w g x0 a ε t2 := by
        rcases houter_bdd ξ t2 ⟨le_trans hε1 h12, h21⟩ with ⟨B2, _, hB2⟩
        have hS2_bdd : BddAbove { val : ℝ | ∃ r : ℝ, Real.sqrt t2 ≤ r ∧ val = centeredEnergy w g x0 a ε r t2 } :=
          ⟨B2, by rintro _ ⟨r, hr, rfl⟩; exact (hB2 r hr).2⟩
        exact le_trans (hB2 (Real.sqrt t2) le_rfl).1 (le_csSup hS2_bdd ⟨Real.sqrt t2, le_rfl, rfl⟩)
      have h1 : supCenteredEnergy w g x0 a ε t1 - supCenteredEnergy w g x0 a ε t2 ≤
          ((t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) - 1) * supCenteredEnergy w g x0 a ε t2 := by linarith
      have h2 : ((t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) - 1) * supCenteredEnergy w g x0 a ε t2 ≤
          (δ / (2 * (Bmax + 1))) * (Bmax + 1) := by
        have hge0 : 0 ≤ (t2 / t1) ^ ((1 : ℝ) / 2 + 2 * a) - 1 := by
          have ht1_pos : 0 < t1 := lt_of_lt_of_le hε hε1
          linarith [Real.one_le_rpow ((one_le_div ht1_pos).mpr h12) hd_pos.le]
        exact mul_le_mul hrat_sub.le (by linarith) hS2_nn (by positivity)
      have h3 : (δ / (2 * (Bmax + 1))) * (Bmax + 1) = δ / 2 := by
        have hne : (Bmax + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hdiff2 : supCenteredEnergy w g x0 a ε t2 - supCenteredEnergy w g x0 a ε t1 < δ := by
      have hterm1 : Cε * (2 * Mw' * (δ / (4 * Cε * (Mw' + 1)))) ≤ δ / 2 := by
        have h1 : 2 * Mw' ≤ 2 * (Mw' + 1) := by linarith
        calc Cε * (2 * Mw' * (δ / (4 * Cε * (Mw' + 1))))
            ≤ Cε * (2 * (Mw' + 1) * (δ / (4 * Cε * (Mw' + 1)))) := by gcongr
          _ = δ / 2 := by
              have hne : (Mw' + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hne, hCε_pos.ne']; ring
      have hterm2 : Cε * ∫ q in t1..t2, gradSlice q < δ / 4 := by
        calc Cε * ∫ q in t1..t2, gradSlice q < Cε * (δ / (4 * Cε)) := mul_lt_mul_of_pos_left hgrad_small hCε_pos
          _ = δ / 4 := by field_simp [hCε_pos.ne']
      linarith
    rw [Real.dist_eq, abs_lt]
    by_cases hle : t_seq n ≤ t
    · have ht1e : t1 = t_seq n := min_eq_left hle
      have ht2e : t2 = t := max_eq_right hle
      rw [ht1e, ht2e] at hdiff1 hdiff2
      exact ⟨by linarith, by linarith⟩
    · push Not at hle
      have ht1e : t1 = t := min_eq_right hle.le
      have ht2e : t2 = t_seq n := max_eq_left hle.le
      rw [ht1e, ht2e] at hdiff1 hdiff2
      exact ⟨by linarith, by linarith⟩
  -- Combine Piece I and Piece II via triangle inequality.
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rcases Metric.tendsto_atTop.mp hpiece1 (δ / 2) (by positivity) with ⟨N1, hN1⟩
  rcases Metric.tendsto_atTop.mp hpiece2 (δ / 2) (by positivity) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_abs] at h1
  rw [Real.dist_eq] at h2 ⊢
  calc |supCenteredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε (t_seq n) -
        supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε t|
      ≤ |supCenteredEnergy (w_fam (ξ_seq n)) (g_fam (ξ_seq n)) x0 a ε (t_seq n) -
         supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε (t_seq n)| +
        |supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε (t_seq n) -
         supCenteredEnergy (w_fam ξ) (g_fam ξ) x0 a ε t| := abs_sub_le _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

/-! ### Part 10: Main Theorem `proposition_5_1_from_lemma_4_1` -/

/-- Proposition 5.1 derived from Lemma 4.1 via the finite-dimensional shooting engine
(`Section5Shooting.lean`), covering both `F = {0}` and `F ≠ {0}` and arbitrary `m ≥ 0`
separated centers. -/
theorem proposition_5_1_from_lemma_4_1
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    (ns : MollifiedNSFacts) (brouwer : BrouwerNoRetraction)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i))
    (hL41a :
      ∃ M_min : ℝ, 0 < M_min ∧
        ∀ M : ℝ, M_min ≤ M →
          ∃ T_str : ℝ, 0 < T_str ∧ T_str < 1 ∧
            ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ) (f : Fin m → sp.F)
              (w0 : EnergySpace) (w : ℝ → EnergySpace)
              (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
              0 < ε → ε ≤ t → t ≤ T_str → 0 < h → h ≤ Real.sqrt ε →
              (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) →
              ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
                mollify ker ε g.1 x +
                  ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) →
              IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
                w0 ε h w gradW p →
              (∀ k : Fin m, ∀ q ∈ Set.Icc ε t,
                supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2 ∧
                sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) q) ≤ 1) →
              ∀ k : Fin m, supCenteredEnergy w gradW (cfg.centers k) a ε t < M ^ 2)
    (hL41b :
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
                Filter.atTop (nhds (sp.A v))) :
    ∃ (M T : ℝ), 0 < M ∧ 0 < T ∧ T < 1 ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h : ℝ),
        0 < ε → ε < T → 0 < h → h ≤ Real.sqrt ε →
        ∃ (f : Fin m → sp.F) (w0 : EnergySpace) (w : ℝ → EnergySpace)
          (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) ∧
          ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
            mollify ker ε g.1 x +
              ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) ∧
          IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
            w0 ε h w gradW p ∧
          (∀ k : Fin m, ∀ t ∈ Set.Icc ε T,
            supCenteredEnergy w gradW (cfg.centers k) a ε t ≤ M ^ 2 ∧
            sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) t) ≤ 1) := by
  let _ := hf
  -- Step 1: Initial inversion threshold `T0 ∈ (0, 1/4]`.
  rcases exists_initial_inversion ha2 sp ker cfg g hg with ⟨T0, hT0_pos, hT0_le, hInv⟩
  -- Step 2: Uniform initial centered energy bound `C_init`.
  rcases initial_supCenteredEnergy_bound ha1 ha2 sp ker cfg g hg with ⟨C_init, hC_init_pos, hInitE⟩
  -- Step 3: Fix `M` from `hL41a` and `C_init`, then obtain `T_str` and `T_out`.
  rcases hL41a with ⟨M_min, hM_min_pos, hStr_all⟩
  let M : ℝ := max M_min (Real.sqrt (C_init + 1)) + 1
  have hM_pos : 0 < M := by positivity
  have hM_ge_min : M_min ≤ M := by dsimp [M]; linarith [le_max_left M_min (Real.sqrt (C_init + 1))]
  have hC_lt_Msq : C_init < M ^ 2 := by
    have h1 : Real.sqrt (C_init + 1) < M := by
      dsimp [M]; linarith [le_max_right M_min (Real.sqrt (C_init + 1))]
    have h2 : C_init + 1 < M ^ 2 := by
      have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith
  rcases hStr_all M hM_ge_min with ⟨T_str, hT_str_pos, hT_str_lt1, hStr⟩
  rcases exists_outward_time sp θ ker cfg g hM_pos hL41b with ⟨T_out, hT_out_pos, hT_out_lt1, hOut⟩
  -- Step 4: Fix `T := min T0 (min T_str T_out) ∈ (0, 1)`.
  let T : ℝ := min T0 (min T_str T_out)
  have hT_pos : 0 < T := lt_min hT0_pos (lt_min hT_str_pos hT_out_pos)
  have hT_le_T0 : T ≤ T0 := min_le_left _ _
  have hT_le_str : T ≤ T_str := le_trans (min_le_right _ _) (min_le_left _ _)
  have hT_le_out : T ≤ T_out := le_trans (min_le_right _ _) (min_le_right _ _)
  have hT_lt1 : T < 1 := lt_of_le_of_lt hT_le_str hT_str_lt1
  refine ⟨M, T, hM_pos, hT_pos, hT_lt1, fun b ε h hε hεT hh hh_le => ?_⟩
  have hε1 : ε < 1 := lt_trans hεT hT_lt1
  have hε_le_T0 : ε ≤ T0 := le_trans hεT.le hT_le_T0
  have hε_le_qtr : ε ≤ (1 / 4 : ℝ) := le_trans hε_le_T0 hT0_le
  -- Step 5: Obtain continuous initial correction map `fOfXi` for this `ε`.
  rcases hInv ε hε hε_le_T0 with ⟨fOfXi, hfOfXi_cont, hfOfXi_bd, hfOfXi_coord⟩
  -- Step 6: Verify PDE hypotheses on `V = multiApproxProfile` and `D = multiDefectTensor`.
  let V := multiApproxProfile c θ cfg b
  let D := multiDefectTensor c θ cfg b
  rcases multiApproxProfile_continuousOn_and_bounded c θ cfg b hε hε1.le with ⟨hV_cont, CV, hV_bd⟩
  rcases multiDefectTensor_continuousOn_and_memLp2 c θ cfg b hε hε1 with ⟨_, hD_memLp⟩
  have hV_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2)
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := by
    have hsub : Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      Set.prod_mono_left fun t ht => lt_trans hε ht.1
    exact aestronglyMeasurable_prod_Ioo_of_continuousOn (hV_cont.mono hsub)
  -- Step 7: Canonical solution family `(w_fam ξ, g_fam ξ, p_fam ξ)` from `ns.mollified_NS_wellposed`.
  let w0_fam : (Fin m → sp.F) → EnergySpace := fun ξ => w0Map sp ker cfg g hε (fOfXi ξ)
  have hw0_cont : Continuous w0_fam := (w0Map_continuous sp ker cfg g hε).comp hfOfXi_cont
  have hwell : ∀ ξ : Fin m → sp.F,
      ∃ (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        IsRegularizedSolution ker V D (w0_fam ξ) ε h w gradW p := fun ξ =>
    ns.mollified_NS_wellposed ker V D ε h hε hε1 hh hh_le hV_meas ⟨CV, hV_bd⟩ hD_memLp (w0_fam ξ)
  choose w_fam g_fam p_fam hsol_fam using hwell
  -- Continuous dependence from `ns.mollified_NS_unique_and_cont_dep`.
  have hcont_dep := (ns.mollified_NS_unique_and_cont_dep ker V D ε h hε hε1 hh hh_le
    hV_meas ⟨CV, hV_bd⟩ hD_memLp).2
  have hw_unif : ∀ (ξ_seq : ℕ → Fin m → sp.F) (ξ : Fin m → sp.F),
      Filter.Tendsto ξ_seq Filter.atTop (nhds ξ) →
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc ε 1, ‖w_fam (ξ_seq n) t - w_fam ξ t‖ < δ :=
    fun ξ_seq ξ hξ =>
      (hcont_dep (fun n => w0_fam (ξ_seq n)) (w0_fam ξ)
        (fun n => w_fam (ξ_seq n)) (w_fam ξ)
        (fun n => g_fam (ξ_seq n)) (g_fam ξ)
        (fun n => p_fam (ξ_seq n)) (p_fam ξ)
        ((hw0_cont.tendsto ξ).comp hξ) (fun n => hsol_fam (ξ_seq n)) (hsol_fam ξ)).1
  have hg_unif : ∀ (ξ_seq : ℕ → Fin m → sp.F) (ξ : Fin m → sp.F),
      Filter.Tendsto ξ_seq Filter.atTop (nhds ξ) →
      Filter.Tendsto (fun n => ∫ t in Set.Ioo ε 1, ∫ x : Space3,
          ∑ i : Fin 3, ‖g_fam (ξ_seq n) t x i - g_fam ξ t x i‖ ^ 2)
        Filter.atTop (nhds 0) :=
    fun ξ_seq ξ hξ =>
      (hcont_dep (fun n => w0_fam (ξ_seq n)) (w0_fam ξ)
        (fun n => w_fam (ξ_seq n)) (w_fam ξ)
        (fun n => g_fam (ξ_seq n)) (g_fam ξ)
        (fun n => p_fam (ξ_seq n)) (p_fam ξ)
        ((hw0_cont.tendsto ξ).comp hξ) (fun n => hsol_fam (ξ_seq n)) (hsol_fam ξ)).2
  -- Step 8: Time derivatives `c_deriv ξ k t` on `[ε, 1]` (and `[ε, T]`).
  have hderiv_ex : ∀ (ξ : Fin m → sp.F) (k : Fin m), ∃ d_fun : ℝ → sp.F,
      ∀ t ∈ Set.Icc ε 1,
        HasDerivWithinAt (fun q => rescaledProjCoord sp (w_fam ξ) (cfg.centers k) q)
          (d_fun t) (Set.Icc ε 1) t := fun ξ k =>
    rescaledProjCoord_hasDerivWithinAt c a sp θ ker cfg b hε hε1 hh (hsol_fam ξ) (cfg.centers k)
  choose c_deriv hc_deriv_Icc1 using hderiv_ex
  -- Step 9: Apply `finite_dim_shooting_engine`.
  let E_sup : (Fin m → sp.F) → Fin m → ℝ → ℝ :=
    fun ξ k t => supCenteredEnergy (w_fam ξ) (g_fam ξ) (cfg.centers k) a ε t
  let c_traj : (Fin m → sp.F) → Fin m → ℝ → sp.F :=
    fun ξ k t => rescaledProjCoord sp (w_fam ξ) (cfg.centers k) t
  have hshoot := finite_dim_shooting_engine sp brouwer hM_pos hεT E_sup c_traj c_deriv
    (fun k => supCenteredEnergy_joint_continuousOn ha1 sp hε hT_lt1.le w_fam g_fam
      (fun ξ => (hsol_fam ξ).continuous_H) (fun ξ => (hsol_fam ξ).grad_memLp2)
      hw_unif hg_unif (cfg.centers k))
    (fun k => rescaledProjCoord_joint_continuousOn sp hε hT_lt1.le w_fam
      (fun ξ => (hsol_fam ξ).continuous_H) hw_unif (cfg.centers k))
    (fun ξ k t ht => (hc_deriv_Icc1 ξ k t ⟨ht.1, le_trans ht.2 hT_lt1.le⟩).mono
      (Set.Icc_subset_Icc_right hT_lt1.le))
    (fun ξ _ k => by
      dsimp [c_traj]; unfold rescaledProjCoord
      rw [(hsol_fam ξ).init_eq]
      exact hfOfXi_coord ξ k)
    (fun ξ hξ k => lt_of_le_of_lt
      (hInitE ε hε hε_le_qtr (fOfXi ξ) (hfOfXi_bd ξ hξ) (w_fam ξ) (g_fam ξ) (hsol_fam ξ).init_eq k)
      hC_lt_Msq)
    (fun ξ t ht hξ hboot k =>
      hStr b ε h t (fOfXi ξ) (w0_fam ξ) (w_fam ξ) (g_fam ξ) (p_fam ξ)
        hε ht.1 (le_trans ht.2 hT_le_str) hh hh_le
        (hfOfXi_bd ξ hξ) (w0Map_ae sp ker cfg g hε (fOfXi ξ)) (hsol_fam ξ) hboot k)
    (fun ξ t ht hξ hboot k hk_one => by
      rcases hOut k b ε h t (fOfXi ξ) (w0_fam ξ) (w_fam ξ) (g_fam ξ) (p_fam ξ)
        hε ht.1 (le_trans ht.2 hT_le_out) hh hh_le
        (hfOfXi_bd ξ hξ) (w0Map_ae sp ker cfg g hε (fOfXi ξ)) (hsol_fam ξ) hboot hk_one with
        ⟨d, hd_deriv, hd_pos⟩
      have hd_eq : c_deriv ξ k t = d :=
        ((uniqueDiffOn_Icc hε1) t ⟨ht.1, le_trans ht.2 hT_lt1.le⟩).eq_deriv (Set.Icc ε 1)
          (hc_deriv_Icc1 ξ k t ⟨ht.1, le_trans ht.2 hT_lt1.le⟩) hd_deriv
      rwa [hd_eq])
  rcases hshoot with ⟨ξ, hξ_bd, hξ_boot⟩
  exact ⟨fOfXi ξ, w0_fam ξ, w_fam ξ, g_fam ξ, p_fam ξ,
    hfOfXi_bd ξ hξ_bd, w0Map_ae sp ker cfg g hε (fOfXi ξ), hsol_fam ξ, hξ_boot⟩

end NavierStokesPrevalence


