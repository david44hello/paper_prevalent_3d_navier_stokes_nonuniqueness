-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 3.1: Construction of `CompactTestProjection`, `L_eq_scriptL`, `F_in_H1`, and `sec3_spectral_split_and_lyapunov` -/

private lemma space3_smul_integral_eq'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 < a) (f : Space3 → E) :
    ∫ x : Space3, f (a • x) = a ^ (-(3 : ℝ)) • ∫ y : Space3, f y := by
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space3)) f a (hR := ha.le)
  rw [finrank_euclideanSpace_fin] at h1
  have habs : (a ^ 3)⁻¹ = a ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_neg ha.le]; norm_num
  rw [habs] at h1
  exact h1

private lemma scale_memLp2'' {f : Space3 → Space3} {a : ℝ} (ha : 0 < a) (hf : MemLp f 2 volume) :
    MemLp (fun x : Space3 => f (a • x)) 2 volume := by
  have hqmp : QuasiMeasurePreserving (fun x : Space3 => a • x) volume volume :=
    ⟨(continuous_const_smul a).measurable, by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [Measure.map_apply (continuous_const_smul a).measurable hs]
      have hpre : (fun x : Space3 => a • x) ⁻¹' s = (a⁻¹) • s := by
        ext x; simp only [Set.mem_preimage, Set.mem_smul_set]
        constructor
        · intro hx; exact ⟨a • x, hx, by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]⟩
        · rintro ⟨y, hy, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      rw [hpre, Measure.addHaar_smul, h0, mul_zero]⟩
  have hmeas : AEStronglyMeasurable (fun x : Space3 => f (a • x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hf_int : Integrable (fun y : Space3 => ‖f y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr (hf_int.comp_smul ha.ne')

private lemma integrable_inner_smooth_compact' (u : L2Field) {η : Space3 → Space3}
    (hη : IsSmoothCompactVec η) :
    Integrable (fun y : Space3 => inner ℝ (u y) (η y)) := by
  have hmem : MemLp η 2 (volume : Measure Space3) :=
    hη.1.continuous.memLp_of_hasCompactSupport hη.2
  have hL2 : Integrable (fun y : Space3 => inner ℝ (u y) ((hmem.toLp η) y)) :=
    L2.integrable_inner u (hmem.toLp η)
  refine hL2.congr ?_
  filter_upwards [hmem.coeFn_toLp] with y hy
  rw [hy]

/-- Construct an explicit `CompactTestProjection F embed` from Helmholtz--Weyl separation
(`hf.solenoidal_tests_separate`). -/
private noncomputable def buildCompactTestProjection
    (hf : HeatAndFredholmFacts)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (embed : F →ₗᵢ[ℝ] EnergySpace) : CompactTestProjection F embed := by
  classical
  let n : ℕ := Module.finrank ℝ F
  let b : Module.Basis (Fin n) ℝ F := Module.finBasis ℝ F
  -- Submodule of `Fin n → ℝ` realized by pairing `embed (b l)` with `IsSmoothCompactSolenoidal` tests.
  let S : Submodule ℝ (Fin n → ℝ) :=
    { carrier := { v : Fin n → ℝ | ∃ η : Space3 → Space3, IsSmoothCompactSolenoidal η ∧
        ∀ l : Fin n, v l = ∫ y : Space3, inner ℝ ((embed (b l)).1 y) (η y) }
      zero_mem' := ⟨0, ⟨⟨contDiff_const, HasCompactSupport.zero⟩, fun x => by
        unfold divVec partialDerivScalar
        simp [fderiv_const_apply]⟩, fun l => by simp⟩
      add_mem' := by
        rintro v₁ v₂ ⟨η₁, hη₁, hv₁⟩ ⟨η₂, hη₂, hv₂⟩
        refine ⟨fun x => η₁ x + η₂ x, ⟨⟨hη₁.1.1.add hη₂.1.1, hη₁.1.2.add hη₂.1.2⟩, fun x => ?_⟩, fun l => ?_⟩
        · unfold divVec partialDerivScalar
          have hcomp : ∀ i : Fin 3,
              fderiv ℝ (fun y : Space3 => (η₁ y + η₂ y) i) x (basis3 i) =
                fderiv ℝ (fun y : Space3 => η₁ y i) x (basis3 i) +
                fderiv ℝ (fun y : Space3 => η₂ y i) x (basis3 i) := by
            intro i
            have hd1 : DifferentiableAt ℝ (fun y : Space3 => η₁ y i) x :=
              ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη₁.1.1).differentiable (by simp) x
            have hd2 : DifferentiableAt ℝ (fun y : Space3 => η₂ y i) x :=
              ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη₂.1.1).differentiable (by simp) x
            have hsum := (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
            change fderiv ℝ ((fun y => η₁ y i) + (fun y => η₂ y i)) x (basis3 i) = _
            rw [hsum]; simp
          simp_rw [hcomp, Finset.sum_add_distrib]
          have h1 := hη₁.2 x; have h2 := hη₂.2 x
          unfold divVec partialDerivScalar at h1 h2
          linarith
        · simp only [Pi.add_apply, hv₁ l, hv₂ l, inner_add_right]
          exact (integral_add (integrable_inner_smooth_compact' (embed (b l)).1 hη₁.1)
            (integrable_inner_smooth_compact' (embed (b l)).1 hη₂.1)).symm
      smul_mem' := by
        rintro r v ⟨η, hη, hv⟩
        refine ⟨fun x => r • η x, ⟨⟨((r • ContinuousLinearMap.id ℝ Space3).contDiff).comp hη.1.1,
          hη.1.2.comp_left (smul_zero r)⟩, fun x => ?_⟩, fun l => ?_⟩
        · unfold divVec partialDerivScalar
          have hcomp : ∀ i : Fin 3,
              fderiv ℝ (fun y : Space3 => (r • η y) i) x (basis3 i) =
                r * fderiv ℝ (fun y : Space3 => η y i) x (basis3 i) := by
            intro i
            have hd : DifferentiableAt ℝ (fun y : Space3 => η y i) x :=
              ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1).differentiable (by simp) x
            have hsm := (hd.hasFDerivAt.const_smul r).fderiv
            change fderiv ℝ (r • fun y => η y i) x (basis3 i) = _
            rw [hsm]; simp
          simp_rw [hcomp, ← Finset.mul_sum]
          have h1 := hη.2 x
          unfold divVec partialDerivScalar at h1
          rw [h1, mul_zero]
        · simp only [Pi.smul_apply, smul_eq_mul, hv l, real_inner_smul_right, integral_const_mul] }
  -- Show `S = ⊤`: any linear functional vanishing on `S` is zero by `hf.solenoidal_tests_separate`.
  have hS_top : S = ⊤ := by
    by_contra hne
    have hker : ∃ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ S ≤ LinearMap.ker φ := by
      rcases Submodule.exists_isCompl S with ⟨T, hST⟩
      have hT_ne : T ≠ ⊥ := by
        intro hbot
        have htop : S = ⊤ := by simpa [hbot] using hST.sup_eq_top
        exact hne htop
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hT_ne with ⟨x0, hx0T, hx0_ne⟩
      let bT : Module.Basis (Fin (Module.finrank ℝ T)) ℝ T := Module.finBasis ℝ T
      have hcoord_ne : ∃ i0 : Fin (Module.finrank ℝ T), bT.coord i0 ⟨x0, hx0T⟩ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum := bT.sum_repr ⟨x0, hx0T⟩
        have h0 : (⟨x0, hx0T⟩ : T) = 0 := by
          rw [← hsum]
          refine Finset.sum_eq_zero fun i _ => ?_
          change bT.coord i ⟨x0, hx0T⟩ • bT i = 0
          rw [hall i, zero_smul]
        exact hx0_ne (congrArg Subtype.val h0)
      rcases hcoord_ne with ⟨i0, hi0⟩
      let projT : (Fin n → ℝ) →ₗ[ℝ] T := Submodule.projectionOnto T S hST.symm
      refine ⟨(bT.coord i0).comp projT, ?_, ?_⟩
      · intro h0
        have := LinearMap.congr_fun h0 x0
        have hp : projT x0 = ⟨x0, hx0T⟩ := Submodule.projectionOnto_apply_left hST.symm ⟨x0, hx0T⟩
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, hp] at this
        exact hi0 this
      · intro x hx
        simp only [LinearMap.mem_ker, LinearMap.comp_apply]
        have hp : projT x = 0 := Submodule.projectionOnto_apply_right hST.symm ⟨x, hx⟩
        simp [hp]
    rcases hker with ⟨φ, hφ_ne, hφ_ker⟩
    let w : Fin n → ℝ := fun l => φ (Pi.single l 1)
    have hφ_eq : ∀ v : Fin n → ℝ, φ v = ∑ l : Fin n, w l * v l := by
      intro v
      conv_lhs => rw [show v = ∑ l : Fin n, v l • Pi.single l (1 : ℝ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let u : EnergySpace := ∑ l : Fin n, w l • embed (b l)
    have hu_zero : u = 0 := by
      refine hf.solenoidal_tests_separate u fun η hη => ?_
      have hpair : ∫ y : Space3, inner ℝ (u.1 y) (η y) =
          ∑ l : Fin n, w l * ∫ y : Space3, inner ℝ ((embed (b l)).1 y) (η y) := by
        have hcoe : (u.1 : Space3 → Space3) =ᵐ[volume]
            fun y => ∑ l : Fin n, w l • (embed (b l)).1 y := by
          have h1 : u.1 = ∑ l : Fin n, w l • (embed (b l)).1 := by
            dsimp [u]; simp
          rw [h1]
          induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
          | empty =>
            filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with y hy
            simp
          | cons a s ha ih =>
            rw [Finset.sum_cons]
            filter_upwards [Lp.coeFn_add (w a • (embed (b a)).1) (∑ x ∈ s, w x • (embed (b x)).1),
              Lp.coeFn_smul (w a) (embed (b a)).1, ih] with y hy1 hy2 hy3
            rw [hy1, Pi.add_apply, hy2, Pi.smul_apply, hy3, Finset.sum_cons]
        have hae : (fun y : Space3 => inner ℝ (u.1 y) (η y)) =ᵐ[volume]
            fun y => ∑ l : Fin n, w l * inner ℝ ((embed (b l)).1 y) (η y) := by
          filter_upwards [hcoe] with y hy
          rw [hy, sum_inner]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [real_inner_smul_left]
        rw [integral_congr_ae hae, integral_finsetSum _ fun l _ =>
          (integrable_inner_smooth_compact' (embed (b l)).1 hη.1).const_mul (w l)]
        refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      rw [hpair, ← hφ_eq (fun l => ∫ y : Space3, inner ℝ ((embed (b l)).1 y) (η y))]
      exact hφ_ker ⟨η, hη, fun _ => rfl⟩
    have hf_zero : ∑ l : Fin n, w l • b l = 0 := by
      apply embed.injective
      rw [map_zero, map_sum]
      simpa only [map_smul] using hu_zero
    have hw_zero : ∀ l : Fin n, w l = 0 := by
      have hlin := b.linearIndependent
      exact Fintype.linearIndependent_iff.mp hlin w hf_zero
    apply hφ_ne
    apply LinearMap.ext
    intro v
    rw [hφ_eq v]
    simp [hw_zero]
  have htests_ex : ∀ k : Fin n, ∃ η : Space3 → Space3, IsSmoothCompactSolenoidal η ∧
      ∀ l : Fin n, (if k = l then (1 : ℝ) else 0) = ∫ y : Space3, inner ℝ ((embed (b l)).1 y) (η y) := by
    intro k
    have hmem : Pi.single k (1 : ℝ) ∈ S := by rw [hS_top]; trivial
    rcases hmem with ⟨η, hη, hpair⟩
    refine ⟨η, hη, fun l => ?_⟩
    have h1 := hpair l
    simpa [Pi.single_apply, eq_comm] using h1
  choose tests htests_sol htests_dual using htests_ex
  exact
    { dim := n
      basis := fun l => b l
      tests := tests
      tests_solenoidal := htests_sol
      dual_pairing := fun k l => (htests_dual k l).symm
      span_eq_top := b.span_eq }

/-- Fundamental lemma of the calculus of variations on `(1, 2)`: if `g` is continuous on `[1, 2]`
and `∫_1^2 χ(s) g(s) ds = 0` for every smooth compactly supported `χ` in `(1, 2)`, then `g 1 = 0`. -/
private lemma eq_zero_at_left_of_integral_bump_eq_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 1 2))
    (hzero : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo 1 2 →
      ∫ s in Set.Ioo (1 : ℝ) 2, χ s * g s = 0) :
    g 1 = 0 := by
  have hopen : ∀ t0 ∈ Set.Ioo (1 : ℝ) 2, g t0 = 0 := by
    intro t0 ht0
    by_contra hne
    have hpos_or_neg : 0 < g t0 ∨ g t0 < 0 := lt_or_gt_of_ne (Ne.symm hne)
    -- WLOG consider `h(s) = sign * g(s) > 0` at `t0`.
    let sgn : ℝ := if 0 < g t0 then 1 else -1
    have hsgn_pos : 0 < sgn * g t0 := by
      dsimp [sgn]; split_ifs with h
      · linarith
      · have : g t0 < 0 := hpos_or_neg.resolve_left h; nlinarith
    have hcont_at : ContinuousAt (fun s => sgn * g s) t0 :=
      continuousAt_const.mul (hg.continuousAt (Icc_mem_nhds ht0.1 ht0.2))
    have hev : ∀ᶠ s in nhds t0, (sgn * g t0) / 2 < sgn * g s :=
      hcont_at.eventually (Ioi_mem_nhds (by linarith))
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ0, hδ0, hball⟩
    let δ : ℝ := min (δ0 / 2) (min ((t0 - 1) / 2) ((2 - t0) / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith [ht0.1]) (by linarith [ht0.2]))
    let b : ContDiffBump t0 :=
      { rIn := δ / 2
        rOut := δ
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
    have hsupp : tsupport (b : ℝ → ℝ) ⊆ Set.Ioo 1 2 := by
      rw [b.tsupport_eq]
      intro s hs
      rw [Metric.mem_closedBall, Real.dist_eq] at hs
      have h1 : δ ≤ (t0 - 1) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ ≤ (2 - t0) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      rw [abs_le] at hs
      exact ⟨by linarith, by linarith⟩
    have h0 := hzero b b.contDiff b.hasCompactSupport hsupp
    have h0' : ∫ s in Set.Ioo (1 : ℝ) 2, b s * (sgn * g s) = 0 := by
      have hfn : (fun s => b s * (sgn * g s)) = fun s => sgn * (b s * g s) := by ext s; ring
      rw [hfn, integral_const_mul, h0, mul_zero]
    have hgt : 0 < ∫ s in Set.Ioo (1 : ℝ) 2, b s * (sgn * g s) := by
      have hint : IntegrableOn (fun s => b s * (sgn * g s)) (Set.Ioo 1 2) := by
        have hcont : ContinuousOn (fun s => b s * (sgn * g s)) (Set.Icc 1 2) :=
          b.continuous.continuousOn.mul (continuousOn_const.mul hg)
        exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hnn : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 ≤ b s * (sgn * g s) := by
        intro s _
        by_cases hmem : s ∈ Metric.ball t0 δ
        · have hdist : dist s t0 < δ0 := lt_of_lt_of_le (Metric.mem_ball.mp hmem)
            (le_trans (min_le_left _ _) (by linarith))
          exact mul_nonneg (b.nonneg' s) (by linarith [hball hdist])
        · have hnot : s ∉ Metric.ball t0 b.rOut := hmem
          have hbz : b s = 0 := b.zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball] using hnot))
          rw [hbz, zero_mul]
      have hsub_in : Metric.ball t0 (δ / 2) ⊆ Set.Ioo 1 2 :=
        Set.Subset.trans (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (show δ / 2 ≤ b.rOut by dsimp [b]; linarith)))
          (by rw [← b.tsupport_eq]; exact hsupp)
      have hmono := setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo hnn)
        (Filter.Eventually.of_forall hsub_in)
      have hlow : ∀ s ∈ Metric.ball t0 (δ / 2), (sgn * g t0) / 2 ≤ b s * (sgn * g s) := by
        intro s hs
        have hb1 : b s = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
        have hdist : dist s t0 < δ0 := by
          have h1 : dist s t0 < δ / 2 := Metric.mem_ball.mp hs
          have h2 : δ ≤ δ0 / 2 := min_le_left _ _
          linarith
        rw [hb1, one_mul]; exact (hball hdist).le
      have hconst_le : ∫ _ in Metric.ball t0 (δ / 2), (sgn * g t0) / 2 ≤
          ∫ s in Metric.ball t0 (δ / 2), b s * (sgn * g s) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hint.mono_set hsub_in) measurableSet_ball hlow
      have hpos_int : 0 < ∫ _ in Metric.ball t0 (δ / 2), (sgn * g t0) / 2 := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, Real.volume_ball]
        have hvol : 0 < (ENNReal.ofReal (2 * (δ / 2))).toReal := by
          rw [ENNReal.toReal_ofReal (by positivity)]; positivity
        exact mul_pos hvol (by linarith)
      linarith
    linarith
  have htend : Filter.Tendsto g (nhdsWithin 1 (Set.Ioo 1 2)) (nhds (g 1)) :=
    (hg 1 ⟨le_rfl, by norm_num⟩).mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have htend0 : Filter.Tendsto g (nhdsWithin 1 (Set.Ioo 1 2)) (nhds 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hopen s hs).symm)
  have hnebot : (nhdsWithin (1 : ℝ) (Set.Ioo 1 2)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]; simp)
  exact tendsto_nhds_unique htend htend0

/-! ## Weak Operator Identity `L = ℒ` and `F ⊆ H¹` Regularity -/

private lemma integral_deriv_mul_eq_neg_on_Ioo {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (_hf_supp : HasCompactSupport f) (hf_sub : tsupport f ⊆ Set.Ioo (1 : ℝ) 2)
    (hg_deriv : ∀ s ∈ Set.Icc (1 : ℝ) 2, HasDerivAt g (deriv g s) s)
    (hg'_cont : ContinuousOn (deriv g) (Set.Icc 1 2)) :
    ∫ s in Set.Ioo (1 : ℝ) 2, deriv f s * g s = -(∫ s in Set.Ioo (1 : ℝ) 2, f s * deriv g s) := by
  have hg_cont : ContinuousOn g (Set.Icc 1 2) := fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Icc 1 2) := hf.continuous.continuousOn
  have hf'_cont : ContinuousOn (deriv f) (Set.Icc 1 2) := (hf.continuous_deriv (by simp)).continuousOn
  have hprod_deriv : ∀ s ∈ Set.Icc (1 : ℝ) 2,
      HasDerivAt (fun q => f q * g q) (deriv f s * g s + f s * deriv g s) s := fun s hs =>
    ((hf.differentiable (by simp) s).hasDerivAt).mul (hg_deriv s hs)
  have hint_sum : IntervalIntegrable (fun s => deriv f s * g s + f s * deriv g s) volume 1 2 :=
    ((hf'_cont.mul hg_cont).add (hf_cont.mul hg'_cont)).intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hprod_deriv s (by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs))
    hint_sum
  have hf1 : f 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => by have := hf_sub h; norm_num at this)
  have hf2 : f 2 = 0 := image_eq_zero_of_notMem_tsupport (fun h => by have := hf_sub h; norm_num at this)
  rw [hf1, hf2, zero_mul, zero_mul, sub_self] at hftc
  have hint1 : IntegrableOn (fun s => deriv f s * g s) (Set.Ioo 1 2) :=
    (hf'_cont.mul hg_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun s => f s * deriv g s) (Set.Ioo 1 2) :=
    (hf_cont.mul hg'_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_Ioc_eq_integral_Ioo,
    integral_add hint1 hint2] at hftc
  linarith

private lemma build_L_eq_scriptL
    (c : CIJPProfileData)
    (T : ℝ → EnergySpace →L[ℝ] EnergySpace)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (embed : F →ₗᵢ[ℝ] EnergySpace)
    (L : F →L[ℝ] F)
    (hT_F : ∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F), T τ (embed f) = embed (NormedSpace.exp (τ • L) f))
    (hT_solves : ∀ (u : EnergySpace) (S : ℝ), 1 < S →
      SatisfiesLinearizedEq c 1 S
        (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x))) :
    ∀ (f : F) (η0 : Space3 → Space3), IsSmoothCompactSolenoidal η0 →
      ∫ y : Space3, inner ℝ ((embed (L f)).1 y) (η0 y) =
        linearOpWeakPairing c (embed f).1 η0 := by
  intro f η0 hη0
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  -- Define the smooth trajectory `φ_s(s) = exp (log s • L) f` on `[1, 2]`.
  let φ_s : ℝ → F := fun s => NormedSpace.exp ((Real.log s) • L) f
  -- Continuous linear functionals on finite-dimensional `F`.
  let lin1 : F →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ y : Space3, inner ℝ ((embed v).1 y) (η0 y)
      map_add' := fun v₁ v₂ => by
        have hae : (fun y : Space3 => inner ℝ ((embed (v₁ + v₂)).1 y) (η0 y)) =ᵐ[volume]
            fun y => inner ℝ ((embed v₁).1 y) (η0 y) + inner ℝ ((embed v₂).1 y) (η0 y) := by
          have hm : (embed (v₁ + v₂)).1 = (embed v₁).1 + (embed v₂).1 := by simp
          rw [hm]; filter_upwards [Lp.coeFn_add (embed v₁).1 (embed v₂).1] with y hy
          rw [hy, Pi.add_apply, inner_add_left]
        rw [integral_congr_ae hae, integral_add (integrable_inner_smooth_compact' (embed v₁).1 hη0.1)
          (integrable_inner_smooth_compact' (embed v₂).1 hη0.1)]
      map_smul' := fun r v => by
        have hae : (fun y : Space3 => inner ℝ ((embed (r • v)).1 y) (η0 y)) =ᵐ[volume]
            fun y => r * inner ℝ ((embed v).1 y) (η0 y) := by
          have hm : (embed (r • v)).1 = r • (embed v).1 := by simp
          rw [hm]; filter_upwards [Lp.coeFn_smul r (embed v).1] with y hy
          rw [hy, Pi.smul_apply, real_inner_smul_left]
        rw [integral_congr_ae hae, integral_const_mul]; rfl }
  let lin1CLM : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap lin1
  have hintegrable_scriptL : ∀ v : F,
      Integrable (fun y : Space3 =>
        inner ℝ ((embed v).1 y) (laplacianVec η0 y - (1 / 2 : ℝ) • fderiv ℝ η0 y y - η0 y) +
        ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (c.U y) ((embed v).1 y) i k + outerProd ((embed v).1 y) (c.U y) i k) *
            partialDerivScalar k (fun x => η0 x i) y) := by
    intro v
    have hη_test : IsSmoothCompactVec (fun y => laplacianVec η0 y - (1 / 2 : ℝ) • fderiv ℝ η0 y y - η0 y) := by
      have hfd_s : ContDiff ℝ ∞ (fun y => fderiv ℝ η0 y y) :=
        (hη0.1.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id
      have hlap_s : ContDiff ℝ ∞ (laplacianVec η0) := by
        have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => laplacianScalar (fun w => η0 w i) y) := by
          intro i
          unfold laplacianScalar divVec
          refine ContDiff.sum fun k _ => ?_
          have h1 : ContDiff ℝ ∞ (fun y => partialDerivScalar k (fun w => η0 w i) y) :=
            (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
              (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη0.1.1).fderiv_right (m := ∞) (by simp))
          exact (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (h1.fderiv_right (m := ∞) (by simp))
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)
      refine ⟨(hlap_s.sub (((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Space3).contDiff).comp hfd_s))).sub hη0.1.1,
        HasCompactSupport.of_support_subset_isCompact hη0.1.2.isCompact fun y hy => ?_⟩
      by_contra hnot
      have heq0 : η0 =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport η0).isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hfd0 : fderiv ℝ η0 y = 0 := by rw [heq0.fderiv_eq]; exact fderiv_const_apply 0
      have hlap0 : laplacianVec η0 y = 0 := by
        ext i
        change ∑ k : Fin 3, partialDerivScalar k (fun w => partialDerivScalar k (fun z => η0 z i) w) y = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hinner0 : (fun w => partialDerivScalar k (fun z => η0 z i) w) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_tsupport η0).isOpen_compl.mem_nhds hnot] with w hw
          have heqw : η0 =ᶠ[𝓝 w] 0 := by
            filter_upwards [(isClosed_tsupport η0).isOpen_compl.mem_nhds hw] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have heqwi : (fun z => η0 z i) =ᶠ[𝓝 w] 0 := by
            filter_upwards [heqw] with z hz; simp [hz]
          unfold partialDerivScalar; rw [heqwi.fderiv_eq]; simp
        unfold partialDerivScalar at hinner0 ⊢
        rw [hinner0.fderiv_eq]; simp
      have hηy0 : η0 y = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hy (by simp [hlap0, hfd0, hηy0])
    have hint1 := integrable_inner_smooth_compact' (embed v).1 hη_test
    have hint2 : Integrable (fun y : Space3 =>
        ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (c.U y) ((embed v).1 y) i k + outerProd ((embed v).1 y) (c.U y) i k) *
            partialDerivScalar k (fun x => η0 x i) y) := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      have hpart_cont : Continuous (fun y => partialDerivScalar k (fun x => η0 x i) y) :=
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη0.1.1).fderiv_right (m := ∞) (by simp))).continuous
      have hpart_supp : HasCompactSupport (fun y => partialDerivScalar k (fun x => η0 x i) y) :=
        HasCompactSupport.of_support_subset_isCompact hη0.1.2.isCompact fun y hy => by
          by_contra hnot
          have heq : (fun x => η0 x i) =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport η0).isOpen_compl.mem_nhds hnot] with w hw
            change (η0 w).ofLp i = 0
            rw [image_eq_zero_of_notMem_tsupport hw]; rfl
          apply hy
          change fderiv ℝ (fun x => η0 x i) y (basis3 k) = 0
          rw [heq.fderiv_eq]; simp
      have hcoeff_mem : MemLp (fun y : Space3 => c.U y i * partialDerivScalar k (fun x => η0 x i) y) 2 volume :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp c.U_smooth.continuous).mul hpart_cont).memLp_of_hasCompactSupport
          hpart_supp.mul_left
      have hcoeff_mem' : MemLp (fun y : Space3 => c.U y k * partialDerivScalar k (fun x => η0 x i) y) 2 volume :=
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp c.U_smooth.continuous).mul hpart_cont).memLp_of_hasCompactSupport
          hpart_supp.mul_left
      have hcoord_mem : ∀ j : Fin 3, MemLp (fun y : Space3 => (embed v).1 y j) 2 volume := by
        intro j
        have hm : AEStronglyMeasurable (fun y : Space3 => (embed v).1 y j) volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (embed v).1)
        refine (memLp_two_iff_integrable_sq hm).mpr ?_
        have hdom := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (embed v).1)).mp (Lp.memLp (embed v).1)
        refine hdom.mono' (hm.pow 2) (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ((embed v).1 y) j) 2
      have h1 : Integrable (fun y => (embed v).1 y k * (c.U y i * partialDerivScalar k (fun x => η0 x i) y)) :=
        (hcoord_mem k).integrable_mul hcoeff_mem
      have h2 : Integrable (fun y => (embed v).1 y i * (c.U y k * partialDerivScalar k (fun x => η0 x i) y)) :=
        (hcoord_mem i).integrable_mul hcoeff_mem'
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun y => ?_)
      change (embed v).1 y k * (c.U y i * partialDerivScalar k (fun x => η0 x i) y) +
          (embed v).1 y i * (c.U y k * partialDerivScalar k (fun x => η0 x i) y) = _
      unfold outerProd; ring
    exact hint1.add hint2
  let lin2 : F →ₗ[ℝ] ℝ :=
    { toFun := fun v => linearOpWeakPairing c (embed v).1 η0
      map_add' := fun v₁ v₂ => by
        unfold linearOpWeakPairing
        have hm : (embed (v₁ + v₂)).1 = (embed v₁).1 + (embed v₂).1 := by simp
        have hae : (fun y : Space3 =>
            inner ℝ ((embed (v₁ + v₂)).1 y) (laplacianVec η0 y - (1 / 2 : ℝ) • fderiv ℝ η0 y y - η0 y) +
            ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd (c.U y) ((embed (v₁ + v₂)).1 y) i k + outerProd ((embed (v₁ + v₂)).1 y) (c.U y) i k) *
                partialDerivScalar k (fun x => η0 x i) y) =ᵐ[volume]
            fun y =>
              (inner ℝ ((embed v₁).1 y) (laplacianVec η0 y - (1 / 2 : ℝ) • fderiv ℝ η0 y y - η0 y) +
               ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd (c.U y) ((embed v₁).1 y) i k + outerProd ((embed v₁).1 y) (c.U y) i k) *
                  partialDerivScalar k (fun x => η0 x i) y) +
              (inner ℝ ((embed v₂).1 y) (laplacianVec η0 y - (1 / 2 : ℝ) • fderiv ℝ η0 y y - η0 y) +
               ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd (c.U y) ((embed v₂).1 y) i k + outerProd ((embed v₂).1 y) (c.U y) i k) *
                  partialDerivScalar k (fun x => η0 x i) y) := by
          rw [hm]; filter_upwards [Lp.coeFn_add (embed v₁).1 (embed v₂).1] with y hy
          rw [hy, Pi.add_apply, inner_add_left]
          simp only [outerProd, PiLp.add_apply]
          have hsum : ∀ i : Fin 3,
              ∑ k : Fin 3, (c.U y i * ((embed v₁).1 y k + (embed v₂).1 y k) +
                ((embed v₁).1 y i + (embed v₂).1 y i) * c.U y k) * partialDerivScalar k (fun x => η0 x i) y =
              (∑ k : Fin 3, (c.U y i * (embed v₁).1 y k + (embed v₁).1 y i * c.U y k) * partialDerivScalar k (fun x => η0 x i) y) +
              (∑ k : Fin 3, (c.U y i * (embed v₂).1 y k + (embed v₂).1 y i * c.U y k) * partialDerivScalar k (fun x => η0 x i) y) := by
            intro i; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [hsum, Finset.sum_add_distrib]; ring
        rw [integral_congr_ae hae, integral_add (hintegrable_scriptL v₁) (hintegrable_scriptL v₂)]
      map_smul' := fun r v => by
        unfold linearOpWeakPairing
        have hm : (embed (r • v)).1 = r • (embed v).1 := by simp
        have hae : (fun y : Space3 =>
            inner ℝ ((embed (r • v)).1 y) (laplacianVec η0 y - (1 / 2 : ℝ) • fderiv ℝ η0 y y - η0 y) +
            ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd (c.U y) ((embed (r • v)).1 y) i k + outerProd ((embed (r • v)).1 y) (c.U y) i k) *
                partialDerivScalar k (fun x => η0 x i) y) =ᵐ[volume]
            fun y => r *
              (inner ℝ ((embed v).1 y) (laplacianVec η0 y - (1 / 2 : ℝ) • fderiv ℝ η0 y y - η0 y) +
               ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd (c.U y) ((embed v).1 y) i k + outerProd ((embed v).1 y) (c.U y) i k) *
                  partialDerivScalar k (fun x => η0 x i) y) := by
          rw [hm]; filter_upwards [Lp.coeFn_smul r (embed v).1] with y hy
          rw [hy, Pi.smul_apply, real_inner_smul_left]
          simp only [outerProd, PiLp.smul_apply, smul_eq_mul]
          rw [mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [integral_congr_ae hae, integral_const_mul]; rfl }
  let lin2CLM : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap lin2
  -- Derivative of `s ↦ φ_s s` on `[1, 2]`: `φ_s'(s) = s⁻¹ • L (φ_s s)`.
  have hφ_deriv : ∀ s ∈ Set.Icc (1 : ℝ) 2, HasDerivAt φ_s (s⁻¹ • L (φ_s s)) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hlog : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs_pos.ne'
    have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • L) f)
        (L (NormedSpace.exp ((Real.log s) • L) f)) (Real.log s) := by
      have h1 := hasDerivAt_exp_smul_const L (Real.log s)
      have hev := (ContinuousLinearMap.apply ℝ F f).hasFDerivAt.comp_hasDerivAt (Real.log s) h1
      have hcomm : NormedSpace.exp ((Real.log s) • L) * L = L * NormedSpace.exp ((Real.log s) • L) :=
        ((Commute.refl L).smul_left (Real.log s)).exp_left
      simpa [Function.comp_def, hcomm, ContinuousLinearMap.mul_def] using hev
    simpa [Function.comp_def, φ_s] using hexp.scomp s hlog
  -- Let `g(s) = √s * (lin1CLM (L (φ_s s)) - lin2CLM (φ_s s))`. Show `g 1 = 0`.
  let g : ℝ → ℝ := fun s => Real.sqrt s * (lin1CLM (L (φ_s s)) - lin2CLM (φ_s s))
  have hg_cont : ContinuousOn g (Set.Icc 1 2) := by
    have hφ_cont : ContinuousOn φ_s (Set.Icc 1 2) := fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
    exact Real.continuous_sqrt.continuousOn.mul
      ((lin1CLM.comp L).continuous.comp_continuousOn hφ_cont |>.sub (lin2CLM.continuous.comp_continuousOn hφ_cont))
  have hg1 : g 1 = 0 := by
    refine eq_zero_at_left_of_integral_bump_eq_zero hg_cont fun χ hχ_smooth hχ_supp hχ_sub => ?_
    -- Build space-time test `η(s, x) = χ(s) • √(max s (1/2)) • η0 ((√(max s (1/2)))⁻¹ • x)`.
    let η : ℝ × Space3 → Space3 := fun p =>
      if 0 < p.1 then χ p.1 • (Real.sqrt p.1 • η0 ((Real.sqrt p.1)⁻¹ • p.2)) else 0
    have hη_smooth : ContDiff ℝ ∞ η := by
      rw [contDiff_iff_contDiffAt]
      rintro ⟨s, x⟩
      by_cases hs : 1 / 2 < s
      · have hopen : IsOpen {p : ℝ × Space3 | (1 / 2 : ℝ) < p.1} :=
          isOpen_lt continuous_const continuous_fst
        have heq : η =ᶠ[𝓝 (s, x)] fun p : ℝ × Space3 =>
            χ p.1 • (Real.sqrt p.1 • η0 ((Real.sqrt p.1)⁻¹ • p.2)) := by
          filter_upwards [hopen.mem_nhds hs] with p hp
          have hp0 : 0 < p.1 := by linarith [show (1 / 2 : ℝ) < p.1 from hp]
          simp [η, hp0]
        refine ContDiffAt.congr_of_eventuallyEq ?_ heq
        have hs0 : s ≠ 0 := by linarith
        have hsqrt_s : ContDiffAt ℝ ∞ (fun p : ℝ × Space3 => Real.sqrt p.1) (s, x) := by
          have h1 : (fun q : ℝ => Real.sqrt q) = fun q => q ^ ((1 : ℝ) / 2) := funext Real.sqrt_eq_rpow
          have h2 : ContDiffAt ℝ ∞ (fun q : ℝ => Real.sqrt q) s := by
            rw [h1]; exact contDiffAt_id.rpow_const_of_ne hs0
          exact h2.comp (s, x) contDiffAt_fst
        have hinv_s : ContDiffAt ℝ ∞ (fun p : ℝ × Space3 => (Real.sqrt p.1)⁻¹) (s, x) :=
          hsqrt_s.inv (Real.sqrt_pos.mpr (by linarith)).ne'
        have hχ_s : ContDiffAt ℝ ∞ (fun p : ℝ × Space3 => χ p.1) (s, x) :=
          hχ_smooth.contDiffAt.comp (s, x) contDiffAt_fst
        exact hχ_s.smul (hsqrt_s.smul (hη0.1.1.contDiffAt.comp (s, x) (hinv_s.smul contDiffAt_snd)))
      · have hopen : IsOpen {p : ℝ × Space3 | p.1 < 1} := isOpen_lt continuous_fst continuous_const
        have hs1 : s < 1 := by linarith
        have heq : η =ᶠ[𝓝 (s, x)] fun _ => (0 : Space3) := by
          filter_upwards [hopen.mem_nhds hs1] with p hp
          have hnot : p.1 ∉ tsupport χ := fun h => by have := hχ_sub h; linarith [this.1]
          have hχ0 : χ p.1 = 0 := image_eq_zero_of_notMem_tsupport hnot
          dsimp [η]; split_ifs <;> simp [hχ0]
        exact contDiffAt_const.congr_of_eventuallyEq heq
    have hη_supp : HasCompactSupport η := by
      rcases hη0.1.2.isCompact.isBounded.subset_ball (0 : Space3) with ⟨R, hR⟩
      have hK : IsCompact (Set.Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : Space3) (Real.sqrt 2 * max R 1)) :=
        isCompact_Icc.prod (isCompact_closedBall _ _)
      refine HasCompactSupport.of_support_subset_isCompact hK fun p hp => ?_
      have hp1 : p.1 ∈ Set.Ioo (1 : ℝ) 2 := by
        by_contra hnot
        have hχ0 : χ p.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (hχ_sub h))
        exact hp (by dsimp [η]; split_ifs <;> simp [hχ0])
      refine ⟨Set.Ioo_subset_Icc_self hp1, ?_⟩
      have hp_pos : 0 < p.1 := by linarith [hp1.1]
      have hη0_ne : η0 ((Real.sqrt p.1)⁻¹ • p.2) ≠ 0 := by
        intro h0; exact hp (by simp [η, hp_pos, h0])
      have hmemR : (Real.sqrt p.1)⁻¹ • p.2 ∈ Metric.ball (0 : Space3) R :=
        hR (subset_tsupport η0 hη0_ne)
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hp_pos)] at hmemR
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq_le : Real.sqrt p.1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hp1.2.le
      have hR_le : R ≤ max R 1 := le_max_left R 1
      calc ‖p.2‖ ≤ Real.sqrt p.1 * R := hmemR.le
        _ ≤ Real.sqrt p.1 * max R 1 := mul_le_mul_of_nonneg_left hR_le (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 2 * max R 1 := mul_le_mul_of_nonneg_right hsq_le (by positivity)
    have hη_sub : tsupport η ⊆ Set.Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set Space3) := by
      refine Set.Subset.trans (closure_minimal ?_ ((isClosed_tsupport χ).prod isClosed_univ))
        (Set.prod_mono hχ_sub Set.Subset.rfl)
      intro p hp
      refine ⟨?_, trivial⟩
      by_contra hnot
      exact hp (by dsimp [η]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot])
    have hη_div : ∀ (s : ℝ) (x : Space3), divVec (fun y => η (s, y)) x = 0 := by
      intro s x
      by_cases hs : 0 < s
      · have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
        have hfun : (fun y : Space3 => η (s, y)) = fun y => (χ s * Real.sqrt s) • η0 ((Real.sqrt s)⁻¹ • y) := by
          ext y; simp [η, hs, smul_smul]
        rw [hfun]
        unfold divVec partialDerivScalar
        have hterm : ∀ i : Fin 3,
            fderiv ℝ (fun y : Space3 => ((χ s * Real.sqrt s) • η0 ((Real.sqrt s)⁻¹ • y)) i) x (basis3 i) =
              χ s * partialDerivScalar i (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x) := by
          intro i
          have hd1 : DifferentiableAt ℝ (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη0.1.1).differentiable (by simp) _
          have hd2 : HasFDerivAt (fun y : Space3 => (Real.sqrt s)⁻¹ • y)
              ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
            ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
          have hcomp := ((hd1.hasFDerivAt.comp x hd2).const_smul (χ s * Real.sqrt s)).fderiv
          change fderiv ℝ ((χ s * Real.sqrt s) • ((fun w => η0 w i) ∘ fun y => (Real.sqrt s)⁻¹ • y)) x (basis3 i) = _
          rw [hcomp]
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
          unfold partialDerivScalar
          field_simp [hss.ne']
        simp_rw [hterm, ← Finset.mul_sum]
        have hdiv0 := hη0.2 ((Real.sqrt s)⁻¹ • x)
        unfold divVec at hdiv0
        rw [hdiv0, mul_zero]
      · have hfun : (fun y : Space3 => η (s, y)) = 0 := by ext y; simp [η, hs]
        rw [hfun]; unfold divVec partialDerivScalar; simp [fderiv_const_apply]
    -- Plug `η` into `hT_solves (embed f) 2 one_lt_two`.
    have hdist0 := (hT_solves (embed f) 2 one_lt_two).2.2 η hη_smooth hη_supp hη_sub hη_div
    -- Evaluate the spatial integral for each `s ∈ Ioo 1 2` by change of variables `y = (√s)⁻¹ • x`.
    have hspatial : ∀ s ∈ Set.Ioo (1 : ℝ) 2,
        ∫ x : Space3,
          (-inner ℝ ((Real.sqrt s)⁻¹ • (T (Real.log s) (embed f)).1 ((Real.sqrt s)⁻¹ • x))
              (timeDerivVec η s x + laplacianVec (fun y => η (s, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c (fun q w => (Real.sqrt q)⁻¹ • (T (Real.log q) (embed f)).1 ((Real.sqrt q)⁻¹ • w)) s x i k *
                  partialDerivScalar k (fun y => η (s, y) i) x) =
        -(deriv (fun q => χ q * q ^ ((3 : ℝ) / 2)) s * lin1CLM (φ_s s) +
          χ s * Real.sqrt s * lin2CLM (φ_s s)) := by
      intro s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs.1.le
      have hT_eq : T (Real.log s) (embed f) = embed (φ_s s) := hT_F (Real.log s) hlog_nn f
      rw [hT_eq]
      -- Compute `timeDerivVec η s x`, `laplacianVec (fun y => η (s, y)) x`, and `partialDerivScalar k (η_i)`.
      have htime : ∀ x : Space3,
          timeDerivVec η s x =
            (deriv χ s * Real.sqrt s + χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) • η0 ((Real.sqrt s)⁻¹ • x)
            - (χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) •
                fderiv ℝ η0 ((Real.sqrt s)⁻¹ • x) ((Real.sqrt s)⁻¹ • x) := by
        intro x
        unfold timeDerivVec
        have heq_nhds : (fun q : ℝ => η (q, x)) =ᶠ[𝓝 s]
            fun q => (χ q * Real.sqrt q) • η0 ((Real.sqrt q)⁻¹ • x) := by
          filter_upwards [Ioi_mem_nhds hs_pos] with q hq
          have hqp : 0 < q := hq
          simp [η, hqp, smul_smul]
        rw [heq_nhds.deriv_eq]
        have hd_sqrt : HasDerivAt Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt s)⁻¹) s := by
          convert Real.hasDerivAt_sqrt hs_pos.ne' using 1
          field_simp [hss.ne']
        have hd_inv_sqrt : HasDerivAt (fun q : ℝ => (Real.sqrt q)⁻¹)
            (-((1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * s⁻¹)) s := by
          have h1 := hd_sqrt.inv hss.ne'
          convert h1 using 1
          rw [Real.sq_sqrt hs_pos.le]; ring
        have hd_χs : HasDerivAt (fun q : ℝ => χ q * Real.sqrt q)
            (deriv χ s * Real.sqrt s + χ s * ((1 / 2 : ℝ) * (Real.sqrt s)⁻¹)) s :=
          (hχ_smooth.differentiable (by simp) s).hasDerivAt.mul hd_sqrt
        have hd_arg : HasDerivAt (fun q : ℝ => (Real.sqrt q)⁻¹ • x)
            (-((1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * s⁻¹) • x) s :=
          hd_inv_sqrt.smul_const x
        have hd_η0 : HasDerivAt (fun q : ℝ => η0 ((Real.sqrt q)⁻¹ • x))
            (fderiv ℝ η0 ((Real.sqrt s)⁻¹ • x) (-((1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * s⁻¹) • x)) s :=
          ((hη0.1.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hd_arg
        have hfull := hd_χs.smul hd_η0
        change deriv ((fun q => χ q * Real.sqrt q) • (fun q => η0 ((Real.sqrt q)⁻¹ • x))) s = _
        rw [hfull.deriv]
        rw [neg_smul, map_neg, map_smul, smul_neg, smul_smul, add_comm, ← sub_eq_add_neg]
        congr 1
        · congr 1; ring
        · have hsc : (χ s * Real.sqrt s * ((1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * s⁻¹)) •
              fderiv ℝ η0 ((Real.sqrt s)⁻¹ • x) x =
              (χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) •
                fderiv ℝ η0 ((Real.sqrt s)⁻¹ • x) ((Real.sqrt s)⁻¹ • x) := by
            rw [map_smul, smul_smul]
            congr 1
            have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
            have hinv : s⁻¹ = (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ := by rw [← mul_inv, hsq]
            rw [hinv]
            field_simp [hss.ne']
          exact hsc
      have hlap : ∀ x : Space3,
          laplacianVec (fun y => η (s, y)) x =
            (χ s * (Real.sqrt s)⁻¹) • laplacianVec η0 ((Real.sqrt s)⁻¹ • x) := by
        intro x
        have hfun : (fun y : Space3 => η (s, y)) = fun y => (χ s * Real.sqrt s) • η0 ((Real.sqrt s)⁻¹ • y) := by
          ext y; simp [η, hs_pos, smul_smul]
        rw [hfun]
        ext i
        change ∑ k : Fin 3, partialDerivScalar k
            (fun y => partialDerivScalar k (fun w => ((χ s * Real.sqrt s) • η0 ((Real.sqrt s)⁻¹ • w)) i) y) x =
          (χ s * (Real.sqrt s)⁻¹) * ∑ k : Fin 3, partialDerivScalar k
            (fun y => partialDerivScalar k (fun w => η0 w i) y) ((Real.sqrt s)⁻¹ • x)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hfirst : (fun y : Space3 => partialDerivScalar k (fun w => ((χ s * Real.sqrt s) • η0 ((Real.sqrt s)⁻¹ • w)) i) y) =
            fun y => χ s * partialDerivScalar k (fun w => η0 w i) ((Real.sqrt s)⁻¹ • y) := by
          ext y
          unfold partialDerivScalar
          have hd1 : DifferentiableAt ℝ (fun w => η0 w i) ((Real.sqrt s)⁻¹ • y) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη0.1.1).differentiable (by simp) _
          have hd2 : HasFDerivAt (fun w : Space3 => (Real.sqrt s)⁻¹ • w)
              ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ Space3) y :=
            ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
          have hcomp := ((hd1.hasFDerivAt.comp y hd2).const_smul (χ s * Real.sqrt s)).fderiv
          change fderiv ℝ ((χ s * Real.sqrt s) • ((fun w => η0 w i) ∘ fun w => (Real.sqrt s)⁻¹ • w)) y (basis3 k) = _
          rw [hcomp]
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
          field_simp [hss.ne']
        rw [hfirst]
        unfold partialDerivScalar
        have hd1' : DifferentiableAt ℝ (partialDerivScalar k (fun w => η0 w i)) ((Real.sqrt s)⁻¹ • x) :=
          ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη0.1.1).fderiv_right (m := ∞) (by simp))).differentiable (by simp) _
        have hd2' : HasFDerivAt (fun w : Space3 => (Real.sqrt s)⁻¹ • w)
            ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
          ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
        have hcomp' := ((hd1'.hasFDerivAt.comp x hd2').const_smul (χ s)).fderiv
        change fderiv ℝ (χ s • (partialDerivScalar k (fun w => η0 w i) ∘ fun w => (Real.sqrt s)⁻¹ • w)) x (basis3 k) = _
        rw [hcomp']
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
        unfold partialDerivScalar; ring
      have hpart_η : ∀ (i k : Fin 3) (x : Space3),
          partialDerivScalar k (fun y => η (s, y) i) x =
            χ s * partialDerivScalar k (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x) := by
        intro i k x
        have hfun : (fun y : Space3 => η (s, y) i) = fun y => (χ s * Real.sqrt s) * η0 ((Real.sqrt s)⁻¹ • y) i := by
          ext y; simp [η, hs_pos, smul_smul]
        rw [hfun]; unfold partialDerivScalar
        have hd1 : DifferentiableAt ℝ (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη0.1.1).differentiable (by simp) _
        have hd2 : HasFDerivAt (fun w : Space3 => (Real.sqrt s)⁻¹ • w)
            ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
          ((Real.sqrt s)⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
        have hcomp := ((hd1.hasFDerivAt.comp x hd2).const_smul (χ s * Real.sqrt s)).fderiv
        change fderiv ℝ ((χ s * Real.sqrt s) • ((fun w => η0 w i) ∘ fun w => (Real.sqrt s)⁻¹ • w)) x (basis3 k) = _
        rw [hcomp]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
        field_simp [hss.ne']
      -- Rewrite integrand as a function of `y = (√s)⁻¹ • x` and change variables.
      have hrew : ∀ x : Space3,
          -inner ℝ ((Real.sqrt s)⁻¹ • (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x))
              (timeDerivVec η s x + laplacianVec (fun y => η (s, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c (fun q w => (Real.sqrt q)⁻¹ • (T (Real.log q) (embed f)).1 ((Real.sqrt q)⁻¹ • w)) s x i k *
                  partialDerivScalar k (fun y => η (s, y) i) x =
          (-(deriv χ s + (3 / 2 : ℝ) * χ s * s⁻¹) * inner ℝ ((embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x)) (η0 ((Real.sqrt s)⁻¹ • x)))
          - (χ s * s⁻¹) * (inner ℝ ((embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x))
              (laplacianVec η0 ((Real.sqrt s)⁻¹ • x) - (1 / 2 : ℝ) • fderiv ℝ η0 ((Real.sqrt s)⁻¹ • x) ((Real.sqrt s)⁻¹ • x) -
                η0 ((Real.sqrt s)⁻¹ • x)) +
              ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd (c.U ((Real.sqrt s)⁻¹ • x)) ((embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x)) i k +
                 outerProd ((embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x)) (c.U ((Real.sqrt s)⁻¹ • x)) i k) *
                  partialDerivScalar k (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x)) := by
        intro x
        rw [htime x, hlap x]
        simp_rw [hpart_η, linearDriftTensor, hT_eq, uStar, outerProd, PiLp.smul_apply, smul_eq_mul]
        rw [real_inner_smul_left, inner_add_right, inner_sub_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          inner_sub_right, inner_sub_right, real_inner_smul_right]
        have hs_sq : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hs_pos.le]
        have hs_c : (Real.sqrt s)⁻¹ * Real.sqrt s = 1 := inv_mul_cancel₀ hss.ne'
        have hsum_eq : ∑ i : Fin 3, ∑ k : Fin 3,
            ((Real.sqrt s)⁻¹ * c.U ((Real.sqrt s)⁻¹ • x) i * ((Real.sqrt s)⁻¹ * (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x) k) +
             (Real.sqrt s)⁻¹ * (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x) i * ((Real.sqrt s)⁻¹ * c.U ((Real.sqrt s)⁻¹ • x) k)) *
              (χ s * partialDerivScalar k (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x)) =
            (χ s * s⁻¹) * ∑ i : Fin 3, ∑ k : Fin 3,
              (c.U ((Real.sqrt s)⁻¹ • x) i * (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x) k +
               (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x) i * c.U ((Real.sqrt s)⁻¹ • x) k) *
                partialDerivScalar k (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          calc ((Real.sqrt s)⁻¹ * c.U ((Real.sqrt s)⁻¹ • x) i * ((Real.sqrt s)⁻¹ * (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x) k) +
                (Real.sqrt s)⁻¹ * (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x) i * ((Real.sqrt s)⁻¹ * c.U ((Real.sqrt s)⁻¹ • x) k)) *
                  (χ s * partialDerivScalar k (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x))
              = (χ s * ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹)) *
                  ((c.U ((Real.sqrt s)⁻¹ • x) i * (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x) k +
                    (embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x) i * c.U ((Real.sqrt s)⁻¹ • x) k) *
                    partialDerivScalar k (fun w => η0 w i) ((Real.sqrt s)⁻¹ • x)) := by ring
            _ = _ := by rw [hs_sq]
        rw [hsum_eq]
        have h1 : (Real.sqrt s)⁻¹ * (deriv χ s * Real.sqrt s + χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) =
            deriv χ s + (1 / 2 : ℝ) * χ s * s⁻¹ := by
          calc (Real.sqrt s)⁻¹ * (deriv χ s * Real.sqrt s + χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹)
              = deriv χ s * ((Real.sqrt s)⁻¹ * Real.sqrt s) + (1 / 2 : ℝ) * χ s * ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) := by ring
            _ = deriv χ s + (1 / 2 : ℝ) * χ s * s⁻¹ := by rw [hs_c, hs_sq]; ring
        have h2 : (Real.sqrt s)⁻¹ * (χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) = (1 / 2 : ℝ) * (χ s * s⁻¹) := by
          calc (Real.sqrt s)⁻¹ * (χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹)
              = (1 / 2 : ℝ) * χ s * ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) := by ring
            _ = (1 / 2 : ℝ) * (χ s * s⁻¹) := by rw [hs_sq]; ring
        have h3 : (Real.sqrt s)⁻¹ * (χ s * (Real.sqrt s)⁻¹) = χ s * s⁻¹ := by
          calc (Real.sqrt s)⁻¹ * (χ s * (Real.sqrt s)⁻¹)
              = χ s * ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) := by ring
            _ = χ s * s⁻¹ := by rw [hs_sq]
        let A1 : ℝ := inner ℝ ((embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x)) (η0 ((Real.sqrt s)⁻¹ • x))
        let A2 : ℝ := inner ℝ ((embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x))
          (fderiv ℝ η0 ((Real.sqrt s)⁻¹ • x) ((Real.sqrt s)⁻¹ • x))
        let A3 : ℝ := inner ℝ ((embed (φ_s s)).1 ((Real.sqrt s)⁻¹ • x))
          (laplacianVec η0 ((Real.sqrt s)⁻¹ • x))
        have hlin : -((Real.sqrt s)⁻¹ *
              ((deriv χ s * Real.sqrt s + χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) * A1 -
              χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * A2 +
              χ s * (Real.sqrt s)⁻¹ * A3)) =
            -(deriv χ s + 3 / 2 * χ s * s⁻¹) * A1 -
            χ s * s⁻¹ * (A3 - 1 / 2 * A2 - A1) := by
          calc -((Real.sqrt s)⁻¹ *
                ((deriv χ s * Real.sqrt s + χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) * A1 -
                χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * A2 +
                χ s * (Real.sqrt s)⁻¹ * A3))
              = -(((Real.sqrt s)⁻¹ * (deriv χ s * Real.sqrt s + χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹)) * A1 -
                ((Real.sqrt s)⁻¹ * (χ s * (1 / 2 : ℝ) * (Real.sqrt s)⁻¹)) * A2 +
                ((Real.sqrt s)⁻¹ * (χ s * (Real.sqrt s)⁻¹)) * A3) := by ring
            _ = -((deriv χ s + 1 / 2 * χ s * s⁻¹) * A1 - (1 / 2 * (χ s * s⁻¹)) * A2 + (χ s * s⁻¹) * A3) := by
                rw [h1, h2, h3]
            _ = -(deriv χ s + 3 / 2 * χ s * s⁻¹) * A1 - χ s * s⁻¹ * (A3 - 1 / 2 * A2 - A1) := by ring
        dsimp only [A1, A2, A3] at hlin
        linarith
      simp_rw [hrew]
      rw [space3_smul_integral_eq'' (Real.sqrt s)⁻¹ (inv_pos.mpr hss) (fun y =>
          (-(deriv χ s + (3 / 2 : ℝ) * χ s * s⁻¹) * inner ℝ ((embed (φ_s s)).1 y) (η0 y))
          - (χ s * s⁻¹) * (inner ℝ ((embed (φ_s s)).1 y)
              (laplacianVec η0 y - (1 / 2 : ℝ) • fderiv ℝ η0 y y - η0 y) +
              ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd (c.U y) ((embed (φ_s s)).1 y) i k +
                 outerProd ((embed (φ_s s)).1 y) (c.U y) i k) *
                  partialDerivScalar k (fun w => η0 w i) y)),
        smul_eq_mul, Real.inv_rpow hss.le, Real.rpow_neg hss.le, inv_inv]
      rw [integral_sub ((integrable_inner_smooth_compact' (embed (φ_s s)).1 hη0.1).const_mul _)
        ((hintegrable_scriptL (φ_s s)).const_mul _), integral_const_mul, integral_const_mul]
      have hd_prod : deriv (fun q => χ q * q ^ ((3 : ℝ) / 2)) s =
          deriv χ s * s ^ ((3 : ℝ) / 2) + χ s * ((3 / 2 : ℝ) * s ^ ((1 : ℝ) / 2)) := by
        have hd1 := (hχ_smooth.differentiable (by simp) s).hasDerivAt
        have hd2 : HasDerivAt (fun q : ℝ => q ^ ((3 : ℝ) / 2)) ((3 / 2 : ℝ) * s ^ ((3 : ℝ) / 2 - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
        have h3 := hd1.mul hd2
        change deriv (χ * fun q : ℝ => q ^ ((3 : ℝ) / 2)) s = _
        rw [h3.deriv]
        have : (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 := by ring
        rw [this]
      have hpow1 : (Real.sqrt s) ^ (3 : ℝ) = s ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]; congr 1; ring
      have hpow2 : (Real.sqrt s) ^ (3 : ℝ) * s⁻¹ = Real.sqrt s := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le, ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]
        congr 1; ring
      have hpow3 : s ^ ((1 : ℝ) / 2) = Real.sqrt s := (Real.sqrt_eq_rpow s).symm
      rw [hd_prod, hpow3]
      change (Real.sqrt s) ^ (3 : ℝ) * (-(deriv χ s + 3 / 2 * χ s * s⁻¹) * lin1CLM (φ_s s) -
          χ s * s⁻¹ * lin2CLM (φ_s s)) = _
      calc (Real.sqrt s) ^ (3 : ℝ) * (-(deriv χ s + 3 / 2 * χ s * s⁻¹) * lin1CLM (φ_s s) -
              χ s * s⁻¹ * lin2CLM (φ_s s))
          = -(deriv χ s * (Real.sqrt s) ^ (3 : ℝ) + χ s * (3 / 2 * ((Real.sqrt s) ^ (3 : ℝ) * s⁻¹))) * lin1CLM (φ_s s) -
            χ s * ((Real.sqrt s) ^ (3 : ℝ) * s⁻¹) * lin2CLM (φ_s s) := by ring
        _ = -(deriv χ s * s ^ ((3 : ℝ) / 2) + χ s * (3 / 2 * Real.sqrt s)) * lin1CLM (φ_s s) -
            χ s * Real.sqrt s * lin2CLM (φ_s s) := by rw [hpow2, hpow1]
        _ = -((deriv χ s * s ^ ((3 : ℝ) / 2) + χ s * (3 / 2 * Real.sqrt s)) * lin1CLM (φ_s s) +
            χ s * Real.sqrt s * lin2CLM (φ_s s)) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioo hspatial, integral_neg] at hdist0
    let ψ_t : ℝ → ℝ := fun q => if 0 < q then χ q * q ^ ((3 : ℝ) / 2) else 0
    have hψ_smooth : ContDiff ℝ ∞ ψ_t := by
      rw [contDiff_iff_contDiffAt]; intro s
      by_cases hs : 1 / 2 < s
      · have heq : ψ_t =ᶠ[𝓝 s] fun q => χ q * q ^ ((3 : ℝ) / 2) := by
          filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < s)] with q hq
          have hqp : 0 < q := hq
          simp [ψ_t, hqp]
        refine ContDiffAt.congr_of_eventuallyEq ?_ heq
        exact hχ_smooth.contDiffAt.mul (contDiffAt_id.rpow_const_of_ne (by linarith : s ≠ 0))
      · have heq : ψ_t =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (by linarith : s < 1)] with q hq
          have h0 : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
            have hmem : q ∈ Set.Ioo (1 : ℝ) 2 := hχ_sub h
            have hq_lt : q < 1 := hq
            linarith [hmem.1])
          dsimp [ψ_t]; split_ifs <;> simp [h0]
        exact contDiffAt_const.congr_of_eventuallyEq heq
    have hψ_supp : HasCompactSupport ψ_t :=
      HasCompactSupport.of_support_subset_isCompact hχ_supp.isCompact fun q hq => by
        by_contra hnot; exact hq (by dsimp [ψ_t]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot])
    have hψ_sub : tsupport ψ_t ⊆ Set.Ioo (1 : ℝ) 2 :=
      Set.Subset.trans (closure_minimal (fun q hq => by
        by_contra hnot; exact hq (by dsimp [ψ_t]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot]))
        (isClosed_tsupport χ)) hχ_sub
    have hF_deriv : ∀ s ∈ Set.Icc (1 : ℝ) 2,
        HasDerivAt (fun q => lin1CLM (φ_s q)) (s⁻¹ * lin1CLM (L (φ_s s))) s := by
      intro s hs
      have h1 := lin1CLM.hasFDerivAt.comp_hasDerivAt s (hφ_deriv s hs)
      simpa [Function.comp_def, map_smul, smul_eq_mul] using h1
    have hF_deriv_eq : ∀ s ∈ Set.Icc (1 : ℝ) 2,
        deriv (fun q => lin1CLM (φ_s q)) s = s⁻¹ * lin1CLM (L (φ_s s)) := fun s hs => (hF_deriv s hs).deriv
    have hF'_cont : ContinuousOn (deriv (fun q => lin1CLM (φ_s q))) (Set.Icc 1 2) := by
      have hφ_cont : ContinuousOn φ_s (Set.Icc 1 2) := fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
      have h1 : ContinuousOn (fun s : ℝ => s⁻¹ * lin1CLM (L (φ_s s))) (Set.Icc 1 2) :=
        (continuousOn_id.inv₀ (fun s hs => ne_of_gt (by linarith [hs.1] : (0 : ℝ) < s))).mul
          ((lin1CLM.comp L).continuous.comp_continuousOn hφ_cont)
      exact h1.congr fun s hs => hF_deriv_eq s hs
    have hibp := integral_deriv_mul_eq_neg_on_Ioo hψ_smooth hψ_supp hψ_sub
      (fun s hs => hF_deriv_eq s hs ▸ hF_deriv s hs) hF'_cont
    have hψ_deriv_eq : ∀ s ∈ Set.Ioo (1 : ℝ) 2,
        deriv ψ_t s = deriv (fun q => χ q * q ^ ((3 : ℝ) / 2)) s := by
      intro s hs
      have hs0 : (0 : ℝ) < s := by have : (1 : ℝ) < s := hs.1; linarith
      have heq : ψ_t =ᶠ[𝓝 s] fun q => χ q * q ^ ((3 : ℝ) / 2) := by
        filter_upwards [Ioi_mem_nhds hs0] with q hq
        have hqp : 0 < q := hq
        simp [ψ_t, hqp]
      exact heq.deriv_eq
    have hterm1 : ∫ s in Set.Ioo (1 : ℝ) 2, deriv (fun q => χ q * q ^ ((3 : ℝ) / 2)) s * lin1CLM (φ_s s) =
        -(∫ s in Set.Ioo (1 : ℝ) 2, χ s * (Real.sqrt s * lin1CLM (L (φ_s s)))) := by
      have hcong : ∫ s in Set.Ioo (1 : ℝ) 2, deriv (fun q => χ q * q ^ ((3 : ℝ) / 2)) s * lin1CLM (φ_s s) =
          ∫ s in Set.Ioo (1 : ℝ) 2, deriv ψ_t s * lin1CLM (φ_s s) :=
        setIntegral_congr_fun measurableSet_Ioo (fun s hs => by rw [hψ_deriv_eq s hs])
      rw [hcong, hibp]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hs_pos : 0 < s := by linarith [hs.1]
      rw [show ψ_t s = χ s * s ^ ((3 : ℝ) / 2) by simp [ψ_t, hs_pos],
        hF_deriv_eq s (Set.Ioo_subset_Icc_self hs)]
      have hpow : s ^ ((3 : ℝ) / 2) * s⁻¹ = Real.sqrt s := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]; congr 1; ring
      calc χ s * s ^ ((3 : ℝ) / 2) * (s⁻¹ * lin1CLM (L (φ_s s)))
          = χ s * ((s ^ ((3 : ℝ) / 2) * s⁻¹) * lin1CLM (L (φ_s s))) := by ring
        _ = χ s * (Real.sqrt s * lin1CLM (L (φ_s s))) := by rw [hpow]
    have hintA : IntegrableOn (fun s => deriv (fun q => χ q * q ^ ((3 : ℝ) / 2)) s * lin1CLM (φ_s s)) (Set.Ioo 1 2) := by
      have h1 : IntegrableOn (fun s => deriv ψ_t s * lin1CLM (φ_s s)) (Set.Ioo 1 2) := by
        have hφ_cont : ContinuousOn φ_s (Set.Icc 1 2) := fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
        exact ((hψ_smooth.continuous_deriv (by simp)).continuousOn.mul
          (lin1CLM.continuous.comp_continuousOn hφ_cont)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      exact h1.congr_fun (fun s hs => by change deriv ψ_t s * lin1CLM (φ_s s) = _; rw [hψ_deriv_eq s hs]) measurableSet_Ioo
    have hintB : IntegrableOn (fun s => χ s * Real.sqrt s * lin2CLM (φ_s s)) (Set.Ioo 1 2) := by
      have hφ_cont : ContinuousOn φ_s (Set.Icc 1 2) := fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
      exact ((hχ_smooth.continuous.continuousOn.mul Real.continuous_sqrt.continuousOn).mul
        (lin2CLM.continuous.comp_continuousOn hφ_cont)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hintC : IntegrableOn (fun s => χ s * (Real.sqrt s * lin1CLM (L (φ_s s)))) (Set.Ioo 1 2) := by
      have hφ_cont : ContinuousOn φ_s (Set.Icc 1 2) := fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
      exact (hχ_smooth.continuous.continuousOn.mul
        (Real.continuous_sqrt.continuousOn.mul ((lin1CLM.comp L).continuous.comp_continuousOn hφ_cont))).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    rw [neg_eq_zero, integral_add hintA hintB, hterm1] at hdist0
    have hsplit_g : (fun s => χ s * g s) =
        fun s => χ s * (Real.sqrt s * lin1CLM (L (φ_s s))) - χ s * Real.sqrt s * lin2CLM (φ_s s) := by
      ext s; dsimp [g]; ring
    rw [hsplit_g, integral_sub hintC hintB]
    linarith
  dsimp [g, φ_s] at hg1
  simp only [Real.sqrt_one, one_mul, Real.log_one, zero_smul, NormedSpace.exp_zero] at hg1
  change lin1CLM (L ((1 : F →L[ℝ] F) f)) - lin2CLM ((1 : F →L[ℝ] F) f) = 0 at hg1
  exact sub_eq_zero.mp hg1

private lemma build_F_in_H1_slice
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    (T : ℝ → EnergySpace →L[ℝ] EnergySpace)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (embed : F →ₗᵢ[ℝ] EnergySpace)
    (L : F →L[ℝ] F)
    (hT_F : ∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F), T τ (embed f) = embed (NormedSpace.exp (τ • L) f))
    (hT_solves : ∀ (u : EnergySpace) (S : ℝ), 1 < S →
      SatisfiesLinearizedEq c 1 S
        (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x)))
    (v : F) :
    ∃ gradZ : ℝ → Space3 → Fin 3 → Space3,
      ∀ᵐ s ∂(volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)),
        (∀ i : Fin 3, MemLp (fun x : Space3 => gradZ s x i) 2 (volume : Measure Space3)) ∧
        (∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ x : Space3, inner ℝ (gradZ s x i) (η x) =
            -(∫ x : Space3, inner ℝ
              ((Real.sqrt s)⁻¹ • (embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 ((Real.sqrt s)⁻¹ • x))
              (partialDerivVec i η x))) := by
  classical
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  let z : ℝ → Space3 → Space3 := fun s x =>
    (Real.sqrt s)⁻¹ • (embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 ((Real.sqrt s)⁻¹ • x)
  -- Show `z` satisfies `SatisfiesForcedHeatEq (1/2) 1 (linearDriftTensor c z) z`.
  have hz_mem_all : ∀ s ∈ Set.Icc ((1 : ℝ) / 2) 1, MemLp (z s) 2 (volume : Measure Space3) := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    exact (scale_memLp2'' (inv_pos.mpr (Real.sqrt_pos.mpr hs_pos))
      (Lp.memLp (embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1)).const_smul (Real.sqrt s)⁻¹
  have hz_div : ∀ s ∈ Set.Icc ((1 : ℝ) / 2) 1, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0 := by
    intro s hs φ hφ
    have hs_pos : 0 < s := by linarith [hs.1]
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have h1 : ∀ y : Space3, inner ℝ (z s y) (gradScalar φ y) =
        (Real.sqrt s)⁻¹ * inner ℝ ((embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 ((Real.sqrt s)⁻¹ • y))
          (gradScalar φ (Real.sqrt s • ((Real.sqrt s)⁻¹ • y))) := by
      intro y; dsimp [z]; rw [real_inner_smul_left, smul_smul, mul_inv_cancel₀ hss.ne', one_smul]
    simp_rw [h1, integral_const_mul,
      space3_smul_integral_eq'' (Real.sqrt s)⁻¹ (inv_pos.mpr hss)
        (fun w => inner ℝ ((embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 w)
          (gradScalar φ (Real.sqrt s • w))),
      smul_eq_mul]
    let ψ : Space3 → ℝ := fun w => φ (Real.sqrt s • w)
    have hψ_smooth : ContDiff ℝ ∞ ψ := hφ.1.comp ((Real.sqrt s • ContinuousLinearMap.id ℝ Space3).contDiff)
    have hψ_supp : HasCompactSupport ψ := by
      let hhomeo : Homeomorph Space3 Space3 := Homeomorph.smul (isUnit_iff_ne_zero.mpr hss.ne').unit
      have heq : ψ = φ ∘ hhomeo := by ext w; simp [ψ, hhomeo]
      rw [heq]; exact hφ.2.comp_homeomorph hhomeo
    have hgrad_s : ∀ w : Space3, gradScalar φ (Real.sqrt s • w) = (Real.sqrt s)⁻¹ • gradScalar ψ w := by
      intro w; ext i
      have hfd : fderiv ℝ ψ w = Real.sqrt s • fderiv ℝ φ (Real.sqrt s • w) := by
        have hd1 := hφ.1.differentiable (by simp) (Real.sqrt s • w)
        have hd2 := (Real.sqrt s • ContinuousLinearMap.id ℝ Space3).hasFDerivAt (x := w)
        have hcomp := (hd1.hasFDerivAt.comp w hd2).fderiv
        change fderiv ℝ (φ ∘ fun r => Real.sqrt s • r) w = _
        rw [hcomp]; apply ContinuousLinearMap.ext; intro e
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul]
      change fderiv ℝ φ (Real.sqrt s • w) (basis3 i) = (Real.sqrt s)⁻¹ * fderiv ℝ ψ w (basis3 i)
      rw [hfd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hss.ne']
    simp_rw [hgrad_s, real_inner_smul_right, integral_const_mul,
      (embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).2 ψ ⟨hψ_smooth, hψ_supp⟩]
    ring
  have hz_pde : SatisfiesForcedHeatEq ((1 : ℝ) / 2) 1 (linearDriftTensor c z) z := by
    refine ⟨fun s hs R _ => (hz_mem_all s hs).restrict (s := Metric.ball (0 : Space3) R),
      hz_div, fun η hη1 hη2 hη3 hη4 => ?_⟩
    -- Rescale test function `etaTilde(t, y) = η(t / 2, (√2)⁻¹ • y)` onto `(1, 2) × ℝ³`.
    let r2 : ℝ := Real.sqrt 2
    have hr2 : 0 < r2 := Real.sqrt_pos.mpr two_pos
    let etaTilde : ℝ × Space3 → Space3 := fun p => η (p.1 / 2, r2⁻¹ • p.2)
    have hlin_p : ContDiff ℝ ∞ (fun p : ℝ × Space3 => (p.1 / 2, r2⁻¹ • p.2)) :=
      (contDiff_fst.div_const 2).prodMk (((r2⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff).comp contDiff_snd)
    have hη1' : ContDiff ℝ ∞ etaTilde := hη1.comp hlin_p
    have hη2' : HasCompactSupport etaTilde := by
      let hhomeo : Homeomorph (ℝ × Space3) (ℝ × Space3) :=
        (Homeomorph.smul (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).unit).prodCongr
          (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr2.ne')).unit)
      have heq : etaTilde = η ∘ hhomeo := by
        ext ⟨t, y⟩; simp [etaTilde, hhomeo, div_eq_inv_mul, smul_eq_mul]
      rw [heq]; exact hη2.comp_homeomorph hhomeo
    have hη3' : tsupport etaTilde ⊆ Set.Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set Space3) := by
      let hhomeo : Homeomorph (ℝ × Space3) (ℝ × Space3) :=
        (Homeomorph.smul (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).unit).prodCongr
          (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr2.ne')).unit)
      have hsub : tsupport etaTilde ⊆ hhomeo ⁻¹' tsupport η := by
        refine closure_minimal ?_ ((isClosed_tsupport η).preimage hhomeo.continuous)
        intro p hp
        have hmem : hhomeo p ∈ Function.support η := by
          have hpeq : hhomeo p = (p.1 / 2, r2⁻¹ • p.2) := by
            rcases p with ⟨t, y⟩
            ext
            · simp [hhomeo, div_eq_inv_mul]
            · simp [hhomeo]
          rw [hpeq]; exact hp
        exact subset_tsupport η hmem
      intro p hp
      have hmem := hη3 (hsub hp)
      have h1 : p.1 / 2 ∈ Set.Ioo ((1 : ℝ) / 2) 1 := by
        simpa [hhomeo, div_eq_inv_mul, smul_eq_mul] using hmem.1
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, trivial⟩
    have hη4' : ∀ (t : ℝ) (y : Space3), divVec (fun x => etaTilde (t, x)) y = 0 := by
      intro t y; unfold divVec partialDerivScalar
      have hterm : ∀ i : Fin 3,
          fderiv ℝ (fun x : Space3 => etaTilde (t, x) i) y (basis3 i) =
            r2⁻¹ * partialDerivScalar i (fun w => η (t / 2, w) i) (r2⁻¹ • y) := by
        intro i
        have hηt : ContDiff ℝ ∞ (fun w : Space3 => η (t / 2, w) i) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη1.comp (contDiff_const.prodMk contDiff_id)))
        have hd1 := hηt.differentiable (by simp) (r2⁻¹ • y)
        have hd2 := (r2⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt (x := y)
        have hcomp := (hd1.hasFDerivAt.comp y hd2).fderiv
        change fderiv ℝ ((fun w => η (t / 2, w) i) ∘ fun x => r2⁻¹ • x) y (basis3 i) = _
        rw [hcomp]; simp [partialDerivScalar, smul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      have h0 := hη4 (t / 2) (r2⁻¹ • y); unfold divVec at h0; rw [h0, mul_zero]
    have hdist0 := (hT_solves (embed v) 2 one_lt_two).2.2 etaTilde hη1' hη2' hη3' hη4'
    -- Change variables `t = 2 * s` (`dt = 2 ds`), `y = r2 • x` (`dy = r2^3 dx`).
    have hscale_inner : ∀ s ∈ Set.Ioo ((1 : ℝ) / 2) 1,
        ∫ y : Space3,
          (-inner ℝ ((Real.sqrt (2 * s))⁻¹ • (T (Real.log (2 * s)) (embed v)).1 ((Real.sqrt (2 * s))⁻¹ • y))
              (timeDerivVec etaTilde (2 * s) y + laplacianVec (fun x => etaTilde (2 * s, x)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c
                  (fun q w => (Real.sqrt q)⁻¹ • (T (Real.log q) (embed v)).1 ((Real.sqrt q)⁻¹ • w)) (2 * s) y i k *
                  partialDerivScalar k (fun x => etaTilde (2 * s, x) i) y) =
        ∫ x : Space3,
          (-inner ℝ (z s x) (timeDerivVec η s x + laplacianVec (fun w => η (s, w)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c z s x i k * partialDerivScalar k (fun w => η (s, w) i) x) := by
      intro s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hlog_nn : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith [hs.1])
      have hT_eq : T (Real.log (2 * s)) (embed v) = embed (NormedSpace.exp ((Real.log (2 * s)) • L) v) :=
        hT_F (Real.log (2 * s)) hlog_nn v
      have hsqrt2s : Real.sqrt (2 * s) = r2 * Real.sqrt s := Real.sqrt_mul zero_le_two s
      -- Substitute `y = r2 • x` via `space3_smul_integral_eq'' r2 hr2`.
      have hchg := space3_smul_integral_eq'' r2 hr2 (fun y : Space3 =>
        -inner ℝ ((Real.sqrt (2 * s))⁻¹ • (T (Real.log (2 * s)) (embed v)).1 ((Real.sqrt (2 * s))⁻¹ • y))
            (timeDerivVec etaTilde (2 * s) y + laplacianVec (fun x => etaTilde (2 * s, x)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              linearDriftTensor c
                (fun q w => (Real.sqrt q)⁻¹ • (T (Real.log q) (embed v)).1 ((Real.sqrt q)⁻¹ • w)) (2 * s) y i k *
                partialDerivScalar k (fun x => etaTilde (2 * s, x) i) y)
      -- Every term at `(2s, r2 • x)` equals `r2^(-3)` times the term at `(s, x)`!
      have hpt : ∀ x : Space3,
          (-inner ℝ ((Real.sqrt (2 * s))⁻¹ • (T (Real.log (2 * s)) (embed v)).1 ((Real.sqrt (2 * s))⁻¹ • (r2 • x)))
              (timeDerivVec etaTilde (2 * s) (r2 • x) + laplacianVec (fun w => etaTilde (2 * s, w)) (r2 • x))
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c
                  (fun q w => (Real.sqrt q)⁻¹ • (T (Real.log q) (embed v)).1 ((Real.sqrt q)⁻¹ • w)) (2 * s) (r2 • x) i k *
                  partialDerivScalar k (fun w => etaTilde (2 * s, w) i) (r2 • x)) =
          r2 ^ (-(3 : ℝ)) *
            (-inner ℝ (z s x) (timeDerivVec η s x + laplacianVec (fun w => η (s, w)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  linearDriftTensor c z s x i k * partialDerivScalar k (fun w => η (s, w) i) x) := by
        intro x
        have harg_s : (Real.sqrt (2 * s))⁻¹ • (r2 • x) = (Real.sqrt s)⁻¹ • x := by
          rw [hsqrt2s, smul_smul, mul_inv, mul_comm r2⁻¹, mul_assoc, inv_mul_cancel₀ hr2.ne', mul_one]
        have hval_z : (Real.sqrt (2 * s))⁻¹ • (T (Real.log (2 * s)) (embed v)).1 ((Real.sqrt (2 * s))⁻¹ • (r2 • x)) =
            r2⁻¹ • z s x := by
          rw [hT_eq, harg_s, hsqrt2s, mul_inv]; dsimp [z]; rw [smul_smul]
        have hval_u : uStar c (2 * s) (r2 • x) = r2⁻¹ • uStar c s x := by
          unfold uStar; rw [harg_s, hsqrt2s, mul_inv, smul_smul]
        have hdt : timeDerivVec etaTilde (2 * s) (r2 • x) = (2 : ℝ)⁻¹ • timeDerivVec η s x := by
          unfold timeDerivVec
          have hfn : (fun q : ℝ => etaTilde (q, r2 • x)) = fun q => η (q / 2, x) := by
            ext q; simp [etaTilde, smul_smul, inv_mul_cancel₀ hr2.ne']
          rw [hfn]
          have hd1 : HasDerivAt (fun q : ℝ => η (q, x)) (deriv (fun q : ℝ => η (q, x)) s) (2 * s / 2) := by
            rw [mul_div_cancel_left₀ s two_ne_zero]
            exact ((hη1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt
          have hd2 : HasDerivAt (fun q : ℝ => q / 2) (2 : ℝ)⁻¹ (2 * s) := by
            simpa [div_eq_mul_inv] using (hasDerivAt_id (2 * s)).mul_const (2 : ℝ)⁻¹
          have hcomp := hd1.scomp (2 * s) hd2
          rw [show (fun q => η (q / 2, x)) = (fun q => η (q, x)) ∘ (fun q => q / 2) from rfl, hcomp.deriv]
        have hpart_k : ∀ (i k : Fin 3),
            partialDerivScalar k (fun w => etaTilde (2 * s, w) i) (r2 • x) =
              r2⁻¹ * partialDerivScalar k (fun w => η (s, w) i) x := by
          intro i k
          have hfn : (fun w : Space3 => etaTilde (2 * s, w) i) = (fun w => η (s, w) i) ∘ (fun w => r2⁻¹ • w) := by
            ext w; simp [etaTilde, mul_div_cancel_left₀ s two_ne_zero]
          rw [hfn]; unfold partialDerivScalar
          have hηs : ContDiff ℝ ∞ (fun w : Space3 => η (s, w) i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη1.comp (contDiff_const.prodMk contDiff_id))
          have hd1 := hηs.differentiable (by simp) (r2⁻¹ • (r2 • x))
          have hd2 := (r2⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt (x := r2 • x)
          have hcomp := (hd1.hasFDerivAt.comp (r2 • x) hd2).fderiv
          rw [hcomp]
          simp [smul_smul, inv_mul_cancel₀ hr2.ne', smul_eq_mul]
        have hlap_eq : laplacianVec (fun w => etaTilde (2 * s, w)) (r2 • x) =
            (2 : ℝ)⁻¹ • laplacianVec (fun w => η (s, w)) x := by
          ext i
          change ∑ k : Fin 3, partialDerivScalar k (fun y => partialDerivScalar k (fun w => etaTilde (2 * s, w) i) y) (r2 • x) =
            (2 : ℝ)⁻¹ * ∑ k : Fin 3, partialDerivScalar k (fun y => partialDerivScalar k (fun w => η (s, w) i) y) x
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          have hfirst : (fun y : Space3 => partialDerivScalar k (fun w => etaTilde (2 * s, w) i) y) =
              fun y => r2⁻¹ * partialDerivScalar k (fun w => η (s, w) i) (r2⁻¹ • y) := by
            ext y
            have hfn : (fun w : Space3 => etaTilde (2 * s, w) i) = (fun w => η (s, w) i) ∘ (fun w => r2⁻¹ • w) := by
              ext w; simp [etaTilde, mul_div_cancel_left₀ s two_ne_zero]
            rw [hfn]; unfold partialDerivScalar
            have hηs : ContDiff ℝ ∞ (fun w : Space3 => η (s, w) i) :=
              (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη1.comp (contDiff_const.prodMk contDiff_id))
            have hd1 := hηs.differentiable (by simp) (r2⁻¹ • y)
            have hd2 := (r2⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt (x := y)
            rw [(hd1.hasFDerivAt.comp y hd2).fderiv]; simp [smul_eq_mul]
          rw [hfirst]; unfold partialDerivScalar
          have hηs' : ContDiff ℝ ∞ (partialDerivScalar k (fun w : Space3 => η (s, w) i)) :=
            (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
              (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη1.comp (contDiff_const.prodMk contDiff_id))).fderiv_right (m := ∞) (by simp))
          have hd1 := hηs'.differentiable (by simp) (r2⁻¹ • (r2 • x))
          have hd2 := (r2⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt (x := r2 • x)
          have hcomp := ((hd1.hasFDerivAt.comp (r2 • x) hd2).const_smul r2⁻¹).fderiv
          change fderiv ℝ (r2⁻¹ • (partialDerivScalar k (fun w => η (s, w) i) ∘ fun y => r2⁻¹ • y)) (r2 • x) (basis3 k) = _
          rw [hcomp]
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, smul_smul, inv_mul_cancel₀ hr2.ne', one_smul]
          have hr2_sq : r2⁻¹ * r2⁻¹ = (2 : ℝ)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
          rw [← mul_assoc, hr2_sq]; rfl
        have hr2_cube : r2⁻¹ * (2 : ℝ)⁻¹ = r2 ^ (-(3 : ℝ)) := by
          have h2eq : (2 : ℝ) = r2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
          rw [h2eq, ← Real.rpow_natCast r2 2, ← Real.rpow_neg hr2.le, ← Real.rpow_neg_one r2,
            ← Real.rpow_add hr2]
          congr 1; norm_num
        have hr2_cube' : r2⁻¹ * r2⁻¹ * r2⁻¹ = r2 ^ (-(3 : ℝ)) := by
          have hr2_sq : r2⁻¹ * r2⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
          rw [mul_assoc, hr2_sq, hr2_cube]
        rw [hval_z, hdt, hlap_eq, ← smul_add, real_inner_smul_left, real_inner_smul_right,
          ← mul_assoc, hr2_cube]
        have hsum_d : ∑ i : Fin 3, ∑ k : Fin 3,
            linearDriftTensor c
              (fun q w => (Real.sqrt q)⁻¹ • (T (Real.log q) (embed v)).1 ((Real.sqrt q)⁻¹ • w)) (2 * s) (r2 • x) i k *
              partialDerivScalar k (fun w => etaTilde (2 * s, w) i) (r2 • x) =
            r2 ^ (-(3 : ℝ)) * ∑ i : Fin 3, ∑ k : Fin 3,
              linearDriftTensor c z s x i k * partialDerivScalar k (fun w => η (s, w) i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [hpart_k i k]
          unfold linearDriftTensor outerProd
          dsimp only
          rw [hval_u, hval_z]
          simp only [PiLp.smul_apply, smul_eq_mul]
          calc (r2⁻¹ * uStar c s x i * (r2⁻¹ * z s x k) + r2⁻¹ * z s x i * (r2⁻¹ * uStar c s x k)) *
                (r2⁻¹ * partialDerivScalar k (fun w => η (s, w) i) x)
              = (r2⁻¹ * r2⁻¹ * r2⁻¹) * ((uStar c s x i * z s x k + z s x i * uStar c s x k) *
                  partialDerivScalar k (fun w => η (s, w) i) x) := by ring
            _ = r2 ^ (-(3 : ℝ)) * ((uStar c s x i * z s x k + z s x i * uStar c s x k) *
                  partialDerivScalar k (fun w => η (s, w) i) x) := by rw [hr2_cube']
        rw [hsum_d]; ring
      simp_rw [hpt, integral_const_mul] at hchg
      rw [smul_eq_mul] at hchg
      have hne : r2 ^ (-(3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr2 _).ne'
      exact (mul_left_cancel₀ hne hchg).symm
    -- Change time variable `t = 2 * s` on `Ioo 1 2` -> `Ioo (1/2) 1`.
    have htime_chg : ∫ t in Set.Ioo (1 : ℝ) 2,
        (∫ y : Space3,
          (-inner ℝ ((Real.sqrt t)⁻¹ • (T (Real.log t) (embed v)).1 ((Real.sqrt t)⁻¹ • y))
              (timeDerivVec etaTilde t y + laplacianVec (fun x => etaTilde (t, x)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c
                  (fun q w => (Real.sqrt q)⁻¹ • (T (Real.log q) (embed v)).1 ((Real.sqrt q)⁻¹ • w)) t y i k *
                  partialDerivScalar k (fun x => etaTilde (t, x) i) y)) =
        2 * ∫ s in Set.Ioo ((1 : ℝ) / 2) 1,
          (∫ x : Space3,
            (-inner ℝ (z s x) (timeDerivVec η s x + laplacianVec (fun w => η (s, w)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  linearDriftTensor c z s x i k * partialDerivScalar k (fun w => η (s, w) i) x)) := by
      let F_t : ℝ → ℝ := fun t =>
        ∫ y : Space3,
          (-inner ℝ ((Real.sqrt t)⁻¹ • (T (Real.log t) (embed v)).1 ((Real.sqrt t)⁻¹ • y))
              (timeDerivVec etaTilde t y + laplacianVec (fun x => etaTilde (t, x)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c
                  (fun q w => (Real.sqrt q)⁻¹ • (T (Real.log q) (embed v)).1 ((Real.sqrt q)⁻¹ • w)) t y i k *
                  partialDerivScalar k (fun x => etaTilde (t, x) i) y)
      change ∫ t in Set.Ioo (1 : ℝ) 2, F_t t = _
      have hcomp := intervalIntegral.integral_comp_mul_left (a := (1 : ℝ) / 2) (b := 1) (c := 2) F_t two_ne_zero
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      have h2 : (2 : ℝ) * 1 = 2 := by norm_num
      rw [h1, h2, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1), integral_Ioc_eq_integral_Ioo,
        smul_eq_mul] at hcomp
      have hmul := congrArg (fun r => (2 : ℝ) * r) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul] at hmul
      rw [← hmul]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo hscale_inner
    rw [htime_chg] at hdist0
    linarith
  -- Uniform `L²` bound on `z s` on `[1/2, 1]` and continuity of test pairings.
  have hφ_cont : ContinuousOn (fun s : ℝ => NormedSpace.exp ((Real.log (2 * s)) • L) v) (Set.Icc ((1 : ℝ) / 2) 1) := by
    have hexp_c : Continuous (NormedSpace.exp : (F →L[ℝ] F) → (F →L[ℝ] F)) :=
      continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
    have hlog_c : ContinuousOn (fun s : ℝ => Real.log (2 * s)) (Set.Icc ((1 : ℝ) / 2) 1) :=
      Real.continuousOn_log.comp (continuous_const.mul continuous_id).continuousOn
        (fun s hs => by simp; linarith [hs.1])
    exact (ContinuousLinearMap.apply ℝ F v).continuous.comp_continuousOn
      (hexp_c.comp_continuousOn (hlog_c.smul continuousOn_const))
  rcases (isCompact_Icc.exists_bound_of_continuousOn hφ_cont) with ⟨Mv, hMv⟩
  let C_poly : ℝ := max Mv 0 * 2
  have hpoly_v : ∀ s ∈ Set.Icc ((1 : ℝ) / 2) 1, ∀ R : ℝ, 0 < R →
      ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ ((1 : ℝ) / 2))) ^ 2 := by
    intro s hs R hR
    have hs_pos : 0 < s := by linarith [hs.1]
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hint_all : Integrable (fun y : Space3 => ‖z s y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (hz_mem_all s hs).aestronglyMeasurable).mp (hz_mem_all s hs)
    have hle_all : ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ ∫ y : Space3, ‖z s y‖ ^ 2 :=
      setIntegral_le_integral hint_all (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    have hnorm_z : ∫ y : Space3, ‖z s y‖ ^ 2 = Real.sqrt s * ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2 := by
      have hfn : ∀ y : Space3, ‖z s y‖ ^ 2 = s⁻¹ * ‖(embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 ((Real.sqrt s)⁻¹ • y)‖ ^ 2 := by
        intro y; dsimp [z]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hss.le), mul_pow, inv_pow, Real.sq_sqrt hs_pos.le]
      simp_rw [hfn, integral_const_mul,
        space3_smul_integral_eq'' (Real.sqrt s)⁻¹ (inv_pos.mpr hss)
          (fun w => ‖(embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 w‖ ^ 2),
        smul_eq_mul, Real.inv_rpow hss.le, Real.rpow_neg hss.le, inv_inv]
      have hsq_emb : ∫ w : Space3, ‖(embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 w‖ ^ 2 =
          ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2 := by
        have h1 : ‖embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)‖ =
            ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ := embed.norm_map _
        rw [← h1]
        change _ = ‖(embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
      rw [hsq_emb]
      have hpow : s⁻¹ * (Real.sqrt s) ^ (3 : ℝ) = Real.sqrt s := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le, ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]
        congr 1; ring
      calc s⁻¹ * ((Real.sqrt s) ^ (3 : ℝ) * ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2)
          = (s⁻¹ * (Real.sqrt s) ^ (3 : ℝ)) * ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2 := by ring
        _ = Real.sqrt s * ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2 := by rw [hpow]
    have hss_le1 : Real.sqrt s ≤ 1 := by
      calc Real.sqrt s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs.2
        _ = 1 := Real.sqrt_one
    have hnv : ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ≤ max Mv 0 :=
      le_trans (hMv s hs) (le_max_left _ _)
    have hle_M : Real.sqrt s * ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2 ≤ (max Mv 0) ^ 2 := by
      calc Real.sqrt s * ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2
          ≤ 1 * (max Mv 0) ^ 2 := mul_le_mul hss_le1 (pow_le_pow_left₀ (norm_nonneg _) hnv 2) (sq_nonneg _) zero_le_one
        _ = (max Mv 0) ^ 2 := one_mul _
    have hle_C : (max Mv 0) ^ 2 ≤ (C_poly * (1 + R ^ ((1 : ℝ) / 2))) ^ 2 := by
      refine pow_le_pow_left₀ (le_max_right _ _) ?_ 2
      have hR_nn : 0 ≤ R ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hR.le _
      dsimp [C_poly]; nlinarith [le_max_right Mv 0]
    linarith
  -- Continuity of `s ↦ ∫ ⟨z s, η⟩` on `[1/2, 1]` by uniform continuity of `(s, y) ↦ η(√s • y)` on `[1/2, 1] × closedBall 0 (2 R)`.
  have hz_pair_cont : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc ((1 : ℝ) / 2) 1) := by
    intro η hη
    let w_c : ℝ → EnergySpace := fun s => embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)
    have hw_cont : ContinuousOn w_c (Set.Icc ((1 : ℝ) / 2) 1) :=
      embed.continuous.comp_continuousOn hφ_cont
    rcases hη.1.2.isCompact.isBounded.subset_ball (0 : Space3) with ⟨R0, hR0⟩
    let R : ℝ := max R0 1
    have hR_pos : 0 < R := by positivity
    have hR_sub : tsupport η ⊆ Metric.ball (0 : Space3) R :=
      Set.Subset.trans hR0 (Metric.ball_subset_ball (le_max_left _ _))
    have hη_mem : ∀ s ∈ Set.Icc ((1 : ℝ) / 2) 1,
        MemLp (fun y : Space3 => η (Real.sqrt s • y)) 2 (volume : Measure Space3) := by
      intro s hs
      have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith [hs.1])
      let hhomeo : Homeomorph Space3 Space3 := Homeomorph.smul (isUnit_iff_ne_zero.mpr hss.ne').unit
      have hsupp : HasCompactSupport (fun y : Space3 => η (Real.sqrt s • y)) :=
        hη.1.2.comp_homeomorph hhomeo
      exact (hη.1.1.continuous.comp (continuous_const_smul (Real.sqrt s))).memLp_of_hasCompactSupport hsupp
    have hrew : ∀ s (hs : s ∈ Set.Icc ((1 : ℝ) / 2) 1),
        ∫ y : Space3, inner ℝ (z s y) (η y) =
          s * inner ℝ (w_c s).1 ((hη_mem s hs).toLp (fun y => η (Real.sqrt s • y))) := by
      intro s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have h1 : ∀ y : Space3, inner ℝ (z s y) (η y) =
          (Real.sqrt s)⁻¹ * inner ℝ ((w_c s).1 ((Real.sqrt s)⁻¹ • y))
            (η (Real.sqrt s • ((Real.sqrt s)⁻¹ • y))) := by
        intro y; dsimp [z, w_c]; rw [real_inner_smul_left, smul_smul, mul_inv_cancel₀ hss.ne', one_smul]
      simp_rw [h1, integral_const_mul,
        space3_smul_integral_eq'' (Real.sqrt s)⁻¹ (inv_pos.mpr hss)
          (fun y => inner ℝ ((w_c s).1 y) (η (Real.sqrt s • y))),
        smul_eq_mul, Real.inv_rpow hss.le, Real.rpow_neg hss.le, inv_inv]
      have hpow : (Real.sqrt s)⁻¹ * (Real.sqrt s) ^ (3 : ℝ) = s := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_add hs_pos]; norm_num
      rw [← mul_assoc, hpow, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [(hη_mem s hs).coeFn_toLp] with y hy; rw [hy]
    let η_L2 : ℝ → L2Field := fun s =>
      if hs : s ∈ Set.Icc ((1 : ℝ) / 2) 1 then
        (hη_mem s hs).toLp (fun y => η (Real.sqrt s • y))
      else 0
    have hη_L2_cont : ContinuousOn η_L2 (Set.Icc ((1 : ℝ) / 2) 1) := by
      let K : Set (ℝ × Space3) := Set.Icc ((1 : ℝ) / 2) 1 ×ˢ Metric.closedBall (0 : Space3) (2 * R)
      have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 (2 * R))
      have huc : UniformContinuousOn (fun p : ℝ × Space3 => η (Real.sqrt p.1 • p.2)) K :=
        hK_comp.uniformContinuousOn_of_continuous
          (hη.1.1.continuous.comp ((Real.continuous_sqrt.comp continuous_fst).smul continuous_snd)).continuousOn
      have hvol_nn : 0 ≤ (volume (Metric.closedBall (0 : Space3) (2 * R))).toReal := ENNReal.toReal_nonneg
      let Vc : ℝ := Real.sqrt ((volume (Metric.closedBall (0 : Space3) (2 * R))).toReal) + 1
      have hVc_pos : 0 < Vc := by positivity
      intro s0 hs0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      rcases Metric.uniformContinuousOn_iff.mp huc (ε / Vc) (div_pos hε hVc_pos) with ⟨δ, hδ, hδ_bd⟩
      refine ⟨δ, hδ, fun s hs hdist => ?_⟩
      rw [dist_eq_norm]
      have hsq_eq : ‖η_L2 s - η_L2 s0‖ ^ 2 = ∫ y : Space3, ‖η (Real.sqrt s • y) - η (Real.sqrt s0 • y)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae_sub : ((η_L2 s - η_L2 s0 : L2Field) : Space3 → Space3) =ᵐ[volume]
            fun y => η (Real.sqrt s • y) - η (Real.sqrt s0 • y) := by
          have hs_eq : η_L2 s = (hη_mem s hs).toLp (fun y => η (Real.sqrt s • y)) := by
            dsimp only [η_L2]; split_ifs; rfl
          have hs0_eq : η_L2 s0 = (hη_mem s0 hs0).toLp (fun y => η (Real.sqrt s0 • y)) := by
            dsimp only [η_L2]; split_ifs; rfl
          have hcs : ((η_L2 s : L2Field) : Space3 → Space3) =ᵐ[volume] fun y => η (Real.sqrt s • y) := by
            rw [hs_eq]; exact (hη_mem s hs).coeFn_toLp
          have hcs0 : ((η_L2 s0 : L2Field) : Space3 → Space3) =ᵐ[volume] fun y => η (Real.sqrt s0 • y) := by
            rw [hs0_eq]; exact (hη_mem s0 hs0).coeFn_toLp
          filter_upwards [Lp.coeFn_sub (η_L2 s) (η_L2 s0), hcs, hcs0] with y hy1 hy2 hy3
          rw [hy1, Pi.sub_apply, hy2, hy3]
        refine integral_congr_ae ?_
        filter_upwards [hae_sub] with y hy
        rw [hy, real_inner_self_eq_norm_sq]
      have hpt_le : ∀ y : Space3, ‖η (Real.sqrt s • y) - η (Real.sqrt s0 • y)‖ ^ 2 ≤
          (Metric.closedBall (0 : Space3) (2 * R)).indicator (fun _ => (ε / Vc) ^ 2) y := by
        intro y
        by_cases hy : y ∈ Metric.closedBall (0 : Space3) (2 * R)
        · rw [Set.indicator_of_mem hy]
          have hp1 : (s, y) ∈ K := ⟨hs, hy⟩
          have hp2 : (s0, y) ∈ K := ⟨hs0, hy⟩
          have hpdist : dist (s, y) (s0, y) < δ := by
            simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
          have hlt := hδ_bd (s, y) hp1 (s0, y) hp2 hpdist
          rw [dist_eq_norm] at hlt
          exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
        · rw [Set.indicator_of_notMem hy]
          have hgt : 2 * R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
          have hvan : ∀ q ∈ Set.Icc ((1 : ℝ) / 2) 1, η (Real.sqrt q • y) = 0 := by
            intro q hq
            have hsq_ge : (1 : ℝ) / 2 ≤ Real.sqrt q := by
              have h1 : ((1 : ℝ) / 2) ^ 2 ≤ q := by linarith [hq.1]
              calc (1 : ℝ) / 2 = Real.sqrt (((1 : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
                _ ≤ Real.sqrt q := Real.sqrt_le_sqrt h1
            have hnot : Real.sqrt q • y ∉ tsupport η := fun hm => by
              have hlt : ‖Real.sqrt q • y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_sub hm
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlt
              nlinarith
            exact image_eq_zero_of_notMem_tsupport hnot
          rw [hvan s hs, hvan s0 hs0, sub_self, norm_zero, zero_pow two_ne_zero]
      have hint_lhs : Integrable (fun y : Space3 => ‖η (Real.sqrt s • y) - η (Real.sqrt s0 • y)‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm ((hη_mem s hs).sub (hη_mem s0 hs0)).aestronglyMeasurable).mp
          ((hη_mem s hs).sub (hη_mem s0 hs0))
      have hint_rhs : Integrable ((Metric.closedBall (0 : Space3) (2 * R)).indicator (fun _ => (ε / Vc) ^ 2)) volume :=
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator Metric.isClosed_closedBall.measurableSet
      have hsq_le : ‖η_L2 s - η_L2 s0‖ ^ 2 ≤ (volume (Metric.closedBall (0 : Space3) (2 * R))).toReal * (ε / Vc) ^ 2 := by
        rw [hsq_eq]
        calc ∫ y : Space3, ‖η (Real.sqrt s • y) - η (Real.sqrt s0 • y)‖ ^ 2
            ≤ ∫ y : Space3, (Metric.closedBall (0 : Space3) (2 * R)).indicator (fun _ => (ε / Vc) ^ 2) y :=
              integral_mono hint_lhs hint_rhs hpt_le
          _ = (volume (Metric.closedBall (0 : Space3) (2 * R))).toReal * (ε / Vc) ^ 2 := by
              rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, Measure.real, smul_eq_mul]
      have hsqrt_le := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hvol_nn, Real.sqrt_sq (div_pos hε hVc_pos).le] at hsqrt_le
      have hlt_V : Real.sqrt ((volume (Metric.closedBall (0 : Space3) (2 * R))).toReal) < Vc := by dsimp [Vc]; linarith
      calc ‖η_L2 s - η_L2 s0‖ ≤ Real.sqrt ((volume (Metric.closedBall (0 : Space3) (2 * R))).toReal) * (ε / Vc) := hsqrt_le
        _ < Vc * (ε / Vc) := mul_lt_mul_of_pos_right hlt_V (div_pos hε hVc_pos)
        _ = ε := mul_div_cancel₀ ε hVc_pos.ne'
    have hcont_rhs : ContinuousOn (fun s : ℝ => s * inner ℝ (w_c s).1 (η_L2 s)) (Set.Icc ((1 : ℝ) / 2) 1) := by
      have hw1 : ContinuousOn (fun s : ℝ => (w_c s).1) (Set.Icc ((1 : ℝ) / 2) 1) :=
        continuous_subtype_val.comp_continuousOn hw_cont
      exact continuousOn_id.mul (hw1.inner hη_L2_cont)
    refine hcont_rhs.congr fun s hs => ?_
    rw [hrew s hs]; dsimp only [η_L2]; split_ifs; rfl
  -- Apply `hf.weyl_liouville_joint_measurable` + `hf.forced_heat_liouville` on `[1/2, 1]`.
  rcases hf.weyl_liouville_joint_measurable ((1 : ℝ) / 2) 1 ((1 : ℝ) / 2) C_poly z
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp [C_poly]; positivity)
      (fun s hs R _ => (hz_mem_all s hs).restrict (s := Metric.ball (0 : Space3) R)) hz_div hpoly_v hz_pair_cont with
    ⟨z_meas, hz_meas, hz_ae⟩
  let G_meas : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := linearDriftTensor c z_meas
  let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)).prod (volume : Measure Space3)
  have hG_memLp : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_meas tx.1 tx.2 i k) 2 μ_st := by
    have huStar_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => uStar c tx.1 tx.2) μ_st := by
      have hcont : ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 tx.2) (Set.Ioo ((1 : ℝ) / 2) 1 ×ˢ (Set.univ : Set Space3)) := by
        intro tx htx
        have ht_pos : 0 < tx.1 := by linarith [htx.1.1]
        have hinv : ContinuousAt (fun p : ℝ × Space3 => (Real.sqrt p.1)⁻¹) tx :=
          (Real.continuous_sqrt.continuousAt.comp continuousAt_fst).inv₀ (Real.sqrt_pos.mpr ht_pos).ne'
        exact (hinv.smul (c.U_smooth.continuous.continuousAt.comp (hinv.smul continuousAt_snd))).continuousWithinAt
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => uStar c tx.1 tx.2)
          (μ_st.restrict (Set.Ioo ((1 : ℝ) / 2) 1 ×ˢ (Set.univ : Set Space3))) :=
        hcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
      have hrest : μ_st.restrict (Set.Ioo ((1 : ℝ) / 2) 1 ×ˢ (Set.univ : Set Space3)) = μ_st := by
        dsimp [μ_st]; rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict_of_subset Set.Subset.rfl]
      rwa [hrest] at h1
    intro i k
    have hG_ae : AEStronglyMeasurable (fun tx : ℝ × Space3 => G_meas tx.1 tx.2 i k) μ_st := by
      unfold G_meas linearDriftTensor outerProd
      exact (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable huStar_meas).mul
        ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hz_meas)).add
        (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hz_meas).mul
        ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable huStar_meas))
    rw [memLp_two_iff_integrable_sq hG_ae]
    refine ⟨hG_ae.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have hbd_slice : ∀ s ∈ Set.Ioo ((1 : ℝ) / 2) 1,
        ∫⁻ y : Space3, ‖(G_meas s y i k) ^ 2‖ₑ ≤ ENNReal.ofReal (8 * CU ^ 2 * (max Mv 0) ^ 2) := by
      intro s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have hs_Icc : s ∈ Set.Icc ((1 : ℝ) / 2) 1 := Set.Ioo_subset_Icc_self hs
      have hpt : (fun y : Space3 => ‖(G_meas s y i k) ^ 2‖ₑ) ≤ᵐ[volume]
          fun y => ENNReal.ofReal (8 * CU ^ 2) * ENNReal.ofReal (‖z s y‖ ^ 2) := by
        filter_upwards [hz_ae s hs_Icc] with y hy
        rw [Real.enorm_eq_ofReal (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hu_bd : ‖uStar c s y‖ ≤ CU * (Real.sqrt s)⁻¹ := by
          unfold uStar; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hss.le)]
          have h1 := hU_bd ((Real.sqrt s)⁻¹ • y)
          have hden : (1 : ℝ) ≤ 1 + ‖(Real.sqrt s)⁻¹ • y‖ := by linarith [norm_nonneg ((Real.sqrt s)⁻¹ • y)]
          calc (Real.sqrt s)⁻¹ * ‖c.U ((Real.sqrt s)⁻¹ • y)‖
              ≤ (Real.sqrt s)⁻¹ * (CU / (1 + ‖(Real.sqrt s)⁻¹ • y‖)) := by gcongr
            _ ≤ (Real.sqrt s)⁻¹ * (CU / 1) := by gcongr
            _ = CU * (Real.sqrt s)⁻¹ := by ring
        have hu_sq : ‖uStar c s y‖ ^ 2 ≤ 2 * CU ^ 2 := by
          have h1 : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs_pos.le]
          have h2 : s⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hs_pos]; linarith [hs.1]
          calc ‖uStar c s y‖ ^ 2 ≤ (CU * (Real.sqrt s)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_bd 2
            _ = CU ^ 2 * s⁻¹ := by rw [mul_pow, h1]
            _ ≤ CU ^ 2 * 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            _ = 2 * CU ^ 2 := by ring
        have hG_le : (G_meas s y i k) ^ 2 ≤ 4 * ‖uStar c s y‖ ^ 2 * ‖z s y‖ ^ 2 := by
          unfold G_meas linearDriftTensor outerProd
          rw [hy]
          have h1 : (uStar c s y i * z s y k + z s y i * uStar c s y k) ^ 2 ≤
              2 * ((uStar c s y i) ^ 2 * (z s y k) ^ 2 + (z s y i) ^ 2 * (uStar c s y k) ^ 2) := by
            nlinarith [sq_nonneg (uStar c s y i * z s y k - z s y i * uStar c s y k)]
          have hui : (uStar c s y i) ^ 2 ≤ ‖uStar c s y‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (uStar c s y) i) 2
          have huk : (uStar c s y k) ^ 2 ≤ ‖uStar c s y‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (uStar c s y) k) 2
          have hzi : (z s y i) ^ 2 ≤ ‖z s y‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (z s y) i) 2
          have hzk : (z s y k) ^ 2 ≤ ‖z s y‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (z s y) k) 2
          nlinarith [mul_le_mul hui hzk (sq_nonneg _) (sq_nonneg _), mul_le_mul hzi huk (sq_nonneg _) (sq_nonneg _)]
        nlinarith [sq_nonneg ‖z s y‖]
      have hint_z := (memLp_two_iff_integrable_sq_norm (hz_mem_all s hs_Icc).aestronglyMeasurable).mp (hz_mem_all s hs_Icc)
      have hz_norm_le : ∫ y : Space3, ‖z s y‖ ^ 2 ≤ (max Mv 0) ^ 2 := by
        have hfn : ∀ y : Space3, ‖z s y‖ ^ 2 = s⁻¹ * ‖(embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 ((Real.sqrt s)⁻¹ • y)‖ ^ 2 := by
          intro y; dsimp [z]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hss.le), mul_pow, inv_pow, Real.sq_sqrt hs_pos.le]
        simp_rw [hfn, integral_const_mul,
          space3_smul_integral_eq'' (Real.sqrt s)⁻¹ (inv_pos.mpr hss)
            (fun w => ‖(embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 w‖ ^ 2),
          smul_eq_mul, Real.inv_rpow hss.le, Real.rpow_neg hss.le, inv_inv]
        have hsq_emb : ∫ w : Space3, ‖(embed (NormedSpace.exp ((Real.log (2 * s)) • L) v)).1 w‖ ^ 2 =
            ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2 := by
          rw [← embed.norm_map _]; change _ = ‖(embed _).1‖ ^ 2
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
        rw [hsq_emb]
        have hpow : s⁻¹ * (Real.sqrt s) ^ (3 : ℝ) = Real.sqrt s := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le, ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]
          congr 1; ring
        have hss_le1 : Real.sqrt s ≤ 1 := by
          calc Real.sqrt s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs.2.le
            _ = 1 := Real.sqrt_one
        have hnv : ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ≤ max Mv 0 :=
          le_trans (hMv s hs_Icc) (le_max_left _ _)
        calc s⁻¹ * ((Real.sqrt s) ^ (3 : ℝ) * ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2)
            = Real.sqrt s * ‖NormedSpace.exp ((Real.log (2 * s)) • L) v‖ ^ 2 := by rw [← mul_assoc, hpow]
          _ ≤ 1 * (max Mv 0) ^ 2 := mul_le_mul hss_le1 (pow_le_pow_left₀ (norm_nonneg _) hnv 2) (sq_nonneg _) zero_le_one
          _ = (max Mv 0) ^ 2 := one_mul _
      calc ∫⁻ y : Space3, ‖(G_meas s y i k) ^ 2‖ₑ
          ≤ ∫⁻ y : Space3, ENNReal.ofReal (8 * CU ^ 2) * ENNReal.ofReal (‖z s y‖ ^ 2) := lintegral_mono_ae hpt
        _ = ENNReal.ofReal (8 * CU ^ 2) * ∫⁻ y : Space3, ENNReal.ofReal (‖z s y‖ ^ 2) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (8 * CU ^ 2) * ENNReal.ofReal (∫ y : Space3, ‖z s y‖ ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_z (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
        _ ≤ ENNReal.ofReal (8 * CU ^ 2) * ENNReal.ofReal ((max Mv 0) ^ 2) := by gcongr
        _ = ENNReal.ofReal (8 * CU ^ 2 * (max Mv 0) ^ 2) := by rw [← ENNReal.ofReal_mul (by positivity)]
    have hmeas_n : AEMeasurable (fun tx : ℝ × Space3 => ‖(G_meas tx.1 tx.2 i k) ^ 2‖ₑ) μ_st :=
      (hG_ae.pow 2).enorm
    calc ∫⁻ tx, ‖(G_meas tx.1 tx.2 i k) ^ 2‖ₑ ∂μ_st
        = ∫⁻ s in Set.Ioo ((1 : ℝ) / 2) 1, ∫⁻ y : Space3, ‖(G_meas s y i k) ^ 2‖ₑ := lintegral_prod _ hmeas_n
      _ ≤ ∫⁻ _ in Set.Ioo ((1 : ℝ) / 2) 1, ENNReal.ofReal (8 * CU ^ 2 * (max Mv 0) ^ 2) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hbd_slice)
      _ = ENNReal.ofReal (8 * CU ^ 2 * (max Mv 0) ^ 2) * volume (Set.Ioo ((1 : ℝ) / 2) 1) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  let z_init : EnergySpace := ⟨(hz_mem_all ((1 : ℝ) / 2) ⟨le_rfl, by norm_num⟩).toLp (z ((1 : ℝ) / 2)), by
    intro φ hφ
    have hae : (fun y : Space3 => inner ℝ (((hz_mem_all ((1 : ℝ) / 2) ⟨le_rfl, by norm_num⟩).toLp _) y) (gradScalar φ y)) =ᵐ[volume]
        fun y => inner ℝ (z ((1 : ℝ) / 2) y) (gradScalar φ y) := by
      filter_upwards [(hz_mem_all ((1 : ℝ) / 2) ⟨le_rfl, by norm_num⟩).coeFn_toLp] with y hy; rw [hy]
    rw [integral_congr_ae hae]; exact hz_div ((1 : ℝ) / 2) ⟨le_rfl, by norm_num⟩ φ hφ⟩
  have hlin_meas : SatisfiesForcedHeatEq ((1 : ℝ) / 2) 1 G_meas z := by
    refine ⟨hz_pde.1, hz_pde.2.1, fun η hη1 hη2 hη3 hη4 => ?_⟩
    have hinner : ∀ s ∈ Set.Ioo ((1 : ℝ) / 2) 1,
        ∫ y : Space3, (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3, G_meas s y i k * partialDerivScalar k (fun x => η (s, x) i) y) =
        ∫ y : Space3, (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z s y i k * partialDerivScalar k (fun x => η (s, x) i) y) := by
      intro s hs; refine integral_congr_ae ?_
      filter_upwards [hz_ae s (Set.Ioo_subset_Icc_self hs)] with y hy
      simp [G_meas, linearDriftTensor, outerProd, hy]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner]
    exact hz_pde.2.2 η hη1 hη2 hη3 hη4
  have hinit_match : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc ((1 : ℝ) / 2) 1) ∧
      ∫ y : Space3, inner ℝ (z ((1 : ℝ) / 2) y) (η y) = ∫ y : Space3, inner ℝ (z_init.1 y) (η y) := by
    intro η hη
    refine ⟨hz_pair_cont η hη, ?_⟩
    refine integral_congr_ae ?_
    filter_upwards [(hz_mem_all ((1 : ℝ) / 2) ⟨le_rfl, by norm_num⟩).coeFn_toLp] with y hy; rw [hy]
  rcases hf.forced_heat_liouville ((1 : ℝ) / 2) 1 ((1 : ℝ) / 2) C_poly G_meas z z_init
      (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by dsimp [C_poly]; positivity)
      hG_memLp hlin_meas hpoly_v hinit_match with
    ⟨zH, gradZ, _, _, hzH_ae, hgradZ_mem, hgradZ_weak, _⟩
  refine ⟨gradZ, ?_⟩
  have hgrad_slice : ∀ i : Fin 3,
      ∀ᵐ s ∂(volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)),
        MemLp (fun x : Space3 => gradZ s x i) 2 (volume : Measure Space3) := by
    intro i
    have hsq : Integrable (fun tx : ℝ × Space3 => ‖gradZ tx.1 tx.2 i‖ ^ 2) μ_st :=
      (memLp_two_iff_integrable_sq_norm (hgradZ_mem i).aestronglyMeasurable).mp (hgradZ_mem i)
    rcases (hgradZ_mem i).aestronglyMeasurable with ⟨g_sm, hg_sm, hge⟩
    have hprod_meas : ∀ᵐ s ∂(volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)),
        AEStronglyMeasurable (fun x : Space3 => gradZ s x i) (volume : Measure Space3) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hge] with s hs_ae
      exact ⟨fun x => g_sm (s, x), hg_sm.comp_measurable measurable_prodMk_left, hs_ae⟩
    filter_upwards [hsq.prod_right_ae, hprod_meas] with s hs_int hs_meas
    exact (memLp_two_iff_integrable_sq_norm hs_meas).mpr hs_int
  have hall_i : ∀ᵐ s ∂(volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)),
      ∀ i : Fin 3, MemLp (fun x : Space3 => gradZ s x i) 2 (volume : Measure Space3) :=
    ae_all_iff.mpr hgrad_slice
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hall_i, hgradZ_weak] with s hs hmi hwk
  refine ⟨hmi, fun i η hη => ?_⟩
  rw [hwk i η hη]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hzH_ae s (Set.Ioo_subset_Icc_self hs)] with y hy; rw [hy]

private lemma build_F_in_H1
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    (T : ℝ → EnergySpace →L[ℝ] EnergySpace)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (embed : F →ₗᵢ[ℝ] EnergySpace)
    (L : F →L[ℝ] F)
    (hT_F : ∀ (τ : ℝ), 0 ≤ τ → ∀ (f : F), T τ (embed f) = embed (NormedSpace.exp (τ • L) f))
    (hT_solves : ∀ (u : EnergySpace) (S : ℝ), 1 < S →
      SatisfiesLinearizedEq c 1 S
        (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x))) :
    ∃ C_H1 : ℝ, 0 < C_H1 ∧
      ∀ f : F, ∃ gradF : Space3 → Fin 3 → Space3,
        (∀ i : Fin 3, MemLp (fun x : Space3 => gradF x i) 2 (volume : Measure Space3)) ∧
        (∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ x : Space3, inner ℝ (gradF x i) (η x) =
            -(∫ x : Space3, inner ℝ ((embed f).1 x) (partialDerivVec i η x))) ∧
        (∫ x : Space3, ∑ i : Fin 3, ‖gradF x i‖ ^ 2) ≤ C_H1 * ‖f‖ ^ 2 := by
  classical
  let n : ℕ := Module.finrank ℝ F
  let b : Module.Basis (Fin n) ℝ F := Module.finBasis ℝ F
  -- Step 2: Pick a common good time `s0 ∈ (1/2, 1)` for all `n` basis vectors `b l`.
  choose gradZ_b hgradZ_b using fun l : Fin n =>
    build_F_in_H1_slice c hf T F embed L hT_F hT_solves (b l)
  have hgood_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)),
      s ∈ Set.Ioo ((1 : ℝ) / 2) 1 ∧
      ∀ l : Fin n,
        (∀ i : Fin 3, MemLp (fun x : Space3 => gradZ_b l s x i) 2 (volume : Measure Space3)) ∧
        (∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ x : Space3, inner ℝ (gradZ_b l s x i) (η x) =
            -(∫ x : Space3, inner ℝ
              ((Real.sqrt s)⁻¹ • (embed (NormedSpace.exp ((Real.log (2 * s)) • L) (b l))).1 ((Real.sqrt s)⁻¹ • x))
              (partialDerivVec i η x))) :=
    (ae_restrict_mem measurableSet_Ioo).and (ae_all_iff.mpr hgradZ_b)
  have hne_vol : (volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)) ≠ 0 := by
    intro h0
    have h1 : (volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h1
    norm_num at h1
  have : NeZero (volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)) := ⟨hne_vol⟩
  rcases hgood_ae.exists with ⟨s0, hs0, hs0_good⟩
  have hs0_pos : 0 < s0 := by linarith [hs0.1]
  have hss0 : 0 < Real.sqrt s0 := Real.sqrt_pos.mpr hs0_pos
  -- Step 3: Rescale `gradZ_b l s0` back to `g_b l y i = s0 • gradZ_b l s0 (√s0 • y) i`.
  let M_op : F →L[ℝ] F := NormedSpace.exp ((Real.log (2 * s0)) • L)
  let M_inv : F →L[ℝ] F := NormedSpace.exp ((-(Real.log (2 * s0))) • L)
  have hM_right : ∀ f : F, M_op (M_inv f) = f := by
    intro f
    have hcomm : Commute ((Real.log (2 * s0)) • L) ((-(Real.log (2 * s0))) • L) :=
      ((Commute.refl L).smul_left _).smul_right _
    have hmul := (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ (F →L[ℝ] F)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (F →L[ℝ] F)).symm ▸ edist_lt_top _ _)).symm
    have h0 : (Real.log (2 * s0)) • L + (-(Real.log (2 * s0))) • L = 0 := by
      rw [← add_smul, add_neg_cancel, zero_smul]
    rw [h0, NormedSpace.exp_zero] at hmul
    simpa [M_op, M_inv, ContinuousLinearMap.mul_def] using congrArg (fun T : F →L[ℝ] F => T f) hmul
  let g_b : Fin n → Space3 → Fin 3 → Space3 := fun l y i => s0 • gradZ_b l s0 (Real.sqrt s0 • y) i
  have hg_mem : ∀ (l : Fin n) (i : Fin 3), MemLp (fun y : Space3 => g_b l y i) 2 (volume : Measure Space3) :=
    fun l i => (scale_memLp2'' hss0 ((hs0_good l).1 i)).const_smul s0
  have hg_weak : ∀ (l : Fin n) (i : Fin 3) (η : Space3 → Space3), IsSmoothCompactVec η →
      ∫ y : Space3, inner ℝ (g_b l y i) (η y) =
        -(∫ y : Space3, inner ℝ ((embed (M_op (b l))).1 y) (partialDerivVec i η y)) := by
    intro l i η hη
    let eta2 : Space3 → Space3 := fun x => η ((Real.sqrt s0)⁻¹ • x)
    have heta2 : IsSmoothCompactVec eta2 := by
      let hhomeo : Homeomorph Space3 Space3 :=
        Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_pos.mpr hss0).ne').unit
      refine ⟨hη.1.comp ((Real.sqrt s0)⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff, ?_⟩
      have heq : eta2 = η ∘ hhomeo := by ext x; simp [eta2, hhomeo]
      rw [heq]; exact hη.2.comp_homeomorph hhomeo
    have hwk := (hs0_good l).2 i eta2 heta2
    have hpart_eta2 : ∀ x : Space3, partialDerivVec i eta2 x = (Real.sqrt s0)⁻¹ • partialDerivVec i η ((Real.sqrt s0)⁻¹ • x) := by
      intro x; unfold partialDerivVec
      have hd1 := hη.1.differentiable (by simp) ((Real.sqrt s0)⁻¹ • x)
      have hd2 := ((Real.sqrt s0)⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt (x := x)
      have hcomp := (hd1.hasFDerivAt.comp x hd2).fderiv
      change fderiv ℝ (η ∘ fun w => (Real.sqrt s0)⁻¹ • w) x (basis3 i) = _
      rw [hcomp]; simp
    have hLHS : ∫ x : Space3, inner ℝ (gradZ_b l s0 x i) (eta2 x) =
        Real.sqrt s0 * ∫ y : Space3, inner ℝ (g_b l y i) (η y) := by
      have hchg := space3_smul_integral_eq'' (Real.sqrt s0) hss0 (fun x => inner ℝ (gradZ_b l s0 x i) (eta2 x))
      have hsimp : (fun y : Space3 => inner ℝ (gradZ_b l s0 (Real.sqrt s0 • y) i) (eta2 (Real.sqrt s0 • y))) =
          fun y => s0⁻¹ * inner ℝ (g_b l y i) (η y) := by
        ext y; dsimp [eta2, g_b]
        rw [smul_smul, inv_mul_cancel₀ hss0.ne', one_smul, real_inner_smul_left, inv_mul_cancel_left₀ hs0_pos.ne']
      rw [hsimp, integral_const_mul, smul_eq_mul] at hchg
      have hpow : s0 * (Real.sqrt s0) ^ (-(3 : ℝ)) = (Real.sqrt s0)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs0_pos.le, ← Real.rpow_neg hs0_pos.le]
        conv_lhs => arg 1; rw [← Real.rpow_one s0]
        rw [← Real.rpow_add hs0_pos]; congr 1; ring
      have hmul := congrArg (fun r => s0 * r) hchg
      rw [← mul_assoc, mul_inv_cancel₀ hs0_pos.ne', one_mul, ← mul_assoc, hpow] at hmul
      rw [hmul, mul_inv_cancel_left₀ hss0.ne']
    have hRHS : ∫ x : Space3, inner ℝ
          ((Real.sqrt s0)⁻¹ • (embed (M_op (b l))).1 ((Real.sqrt s0)⁻¹ • x)) (partialDerivVec i eta2 x) =
        Real.sqrt s0 * ∫ y : Space3, inner ℝ ((embed (M_op (b l))).1 y) (partialDerivVec i η y) := by
      simp_rw [hpart_eta2, real_inner_smul_left, real_inner_smul_right]
      have hfn : ∀ x : Space3, (Real.sqrt s0)⁻¹ * ((Real.sqrt s0)⁻¹ *
          inner ℝ ((embed (M_op (b l))).1 ((Real.sqrt s0)⁻¹ • x)) (partialDerivVec i η ((Real.sqrt s0)⁻¹ • x))) =
          s0⁻¹ * inner ℝ ((embed (M_op (b l))).1 ((Real.sqrt s0)⁻¹ • x)) (partialDerivVec i η ((Real.sqrt s0)⁻¹ • x)) := by
        intro x; rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs0_pos.le]
      simp_rw [hfn, integral_const_mul,
        space3_smul_integral_eq'' (Real.sqrt s0)⁻¹ (inv_pos.mpr hss0)
          (fun y => inner ℝ ((embed (M_op (b l))).1 y) (partialDerivVec i η y)),
        smul_eq_mul, Real.inv_rpow hss0.le, Real.rpow_neg hss0.le, inv_inv]
      have hpow : s0⁻¹ * (Real.sqrt s0) ^ (3 : ℝ) = Real.sqrt s0 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs0_pos.le, ← Real.rpow_neg_one s0, ← Real.rpow_add hs0_pos]
        congr 1; ring
      rw [← mul_assoc, hpow]
    rw [hLHS, hRHS] at hwk
    exact mul_left_cancel₀ hss0.ne' (by linarith)
  -- Step 4: Express arbitrary `f : F` via coordinates `α l f = b.coord l (M_inv f)`.
  let α : Fin n → F →L[ℝ] ℝ := fun l =>
    (LinearMap.toContinuousLinearMap (b.coord l)).comp M_inv
  have hrep : ∀ f : F, f = ∑ l : Fin n, (α l f) • M_op (b l) := by
    intro f
    have h1 := (b.sum_repr (M_inv f)).symm
    have h2 := congrArg M_op h1
    rw [hM_right f, map_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_smul]; rfl
  let E_b : Fin n → ℝ := fun l => ∫ x : Space3, ∑ i : Fin 3, ‖g_b l x i‖ ^ 2
  have hEb_nn : ∀ l : Fin n, 0 ≤ E_b l := fun l =>
    integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  let C_H1 : ℝ := (n : ℝ) * (∑ l : Fin n, ‖α l‖ ^ 2 * E_b l) + 1
  have hC_H1_pos : 0 < C_H1 := by
    have h1 : 0 ≤ ∑ l : Fin n, ‖α l‖ ^ 2 * E_b l :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (hEb_nn l)
    dsimp [C_H1]; positivity
  refine ⟨C_H1, hC_H1_pos, fun f => ?_⟩
  let gradF : Space3 → Fin 3 → Space3 := fun x i => ∑ l : Fin n, (α l f) • g_b l x i
  have hmemF : ∀ i : Fin 3, MemLp (fun x : Space3 => gradF x i) 2 (volume : Measure Space3) := fun i =>
    memLp_finsetSum _ fun l _ => (hg_mem l i).const_smul (α l f)
  refine ⟨gradF, hmemF, ?_, ?_⟩
  · intro i η hη
    have hint_g : ∀ l : Fin n, Integrable (fun x : Space3 => (α l f) * inner ℝ (g_b l x i) (η x)) := by
      intro l
      have hηm : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
      have h1 : Integrable (fun x : Space3 => inner ℝ (g_b l x i) (η x)) := by
        refine (L2.integrable_inner ((hg_mem l i).toLp _) (hηm.toLp η)).congr ?_
        filter_upwards [(hg_mem l i).coeFn_toLp, hηm.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
      exact h1.const_mul (α l f)
    have hLHS : ∫ x : Space3, inner ℝ (gradF x i) (η x) =
        ∑ l : Fin n, (α l f) * ∫ x : Space3, inner ℝ (g_b l x i) (η x) := by
      have hfn : ∀ x : Space3, inner ℝ (gradF x i) (η x) = ∑ l : Fin n, (α l f) * inner ℝ (g_b l x i) (η x) := by
        intro x; dsimp [gradF]; rw [sum_inner]
        refine Finset.sum_congr rfl fun l _ => real_inner_smul_left _ _ _
      simp_rw [hfn, integral_finsetSum _ fun l _ => hint_g l, integral_const_mul]
    have hRHS : ∫ x : Space3, inner ℝ ((embed f).1 x) (partialDerivVec i η x) =
        ∑ l : Fin n, (α l f) * ∫ x : Space3, inner ℝ ((embed (M_op (b l))).1 x) (partialDerivVec i η x) := by
      have hcoe : ((embed f).1 : Space3 → Space3) =ᵐ[volume]
          fun x => ∑ l : Fin n, (α l f) • (embed (M_op (b l))).1 x := by
        have hm : (embed f).1 = ∑ l : Fin n, (α l f) • (embed (M_op (b l))).1 := by
          conv_lhs => rw [hrep f]
          simp [map_sum, map_smul]
        rw [hm]
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x _; simp
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add ((α a f) • (embed (M_op (b a))).1) (∑ l ∈ s, (α l f) • (embed (M_op (b l))).1),
            Lp.coeFn_smul (α a f) (embed (M_op (b a))).1, ih] with x hx1 hx2 hx3
          rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, hx3, Finset.sum_cons]
      have hpart_η : IsSmoothCompactVec (partialDerivVec i η) := by
        refine ⟨(ContinuousLinearMap.apply ℝ Space3 (basis3 i)).contDiff.comp (hη.1.fderiv_right (m := ∞) (by simp)),
          HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => ?_⟩
        by_contra hnot
        have heq : η =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact hx (by unfold partialDerivVec; rw [heq.fderiv_eq]; simp)
      have hae : (fun x : Space3 => inner ℝ ((embed f).1 x) (partialDerivVec i η x)) =ᵐ[volume]
          fun x => ∑ l : Fin n, (α l f) * inner ℝ ((embed (M_op (b l))).1 x) (partialDerivVec i η x) := by
        filter_upwards [hcoe] with x hx
        rw [hx, sum_inner]; refine Finset.sum_congr rfl fun l _ => real_inner_smul_left _ _ _
      rw [integral_congr_ae hae, integral_finsetSum _ fun l _ =>
        (integrable_inner_smooth_compact' (embed (M_op (b l))).1 hpart_η).const_mul (α l f)]
      refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    rw [hLHS, hRHS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hg_weak l i η hη]; ring
  · have hpt : ∀ x : Space3, ∑ i : Fin 3, ‖gradF x i‖ ^ 2 ≤
        (n : ℝ) * ∑ l : Fin n, ((α l f) ^ 2 * ∑ i : Fin 3, ‖g_b l x i‖ ^ 2) := by
      intro x
      have hcs : ∀ i : Fin 3, ‖gradF x i‖ ^ 2 ≤ (n : ℝ) * ∑ l : Fin n, (α l f) ^ 2 * ‖g_b l x i‖ ^ 2 := by
        intro i
        have htri : ‖gradF x i‖ ≤ ∑ l : Fin n, |(α l f)| * ‖g_b l x i‖ := by
          calc ‖∑ l : Fin n, (α l f) • g_b l x i‖
              ≤ ∑ l : Fin n, ‖(α l f) • g_b l x i‖ := norm_sum_le _ _
            _ = ∑ l : Fin n, |α l f| * ‖g_b l x i‖ := by
                refine Finset.sum_congr rfl fun l _ => by rw [norm_smul, Real.norm_eq_abs]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsum_sq : (∑ l : Fin n, |α l f| * ‖g_b l x i‖) ^ 2 ≤
            (n : ℝ) * ∑ l : Fin n, (|α l f| * ‖g_b l x i‖) ^ 2 := by
          have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun _ => (1 : ℝ)) (fun l => |α l f| * ‖g_b l x i‖)
          simpa using hcs1
        refine le_trans hsq (le_trans hsum_sq ?_)
        refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun l _ => by rw [mul_pow, sq_abs]))
      calc ∑ i : Fin 3, ‖gradF x i‖ ^ 2
          ≤ ∑ i : Fin 3, ((n : ℝ) * ∑ l : Fin n, (α l f) ^ 2 * ‖g_b l x i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hcs i
        _ = (n : ℝ) * ∑ l : Fin n, ((α l f) ^ 2 * ∑ i : Fin 3, ‖g_b l x i‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
    have hint_L : Integrable (fun x : Space3 => ∑ i : Fin 3, ‖gradF x i‖ ^ 2) volume :=
      integrable_finsetSum _ fun i _ =>
        (memLp_two_iff_integrable_sq_norm (hmemF i).aestronglyMeasurable).mp (hmemF i)
    have hint_R : Integrable (fun x : Space3 =>
        (n : ℝ) * ∑ l : Fin n, ((α l f) ^ 2 * ∑ i : Fin 3, ‖g_b l x i‖ ^ 2)) volume :=
      (integrable_finsetSum _ fun l _ =>
        (integrable_finsetSum _ fun i _ =>
          (memLp_two_iff_integrable_sq_norm (hg_mem l i).aestronglyMeasurable).mp (hg_mem l i)).const_mul _).const_mul _
    calc ∫ x : Space3, ∑ i : Fin 3, ‖gradF x i‖ ^ 2
        ≤ ∫ x : Space3, (n : ℝ) * ∑ l : Fin n, ((α l f) ^ 2 * ∑ i : Fin 3, ‖g_b l x i‖ ^ 2) :=
          integral_mono hint_L hint_R hpt
      _ = (n : ℝ) * ∑ l : Fin n, ((α l f) ^ 2 * E_b l) := by
          rw [integral_const_mul, integral_finsetSum _ fun l _ =>
            (integrable_finsetSum _ fun i _ =>
              (memLp_two_iff_integrable_sq_norm (hg_mem l i).aestronglyMeasurable).mp (hg_mem l i)).const_mul _]
          congr 1; refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      _ ≤ (n : ℝ) * ∑ l : Fin n, (‖α l‖ ^ 2 * ‖f‖ ^ 2 * E_b l) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (Nat.cast_nonneg n)
          have hle : (α l f) ^ 2 ≤ ‖α l‖ ^ 2 * ‖f‖ ^ 2 := by
            have := ContinuousLinearMap.le_opNorm (α l) f
            simpa [Real.norm_eq_abs, sq_abs, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) this 2
          exact mul_le_mul_of_nonneg_right hle (hEb_nn l)
      _ = ((n : ℝ) * ∑ l : Fin n, ‖α l‖ ^ 2 * E_b l) * ‖f‖ ^ 2 := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun l _ => by ring
      _ ≤ C_H1 * ‖f‖ ^ 2 := by
          dsimp [C_H1]; nlinarith [sq_nonneg ‖f‖]

/-- Complete proof of `sec3_spectral_split_and_lyapunov` from `HeatAndFredholmFacts`
+ `Section3Lyapunov`. -/
theorem sec3_spectral_split_and_lyapunov_proof
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts) :
    ∃ (a : ℝ) (_ha1 : c.lam < a) (_ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a),
      let d := (1 : ℝ) / 2 + 2 * a
      (0 < d ∧ d < 1 ∧ 0 < 1 - 4 * a ∧ (1 : ℝ) / 2 < (3 : ℝ) / 2 - d) ∧
      (∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
        ∀ f : sp.F, c1 * ‖f‖ ≤ sp.lyapNorm f ∧ sp.lyapNorm f ≤ c2 * ‖f‖) ∧
      (∀ f : sp.F, 2 * sp.lyapInner f (sp.A f) = ‖f‖ ^ 2) ∧
      (∀ τ : ℝ, 0 ≤ τ → ∀ f : sp.F,
        sp.lyapNorm (NormedSpace.exp ((-τ) • sp.A) f) ≤ sp.lyapNorm f) ∧
      (∀ s : ℝ, 0 < s →
        ∑' k : ℕ, ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2) =
          s ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1))) := by
  rcases hf.heat_drift_kernel c.U c.U_smooth c.U_pointwise_bound with
    ⟨T0, K, C_K, hCK, hT0_0, hT0_add, hT0_cont, hT0_norm, hK_comp, hK_cont, hK_compat, hK_norm, hVol_solves⟩
  rcases hf.volterra_compact_semigroup T0 K C_K hCK hT0_0 hT0_add hT0_cont hT0_norm hK_comp hK_cont hK_compat hK_norm with
    ⟨T, hT0, hT_add, hT_cont, hT_vol, hT_comp⟩
  rcases hf.analytic_fredholm_riesz T (T0 1) hT0 hT_add hT_cont (by simpa using hT0_norm 1 zero_le_one) hT_comp with
    ⟨specRadii, hcnt, hspec⟩
  rcases exists_spectral_gap_exponent c specRadii hcnt with ⟨a, ha1, ha2, ha_notin⟩
  have ha_gt : -(1 : ℝ) / 4 < a := by linarith [c.lam_bounds.1]
  rcases hspec a ha_gt ha_notin with
    ⟨F, hF_norm, hF_inner, hF_fin, embed, Q, L, C_slow, delta0, C_exp, gamma_exp,
      hCs, hd0, hCe, hge, hQ_idem, hQ_comm, hslow, hT_F, hexp⟩
  have hT_solves : ∀ (u : EnergySpace) (S : ℝ), 1 < S →
      SatisfiesLinearizedEq c 1 S
        (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x)) :=
    fun u S hS => hVol_solves T hT_cont hT_vol u S hS
  have hL_script := build_L_eq_scriptL c T F embed L hT_F hT_solves
  rcases build_F_in_H1 c hf T F embed L hT_F hT_solves with ⟨C_H1, hCH1_pos, hF_H1⟩
  let sp : SpectralSplitAt c a :=
    { T := T
      T_zero := hT0
      T_add := hT_add
      T_strong_cont := hT_cont
      T_solves_linearized := hT_solves
      F := F
      F_normed := hF_norm
      F_inner := hF_inner
      F_finiteDim := hF_fin
      embed := embed
      Q := Q
      Q_idem_on_F := hQ_idem
      Q_comm_T := hQ_comm
      C_slow := C_slow
      C_slow_pos := hCs
      delta0 := delta0
      delta0_pos := hd0
      slow_decay := hslow
      L := L
      T_on_F := hT_F
      L_eq_scriptL := hL_script
      C_exp := C_exp
      C_exp_pos := hCe
      gamma_exp := gamma_exp
      gamma_exp_pos := hge
      exp_decay := hexp
      proj := buildCompactTestProjection hf F embed
      C_H1 := C_H1
      C_H1_pos := hCH1_pos
      F_in_H1 := hF_H1 }
  exact ⟨a, ha1, ha2, sp, lyapunov_and_dyadic_bundle c a ha1 ha2 sp⟩

end NavierStokesPrevalence
