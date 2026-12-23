-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 3: Complete Proof of `lemma_3_1` -/

private lemma space3_smul_integral_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 < a) (f : Space3 → E) :
    ∫ x : Space3, f (a • x) = a ^ (-(3 : ℝ)) • ∫ y : Space3, f y := by
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space3)) f a (hR := ha.le)
  rw [finrank_euclideanSpace_fin] at h1
  have habs : (a ^ 3)⁻¹ = a ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_neg ha.le]; norm_num
  rw [habs] at h1
  exact h1

private lemma scale_memLp2' {f : Space3 → Space3} {a : ℝ} (ha : 0 < a) (hf : MemLp f 2 volume) :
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

private lemma rescaleH_memLp (a r : ℝ) (hr : 0 < r) (u : EnergySpace) :
    MemLp (fun y : Space3 => r ^ (a - (1 / 2 : ℝ)) • (u.1 : Space3 → Space3) ((Real.sqrt r)⁻¹ • y))
      2 (volume : Measure Space3) :=
  (scale_memLp2' (inv_pos.mpr (Real.sqrt_pos.mpr hr)) (Lp.memLp u.1)).const_smul (r ^ (a - (1 / 2 : ℝ)))

/-- Parabolic rescaling of an element `u ∈ H` at scale `r > 0`:
`(rescaleH a r u)(y) = r^{a - 1/2} u(y / √r)` lies in `H`. -/
private noncomputable def rescaleH (a r : ℝ) (hr : 0 < r) (u : EnergySpace) : EnergySpace := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hmem := rescaleH_memLp a r hr u
  refine ⟨hmem.toLp _, ?_⟩
  intro φ hφ
  have hae := hmem.coeFn_toLp
  have h1 : (fun y : Space3 => inner ℝ ((hmem.toLp _) y) (gradScalar φ y)) =ᵐ[volume]
      fun y => r ^ (a - (1 / 2 : ℝ)) * inner ℝ ((u.1 : Space3 → Space3) ((Real.sqrt r)⁻¹ • y)) (gradScalar φ y) := by
    filter_upwards [hae] with y hy
    rw [hy, real_inner_smul_left]
  rw [integral_congr_ae h1, integral_const_mul]
  let ψ : Space3 → ℝ := fun z => φ (Real.sqrt r • z)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    hφ.1.comp ((Real.sqrt r • ContinuousLinearMap.id ℝ Space3).contDiff)
  have hψ_supp : HasCompactSupport ψ := by
    let hhomeo : Homeomorph Space3 Space3 :=
      Homeomorph.smul (isUnit_iff_ne_zero.mpr hsr.ne').unit
    have heq : ψ = φ ∘ hhomeo := by
      ext z; simp [ψ, hhomeo]
    rw [heq]
    exact hφ.2.comp_homeomorph hhomeo
  have hgrad_scale : ∀ z : Space3, gradScalar φ (Real.sqrt r • z) = (Real.sqrt r)⁻¹ • gradScalar ψ z := by
    intro z
    ext i
    have hfd : fderiv ℝ ψ z = Real.sqrt r • fderiv ℝ φ (Real.sqrt r • z) := by
      have hd1 : DifferentiableAt ℝ φ (Real.sqrt r • z) := hφ.1.differentiable (by simp) _
      have hd2 : HasFDerivAt (fun w : Space3 => Real.sqrt r • w)
          (Real.sqrt r • ContinuousLinearMap.id ℝ Space3) z :=
        (Real.sqrt r • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
      have hcomp := (hd1.hasFDerivAt.comp z hd2).fderiv
      change fderiv ℝ (φ ∘ fun w : Space3 => Real.sqrt r • w) z = _
      rw [hcomp]
      apply ContinuousLinearMap.ext
      intro v
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul]
    change fderiv ℝ φ (Real.sqrt r • z) (basis3 i) = (Real.sqrt r)⁻¹ * fderiv ℝ ψ z (basis3 i)
    rw [hfd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hsr.ne']
  have hchg : ∫ y : Space3, inner ℝ ((u.1 : Space3 → Space3) ((Real.sqrt r)⁻¹ • y)) (gradScalar φ y) =
      (Real.sqrt r) ^ (3 : ℝ) *
        ∫ z : Space3, inner ℝ ((u.1 : Space3 → Space3) z) (gradScalar φ (Real.sqrt r • z)) := by
    have hfun : (fun y : Space3 => inner ℝ ((u.1 : Space3 → Space3) ((Real.sqrt r)⁻¹ • y)) (gradScalar φ y)) =
        fun y => inner ℝ ((u.1 : Space3 → Space3) ((Real.sqrt r)⁻¹ • y))
          (gradScalar φ (Real.sqrt r • ((Real.sqrt r)⁻¹ • y))) := by
      ext y; rw [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul]
    rw [hfun, space3_smul_integral_eq' (Real.sqrt r)⁻¹ (inv_pos.mpr hsr)
      (fun z => inner ℝ ((u.1 : Space3 → Space3) z) (gradScalar φ (Real.sqrt r • z))),
      smul_eq_mul, Real.inv_rpow hsr.le, Real.rpow_neg hsr.le, inv_inv]
  rw [hchg]
  simp_rw [hgrad_scale, real_inner_smul_right, integral_const_mul, u.2 ψ ⟨hψ_smooth, hψ_supp⟩]
  ring

private lemma rescaleH_ae (a r : ℝ) (hr : 0 < r) (u : EnergySpace) :
    ((rescaleH a r hr u).1 : Space3 → Space3) =ᵐ[volume]
      fun y => r ^ (a - (1 / 2 : ℝ)) • (u.1 : Space3 → Space3) ((Real.sqrt r)⁻¹ • y) :=
  (rescaleH_memLp a r hr u).coeFn_toLp

private lemma energySpace_norm_sq_eq (u : EnergySpace) :
    ‖u‖ ^ 2 = ∫ y : Space3, ‖(u.1 : Space3 → Space3) y‖ ^ 2 := by
  change ‖u.1‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma norm_sq_similarity_eq {u v : EnergySpace} {s : ℝ} (hs : 0 < s)
    (hae : (u.1 : Space3 → Space3) =ᵐ[volume] fun y => Real.sqrt s • (v.1 : Space3 → Space3) (Real.sqrt s • y)) :
    ‖u‖ ^ 2 = s ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ 2 := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [energySpace_norm_sq_eq u, energySpace_norm_sq_eq v]
  have hsq : (fun y : Space3 => ‖(u.1 : Space3 → Space3) y‖ ^ 2) =ᵐ[volume]
      fun y => s * ‖(v.1 : Space3 → Space3) (Real.sqrt s • y)‖ ^ 2 := by
    filter_upwards [hae] with y hy
    rw [hy, norm_smul, Real.norm_of_nonneg hss.le, mul_pow, Real.sq_sqrt hs.le]
  rw [integral_congr_ae hsq, integral_const_mul,
    space3_smul_integral_eq' (Real.sqrt s) hss (fun y => ‖(v.1 : Space3 → Space3) y‖ ^ 2),
    smul_eq_mul]
  have hpow : s * (Real.sqrt s) ^ (-(3 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    congr 1; ring
  calc s * ((Real.sqrt s) ^ (-(3 : ℝ)) * ∫ y : Space3, ‖(v.1 : Space3 → Space3) y‖ ^ 2)
      = (s * (Real.sqrt s) ^ (-(3 : ℝ))) * ∫ y : Space3, ‖(v.1 : Space3 → Space3) y‖ ^ 2 := by ring
    _ = s ^ (-(1 / 2 : ℝ)) * ∫ y : Space3, ‖(v.1 : Space3 → Space3) y‖ ^ 2 := by rw [hpow]

private lemma tensorNormSq_linearDrift_le (u z : Space3) :
    tensorNormSq (fun i k => outerProd u z i k + outerProd z u i k) ≤ 4 * ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
  unfold tensorNormSq outerProd
  have h1 : ∀ i k : Fin 3, (u i * z k + z i * u k) ^ 2 ≤ 2 * ((u i) ^ 2 * (z k) ^ 2 + (z i) ^ 2 * (u k) ^ 2) := by
    intro i k; nlinarith [sq_nonneg (u i * z k - z i * u k)]
  calc ∑ i : Fin 3, ∑ k : Fin 3, (u i * z k + z i * u k) ^ 2
      ≤ ∑ i : Fin 3, ∑ k : Fin 3, 2 * ((u i) ^ 2 * (z k) ^ 2 + (z i) ^ 2 * (u k) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k
    _ = 2 * ((∑ i : Fin 3, (u i) ^ 2) * (∑ k : Fin 3, (z k) ^ 2) +
          (∑ i : Fin 3, (z i) ^ 2) * (∑ k : Fin 3, (u k) ^ 2)) := by
        simp [Fin.sum_univ_three]; ring
    _ = 4 * ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
        have hu : ∑ i : Fin 3, (u i) ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        have hz : ∑ i : Fin 3, (z i) ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hu, hz]; ring

private lemma uStar_le_inv_sqrt_and_norm (c : CIJPProfileData) {CU : ℝ} (_hCU : 0 < CU)
    (hU_bd : ∀ y : Space3, ‖c.U y‖ ≤ CU / (1 + ‖y‖)) {s : ℝ} (hs : 0 < s) (y : Space3) :
    ‖uStar c s y‖ ≤ CU * (Real.sqrt s)⁻¹ ∧ (y ≠ 0 → ‖uStar c s y‖ ≤ CU * ‖y‖⁻¹) := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  unfold uStar
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hss.le)]
  have h1 := hU_bd ((Real.sqrt s)⁻¹ • y)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hss.le)] at h1
  constructor
  · have hden : (1 : ℝ) ≤ 1 + (Real.sqrt s)⁻¹ * ‖y‖ := by linarith [mul_nonneg (inv_nonneg.mpr hss.le) (norm_nonneg y)]
    calc (Real.sqrt s)⁻¹ * ‖c.U ((Real.sqrt s)⁻¹ • y)‖
        ≤ (Real.sqrt s)⁻¹ * (CU / (1 + (Real.sqrt s)⁻¹ * ‖y‖)) := by gcongr
      _ ≤ (Real.sqrt s)⁻¹ * (CU / 1) := by gcongr
      _ = CU * (Real.sqrt s)⁻¹ := by ring
  · intro hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hpos : 0 < (Real.sqrt s)⁻¹ * ‖y‖ := by positivity
    calc (Real.sqrt s)⁻¹ * ‖c.U ((Real.sqrt s)⁻¹ • y)‖
        ≤ (Real.sqrt s)⁻¹ * (CU / (1 + (Real.sqrt s)⁻¹ * ‖y‖)) := by gcongr
      _ ≤ (Real.sqrt s)⁻¹ * (CU / ((Real.sqrt s)⁻¹ * ‖y‖)) := by gcongr; linarith
      _ = CU * ‖y‖⁻¹ := by field_simp [hss.ne', hny.ne']

private lemma integral_rpow_Ioo_le {σ S d : ℝ} (hσ : 0 ≤ σ) (hσS : σ ≤ S) (hd : 0 < d) :
    IntegrableOn (fun s : ℝ => s ^ (d - 1)) (Set.Ioo σ S) ∧
    ∫ s in Set.Ioo σ S, s ^ (d - 1) ≤ S ^ d / d := by
  have hint_Ioc : IntervalIntegrable (fun s : ℝ => s ^ (d - 1)) volume σ S :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_Ioo : IntegrableOn (fun s : ℝ => s ^ (d - 1)) (Set.Ioo σ S) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hσS).mp hint_Ioc).mono_set Set.Ioo_subset_Ioc_self
  refine ⟨hint_Ioo, ?_⟩
  have heq : ∫ s in Set.Ioo σ S, s ^ (d - 1) = ∫ s in σ..S, s ^ (d - 1) := by
    rw [intervalIntegral.integral_of_le hσS, integral_Ioc_eq_integral_Ioo]
  rw [heq, integral_rpow (Or.inl (by linarith : -1 < d - 1))]
  have hd1 : d - 1 + 1 = d := by ring
  rw [hd1]
  have hσ_nn : 0 ≤ σ ^ d := Real.rpow_nonneg hσ d
  exact div_le_div_of_nonneg_right (by linarith) hd.le

private lemma lintegral_ball_sq_le {f : Space3 → Space3} {R B : ℝ}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hbd : ∫ y in Metric.ball (0 : Space3) R, ‖f y‖ ^ 2 ≤ B) :
    ∫⁻ y in Metric.ball (0 : Space3) R, ENNReal.ofReal (‖f y‖ ^ 2) ≤ ENNReal.ofReal B := by
  have hint : IntegrableOn (fun y : Space3 => ‖f y‖ ^ 2) (Metric.ball (0 : Space3) R) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hbd

/-- Dyadic-annular spatial `L²` bound for the linearized drift tensor `G = u_* ⊗ z + z ⊗ u_*`. -/
private lemma dyadic_drift_spatial_bound
    (c : CIJPProfileData) {a σ S C_grow CU : ℝ} (_ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (hCU : 0 < CU) (hU_bd : ∀ y : Space3, ‖c.U y‖ ≤ CU / (1 + ‖y‖))
    (_hC_grow : 0 ≤ C_grow)
    {z : ℝ → Space3 → Space3}
    (hmem_loc : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
      MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hgrow : HasLinearGrowthBound a σ S C_grow z)
    {s : ℝ} (hs : s ∈ Set.Ioo σ S) (hs_pos : 0 < s) :
    let d := (1 : ℝ) / 2 + 2 * a
    let C_ann := 4 * CU ^ 2 * (1 + (2 : ℝ) ^ (2 * d) / (1 - (2 : ℝ) ^ (4 * a - 1)))
    ∫⁻ y : Space3, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) ≤
      ENNReal.ofReal (C_ann * C_grow ^ 2 * s ^ (d - 1)) := by
  dsimp only
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have h4a_neg : 4 * a - 1 < 0 := by linarith
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (4 * a - 1) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h4a_neg; linarith
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hs_Icc : s ∈ Set.Icc σ S := Set.Ioo_subset_Icc_self hs
  let B0 : Set Space3 := Metric.ball (0 : Space3) (Real.sqrt s)
  let A : ℕ → Set Space3 := fun k =>
    { y : Space3 | (2 : ℝ) ^ k * Real.sqrt s ≤ ‖y‖ ∧ ‖y‖ < (2 : ℝ) ^ (k + 1) * Real.sqrt s }
  have hcov : (Set.univ : Set Space3) ⊆ B0 ∪ ⋃ k : ℕ, A k := by
    intro y _
    by_cases hlt : ‖y‖ < Real.sqrt s
    · exact Or.inl (by simpa [B0, Metric.mem_ball, dist_zero_right] using hlt)
    · push Not at hlt; right
      have hex : ∃ k : ℕ, ‖y‖ < (2 : ℝ) ^ (k + 1) * Real.sqrt s := by
        have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1) * Real.sqrt s) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hss
            ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
        exact (hlim.eventually (Filter.eventually_gt_atTop ‖y‖)).exists
      classical
      cases hk : Nat.find hex with
      | zero =>
        have hk_lt : ‖y‖ < (2 : ℝ) ^ (0 + 1) * Real.sqrt s := by simpa [hk] using Nat.find_spec hex
        exact Set.mem_iUnion.mpr ⟨0, by simpa using hlt, hk_lt⟩
      | succ m =>
        have hk_lt : ‖y‖ < (2 : ℝ) ^ (m + 1 + 1) * Real.sqrt s := by simpa [hk] using Nat.find_spec hex
        have hk_ge : (2 : ℝ) ^ (m + 1) * Real.sqrt s ≤ ‖y‖ :=
          not_lt.mp (Nat.find_min hex (show m < Nat.find hex by rw [hk]; exact Nat.lt_succ_self m))
        exact Set.mem_iUnion.mpr ⟨m + 1, hk_ge, hk_lt⟩
  have hsplit : ∫⁻ y : Space3, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) ≤
      (∫⁻ y in B0, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))) +
      ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) := by
    calc ∫⁻ y : Space3, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))
        = ∫⁻ y in (Set.univ : Set Space3), ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) := by
          rw [Measure.restrict_univ]
      _ ≤ ∫⁻ y in B0 ∪ ⋃ k : ℕ, A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ y in B0, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))) +
          (∫⁻ y in ⋃ k : ℕ, A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))) :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ y in B0, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))) +
          ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) :=
          add_le_add_right (lintegral_iUnion_le _ _) _
  have hB0_le : ∫⁻ y in B0, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) ≤
      ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * s ^ (d - 1)) := by
    have hpt : ∀ y ∈ B0, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) ≤
        ENNReal.ofReal (4 * CU ^ 2 * s⁻¹) * ENNReal.ofReal (‖z s y‖ ^ 2) := by
      intro y _
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : tensorNormSq (linearDriftTensor c z s y) ≤ 4 * ‖uStar c s y‖ ^ 2 * ‖z s y‖ ^ 2 :=
        tensorNormSq_linearDrift_le (uStar c s y) (z s y)
      have h2 := (uStar_le_inv_sqrt_and_norm c hCU hU_bd hs_pos y).1
      have h3 : ‖uStar c s y‖ ^ 2 ≤ CU ^ 2 * s⁻¹ := by
        calc ‖uStar c s y‖ ^ 2 ≤ (CU * (Real.sqrt s)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          _ = CU ^ 2 * ((Real.sqrt s) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
          _ = CU ^ 2 * s⁻¹ := by rw [Real.sq_sqrt hs_pos.le]
      nlinarith [sq_nonneg ‖z s y‖]
    have hgr0 := hgrow s hs_Icc.1 hs_Icc.2 (Real.sqrt s) le_rfl hss
    have halg : (4 * CU ^ 2 * s⁻¹) * (C_grow * (Real.sqrt s) ^ d) ^ 2 =
        4 * CU ^ 2 * C_grow ^ 2 * s ^ (d - 1) := by
      have hpow : s⁻¹ * ((Real.sqrt s) ^ d) ^ 2 = s ^ (d - 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]
        congr 1; ring
      calc (4 * CU ^ 2 * s⁻¹) * (C_grow * (Real.sqrt s) ^ d) ^ 2
          = 4 * CU ^ 2 * C_grow ^ 2 * (s⁻¹ * ((Real.sqrt s) ^ d) ^ 2) := by ring
        _ = 4 * CU ^ 2 * C_grow ^ 2 * s ^ (d - 1) := by rw [hpow]
    calc ∫⁻ y in B0, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))
        ≤ ∫⁻ y in B0, ENNReal.ofReal (4 * CU ^ 2 * s⁻¹) * ENNReal.ofReal (‖z s y‖ ^ 2) :=
          setLIntegral_mono_ae' measurableSet_ball (Filter.Eventually.of_forall hpt)
      _ = ENNReal.ofReal (4 * CU ^ 2 * s⁻¹) * ∫⁻ y in B0, ENNReal.ofReal (‖z s y‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * CU ^ 2 * s⁻¹) * ENNReal.ofReal ((C_grow * (Real.sqrt s) ^ d) ^ 2) := by
          gcongr; exact lintegral_ball_sq_le (hmem_loc s hs_Icc (Real.sqrt s) hss) hgr0
      _ = ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * s ^ (d - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), halg]
  have hAk_le : ∀ k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) ≤
      ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d) *
        ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2)) := by
    intro k
    let Rk : ℝ := (2 : ℝ) ^ k * Real.sqrt s
    let Rk1 : ℝ := (2 : ℝ) ^ (k + 1) * Real.sqrt s
    have hRk_pos : 0 < Rk := by dsimp [Rk]; positivity
    have hRk1_pos : 0 < Rk1 := by dsimp [Rk1]; positivity
    have hRk1_ge : Real.sqrt s ≤ Rk1 := by
      dsimp [Rk1]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hA_meas : MeasurableSet (A k) :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)
    have hA_sub : A k ⊆ Metric.ball (0 : Space3) Rk1 := fun y hy => by
      simpa [Rk1, Metric.mem_ball, dist_zero_right] using hy.2
    have hpt : ∀ y ∈ A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) ≤
        ENNReal.ofReal (4 * CU ^ 2 * (Rk ^ 2)⁻¹) * ENNReal.ofReal (‖z s y‖ ^ 2) := by
      intro y hy
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy0 : y ≠ 0 := by
        intro h0; have hge := hy.1; rw [h0, norm_zero] at hge; linarith
      have h1 : tensorNormSq (linearDriftTensor c z s y) ≤ 4 * ‖uStar c s y‖ ^ 2 * ‖z s y‖ ^ 2 :=
        tensorNormSq_linearDrift_le (uStar c s y) (z s y)
      have h2 := (uStar_le_inv_sqrt_and_norm c hCU hU_bd hs_pos y).2 hy0
      have hinv : ‖y‖⁻¹ ≤ Rk⁻¹ := inv_anti₀ hRk_pos hy.1
      have h3 : ‖uStar c s y‖ ^ 2 ≤ CU ^ 2 * (Rk ^ 2)⁻¹ := by
        have hle : ‖uStar c s y‖ ≤ CU * Rk⁻¹ := le_trans h2 (mul_le_mul_of_nonneg_left hinv hCU.le)
        calc ‖uStar c s y‖ ^ 2 ≤ (CU * Rk⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = CU ^ 2 * (Rk ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
      nlinarith [sq_nonneg ‖z s y‖]
    have hgrk := hgrow s hs_Icc.1 hs_Icc.2 Rk1 hRk1_ge hRk1_pos
    have halg : (4 * CU ^ 2 * (Rk ^ 2)⁻¹) * (C_grow * Rk1 ^ d) ^ 2 =
        4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d) * Rk ^ (2 * d - 2) := by
      have hRk1_eq : Rk1 = 2 * Rk := by dsimp [Rk, Rk1]; rw [pow_succ]; ring
      have hpow1 : Rk1 ^ d = (2 : ℝ) ^ d * Rk ^ d := by
        rw [hRk1_eq, Real.mul_rpow zero_le_two hRk_pos.le]
      have hpow2 : (Rk ^ 2)⁻¹ * (Rk ^ d) ^ 2 = Rk ^ (2 * d - 2) := by
        rw [← Real.rpow_natCast Rk 2, ← Real.rpow_neg hRk_pos.le,
          ← Real.rpow_natCast (Rk ^ d) 2, ← Real.rpow_mul hRk_pos.le, ← Real.rpow_add hRk_pos]
        congr 1; norm_num; ring
      have hpow3 : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; congr 1; norm_num; ring
      rw [hpow1]
      calc (4 * CU ^ 2 * (Rk ^ 2)⁻¹) * (C_grow * ((2 : ℝ) ^ d * Rk ^ d)) ^ 2
          = 4 * CU ^ 2 * C_grow ^ 2 * ((2 : ℝ) ^ d) ^ 2 * ((Rk ^ 2)⁻¹ * (Rk ^ d) ^ 2) := by ring
        _ = 4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d) * Rk ^ (2 * d - 2) := by rw [hpow2, hpow3]
    calc ∫⁻ y in A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))
        ≤ ∫⁻ y in A k, ENNReal.ofReal (4 * CU ^ 2 * (Rk ^ 2)⁻¹) * ENNReal.ofReal (‖z s y‖ ^ 2) :=
          setLIntegral_mono_ae' hA_meas (Filter.Eventually.of_forall hpt)
      _ = ENNReal.ofReal (4 * CU ^ 2 * (Rk ^ 2)⁻¹) * ∫⁻ y in A k, ENNReal.ofReal (‖z s y‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * CU ^ 2 * (Rk ^ 2)⁻¹) * ∫⁻ y in Metric.ball (0 : Space3) Rk1, ENNReal.ofReal (‖z s y‖ ^ 2) := by
          gcongr
      _ ≤ ENNReal.ofReal (4 * CU ^ 2 * (Rk ^ 2)⁻¹) * ENNReal.ofReal ((C_grow * Rk1 ^ d) ^ 2) := by
          gcongr; exact lintegral_ball_sq_le (hmem_loc s hs_Icc Rk1 hRk1_pos) hgrk
      _ = ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d) * Rk ^ (2 * d - 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), halg]
  have hsum_A : ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) ≤
      ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d) *
        (s ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1)))) := by
    have hterm_nn : ∀ k : ℕ, 0 ≤ ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2) := fun k =>
      Real.rpow_nonneg (by positivity) _
    have hsumm : Summable (fun k : ℕ => ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2)) := by
      have hterm : ∀ k : ℕ, ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2) =
          ((2 : ℝ) ^ (4 * a - 1)) ^ k * s ^ (d - 1) := by
        intro k
        rw [Real.mul_rpow (pow_nonneg zero_le_two k) (Real.sqrt_nonneg s)]
        have h1 : ((2 : ℝ) ^ k) ^ (2 * d - 2) = ((2 : ℝ) ^ (4 * a - 1)) ^ k := by
          have hex : 2 * d - 2 = 4 * a - 1 := by dsimp [d]; ring
          rw [hex, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
        have h2 : (Real.sqrt s) ^ (2 * d - 2) = s ^ (d - 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]; congr 1; ring
        rw [h1, h2]
      simp_rw [hterm]
      exact (summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h4a_neg)).mul_right _
    calc ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))
        ≤ ∑' k : ℕ, ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d) *
            ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2)) := ENNReal.tsum_le_tsum hAk_le
      _ = ∑' k : ℕ, ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d)) *
            ENNReal.ofReal (((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2)) := by
          congr 1; ext k; rw [ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d)) *
            ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2)) := by
          rw [ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d)) *
            ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ) ^ k * Real.sqrt s) ^ (2 * d - 2)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm]
      _ = ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d) *
            (s ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1)))) := by
          rw [dyadic_annular_sum_eq ha2 hs_pos, ← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ y : Space3, ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y))
      ≤ ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * s ^ (d - 1)) +
        ENNReal.ofReal (4 * CU ^ 2 * C_grow ^ 2 * (2 : ℝ) ^ (2 * d) *
          (s ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1)))) := add_le_add hB0_le hsum_A |>.trans' hsplit
    _ = ENNReal.ofReal (4 * CU ^ 2 * (1 + (2 : ℝ) ^ (2 * d) / (1 - (2 : ℝ) ^ (4 * a - 1))) *
          C_grow ^ 2 * s ^ (d - 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Complete proof of `lemma_3_1` from `HeatAndFredholmFacts` + `Section3Lyapunov`
+ `Section3Lemma31`. -/
theorem lemma_3_1_proof
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a) :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ (σ S C_grow : ℝ), 0 ≤ σ → σ < S → S ≤ 1 → 0 ≤ C_grow →
        ∀ (z : ℝ → Space3 → Space3) (initF : Option sp.F),
          SatisfiesLinearizedEq c σ S z →
          HasLinearGrowthBound a σ S C_grow z →
          HasLinearInitialTrace sp σ S z initF →
          ∃ (zH ZH : ℝ → EnergySpace) (gradZ : ℝ → Space3 → Fin 3 → Space3),
            (∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s) ∧
            (σ = 0 → zH 0 = 0) ∧
            (∀ f : sp.F, initF = some f → 0 < σ →
              ((zH σ).1 : Space3 → Space3) =ᵐ[volume]
                fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f).1 ((Real.sqrt σ)⁻¹ • y)) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s →
              ((ZH s).1 : Space3 → Space3) =ᵐ[volume]
                fun y => s ^ ((1 : ℝ) / 2 - a) • z s (Real.sqrt s • y)) ∧
            (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
              ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
            (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
              ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
                ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
                  -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s → ZH s ∈ sp.subspace) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s → sp.embed (sp.P (ZH s).1) = ZH s) ∧
            (∀ s ∈ Set.Icc σ S, 0 < s →
              HasDerivWithinAt (fun q : ℝ => sp.P (ZH q).1)
                (s⁻¹ • sp.A (sp.P (ZH s).1)) (Set.Icc σ S) s) ∧
            (∀ s ∈ Set.Icc σ S,
              ‖zH s‖ ^ 2 ≤
                C_F * S ^ ((1 : ℝ) / 2 + 2 * a) * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) ∧
            (∫ s in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ s y ≤
              C_F * S ^ ((1 : ℝ) / 2 + 2 * a) * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1]
  have hd_lt1 : d < 1 := by dsimp [d]; linarith
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  rcases lyapNorm_equiv sp with ⟨c1, c2, hc1, _, hlyap_eq⟩
  let C_F : ℝ := (1 + 4 * hf.C_heat * CU ^ 2 / d) * (c1 ^ 2)⁻¹ + 1
  have hC_F_pos : 0 < C_F := by dsimp [C_F]; positivity [hf.C_heat_pos]
  refine ⟨C_F, hC_F_pos, fun σ S C_grow hσ0 hσS hS1 hC_grow z initF hlin hgrow htrace => ?_⟩
  have hS_pos : 0 < S := lt_of_le_of_lt hσ0 hσS
  -- 1. Polynomial ball growth on ALL `R > 0`.
  have hpoly : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
      ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_grow * (1 + R ^ d)) ^ 2 := by
    intro s hs R hR
    by_cases hle : Real.sqrt s ≤ R
    · have h1 := hgrow s hs.1 hs.2 R hle hR
      have hle2 : C_grow * R ^ d ≤ C_grow * (1 + R ^ d) := by
        have := Real.rpow_nonneg hR.le d; nlinarith
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) hle2 2)
    · push Not at hle
      have hss_pos : 0 < Real.sqrt s := lt_trans hR hle
      have hsub : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (Real.sqrt s) :=
        Metric.ball_subset_ball hle.le
      have hint_big : IntegrableOn (fun y : Space3 => ‖z s y‖ ^ 2) (Metric.ball (0 : Space3) (Real.sqrt s)) :=
        (memLp_two_iff_integrable_sq_norm (hlin.1 s hs (Real.sqrt s) hss_pos).aestronglyMeasurable).mp
          (hlin.1 s hs (Real.sqrt s) hss_pos)
      have hmono := setIntegral_mono_set hint_big
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
      have h1 := hgrow s hs.1 hs.2 (Real.sqrt s) le_rfl hss_pos
      have hs_le1 : Real.sqrt s ≤ 1 := by
        calc Real.sqrt s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (le_trans hs.2 hS1)
          _ = 1 := Real.sqrt_one
      have hpow_le1 : (Real.sqrt s) ^ d ≤ 1 := Real.rpow_le_one hss_pos.le hs_le1 hd_pos.le
      have hle2 : C_grow * (Real.sqrt s) ^ d ≤ C_grow * (1 + R ^ d) := by
        have := Real.rpow_nonneg hR.le d; nlinarith
      exact le_trans (le_trans hmono h1) (pow_le_pow_left₀ (by positivity) hle2 2)
  -- 2. Jointly measurable representative `z_meas` from `hf.weyl_liouville_joint_measurable`.
  rcases hf.weyl_liouville_joint_measurable σ S d C_grow z hσ0 hσS hd_pos hd_lt1 hC_grow
      hlin.1 hlin.2.1 hpoly (fun η hη => (htrace.2 η hη).1) with ⟨z_meas, hz_meas, hz_ae⟩
  let G_meas : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := linearDriftTensor c z_meas
  let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)
  -- 3. Show `G_meas` is componentwise `MemLp 2` on `(σ, S) × ℝ³` via `dyadic_drift_spatial_bound`.
  let C_ann : ℝ := 4 * CU ^ 2 * (1 + (2 : ℝ) ^ (2 * d) / (1 - (2 : ℝ) ^ (4 * a - 1)))
  have h4a_neg : 4 * a - 1 < 0 := by linarith
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (4 * a - 1) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h4a_neg; linarith
  have hC_ann_pos : 0 < C_ann := by dsimp [C_ann]; positivity
  have huStar_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => uStar c tx.1 tx.2) μ_st := by
    have hcont : ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 tx.2) (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) := by
      intro tx htx
      have ht_pos : 0 < tx.1 := lt_of_le_of_lt hσ0 htx.1.1
      have hst_ne : Real.sqrt tx.1 ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hinv : ContinuousAt (fun p : ℝ × Space3 => (Real.sqrt p.1)⁻¹) tx :=
        (Real.continuous_sqrt.continuousAt.comp continuousAt_fst).inv₀ hst_ne
      have harg : ContinuousAt (fun p : ℝ × Space3 => (Real.sqrt p.1)⁻¹ • p.2) tx :=
        hinv.smul continuousAt_snd
      exact (hinv.smul (c.U_smooth.continuous.continuousAt.comp harg)).continuousWithinAt
    have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => uStar c tx.1 tx.2)
        (μ_st.restrict (Set.Ioo σ S ×ˢ (Set.univ : Set Space3))) :=
      hcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    have hrest : μ_st.restrict (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) = μ_st := by
      dsimp [μ_st]; rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict_of_subset Set.Subset.rfl]
    rwa [hrest] at h1
  have hG_meas_ae : ∀ i k : Fin 3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => G_meas tx.1 tx.2 i k) μ_st := by
    intro i k
    unfold G_meas linearDriftTensor outerProd
    have hui := (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable huStar_meas
    have huk := (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable huStar_meas
    have hzi := (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hz_meas
    have hzk := (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hz_meas
    exact (hui.mul hzk).add (hzi.mul huk)
  have hG_spatial : ∀ s ∈ Set.Ioo σ S,
      ∫⁻ y : Space3, ENNReal.ofReal (tensorNormSq (G_meas s y)) ≤
        ENNReal.ofReal (C_ann * C_grow ^ 2 * s ^ (d - 1)) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt hσ0 hs.1
    have hs_Icc : s ∈ Set.Icc σ S := Set.Ioo_subset_Icc_self hs
    have hae_s : (fun y : Space3 => ENNReal.ofReal (tensorNormSq (G_meas s y))) =ᵐ[volume]
        fun y => ENNReal.ofReal (tensorNormSq (linearDriftTensor c z s y)) := by
      filter_upwards [hz_ae s hs_Icc] with y hy
      congr 1; unfold tensorNormSq G_meas linearDriftTensor outerProd; simp [hy]
    rw [lintegral_congr_ae hae_s]
    exact dyadic_drift_spatial_bound c ha1 ha2 hCU hU_bd hC_grow hlin.1 hgrow hs hs_pos
  have hG_memLp : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_meas tx.1 tx.2 i k) 2 μ_st := by
    intro i k
    rw [memLp_two_iff_integrable_sq (hG_meas_ae i k)]
    refine ⟨((hG_meas_ae i k).pow 2), ?_⟩
    rw [HasFiniteIntegral]
    have hpt_le : ∀ tx : ℝ × Space3,
        ‖(G_meas tx.1 tx.2 i k) ^ 2‖ₑ ≤ ENNReal.ofReal (tensorNormSq (G_meas tx.1 tx.2)) := by
      intro tx
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold tensorNormSq
      exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hmeas_t : AEMeasurable (fun tx : ℝ × Space3 => ENNReal.ofReal (tensorNormSq (G_meas tx.1 tx.2))) μ_st := by
      refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      unfold tensorNormSq
      exact (Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun q _ => (hG_meas_ae p q).pow 2).aemeasurable
    calc ∫⁻ tx, ‖(G_meas tx.1 tx.2 i k) ^ 2‖ₑ ∂μ_st
        ≤ ∫⁻ tx, ENNReal.ofReal (tensorNormSq (G_meas tx.1 tx.2)) ∂μ_st := lintegral_mono hpt_le
      _ = ∫⁻ s in Set.Ioo σ S, ∫⁻ y : Space3, ENNReal.ofReal (tensorNormSq (G_meas s y)) :=
          lintegral_prod _ hmeas_t
      _ ≤ ∫⁻ s in Set.Ioo σ S, ENNReal.ofReal (C_ann * C_grow ^ 2 * s ^ (d - 1)) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hG_spatial)
      _ < ⊤ := by
          have hint_s := (integral_rpow_Ioo_le hσ0 hσS.le hd_pos).1.const_mul (C_ann * C_grow ^ 2)
          have hfin := hint_s.2
          rw [HasFiniteIntegral] at hfin
          refine lt_of_le_of_lt ?_ hfin
          refine setLIntegral_mono_ae' measurableSet_Ioo ?_
          filter_upwards with s hs
          have hs_pos : 0 < s := lt_of_le_of_lt hσ0 hs.1
          rw [Real.enorm_eq_ofReal (by positivity)]
  -- 4. Build `z_init : EnergySpace` matching `initF`, and apply `hf.forced_heat_liouville`.
  have hinit_ex : ∃ z_init : EnergySpace,
      (σ = 0 → z_init = 0) ∧
      (∀ f : sp.F, initF = some f → 0 < σ →
        ((z_init.1 : Space3 → Space3) =ᵐ[volume]
          fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f).1 ((Real.sqrt σ)⁻¹ • y))) ∧
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
        ∫ y : Space3, inner ℝ (z σ y) (η y) = ∫ y : Space3, inner ℝ (z_init.1 y) (η y)) := by
    by_cases hσ_eq0 : σ = 0
    · refine ⟨0, fun _ => rfl, fun _ _ hpos => (hpos.ne' hσ_eq0).elim, fun η hη => ?_⟩
      have h0 := (htrace.2 η hη).2.1 hσ_eq0
      have hr : ∫ y : Space3, inner ℝ (((0 : EnergySpace).1 : Space3 → Space3) y) (η y) = 0 := by
        have hae : (fun y : Space3 => inner ℝ (((0 : EnergySpace).1 : Space3 → Space3) y) (η y)) =ᵐ[volume]
            fun _ => (0 : ℝ) := by
          filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with y hy
          change inner ℝ (((0 : L2Field) : Space3 → Space3) y) (η y) = 0
          rw [hy, Pi.zero_apply, inner_zero_left]
        rw [integral_congr_ae hae, integral_zero]
      rw [hσ_eq0, h0, hr]
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ_eq0)
      cases hinit : initF with
      | none => exact (hσ_eq0 (htrace.1.mpr hinit)).elim
      | some f =>
        refine ⟨rescaleH a σ hσ_pos (sp.embed f), fun h0 => (hσ_eq0 h0).elim, ?_, fun η hη => ?_⟩
        · intro f' hf' _
          cases Option.some.inj hf'
          exact rescaleH_ae a σ hσ_pos (sp.embed f)
        · rw [(htrace.2 η hη).2.2 f hinit hσ_pos]
          refine integral_congr_ae ?_
          filter_upwards [rescaleH_ae a σ hσ_pos (sp.embed f)] with y hy
          rw [hy]
  rcases hinit_ex with ⟨z_init, hz_init0, hz_init_pos, hz_init_match⟩
  have hlin_meas : SatisfiesForcedHeatEq σ S G_meas z := by
    refine ⟨hlin.1, hlin.2.1, fun η hη1 hη2 hη3 hη4 => ?_⟩
    have hinner_eq : ∀ s ∈ Set.Ioo σ S,
        ∫ y : Space3,
          (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                G_meas s y i k * partialDerivScalar k (fun x => η (s, x) i) y) =
        ∫ y : Space3,
          (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c z s y i k * partialDerivScalar k (fun x => η (s, x) i) y) := by
      intro s hs
      refine integral_congr_ae ?_
      filter_upwards [hz_ae s (Set.Ioo_subset_Icc_self hs)] with y hy
      simp [G_meas, linearDriftTensor, outerProd, hy]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner_eq]
    exact hlin.2.2 η hη1 hη2 hη3 hη4
  rcases hf.forced_heat_liouville σ S d C_grow G_meas z z_init hσ0 hσS hS1 hd_pos hd_lt1 hC_grow
      hG_memLp hlin_meas hpoly (fun η hη => ⟨(htrace.2 η hη).1, hz_init_match η hη⟩) with
    ⟨zH, gradZ, hzH_cont, hzH_init, hzH_ae, hgradZ_mem, hgradZ_weak, hheat_bd⟩
  -- 5. Apply `hf.linearized_mild_uniqueness` to `zH`.
  have hzH_lin : SatisfiesForcedHeatEq σ S
      (fun s y i k =>
        outerProd ((Real.sqrt s)⁻¹ • c.U ((Real.sqrt s)⁻¹ • y)) ((zH s).1 y) i k +
        outerProd ((zH s).1 y) ((Real.sqrt s)⁻¹ • c.U ((Real.sqrt s)⁻¹ • y)) i k)
      (fun s y => (zH s).1 y) := by
    refine ⟨fun s _ R _ => (Lp.memLp (zH s).1).restrict (s := Metric.ball (0 : Space3) R),
      fun s _ φ hφ => (zH s).2 φ hφ, fun η hη1 hη2 hη3 hη4 => ?_⟩
    have hinner : ∀ s ∈ Set.Ioo σ S,
        ∫ y : Space3,
          (-inner ℝ ((zH s).1 y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((Real.sqrt s)⁻¹ • c.U ((Real.sqrt s)⁻¹ • y)) ((zH s).1 y) i k +
                 outerProd ((zH s).1 y) ((Real.sqrt s)⁻¹ • c.U ((Real.sqrt s)⁻¹ • y)) i k) *
                  partialDerivScalar k (fun x => η (s, x) i) y) =
        ∫ y : Space3,
          (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c z s y i k * partialDerivScalar k (fun x => η (s, x) i) y) := by
      intro s hs
      refine integral_congr_ae ?_
      filter_upwards [hzH_ae s (Set.Ioo_subset_Icc_self hs)] with y hy
      simp [linearDriftTensor, uStar, outerProd, hy]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner]
    exact hlin.2.2 η hη1 hη2 hη3 hη4
  rcases hf.linearized_mild_uniqueness c.U sp.T c.U_smooth ⟨CU, hCU, hU_bd⟩
      sp.T_zero sp.T_add sp.T_strong_cont sp.T_solves_linearized
      σ S zH hσ0 hσS hS1 hzH_cont hzH_lin with ⟨X, hX_ae, hX_prop_open, hX_prop_σ⟩
  -- 6. Show `X s ∈ sp.subspace` for all positive `s ∈ [σ, S]`.
  have hX_prop : ∀ r ∈ Set.Icc σ S, 0 < r → ∀ s ∈ Set.Icc σ S, r ≤ s →
      X s = sp.T (Real.log (s / r)) (X r) := by
    intro r hr hr_pos s hs hrs
    by_cases heq : r = σ
    · subst heq; exact hX_prop_σ hr_pos s hs
    · exact hX_prop_open r s (lt_of_le_of_ne hr.1 (Ne.symm heq)) hrs hs.2
  have hX_mem : ∀ s ∈ Set.Icc σ S, 0 < s → X s ∈ sp.subspace := by
    by_cases hσ_eq0 : σ = 0
    · -- Slow-mode elimination (`σ = 0`).
      let C_X : ℝ := Real.sqrt (hf.C_heat * C_ann * C_grow ^ 2 / d)
      have hCX_nn : 0 ≤ C_X := Real.sqrt_nonneg _
      have hX_bd : ∀ r : ℝ, 0 < r → r ≤ S → ‖X r‖ ≤ C_X * r ^ a := by
        intro r hr hrS
        have hr_Icc : r ∈ Set.Icc σ S := ⟨by linarith, hrS⟩
        have hbd_r := hheat_bd r hr_Icc
        rw [hz_init0 hσ_eq0, norm_zero, zero_pow two_ne_zero, zero_add] at hbd_r
        have hgrad_nn : 0 ≤ ∫ q in Set.Ioo σ r, ∫ y : Space3, gradNormSq gradZ q y :=
          integral_nonneg (fun _ => integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        have hG_int_r : ∫ q in Set.Ioo σ r, ∫ y : Space3, tensorNormSq (G_meas q y) ≤
            C_ann * C_grow ^ 2 * (r ^ d / d) := by
          have hint_q : ∀ q ∈ Set.Ioo σ r,
              ∫ y : Space3, tensorNormSq (G_meas q y) ≤ C_ann * C_grow ^ 2 * q ^ (d - 1) := by
            intro q hq
            have hqS : q ∈ Set.Ioo σ S := ⟨hq.1, lt_of_lt_of_le hq.2 hrS⟩
            have hl := hG_spatial q hqS
            have hq_pos : 0 < q := lt_of_le_of_lt hσ0 hq.1
            have hnn : 0 ≤ C_ann * C_grow ^ 2 * q ^ (d - 1) := by positivity
            have hle_t := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
            rw [ENNReal.toReal_ofReal hnn] at hle_t
            have hfin_q : ∫⁻ y : Space3, ENNReal.ofReal (tensorNormSq (G_meas q y)) < ⊤ :=
              lt_of_le_of_lt hl ENNReal.ofReal_lt_top
            have hmeas_q : AEStronglyMeasurable (fun y : Space3 => tensorNormSq (G_meas q y)) volume := by
              have hzq : AEStronglyMeasurable (z_meas q) volume := by
                have hloc : ∀ R : ℝ, 0 < R → MemLp (z_meas q) 2 (volume.restrict (Metric.ball (0 : Space3) R)) :=
                  fun R hR => (hlin.1 q (Set.Ioo_subset_Icc_self hqS) R hR).ae_eq (ae_restrict_of_ae (hz_ae q (Set.Ioo_subset_Icc_self hqS)).symm)
                -- Wait: `z_meas q` is `=ᵐ z q`, and `zH q` is globally `AEStronglyMeasurable` with `(zH q).1 =ᵐ z q`!
                exact (Lp.aestronglyMeasurable (zH q).1).congr
                  ((hzH_ae q (Set.Ioo_subset_Icc_self hqS)).trans (hz_ae q (Set.Ioo_subset_Icc_self hqS)).symm)
              have huq : Continuous (uStar c q) := by
                unfold uStar
                exact (c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt q)⁻¹)).const_smul (Real.sqrt q)⁻¹
              unfold tensorNormSq G_meas linearDriftTensor outerProd
              refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => Finset.aestronglyMeasurable_fun_sum _ fun m _ => ?_
              exact ((((EuclideanSpace.proj p).continuous.comp_aestronglyMeasurable huq.aestronglyMeasurable).mul
                ((EuclideanSpace.proj m).continuous.comp_aestronglyMeasurable hzq)).add
                (((EuclideanSpace.proj p).continuous.comp_aestronglyMeasurable hzq).mul
                ((EuclideanSpace.proj m).continuous.comp_aestronglyMeasurable huq.aestronglyMeasurable))).pow 2
            have hint_yq : Integrable (fun y : Space3 => tensorNormSq (G_meas q y)) volume := by
              refine ⟨hmeas_q, ?_⟩
              rw [HasFiniteIntegral]
              have heq : (fun y : Space3 => ‖tensorNormSq (G_meas q y)‖ₑ) =
                  fun y => ENNReal.ofReal (tensorNormSq (G_meas q y)) := by
                ext y; exact Real.enorm_eq_ofReal (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              rw [heq]; exact hfin_q
            have hof : ENNReal.ofReal (∫ y : Space3, tensorNormSq (G_meas q y)) =
                ∫⁻ y : Space3, ENNReal.ofReal (tensorNormSq (G_meas q y)) :=
              ofReal_integral_eq_lintegral_ofReal hint_yq
                (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hnn_int : 0 ≤ ∫ y : Space3, tensorNormSq (G_meas q y) :=
              integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            rw [← hof, ENNReal.toReal_ofReal hnn_int] at hle_t
            exact hle_t
          have hG_int_on : IntegrableOn (fun q : ℝ => ∫ y : Space3, tensorNormSq (G_meas q y)) (Set.Ioo σ r) := by
            have hprod_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_meas tx.1 tx.2)) μ_st := by
              unfold tensorNormSq
              exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun m _ =>
                (memLp_two_iff_integrable_sq (hG_meas_ae p m)).mp (hG_memLp p m)
            have hleft : IntegrableOn (fun q : ℝ => ∫ y : Space3, tensorNormSq (G_meas q y)) (Set.Ioo σ S) :=
              hprod_int.integral_prod_left
            exact hleft.mono_set (Set.Ioo_subset_Ioo_right hrS)
          have hrpow := integral_rpow_Ioo_le hσ0 (by linarith : σ ≤ r) hd_pos
          calc ∫ q in Set.Ioo σ r, ∫ y : Space3, tensorNormSq (G_meas q y)
              ≤ ∫ q in Set.Ioo σ r, C_ann * C_grow ^ 2 * q ^ (d - 1) :=
                setIntegral_mono_on hG_int_on (hrpow.1.const_mul _) measurableSet_Ioo hint_q
            _ = C_ann * C_grow ^ 2 * ∫ q in Set.Ioo σ r, q ^ (d - 1) := integral_const_mul _ _
            _ ≤ C_ann * C_grow ^ 2 * (r ^ d / d) :=
                mul_le_mul_of_nonneg_left hrpow.2 (by positivity)
        have hXr_sq : ‖X r‖ ^ 2 ≤ (C_X * r ^ a) ^ 2 := by
          rw [norm_sq_similarity_eq hr (hX_ae r hr_Icc hr)]
          have hzH_le : ‖zH r‖ ^ 2 ≤ hf.C_heat * (C_ann * C_grow ^ 2 * (r ^ d / d)) := by
            have := mul_le_mul_of_nonneg_left hG_int_r hf.C_heat_pos.le
            linarith
          have hpow : r ^ (-(1 / 2 : ℝ)) * r ^ d = (r ^ a) ^ 2 := by
            rw [← Real.rpow_add hr, ← Real.rpow_natCast (r ^ a) 2, ← Real.rpow_mul hr.le]
            congr 1; dsimp [d]; norm_num; ring
          have hCX_sq : C_X ^ 2 = hf.C_heat * C_ann * C_grow ^ 2 / d :=
            Real.sq_sqrt (by positivity [hf.C_heat_pos])
          calc r ^ (-(1 / 2 : ℝ)) * ‖zH r‖ ^ 2
              ≤ r ^ (-(1 / 2 : ℝ)) * (hf.C_heat * (C_ann * C_grow ^ 2 * (r ^ d / d))) :=
                mul_le_mul_of_nonneg_left hzH_le (Real.rpow_nonneg hr.le _)
            _ = (hf.C_heat * C_ann * C_grow ^ 2 / d) * (r ^ (-(1 / 2 : ℝ)) * r ^ d) := by ring
            _ = C_X ^ 2 * (r ^ a) ^ 2 := by rw [hCX_sq, hpow]
            _ = (C_X * r ^ a) ^ 2 := by ring
        have hsqrt := Real.sqrt_le_sqrt hXr_sq
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hCX_nn (Real.rpow_nonneg hr.le _))] at hsqrt
        exact hsqrt
      intro s hs hs_pos
      have heq := slow_mode_elimination sp hs_pos hCX_nn X
        (fun r hr hrs => hX_prop_open r s (by linarith) hrs hs.2)
        (fun r hr hrs => hX_bd r hr (le_trans hrs hs.2))
      exact ⟨sp.Q (X s), heq.symm⟩
    · -- Positive start `σ > 0`: `X σ = σ^a • sp.embed f ∈ sp.subspace`.
      have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ_eq0)
      cases hinit : initF with
      | none => exact (hσ_eq0 (htrace.1.mpr hinit)).elim
      | some f =>
        have hXσ : X σ = sp.embed ((σ ^ a) • f) := by
          apply Subtype.ext
          apply Lp.ext
          have hae1 := hX_ae σ ⟨le_rfl, hσS.le⟩ hσ_pos
          have hae2 := hz_init_pos f hinit hσ_pos
          rw [← hzH_init] at hae2
          have hqmp : QuasiMeasurePreserving (fun y : Space3 => Real.sqrt σ • y) volume volume := by
            have hsr : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ_pos
            refine ⟨(continuous_const_smul (Real.sqrt σ)).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
            rw [Measure.map_apply (continuous_const_smul (Real.sqrt σ)).measurable hs]
            have hpre : (fun y : Space3 => Real.sqrt σ • y) ⁻¹' s = (Real.sqrt σ)⁻¹ • s := by
              ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
              constructor
              · intro hy; exact ⟨Real.sqrt σ • y, hy, by rw [smul_smul, inv_mul_cancel₀ hsr.ne', one_smul]⟩
              · rintro ⟨w, hw, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul]
            rw [hpre, Measure.addHaar_smul, h0, mul_zero]
          have hae2_comp : (fun y : Space3 => ((zH σ).1 : Space3 → Space3) (Real.sqrt σ • y)) =ᵐ[volume]
              fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f).1 y := by
            have hsr : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ_pos
            filter_upwards [hqmp.ae hae2] with y hy
            rw [hy, smul_smul, inv_mul_cancel₀ hsr.ne', one_smul]
          have hsmul_coe : ((sp.embed ((σ ^ a) • f)).1 : Space3 → Space3) =ᵐ[volume]
              fun y => σ ^ a • (sp.embed f).1 y := by
            have hmap : (sp.embed ((σ ^ a) • f)).1 = (σ ^ a) • (sp.embed f).1 := by simp
            rw [hmap]
            exact Lp.coeFn_smul (σ ^ a) (sp.embed f).1
          filter_upwards [hae1, hae2_comp, hsmul_coe] with y hy1 hy2 hy3
          rw [hy1, hy2, hy3, smul_smul]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hσ_pos]
          congr 1; ring
        intro s hs _
        have hlog_nn : 0 ≤ Real.log (s / σ) := Real.log_nonneg ((one_le_div hσ_pos).mpr hs.1)
        rw [hX_prop_σ hσ_pos s hs, hXσ, sp.T_on_F (Real.log (s / σ)) hlog_nn]
        exact ⟨_, rfl⟩
  -- 7. Define `ZH` and invoke `fast_subspace_ode_and_mono`.
  let ZH : ℝ → EnergySpace := fun s => if 0 < s then (s ^ (-a)) • X s else 0
  have hX_eq_ZH : ∀ s ∈ Set.Icc σ S, 0 < s → X s = (s ^ a) • ZH s := by
    intro s _ hs_pos
    dsimp [ZH]; simp only [hs_pos, ↓reduceIte]
    rw [smul_smul, ← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero, one_smul]
  rcases fast_subspace_ode_and_mono sp hσ0 hσS ZH X hX_eq_ZH hX_mem hX_prop with
    ⟨hZH_mem, hP_eq, _, hderiv, hmono⟩
  -- 8. Prove `C_grow`-independent bounds on `‖zH s‖²` and `∫ |∇z|²`.
  have hzH_bd : ∀ s ∈ Set.Icc σ S,
      ‖zH s‖ ^ 2 ≤ s ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by
    intro s hs
    by_cases hs0 : s = 0
    · have hσ_eq0 : σ = 0 := le_antisymm (hs0 ▸ hs.1) hσ0
      rw [hs0, ← hσ_eq0, hzH_init, hz_init0 hσ_eq0, norm_zero, zero_pow two_ne_zero]
      have : 0 ≤ (0 : ℝ) ^ d := Real.rpow_nonneg le_rfl d
      positivity
    · have hs_pos : 0 < s := lt_of_le_of_ne (le_trans hσ0 hs.1) (Ne.symm hs0)
      have hX_norm : ‖X s‖ ^ 2 = s ^ (-(1 / 2 : ℝ)) * ‖zH s‖ ^ 2 :=
        norm_sq_similarity_eq hs_pos (hX_ae s hs hs_pos)
      have hZH_norm : ‖X s‖ ^ 2 = s ^ (2 * a) * ‖ZH s‖ ^ 2 := by
        rw [hX_eq_ZH s hs hs_pos, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le a), mul_pow,
          ← Real.rpow_natCast (s ^ a) 2, ← Real.rpow_mul hs_pos.le]
        congr 2; norm_num; ring
      have hzH_eq : ‖zH s‖ ^ 2 = s ^ d * ‖sp.P (ZH s).1‖ ^ 2 := by
        have hnormP : ‖ZH s‖ = ‖sp.P (ZH s).1‖ := by
          conv_lhs => rw [← hP_eq s hs hs_pos]
          exact sp.embed.norm_map _
        have h1 : s ^ (-(1 / 2 : ℝ)) * ‖zH s‖ ^ 2 = s ^ (2 * a) * ‖sp.P (ZH s).1‖ ^ 2 := by
          rw [← hX_norm, hZH_norm, hnormP]
        have hmul := congrArg (fun x => s ^ ((1 : ℝ) / 2) * x) h1
        rw [← mul_assoc, ← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero, one_mul,
          ← mul_assoc, ← Real.rpow_add hs_pos] at hmul
        exact hmul
      have hc1_le : ‖sp.P (ZH s).1‖ ^ 2 ≤ (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by
        have h1 := (hlyap_eq (sp.P (ZH s).1)).1
        have h2 := hmono s hs hs_pos
        have h3 : c1 * ‖sp.P (ZH s).1‖ ≤ sp.lyapNorm (sp.P (ZH S).1) := le_trans h1 h2
        have hsq := pow_le_pow_left₀ (by positivity) h3 2
        rw [mul_pow] at hsq
        rw [inv_mul_eq_div, le_div_iff₀' (by positivity)]
        exact hsq
      rw [hzH_eq]
      calc s ^ d * ‖sp.P (ZH s).1‖ ^ 2
          ≤ s ^ d * ((c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hc1_le (Real.rpow_nonneg hs_pos.le d)
        _ = s ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by ring
  have hzH_bd_S : ∀ s ∈ Set.Icc σ S,
      ‖zH s‖ ^ 2 ≤ S ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by
    intro s hs
    have hpow_le : s ^ d ≤ S ^ d := Real.rpow_le_rpow (le_trans hσ0 hs.1) hs.2 hd_pos.le
    calc ‖zH s‖ ^ 2 ≤ s ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := hzH_bd s hs
      _ ≤ S ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by gcongr
  have hgrad_bd_S : ∫ s in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ s y ≤
      C_F * S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by
    have hheatS := hheat_bd S ⟨hσS.le, le_rfl⟩
    have hinit_le : ‖z_init‖ ^ 2 ≤ S ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by
      rw [← hzH_init]; exact hzH_bd_S σ ⟨le_rfl, hσS.le⟩
    have hG_s_le : ∀ s ∈ Set.Ioo σ S,
        ∫ y : Space3, tensorNormSq (G_meas s y) ≤
          4 * CU ^ 2 * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 * s ^ (d - 1) := by
      intro s hs
      have hs_pos : 0 < s := lt_of_le_of_lt hσ0 hs.1
      have hs_Icc : s ∈ Set.Icc σ S := Set.Ioo_subset_Icc_self hs
      have hpt_ae : (fun y : Space3 => tensorNormSq (G_meas s y)) ≤ᵐ[volume]
          fun y => (4 * CU ^ 2 * s⁻¹) * ‖(zH s).1 y‖ ^ 2 := by
        filter_upwards [hz_ae s hs_Icc, hzH_ae s hs_Icc] with y hy1 hy2
        have h1 : G_meas s y = linearDriftTensor c (fun q => (zH q).1) s y := by
          ext i k; simp [G_meas, linearDriftTensor, outerProd, hy1, hy2]
        rw [h1]
        have h2 : tensorNormSq (linearDriftTensor c (fun q => (zH q).1) s y) ≤
            4 * ‖uStar c s y‖ ^ 2 * ‖(zH s).1 y‖ ^ 2 :=
          tensorNormSq_linearDrift_le (uStar c s y) ((zH s).1 y)
        have h3 := (uStar_le_inv_sqrt_and_norm c hCU hU_bd hs_pos y).1
        have h4 : ‖uStar c s y‖ ^ 2 ≤ CU ^ 2 * s⁻¹ := by
          calc ‖uStar c s y‖ ^ 2 ≤ (CU * (Real.sqrt s)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
            _ = CU ^ 2 * ((Real.sqrt s) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
            _ = CU ^ 2 * s⁻¹ := by rw [Real.sq_sqrt hs_pos.le]
        nlinarith [sq_nonneg ‖(zH s).1 y‖]
      have hint_RHS : Integrable (fun y : Space3 => (4 * CU ^ 2 * s⁻¹) * ‖(zH s).1 y‖ ^ 2) volume :=
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (zH s).1)).mp (Lp.memLp (zH s).1)).const_mul _
      have hmeas_LHS : AEStronglyMeasurable (fun y : Space3 => tensorNormSq (G_meas s y)) volume := by
        have hzs : AEStronglyMeasurable (z_meas s) volume :=
          (Lp.aestronglyMeasurable (zH s).1).congr ((hzH_ae s hs_Icc).trans (hz_ae s hs_Icc).symm)
        have hus : Continuous (uStar c s) := by
          unfold uStar
          exact (c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt s)⁻¹)).const_smul (Real.sqrt s)⁻¹
        unfold tensorNormSq G_meas linearDriftTensor outerProd
        refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => Finset.aestronglyMeasurable_fun_sum _ fun m _ => ?_
        exact ((((EuclideanSpace.proj p).continuous.comp_aestronglyMeasurable hus.aestronglyMeasurable).mul
          ((EuclideanSpace.proj m).continuous.comp_aestronglyMeasurable hzs)).add
          (((EuclideanSpace.proj p).continuous.comp_aestronglyMeasurable hzs).mul
          ((EuclideanSpace.proj m).continuous.comp_aestronglyMeasurable hus.aestronglyMeasurable))).pow 2
      have hint_LHS : Integrable (fun y : Space3 => tensorNormSq (G_meas s y)) volume := by
        refine hint_RHS.mono' hmeas_LHS ?_
        filter_upwards [hpt_ae] with y hy
        have hnn : 0 ≤ tensorNormSq (G_meas s y) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rwa [Real.norm_of_nonneg hnn]
      have hpow_s : s⁻¹ * s ^ d = s ^ (d - 1) := by
        rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]; congr 1; ring
      calc ∫ y : Space3, tensorNormSq (G_meas s y)
          ≤ ∫ y : Space3, (4 * CU ^ 2 * s⁻¹) * ‖(zH s).1 y‖ ^ 2 :=
            integral_mono_ae hint_LHS hint_RHS hpt_ae
        _ = (4 * CU ^ 2 * s⁻¹) * ‖zH s‖ ^ 2 := by
            rw [integral_const_mul, ← energySpace_norm_sq_eq (zH s)]
        _ ≤ (4 * CU ^ 2 * s⁻¹) * (s ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) :=
            mul_le_mul_of_nonneg_left (hzH_bd s hs_Icc) (by positivity)
        _ = 4 * CU ^ 2 * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 * s ^ (d - 1) := by
            rw [← hpow_s]; ring
    have hG_int_on : IntegrableOn (fun s : ℝ => ∫ y : Space3, tensorNormSq (G_meas s y)) (Set.Ioo σ S) := by
      have hprod_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_meas tx.1 tx.2)) μ_st := by
        unfold tensorNormSq
        exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun m _ =>
          (memLp_two_iff_integrable_sq (hG_meas_ae p m)).mp (hG_memLp p m)
      exact hprod_int.integral_prod_left
    have hrpow := integral_rpow_Ioo_le hσ0 hσS.le hd_pos
    have hG_tot : ∫ s in Set.Ioo σ S, ∫ y : Space3, tensorNormSq (G_meas s y) ≤
        4 * CU ^ 2 * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 * (S ^ d / d) := by
      calc ∫ s in Set.Ioo σ S, ∫ y : Space3, tensorNormSq (G_meas s y)
          ≤ ∫ s in Set.Ioo σ S, (4 * CU ^ 2 * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) * s ^ (d - 1) :=
            setIntegral_mono_on hG_int_on (hrpow.1.const_mul _) measurableSet_Ioo hG_s_le
        _ = 4 * CU ^ 2 * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 * ∫ s in Set.Ioo σ S, s ^ (d - 1) :=
            integral_const_mul _ _
        _ ≤ 4 * CU ^ 2 * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 * (S ^ d / d) :=
            mul_le_mul_of_nonneg_left hrpow.2 (by positivity)
    have hcomb : ‖z_init‖ ^ 2 + hf.C_heat * ∫ s in Set.Ioo σ S, ∫ y : Space3, tensorNormSq (G_meas s y) ≤
        ((1 + 4 * hf.C_heat * CU ^ 2 / d) * (c1 ^ 2)⁻¹) * S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hG_tot hf.C_heat_pos.le
      have h2 : S ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 +
          hf.C_heat * (4 * CU ^ 2 * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 * (S ^ d / d)) =
          ((1 + 4 * hf.C_heat * CU ^ 2 / d) * (c1 ^ 2)⁻¹) * S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by
        ring
      linarith
    have hnn_term : 0 ≤ S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hS_pos.le d) (sq_nonneg _)
    have hzH_S_nn : 0 ≤ ‖zH S‖ ^ 2 := sq_nonneg _
    dsimp [C_F]
    nlinarith
  -- 9. Assemble all 11 conjuncts of `lemma_3_1`.
  refine ⟨zH, ZH, gradZ, hzH_ae, fun h0 => by rw [← h0, hzH_init, hz_init0 h0],
    fun f hf_eq hσ_pos => by rw [hzH_init]; exact hz_init_pos f hf_eq hσ_pos,
    ?_, hgradZ_mem, hgradZ_weak, hZH_mem, hP_eq, hderiv, ?_, hgrad_bd_S⟩
  · intro s hs hs_pos
    have hZH_def : ZH s = (s ^ (-a)) • X s := by dsimp [ZH]; simp [hs_pos]
    have hsmul_ae : ((ZH s).1 : Space3 → Space3) =ᵐ[volume] fun y => (s ^ (-a)) • (X s).1 y := by
      rw [hZH_def]
      exact Lp.coeFn_smul (s ^ (-a)) (X s).1
    have hqmp : QuasiMeasurePreserving (fun y : Space3 => Real.sqrt s • y) volume volume := by
      have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      refine ⟨(continuous_const_smul (Real.sqrt s)).measurable, Measure.AbsolutelyContinuous.mk fun t ht h0 => ?_⟩
      rw [Measure.map_apply (continuous_const_smul (Real.sqrt s)).measurable ht]
      have hpre : (fun y : Space3 => Real.sqrt s • y) ⁻¹' t = (Real.sqrt s)⁻¹ • t := by
        ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
        constructor
        · intro hy; exact ⟨Real.sqrt s • y, hy, by rw [smul_smul, inv_mul_cancel₀ hsr.ne', one_smul]⟩
        · rintro ⟨w, hw, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul]
      rw [hpre, Measure.addHaar_smul, h0, mul_zero]
    filter_upwards [hsmul_ae, hX_ae s hs hs_pos, hqmp.ae (hzH_ae s hs)] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3, smul_smul]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]
    congr 1; ring
  · intro s hs
    have h1 := hzH_bd_S s hs
    have hnn_term : 0 ≤ S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hS_pos.le d) (sq_nonneg _)
    have hc_le : (c1 ^ 2)⁻¹ ≤ C_F := by
      dsimp [C_F]
      have : 0 ≤ 4 * hf.C_heat * CU ^ 2 / d * (c1 ^ 2)⁻¹ := by positivity [hf.C_heat_pos]
      nlinarith
    calc ‖zH s‖ ^ 2 ≤ S ^ d * (c1 ^ 2)⁻¹ * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := h1
      _ = (c1 ^ 2)⁻¹ * (S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) := by ring
      _ ≤ C_F * (S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) := mul_le_mul_of_nonneg_right hc_le hnn_term
      _ = C_F * S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 := by ring

end NavierStokesPrevalence
