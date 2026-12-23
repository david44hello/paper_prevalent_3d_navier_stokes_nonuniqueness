-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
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
public import NavierStokesPrevalence.Proofs.Section4Case3Limit
public import NavierStokesPrevalence.Proofs.Section4Case3GConv
public import NavierStokesPrevalence.Proofs.Section4Case3A

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Case 3b Helpers: Strong×Weak Pairing, `sp.lyapNorm` Continuity, and `P Y_j(t_j) → P ZH(S)` -/

/-- Triangle inequality for the Lyapunov norm `sp.lyapNorm`. -/
lemma lyapNorm_add_le {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (f g : sp.F) :
    sp.lyapNorm (f + g) ≤ sp.lyapNorm f + sp.lyapNorm g := by
  have hsq : sp.lyapNormSq (f + g) = sp.lyapNormSq f + 2 * sp.lyapInner f g + sp.lyapNormSq g := by
    have hfn : ∀ r : ℝ, ‖NormedSpace.exp ((-r) • sp.A) (f + g)‖ ^ 2 =
        ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2 +
          2 * inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g) +
          ‖NormedSpace.exp ((-r) • sp.A) g‖ ^ 2 := fun r => by
      rw [map_add, norm_add_sq_real]
    unfold SpectralSplitAt.lyapNormSq SpectralSplitAt.lyapInner
    simp_rw [hfn]
    have hf_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2) (Set.Ioi 0) := by
      simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp f f
    have hg_int : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) g‖ ^ 2) (Set.Ioi 0) := by
      simpa [real_inner_self_eq_norm_sq] using integrableOn_lyap_integrand_pub sp g g
    have hfg_int := integrableOn_lyap_integrand_pub sp f g
    have h12 : IntegrableOn (fun r : ℝ => ‖NormedSpace.exp ((-r) • sp.A) f‖ ^ 2 +
        2 * inner ℝ (NormedSpace.exp ((-r) • sp.A) f) (NormedSpace.exp ((-r) • sp.A) g)) (Set.Ioi 0) :=
      hf_int.add (hfg_int.const_mul 2)
    rw [integral_add h12 hg_int, integral_add hf_int (hfg_int.const_mul 2), integral_const_mul]
  have hcs : sp.lyapInner f g ≤ sp.lyapNorm f * sp.lyapNorm g :=
    le_trans (le_abs_self _) (abs_lyapInner_le sp f g)
  have hle : sp.lyapNormSq (f + g) ≤ (sp.lyapNorm f + sp.lyapNorm g) ^ 2 := by
    have hnf : sp.lyapNorm f ^ 2 = sp.lyapNormSq f := Real.sq_sqrt (lyapNormSq_nonneg sp f)
    have hng : sp.lyapNorm g ^ 2 = sp.lyapNormSq g := Real.sq_sqrt (lyapNormSq_nonneg sp g)
    nlinarith
  calc sp.lyapNorm (f + g) = Real.sqrt (sp.lyapNormSq (f + g)) := rfl
    _ ≤ Real.sqrt ((sp.lyapNorm f + sp.lyapNorm g) ^ 2) := Real.sqrt_le_sqrt hle
    _ = sp.lyapNorm f + sp.lyapNorm g := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Negation invariance of `sp.lyapNorm`. -/
lemma lyapNorm_neg {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (f : sp.F) :
    sp.lyapNorm (-f) = sp.lyapNorm f := by
  unfold SpectralSplitAt.lyapNorm SpectralSplitAt.lyapNormSq
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [map_neg, norm_neg]

/-- Continuity of `sp.lyapNorm` on finite-dimensional `sp.F`. -/
lemma continuous_lyapNorm {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) :
    Continuous sp.lyapNorm := by
  rcases lyapNorm_equiv sp with ⟨_, c2, _, hc2, hlyap_eq⟩
  rw [Metric.continuous_iff]
  intro u δ hδ
  refine ⟨δ / c2, div_pos hδ hc2, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have h1 : sp.lyapNorm v - sp.lyapNorm u ≤ sp.lyapNorm (v - u) := by
    have htri := lyapNorm_add_le sp (v - u) u
    rw [sub_add_cancel] at htri; linarith
  have h2 : sp.lyapNorm u - sp.lyapNorm v ≤ sp.lyapNorm (v - u) := by
    have htri := lyapNorm_add_le sp (u - v) v
    rw [sub_add_cancel] at htri
    have hneg : sp.lyapNorm (u - v) = sp.lyapNorm (v - u) := by
      rw [show u - v = -(v - u) by abel, lyapNorm_neg]
    linarith
  have habs : |sp.lyapNorm v - sp.lyapNorm u| ≤ sp.lyapNorm (v - u) :=
    abs_le.mpr ⟨by linarith, h1⟩
  calc |sp.lyapNorm v - sp.lyapNorm u| ≤ sp.lyapNorm (v - u) := habs
    _ ≤ c2 * ‖v - u‖ := (hlyap_eq (v - u)).2
    _ < c2 * (δ / c2) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hv) hc2
    _ = δ := mul_div_cancel₀ δ hc2.ne'

/-- Strong `L²` paired with bounded weak `L²` converges (scalar product version). -/
lemma tendsto_integral_strong_mul_weak {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : ℝ} (hB : 0 ≤ B)
    {f_seq g_seq : ℕ → α → ℝ} {f g : α → ℝ}
    (hf_seq : ∀ j, MemLp (f_seq j) 2 μ) (hf : MemLp f 2 μ)
    (hg_seq : ∀ j, MemLp (g_seq j) 2 μ) (hg : MemLp g 2 μ)
    (hf_strong : Filter.Tendsto (fun j => ∫ x, (f_seq j x - f x) ^ 2 ∂μ) Filter.atTop (nhds 0))
    (hg_bd : ∀ j, ∫ x, (g_seq j x) ^ 2 ∂μ ≤ B ^ 2)
    (hg_weak : Filter.Tendsto (fun j => ∫ x, f x * g_seq j x ∂μ) Filter.atTop (nhds (∫ x, f x * g x ∂μ))) :
    Filter.Tendsto (fun j => ∫ x, f_seq j x * g_seq j x ∂μ) Filter.atTop (nhds (∫ x, f x * g x ∂μ)) := by
  have hdiff0 : Filter.Tendsto (fun j => ∫ x, (f_seq j x - f x) * g_seq j x ∂μ) Filter.atTop (nhds 0) := by
    have hrt0 : Filter.Tendsto (fun j => Real.sqrt (∫ x, (f_seq j x - f x) ^ 2 ∂μ) * B) Filter.atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hf_strong
      rw [Real.sqrt_zero] at h1; simpa using h1.mul_const B
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hrt0.eventually (gt_mem_nhds hε)] with j hj
    rw [Real.dist_eq, sub_zero]
    let dLp := ((hf_seq j).sub hf).toLp _
    let gLp := (hg_seq j).toLp _
    have hpair : ∫ x, (f_seq j x - f x) * g_seq j x ∂μ = inner ℝ dLp gLp := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((hf_seq j).sub hf).coeFn_toLp, (hg_seq j).coeFn_toLp] with x h1 h2
      dsimp only [dLp, gLp]; rw [h1, h2, Pi.sub_apply, real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
    have hd_norm : ‖dLp‖ = Real.sqrt (∫ x, (f_seq j x - f x) ^ 2 ∂μ) := by
      have hsq : ‖dLp‖ ^ 2 = ∫ x, (f_seq j x - f x) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (((hf_seq j).sub hf).coeFn_toLp.mono fun x hx => by
          dsimp only [dLp]; rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hg_norm : ‖gLp‖ ≤ B := by
      have hsq : ‖gLp‖ ^ 2 = ∫ x, (g_seq j x) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae ((hg_seq j).coeFn_toLp.mono fun x hx => by
          dsimp only [gLp]; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      nlinarith [norm_nonneg gLp, hg_bd j]
    rw [hpair]
    calc |inner ℝ dLp gLp| ≤ ‖dLp‖ * ‖gLp‖ := abs_real_inner_le_norm dLp gLp
      _ ≤ ‖dLp‖ * B := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)
      _ = Real.sqrt (∫ x, (f_seq j x - f x) ^ 2 ∂μ) * B := by rw [hd_norm]
      _ < ε := hj
  have hsum := hdiff0.add hg_weak
  rw [zero_add] at hsum
  refine hsum.congr fun j => ?_
  have h1 : Integrable (fun x => (f_seq j x - f x) * g_seq j x) μ := ((hf_seq j).sub hf).integrable_mul (hg_seq j)
  have h2 : Integrable (fun x => f x * g_seq j x) μ := hf.integrable_mul (hg_seq j)
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- Strong `L²` paired with bounded weak `L²` converges (`Space3` inner product version). -/
lemma tendsto_integral_strong_inner_weak {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : ℝ} (hB : 0 ≤ B)
    {f_seq g_seq : ℕ → α → Space3} {f g : α → Space3}
    (hf_seq : ∀ j, MemLp (f_seq j) 2 μ) (hf : MemLp f 2 μ)
    (hg_seq : ∀ j, MemLp (g_seq j) 2 μ) (hg : MemLp g 2 μ)
    (hf_strong : Filter.Tendsto (fun j => ∫ x, ‖f_seq j x - f x‖ ^ 2 ∂μ) Filter.atTop (nhds 0))
    (hg_bd : ∀ j, ∫ x, ‖g_seq j x‖ ^ 2 ∂μ ≤ B ^ 2)
    (hg_weak : Filter.Tendsto (fun j => ∫ x, inner ℝ (g_seq j x) (f x) ∂μ) Filter.atTop (nhds (∫ x, inner ℝ (g x) (f x) ∂μ))) :
    Filter.Tendsto (fun j => ∫ x, inner ℝ (g_seq j x) (f_seq j x) ∂μ) Filter.atTop (nhds (∫ x, inner ℝ (g x) (f x) ∂μ)) := by
  have hdiff0 : Filter.Tendsto (fun j => ∫ x, inner ℝ (g_seq j x) (f_seq j x - f x) ∂μ) Filter.atTop (nhds 0) := by
    have hrt0 : Filter.Tendsto (fun j => B * Real.sqrt (∫ x, ‖f_seq j x - f x‖ ^ 2 ∂μ)) Filter.atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hf_strong
      rw [Real.sqrt_zero] at h1; simpa using h1.const_mul B
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hrt0.eventually (gt_mem_nhds hε)] with j hj
    rw [Real.dist_eq, sub_zero]
    let dLp := ((hf_seq j).sub hf).toLp _
    let gLp := (hg_seq j).toLp _
    have hpair : ∫ x, inner ℝ (g_seq j x) (f_seq j x - f x) ∂μ = inner ℝ gLp dLp := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hg_seq j).coeFn_toLp, ((hf_seq j).sub hf).coeFn_toLp] with x h1 h2
      dsimp only [gLp, dLp]; rw [h1, h2, Pi.sub_apply]
    have hd_norm : ‖dLp‖ = Real.sqrt (∫ x, ‖f_seq j x - f x‖ ^ 2 ∂μ) := by
      have hsq : ‖dLp‖ ^ 2 = ∫ x, ‖f_seq j x - f x‖ ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (((hf_seq j).sub hf).coeFn_toLp.mono fun x hx => by
          dsimp only [dLp]; rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq])
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hg_norm : ‖gLp‖ ≤ B := by
      have hsq : ‖gLp‖ ^ 2 = ∫ x, ‖g_seq j x‖ ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae ((hg_seq j).coeFn_toLp.mono fun x hx => by
          dsimp only [gLp]; rw [hx, real_inner_self_eq_norm_sq])
      nlinarith [norm_nonneg gLp, hg_bd j]
    rw [hpair]
    calc |inner ℝ gLp dLp| ≤ ‖gLp‖ * ‖dLp‖ := abs_real_inner_le_norm gLp dLp
      _ ≤ B * ‖dLp‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = B * Real.sqrt (∫ x, ‖f_seq j x - f x‖ ^ 2 ∂μ) := by rw [hd_norm]
      _ < ε := hj
  have hsum := hdiff0.add hg_weak
  rw [zero_add] at hsum
  refine hsum.congr fun j => ?_
  have h1 : Integrable (fun x => inner ℝ (g_seq j x) (f_seq j x - f x)) μ :=
    memLp_integrable_inner (hg_seq j) ((hf_seq j).sub hf)
  have h2 : Integrable (fun x => inner ℝ (g_seq j x) (f x)) μ :=
    memLp_integrable_inner (hg_seq j) hf
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [← inner_add_right, sub_add_cancel])

set_option maxHeartbeats 800000 in
/-- Convergence of the rescaled compact-test coordinate `rescaledProjCoord sp (w j) x0 (t j)`
to `sp.P (ZH S).1`, implying `sp.lyapNorm (sp.P (ZH S).1) ≤ 1` when `S > 0`. -/
lemma rescaledProjCoord_tendsto_P_ZH
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a) (x0 : Space3)
    {r t S_seq : ℕ → ℝ} {S : ℝ} (hS : 0 < S)
    (hr_pos : ∀ j, 0 < r j) (ht_eq : ∀ j, t j = (r j) ^ 2 * S_seq j)
    (hS_pos_j : ∀ j, 0 < S_seq j) (hS_tend : Filter.Tendsto S_seq Filter.atTop (nhds S))
    {w : ℕ → ℝ → EnergySpace} {z_j : ℕ → Space3 → Space3} {zS : Space3 → Space3}
    {ZH_S : EnergySpace}
    (hzj_ae : ∀ j, z_j j =ᵐ[volume] fun y => (r j) ^ (1 - 2 * a) • (w j (t j)).1 (x0 + r j • y))
    (hZH_ae : (ZH_S.1 : Space3 → Space3) =ᵐ[volume] fun y => S ^ ((1 : ℝ) / 2 - a) • zS (Real.sqrt S • y))
    (hzj_bd : ∀ R : ℝ, 0 < R → ∃ M_R : ℝ, 0 ≤ M_R ∧ ∀ j,
      MemLp (z_j j) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧
      ∫ y in Metric.ball (0 : Space3) R, ‖z_j j y‖ ^ 2 ≤ M_R ^ 2)
    (hweak : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ (z_j j y) (η y)) Filter.atTop
        (nhds (∫ y : Space3, inner ℝ (zS y) (η y))))
    (hlyap_bd : ∀ j, sp.lyapNorm (rescaledProjCoord sp (w j) x0 (t j)) ≤ 1) :
    sp.lyapNorm (sp.P ZH_S.1) ≤ 1 := by
  -- Show each coordinate `∫ ⟨t_j^{1/2-a} w_j(t_j, x0 + √t_j y), tests k y⟩ dy → ∫ ⟨ZH_S.1 y, tests k y⟩ dy`.
  have hcoord_tend : ∀ k : Fin sp.proj.dim,
      Filter.Tendsto (fun j => ∫ y : Space3,
          inner ℝ ((t j) ^ ((1 : ℝ) / 2 - a) • (w j (t j)).1 (x0 + Real.sqrt (t j) • y)) (sp.proj.tests k y))
        Filter.atTop (nhds (∫ y : Space3, inner ℝ (ZH_S.1 y) (sp.proj.tests k y))) := by
    intro k
    let η0 : Space3 → Space3 := sp.proj.tests k
    have hη0_sm : ContDiff ℝ ∞ η0 := (sp.proj.tests_solenoidal k).1.1
    have hη0_supp : HasCompactSupport η0 := (sp.proj.tests_solenoidal k).1.2
    rcases hη0_supp.isCompact.isBounded.subset_closedBall (0 : Space3) with ⟨R0, hR0⟩
    let R : ℝ := max (R0 * (Real.sqrt S + 1)) 1 + 1
    have hR : 0 < R := by positivity
    rcases hzj_bd R hR with ⟨M_R, hMR_nn, hMR⟩
    -- Rewrite the `j`-th integral by change of variable `x = √(S_j) • y`!
    have hrew_j : ∀ j : ℕ,
        ∫ y : Space3, inner ℝ ((t j) ^ ((1 : ℝ) / 2 - a) • (w j (t j)).1 (x0 + Real.sqrt (t j) • y)) (η0 y) =
        (S_seq j) ^ (-(1 : ℝ) - a) * ∫ x : Space3, inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x)) := by
      intro j
      have hrj : 0 < r j := hr_pos j
      have hSj : 0 < S_seq j := hS_pos_j j
      have ht_pos : 0 < t j := by rw [ht_eq j]; positivity
      have hsqrt_t : Real.sqrt (t j) = r j * Real.sqrt (S_seq j) := by
        rw [ht_eq j, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrj.le]
      have hpow_t : (t j) ^ ((1 : ℝ) / 2 - a) = (S_seq j) ^ ((1 : ℝ) / 2 - a) * (r j) ^ (1 - 2 * a) := by
        rw [ht_eq j, Real.mul_rpow (sq_nonneg _) hSj.le, ← Real.rpow_natCast (r j) 2, ← Real.rpow_mul hrj.le, mul_comm]
        congr 2; norm_num; ring
      have hae_chg : (fun y : Space3 => inner ℝ ((t j) ^ ((1 : ℝ) / 2 - a) • (w j (t j)).1 (x0 + Real.sqrt (t j) • y)) (η0 y)) =ᵐ[volume]
          fun y => (S_seq j) ^ ((1 : ℝ) / 2 - a) * inner ℝ (z_j j (Real.sqrt (S_seq j) • y)) (η0 ((Real.sqrt (S_seq j))⁻¹ • (Real.sqrt (S_seq j) • y))) := by
        have hqmp : QuasiMeasurePreserving (fun y : Space3 => Real.sqrt (S_seq j) • y) volume volume :=
          ⟨(continuous_const_smul _).measurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 => by
            rw [Measure.map_apply (continuous_const_smul _).measurable hE]
            have hpre : (fun y : Space3 => Real.sqrt (S_seq j) • y) ⁻¹' E = (Real.sqrt (S_seq j))⁻¹ • E := by
              ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
              constructor
              · intro hy; exact ⟨Real.sqrt (S_seq j) • y, hy, by rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hSj).ne', one_smul]⟩
              · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hSj).ne', one_smul]
            rw [hpre, Measure.addHaar_smul, hE0, mul_zero]⟩
        filter_upwards [hqmp.ae (hzj_ae j)] with y hy
        rw [hy, ← real_inner_smul_left, smul_smul, ← hpow_t, hsqrt_t, mul_smul,
          inv_smul_smul₀ (Real.sqrt_pos.mpr hSj).ne' y]
      rw [integral_congr_ae hae_chg, integral_const_mul,
        space3_smul_integral (f := fun x => inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x)))
          (Real.sqrt (S_seq j)) (Real.sqrt_pos.mpr hSj), smul_eq_mul, ← mul_assoc]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hSj.le, ← Real.rpow_add hSj]
      congr 1; norm_num; ring
    have hrew_lim : ∫ y : Space3, inner ℝ (ZH_S.1 y) (η0 y) =
        S ^ (-(1 : ℝ) - a) * ∫ x : Space3, inner ℝ (zS x) (η0 ((Real.sqrt S)⁻¹ • x)) := by
      have hae : (fun y : Space3 => inner ℝ (ZH_S.1 y) (η0 y)) =ᵐ[volume]
          fun y => S ^ ((1 : ℝ) / 2 - a) * inner ℝ (zS (Real.sqrt S • y)) (η0 ((Real.sqrt S)⁻¹ • (Real.sqrt S • y))) := by
        filter_upwards [hZH_ae] with y hy
        rw [hy, real_inner_smul_left, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hS).ne', one_smul]
      rw [integral_congr_ae hae, integral_const_mul,
        space3_smul_integral (f := fun x => inner ℝ (zS x) (η0 ((Real.sqrt S)⁻¹ • x)))
          (Real.sqrt S) (Real.sqrt_pos.mpr hS), smul_eq_mul, ← mul_assoc]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS.le, ← Real.rpow_add hS]
      congr 1; norm_num; ring
    -- Show `∫ ⟨z_j j x, η0 (x / √S_j)⟩ → ∫ ⟨zS x, η0 (x / √S)⟩` by uniform continuity of `η0`!
    let ηS : Space3 → Space3 := fun x => η0 ((Real.sqrt S)⁻¹ • x)
    have hηS : IsSmoothCompactVec ηS :=
      ⟨hη0_sm.comp ((Real.sqrt S)⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff,
        hη0_supp.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hS).ne')).unit)⟩
    have hpair_tend : Filter.Tendsto (fun j => ∫ x : Space3, inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x)))
        Filter.atTop (nhds (∫ x : Space3, inner ℝ (zS x) (ηS x))) := by
      have hmain := hweak ηS hηS
      have hdiff0 : Filter.Tendsto (fun j =>
          (∫ x : Space3, inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x))) -
          (∫ x : Space3, inner ℝ (z_j j x) (ηS x))) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let volR : ℝ := (volume (Metric.ball (0 : Space3) R)).toReal
        have hvolR_nn : 0 ≤ volR := ENNReal.toReal_nonneg
        let δ0 : ℝ := ε / ((M_R + 1) * (Real.sqrt volR + 1))
        have hδ0 : 0 < δ0 := by positivity
        -- Uniform continuity of `η0` on compact `closedBall 0 (R0 + 1)` (actually globally since compact support!).
        have huc := (isCompact_closedBall (0 : Space3) (R0 + 2)).uniformContinuousOn_of_continuous hη0_sm.continuous.continuousOn
        rcases Metric.uniformContinuousOn_iff.mp huc δ0 hδ0 with ⟨ρ, hρ, hρ_bd⟩
        have hsqrt_tend : Filter.Tendsto (fun j => Real.sqrt (S_seq j)) Filter.atTop (nhds (Real.sqrt S)) :=
          (Real.continuous_sqrt.tendsto S).comp hS_tend
        have hinv_tend : Filter.Tendsto (fun j => (Real.sqrt (S_seq j))⁻¹) Filter.atTop (nhds (Real.sqrt S)⁻¹) :=
          hsqrt_tend.inv₀ (Real.sqrt_pos.mpr hS).ne'
        have hev1 : ∀ᶠ j in Filter.atTop, Real.sqrt (S_seq j) < Real.sqrt S + 1 :=
          hsqrt_tend.eventually (gt_mem_nhds (by linarith))
        have hev2 : ∀ᶠ j in Filter.atTop, |(Real.sqrt (S_seq j))⁻¹ - (Real.sqrt S)⁻¹| * R < min ρ 1 := by
          have h0 : Filter.Tendsto (fun j => |(Real.sqrt (S_seq j))⁻¹ - (Real.sqrt S)⁻¹| * R) Filter.atTop (nhds 0) := by
            have ha := (hinv_tend.sub (tendsto_const_nhds (x := (Real.sqrt S)⁻¹))).abs.mul_const R; simpa using ha
          exact h0.eventually (gt_mem_nhds (lt_min hρ zero_lt_one))
        filter_upwards [hev1, hev2] with j hj1 hj2
        rw [Real.dist_eq, sub_zero]
        have hsupp_j : ∀ x : Space3, x ∉ Metric.ball (0 : Space3) R →
            η0 ((Real.sqrt (S_seq j))⁻¹ • x) = 0 ∧ ηS x = 0 := fun x hx => by
          have hx_ge : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
          have h1 : (Real.sqrt (S_seq j))⁻¹ • x ∉ tsupport η0 := fun hm => by
            have hb := hR0 hm; rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hb
            have h1' : ‖x‖ ≤ R0 * Real.sqrt (S_seq j) := by
              have := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (S_seq j))
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hS_pos_j j)).ne', one_mul] at this
              linarith
            have hR0_nn : 0 ≤ R0 := le_trans (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg x)) hb
            have h2' : R0 * Real.sqrt (S_seq j) ≤ R0 * (Real.sqrt S + 1) := mul_le_mul_of_nonneg_left hj1.le hR0_nn
            dsimp [R] at hx_ge; linarith [le_max_left (R0 * (Real.sqrt S + 1)) 1]
          have h2 : (Real.sqrt S)⁻¹ • x ∉ tsupport η0 := fun hm => by
            have hb := hR0 hm; rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hb
            have h1' : ‖x‖ ≤ R0 * Real.sqrt S := by
              have := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg S)
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hS).ne', one_mul] at this
              linarith
            have hR0_nn : 0 ≤ R0 := le_trans (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg x)) hb
            dsimp [R] at hx_ge; linarith [le_max_left (R0 * (Real.sqrt S + 1)) 1]
          exact ⟨image_eq_zero_of_notMem_tsupport h1, show η0 ((Real.sqrt S)⁻¹ • x) = 0 from image_eq_zero_of_notMem_tsupport h2⟩
        have hdiff_pt : ∀ x ∈ Metric.ball (0 : Space3) R, ‖η0 ((Real.sqrt (S_seq j))⁻¹ • x) - ηS x‖ ≤ δ0 := fun x hx => by
          have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
          have hdist_arg : dist ((Real.sqrt (S_seq j))⁻¹ • x) ((Real.sqrt S)⁻¹ • x) < min ρ 1 := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx_lt.le (abs_nonneg _)) hj2
          by_cases h1 : (Real.sqrt (S_seq j))⁻¹ • x ∈ Metric.closedBall (0 : Space3) (R0 + 2)
          · by_cases h2 : (Real.sqrt S)⁻¹ • x ∈ Metric.closedBall (0 : Space3) (R0 + 2)
            · simpa [dist_eq_norm, ηS] using (hρ_bd _ h1 _ h2 (lt_of_lt_of_le hdist_arg (min_le_left _ _))).le
            · -- Both points are outside `closedBall 0 R0` since their distance is `< 1`!
              have hnot2 : (Real.sqrt S)⁻¹ • x ∉ tsupport η0 := fun hm =>
                h2 (Metric.closedBall_subset_closedBall (by linarith) (hR0 hm))
              have hnot1 : (Real.sqrt (S_seq j))⁻¹ • x ∉ tsupport η0 := fun hm => by
                have hb1 := hR0 hm; rw [Metric.mem_closedBall, dist_zero_right] at hb1
                apply h2; rw [Metric.mem_closedBall, dist_zero_right]
                have hd1 : ‖(Real.sqrt S)⁻¹ • x - (Real.sqrt (S_seq j))⁻¹ • x‖ < 1 := by
                  rw [norm_sub_rev]; exact lt_of_lt_of_le (by simpa [dist_eq_norm] using hdist_arg) (min_le_right _ _)
                have htri : ‖(Real.sqrt S)⁻¹ • x‖ ≤ ‖(Real.sqrt (S_seq j))⁻¹ • x‖ + ‖(Real.sqrt S)⁻¹ • x - (Real.sqrt (S_seq j))⁻¹ • x‖ := by
                  calc _ = ‖(Real.sqrt (S_seq j))⁻¹ • x + ((Real.sqrt S)⁻¹ • x - (Real.sqrt (S_seq j))⁻¹ • x)‖ := by abel_nf
                    _ ≤ _ := norm_add_le _ _
                linarith
              rw [image_eq_zero_of_notMem_tsupport hnot1,
                show ηS x = 0 from image_eq_zero_of_notMem_tsupport (f := η0) hnot2, sub_self, norm_zero]
              exact hδ0.le
          · have hnot1 : (Real.sqrt (S_seq j))⁻¹ • x ∉ tsupport η0 := fun hm =>
              h1 (Metric.closedBall_subset_closedBall (by linarith) (hR0 hm))
            have hnot2 : (Real.sqrt S)⁻¹ • x ∉ tsupport η0 := fun hm => by
              have hb2 := hR0 hm; rw [Metric.mem_closedBall, dist_zero_right] at hb2
              apply h1; rw [Metric.mem_closedBall, dist_zero_right]
              have hd1 : ‖(Real.sqrt (S_seq j))⁻¹ • x - (Real.sqrt S)⁻¹ • x‖ < 1 :=
                lt_of_lt_of_le (by simpa [dist_eq_norm] using hdist_arg) (min_le_right _ _)
              have htri : ‖(Real.sqrt (S_seq j))⁻¹ • x‖ ≤ ‖(Real.sqrt S)⁻¹ • x‖ + ‖(Real.sqrt (S_seq j))⁻¹ • x - (Real.sqrt S)⁻¹ • x‖ := by
                calc _ = ‖(Real.sqrt S)⁻¹ • x + ((Real.sqrt (S_seq j))⁻¹ • x - (Real.sqrt S)⁻¹ • x)‖ := by abel_nf
                  _ ≤ _ := norm_add_le _ _
              linarith
            rw [image_eq_zero_of_notMem_tsupport hnot1,
              show ηS x = 0 from image_eq_zero_of_notMem_tsupport (f := η0) hnot2, sub_self, norm_zero]
            exact hδ0.le
        -- Rewrite the difference as an integral over `B_R` and apply Cauchy-Schwarz!
        have heq_B : (∫ x : Space3, inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x))) -
            (∫ x : Space3, inner ℝ (z_j j x) (ηS x)) =
            ∫ x in Metric.ball (0 : Space3) R, inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x) - ηS x) := by
          have h1 : ∫ x : Space3, inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x)) =
              ∫ x in Metric.ball (0 : Space3) R, inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x)) := by
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ Metric.ball (0 : Space3) R
            · simp [Set.indicator, hx]
            · simp [Set.indicator, hx, (hsupp_j x hx).1]
          have h2 : ∫ x : Space3, inner ℝ (z_j j x) (ηS x) =
              ∫ x in Metric.ball (0 : Space3) R, inner ℝ (z_j j x) (ηS x) := by
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ Metric.ball (0 : Space3) R
            · simp [Set.indicator, hx]
            · simp [Set.indicator, hx, (hsupp_j x hx).2]
          have hηj_mem : MemLp (fun x => η0 ((Real.sqrt (S_seq j))⁻¹ • x)) 2 volume :=
            (hη0_sm.continuous.comp (continuous_const_smul _)).memLp_of_hasCompactSupport
              (hη0_supp.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hS_pos_j j)).ne')).unit))
          have hηS_mem : MemLp ηS 2 volume := hηS.1.continuous.memLp_of_hasCompactSupport hηS.2
          have hi1 : IntegrableOn (fun x => inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x))) (Metric.ball (0 : Space3) R) :=
            memLp_integrable_inner (hMR j).1 (hηj_mem.restrict (Metric.ball (0 : Space3) R))
          have hi2 : IntegrableOn (fun x => inner ℝ (z_j j x) (ηS x)) (Metric.ball (0 : Space3) R) :=
            memLp_integrable_inner (hMR j).1 (hηS_mem.restrict (Metric.ball (0 : Space3) R))
          rw [h1, h2, ← integral_sub hi1 hi2]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x => (inner_sub_right _ _ _).symm)
        rw [heq_B]
        let μR := volume.restrict (Metric.ball (0 : Space3) R)
        have hηj_mem' : MemLp (fun x => η0 ((Real.sqrt (S_seq j))⁻¹ • x)) 2 volume :=
          (hη0_sm.continuous.comp (continuous_const_smul _)).memLp_of_hasCompactSupport
            (hη0_supp.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hS_pos_j j)).ne')).unit))
        have hηS_mem' : MemLp ηS 2 volume := hηS.1.continuous.memLp_of_hasCompactSupport hηS.2
        have hd_mem : MemLp (fun x => η0 ((Real.sqrt (S_seq j))⁻¹ • x) - ηS x) 2 μR :=
          (hηj_mem'.sub hηS_mem').restrict (Metric.ball (0 : Space3) R)
        let zLp := (hMR j).1.toLp (z_j j)
        let dLp := hd_mem.toLp _
        have hpair_d : ∫ x in Metric.ball (0 : Space3) R, inner ℝ (z_j j x) (η0 ((Real.sqrt (S_seq j))⁻¹ • x) - ηS x) = inner ℝ zLp dLp := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [(hMR j).1.coeFn_toLp, hd_mem.coeFn_toLp] with x h1 h2
          dsimp only [zLp, dLp]; rw [h1, h2]
        have hz_n : ‖zLp‖ ≤ M_R := by
          have hsq : ‖zLp‖ ^ 2 = ∫ x in Metric.ball (0 : Space3) R, ‖z_j j x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            exact integral_congr_ae ((hMR j).1.coeFn_toLp.mono fun x hx => by
              dsimp only [zLp]; rw [hx, real_inner_self_eq_norm_sq])
          nlinarith [norm_nonneg zLp, (hMR j).2]
        have hd_n : ‖dLp‖ ≤ δ0 * Real.sqrt volR := by
          have hsq : ‖dLp‖ ^ 2 ≤ (δ0 * Real.sqrt volR) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt hvolR_nn]
            have hconst : ∫ _ in Metric.ball (0 : Space3) R, δ0 ^ 2 = δ0 ^ 2 * volR := by
              rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
            have hsq_d := (memLp_two_iff_integrable_sq_norm hd_mem.aestronglyMeasurable).mp hd_mem
            calc ∫ x in Metric.ball (0 : Space3) R, inner ℝ (dLp x) (dLp x)
                = ∫ x in Metric.ball (0 : Space3) R, ‖η0 ((Real.sqrt (S_seq j))⁻¹ • x) - ηS x‖ ^ 2 :=
                  integral_congr_ae (hd_mem.coeFn_toLp.mono fun x hx => by
                    dsimp only [dLp]; rw [hx, real_inner_self_eq_norm_sq])
              _ ≤ ∫ _ in Metric.ball (0 : Space3) R, δ0 ^ 2 :=
                  setIntegral_mono_on hsq_d (integrableOn_const_lt_top _ measure_ball_lt_top) measurableSet_ball
                    fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hdiff_pt x hx) 2
              _ = δ0 ^ 2 * volR := hconst
          nlinarith [norm_nonneg dLp, mul_nonneg hδ0.le (Real.sqrt_nonneg volR)]
        rw [hpair_d]
        calc |inner ℝ zLp dLp| ≤ ‖zLp‖ * ‖dLp‖ := abs_real_inner_le_norm zLp dLp
          _ ≤ M_R * (δ0 * Real.sqrt volR) := mul_le_mul hz_n hd_n (norm_nonneg _) hMR_nn
          _ < ε := by
              dsimp [δ0]
              have hpos : 0 < (M_R + 1) * (Real.sqrt volR + 1) := by positivity
              have hlt : M_R * Real.sqrt volR < (M_R + 1) * (Real.sqrt volR + 1) := by nlinarith [Real.sqrt_nonneg volR]
              calc M_R * (ε / ((M_R + 1) * (Real.sqrt volR + 1)) * Real.sqrt volR)
                  = (M_R * Real.sqrt volR / ((M_R + 1) * (Real.sqrt volR + 1))) * ε := by field_simp [hpos.ne']
                _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr hlt) hε
                _ = ε := one_mul ε
      simpa using hdiff0.add hmain
    have hpow_tend : Filter.Tendsto (fun j => (S_seq j) ^ (-(1 : ℝ) - a)) Filter.atTop (nhds (S ^ (-(1 : ℝ) - a))) :=
      hS_tend.rpow_const (Or.inl hS.ne')
    rw [hrew_lim]
    exact (hpow_tend.mul hpair_tend).congr fun j => (hrew_j j).symm
  have hP_tend : Filter.Tendsto (fun j => rescaledProjCoord sp (w j) x0 (t j)) Filter.atTop (nhds (sp.P ZH_S.1)) := by
    unfold rescaledProjCoord SpectralSplitAt.P CompactTestProjection.apply
    exact tendsto_finsetSum Finset.univ fun k _ => (hcoord_tend k).smul_const (sp.proj.basis k)
  exact le_of_tendsto (((continuous_lyapNorm sp).tendsto (sp.P ZH_S.1)).comp hP_tend) (Filter.Eventually.of_forall hlyap_bd)

end NavierStokesPrevalence
