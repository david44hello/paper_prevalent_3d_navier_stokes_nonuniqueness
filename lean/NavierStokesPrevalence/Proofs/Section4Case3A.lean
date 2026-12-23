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

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Case 3 Subcase 3a (`σ = S`) Contradiction & Shared Spatial-Cutoff Helpers -/

/-- Standard smooth compactly supported spatial cutoff `χ` on `ℝ³` (`0 ≤ χ ≤ 1`, `χ = 1` on `B_1`,
`tsupport χ ⊆ B_3`) extended constantly in time on `[0, 1]` by `φ(s, y) = bump_t s * χ y`. -/
lemma exists_spatial_local_energy_cutoff :
    ∃ (χ : Space3 → ℝ) (φ : ℝ × Space3 → ℝ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y : Space3, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ Metric.ball (0 : Space3) 1, χ y = 1) ∧
      tsupport χ ⊆ Metric.ball (0 : Space3) 3 ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : Space3, φ (s, y) = χ y) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ y : Space3, timeDerivScalar φ s y = 0) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ y : Space3, laplacianScalar (fun z => φ (s, z)) y = laplacianScalar χ y) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ y : Space3, gradScalar (fun z => φ (s, z)) y = gradScalar χ y) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ y : Space3, ∀ k : Fin 3,
        partialDerivScalar k (fun z => φ (s, z)) y = partialDerivScalar k χ y) := by
  let bump : ContDiffBump (0 : Space3) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let bump_t : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let χ : Space3 → ℝ := bump
  let φ : ℝ × Space3 → ℝ := fun tx => bump_t tx.1 * χ tx.2
  have hbt_one : ∀ s ∈ Set.Icc (0 : ℝ) 1, bump_t s = 1 := fun s hs =>
    bump_t.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2]))
  refine ⟨χ, φ, bump.contDiff, bump.hasCompactSupport,
    fun y => ⟨bump.nonneg, bump.le_one⟩,
    fun y hy => bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),
    by rw [bump.tsupport_eq]; exact Metric.closedBall_subset_ball (by norm_num),
    (bump_t.contDiff.comp contDiff_fst).mul (bump.contDiff.comp contDiff_snd),
    HasCompactSupport.of_support_subset_isCompact (bump_t.hasCompactSupport.isCompact.prod bump.hasCompactSupport.isCompact)
      (fun tx htx => ⟨subset_tsupport bump_t fun h0 => htx (by simp [φ, h0]), subset_tsupport χ fun h0 => htx (by simp [φ, h0])⟩),
    fun s hs y => by simp [φ, hbt_one s hs], ?_, ?_, ?_, ?_⟩
  · intro s hs y
    have hev : (fun t' : ℝ => φ (t', y)) =ᶠ[𝓝 s] (fun _ => χ y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t' ht'
      simp [φ, hbt_one t' (Set.Ioo_subset_Icc_self ht')]
    unfold timeDerivScalar; rw [hev.deriv_eq]; simp
  · intro s hs y
    have heq : (fun z : Space3 => φ (s, z)) = χ := funext fun z => by simp [φ, hbt_one s (Set.Ioo_subset_Icc_self hs)]
    rw [heq]
  · intro s hs y
    have heq : (fun z : Space3 => φ (s, z)) = χ := funext fun z => by simp [φ, hbt_one s (Set.Ioo_subset_Icc_self hs)]
    rw [heq]
  · intro s hs y k
    have heq : (fun z : Space3 => φ (s, z)) = χ := funext fun z => by simp [φ, hbt_one s (Set.Ioo_subset_Icc_self hs)]
    rw [heq]

set_option maxHeartbeats 1200000 in
/-- Subcase 3a (`σ_j → σ` and `S_j → σ`, i.e., `S = σ`): every time-integral term on `(σ_j, s_end)`
vanishes as `j → ∞`, leaving `M² ≤ (3 / 2) * (2 / c1)² < M²`. -/
lemma case3a_sigma_eq_S_contradiction
    (c : CIJPProfileData) (ns : MollifiedNSFacts)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (g : EnergySpace) (i0 : Fin m)
    (hg0 : CenteredBound g (cfg.centers i0))
    {c1 : ℝ} (hc1 : 0 < c1) (hlyap_l : ∀ v : sp.F, c1 * ‖v‖ ≤ sp.lyapNorm v)
    {M σ : ℝ} (hM : 0 < M) (hM_gt : (3 / 2 : ℝ) * (2 / c1) ^ 2 < M ^ 2)
    {b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1} {ε h t r : ℕ → ℝ} {f : ℕ → Fin m → sp.F}
    {f_lim : sp.F}
    {w0 : ℕ → EnergySpace} {w : ℕ → ℝ → EnergySpace}
    {gradW : ℕ → ℝ → Space3 → Fin 3 → Space3} {p_raw : ℕ → ℝ → Space3 → ℝ}
    (hparams : ∀ j, 0 < ε j ∧ ε j < t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j))
    (hr_ge : ∀ j, Real.sqrt (t j) ≤ r j) (hr_le1 : ∀ j, r j ≤ 1)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds 0))
    (hσ_tend : Filter.Tendsto (fun j => ε j / (r j) ^ 2) Filter.atTop (nhds σ))
    (hS_tend : Filter.Tendsto (fun j => t j / (r j) ^ 2) Filter.atTop (nhds σ))
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hf_tend : Filter.Tendsto (fun j => f j i0) Filter.atTop (nhds f_lim))
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))
    (hreg : ∀ j, IsRegularizedSolution ker (multiApproxProfile c θ cfg (b j))
      (multiDefectTensor c θ cfg (b j)) (w0 j) (ε j) (h j) (w j) (gradW j) (p_raw j))
    (hboot : ∀ j, ∀ k : Fin m, ∀ q ∈ Set.Icc (ε j) (t j),
      supCenteredEnergy (w j) (gradW j) (cfg.centers k) a (ε j) q ≤ M ^ 2)
    (hE_lim : Filter.Tendsto (fun j => centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (t j))
      Filter.atTop (nhds (M ^ 2))) :
    False := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have h2_2d_pos : 0 < 2 - 2 * d := by dsimp [d]; linarith
  have ha_23 : (23 / 100 : ℝ) < a := lt_of_le_of_lt c.lam_bounds.1 ha1
  have hr_pos : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans (hparams j).1 (hparams j).2.1)) (hr_ge j)
  let σ_seq : ℕ → ℝ := fun j => ε j / (r j) ^ 2
  let S_seq : ℕ → ℝ := fun j => t j / (r j) ^ 2
  have hσ_nn : 0 ≤ σ := ge_of_tendsto hσ_tend (Filter.Eventually.of_forall fun j => div_nonneg (hparams j).1.le (sq_nonneg _))
  rcases exists_spatial_local_energy_cutoff with ⟨χ, φ, hχ_sm, hχ_supp, hχ_01, hχ_1, hχ_sub3,
    hφ_sm, hφ_supp, hφ_eq, hφ_td0, hφ_lap, hφ_grad, hφ_pd⟩
  rcases rescaled_single_step_pde_and_bounds c ns θ ker cfg ha1 ha2 i0 with ⟨C_G, C_D, hC_G, hC_D, hstep⟩
  rcases rescaled_nonlinear_local_energy_decay ns ker ha_23 ha2 hM χ hχ_sm hχ_supp with ⟨C_nl_err, hC_nl_err, hnl_decay⟩
  -- Derivative bounds on `χ`.
  have hΔχ_cont : Continuous (laplacianScalar χ) := by
    change Continuous (fun x => ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k χ) x)
    refine continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => ?_
    have h1 : ContDiff ℝ ∞ (fun y => partialDerivScalar k χ y) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hχ_sm.fderiv_right (by simp))
    exact (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp (h1.continuous_fderiv (by simp))
  have hΔχ_supp : HasCompactSupport (laplacianScalar χ) := by
    refine HasCompactSupport.of_support_subset_isCompact hχ_supp.isCompact ?_
    intro x hx; by_contra hnot
    have h0 : laplacianScalar χ x = 0 := by
      unfold laplacianScalar; refine Finset.sum_eq_zero fun k _ => ?_
      have hev2 : partialDerivScalar k χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
        have hevy : χ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        unfold partialDerivScalar; rw [hevy.fderiv_eq]; simp
      change fderiv ℝ (partialDerivScalar k χ) x (basis3 k) = 0; rw [hev2.fderiv_eq]; simp
    exact hx h0
  rcases hΔχ_supp.isCompact.exists_bound_of_continuousOn hΔχ_cont.continuousOn with ⟨MΔ0, hMΔ0⟩
  let MΔ : ℝ := max MΔ0 0
  have hMΔ_bd : ∀ y : Space3, |laplacianScalar χ y| ≤ MΔ := fun y => by
    by_cases hy : y ∈ tsupport (laplacianScalar χ)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMΔ0 y hy) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact le_max_right _ _
  have hΔχ_sub3 : tsupport (laplacianScalar χ) ⊆ Metric.ball (0 : Space3) 3 := by
    refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport χ)) hχ_sub3
    intro x hx; by_contra hnot
    have h0 : laplacianScalar χ x = 0 := by
      unfold laplacianScalar; refine Finset.sum_eq_zero fun k _ => ?_
      have hev2 : partialDerivScalar k χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
        have hevy : χ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        unfold partialDerivScalar; rw [hevy.fderiv_eq]; simp
      change fderiv ℝ (partialDerivScalar k χ) x (basis3 k) = 0; rw [hev2.fderiv_eq]; simp
    exact hx h0
  have hgradχ_cont : Continuous (gradScalar χ) := continuous_gradScalar_of_smooth hχ_sm
  rcases (hasCompactSupport_gradScalar ⟨hχ_sm, hχ_supp⟩).isCompact.exists_bound_of_continuousOn hgradχ_cont.continuousOn with ⟨Mg0, hMg0⟩
  let Mg : ℝ := max Mg0 0
  have hMg_bd : ∀ y : Space3, ‖gradScalar χ y‖ ≤ Mg := fun y => by
    by_cases hy : y ∈ tsupport (gradScalar χ)
    · exact le_trans (hMg0 y hy) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _
  have hgradχ_sub3 : tsupport (gradScalar χ) ⊆ Metric.ball (0 : Space3) 3 := by
    refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport χ)) hχ_sub3
    intro x hx; by_contra hnot
    have hev : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : gradScalar χ x = 0 := by
      ext i; unfold gradScalar partialDerivScalar; simp only [WithLp.equiv_symm_apply]; rw [hev.fderiv_eq]; simp
    exact hx h0
  -- Uniform bound on the `G_sc` + `p_G` + `Δχ` + nonlinear RHS error at EVERY `j`!
  let err_seq : ℕ → ℝ := fun j =>
    (1 / 2 : ℝ) * MΔ * M ^ 2 * (3 : ℝ) ^ (2 * d) * (S_seq j - σ_seq j) +
    (1 + Mg + Mg * Real.sqrt ns.C_CZ2) * (M * (3 : ℝ) ^ d) *
      Real.sqrt (C_G * (M ^ 2 * ((S_seq j) ^ d - (σ_seq j) ^ d) + (r j) ^ (2 - 2 * d) * (S_seq j - σ_seq j))) +
    2 * C_nl_err * (r j) ^ (2 * a)
  have herr_tend : Filter.Tendsto err_seq Filter.atTop (nhds 0) := by
    have hdiff0 : Filter.Tendsto (fun j => S_seq j - σ_seq j) Filter.atTop (nhds 0) := by
      simpa using hS_tend.sub hσ_tend
    have hpow_d0 : Filter.Tendsto (fun j => (S_seq j) ^ d - (σ_seq j) ^ d) Filter.atTop (nhds 0) := by
      have h1 := ((Real.continuous_rpow_const hd_pos.le).tendsto σ).comp hS_tend
      have h2 := ((Real.continuous_rpow_const hd_pos.le).tendsto σ).comp hσ_tend
      simpa using h1.sub h2
    have hr2d0 : Filter.Tendsto (fun j => (r j) ^ (2 - 2 * d)) Filter.atTop (nhds 0) := by
      have h1 := ((Real.continuous_rpow_const h2_2d_pos.le).tendsto 0).comp hr_tend
      rwa [Real.zero_rpow h2_2d_pos.ne'] at h1
    have hr2a0 : Filter.Tendsto (fun j => (r j) ^ (2 * a)) Filter.atTop (nhds 0) := by
      have h1 := ((Real.continuous_rpow_const (by linarith [c.lam_bounds.1] : 0 ≤ 2 * a)).tendsto 0).comp hr_tend
      rwa [Real.zero_rpow (by linarith [c.lam_bounds.1])] at h1
    have hinside0 : Filter.Tendsto (fun j => C_G * (M ^ 2 * ((S_seq j) ^ d - (σ_seq j) ^ d) + (r j) ^ (2 - 2 * d) * (S_seq j - σ_seq j)))
        Filter.atTop (nhds 0) := by
      simpa using ((hpow_d0.const_mul (M ^ 2)).add (hr2d0.mul hdiff0)).const_mul C_G
    have hrt0 : Filter.Tendsto (fun j => Real.sqrt (C_G * (M ^ 2 * ((S_seq j) ^ d - (σ_seq j) ^ d) + (r j) ^ (2 - 2 * d) * (S_seq j - σ_seq j))))
        Filter.atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hinside0
      rwa [Real.sqrt_zero] at h1
    simpa [err_seq] using ((hdiff0.const_mul _).add (hrt0.const_mul _)).add (hr2a0.const_mul _)
  -- Initial energy term `(1/2) ∫ χ |z_j(σ_j)|²` has limsup `≤ (1/2) (2 / c1)²`!
  let z_σ : Space3 → Space3 := fun y =>
    if hσ : 0 < σ then σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) else 0
  have hinit_tend := rescaled_initial_trace_strong ha1 ha2 sp ker cfg g i0 hg0
    (fun j => (hparams j).1) hr_pos
    (fun j => le_trans (hparams j).2.1.le (by have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2; rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this))
    hr_tend hσ_tend hf_bd hf_tend hw0 3 (by norm_num)
  have hz_σ_norm_le : ∫ y in Metric.ball (0 : Space3) 3, ‖z_σ y‖ ^ 2 ≤ (2 / c1) ^ 2 := by
    by_cases hσ : 0 < σ
    · have hσ_le1 : σ ≤ 1 := le_of_tendsto hσ_tend (Filter.Eventually.of_forall fun j => by
        rw [div_le_one (sq_pos_of_pos (hr_pos j))]
        exact le_trans (hparams j).2.1.le (by have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2; rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this))
      have hfl_norm : ‖f_lim‖ ≤ 2 / c1 := by
        refine le_of_tendsto hf_tend.norm (Filter.Eventually.of_forall fun j => ?_)
        rw [le_div_iff₀ hc1, mul_comm]; exact le_trans (hlyap_l (f j i0)) (hf_bd j i0)
      have hpt_z : (fun y : Space3 => ‖z_σ y‖ ^ 2) =
          fun y => (σ ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖(sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)‖ ^ 2 := by
        ext y; simp only [z_σ, hσ, ↓reduceDIte, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hσ.le _), mul_pow]
      have hz_sq_int : Integrable (fun y : Space3 => ‖z_σ y‖ ^ 2) volume := by
        rw [hpt_z]
        exact (((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable).mp
          (Lp.memLp (sp.embed f_lim).1)).comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hσ).ne')).const_mul _
      have hpow_σ : (σ ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt σ) ^ (3 : ℝ) = σ ^ d := by
        rw [← Real.rpow_natCast (σ ^ _) 2, ← Real.rpow_mul hσ.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ]
        congr 1; dsimp [d]; norm_num; ring
      calc ∫ y in Metric.ball (0 : Space3) 3, ‖z_σ y‖ ^ 2
          ≤ ∫ y : Space3, ‖z_σ y‖ ^ 2 := setIntegral_le_integral hz_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ = (σ ^ (a - (1 / 2 : ℝ))) ^ 2 * ((Real.sqrt σ) ^ (3 : ℝ) * ‖sp.embed f_lim‖ ^ 2) := by
            rw [hpt_z, integral_const_mul,
              space3_smul_integral (Real.sqrt σ)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hσ)) (fun z => ‖(sp.embed f_lim).1 z‖ ^ 2),
              smul_eq_mul, Real.inv_rpow (Real.sqrt_nonneg σ), Real.rpow_neg (Real.sqrt_nonneg σ), inv_inv,
              ← energySpace_norm_sq_eq' (sp.embed f_lim)]
        _ = σ ^ d * ‖f_lim‖ ^ 2 := by rw [← mul_assoc, hpow_σ, sp.embed.norm_map]
        _ ≤ 1 * (2 / c1) ^ 2 := mul_le_mul (Real.rpow_le_one hσ.le hσ_le1 hd_pos.le)
            (pow_le_pow_left₀ (norm_nonneg _) hfl_norm 2) (sq_nonneg _) zero_le_one
        _ = (2 / c1) ^ 2 := one_mul _
    · have h0 : ∀ y : Space3, z_σ y = 0 := fun y => by simp [z_σ, hσ]
      simp [h0]; positivity
  -- Bound `E_{r_j}(t_j)` for every `j` via `hstep` + `hnl_decay` + `exists_joint_rieszPressure_L2`!
  have hE_le : ∀ j : ℕ, centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (t j) ≤
      (3 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) 3, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2) +
      3 * err_seq j + 1 / ((j : ℝ) + 1) := by
    intro j
    have hst := hstep (b j) M (ε j) (h j) (t j) (r j) (w0 j) (w j) (gradW j) (p_raw j)
      hM (hparams j).1 (hparams j).2.1 (hparams j).2.2.1 (hparams j).2.2.2.1 (hparams j).2.2.2.2
      (hr_ge j) (hr_le1 j) (hreg j) (hboot j)
    rcases hst with ⟨z_rep, hzH_cont, hz_rep_mem, hz_rep_ae, hgradZ_mem, hgradZ_weak, hE_eq,
      hz_ball_bd, hgrad_ball_bd, hG_sc_mem, hG_int_bd, _, hp_sc_mem, _, hp_sc_riesz, hlei⟩
    let σj := σ_seq j
    let Sj := S_seq j
    have hσj_pos : 0 < σj := div_pos (hparams j).1 (sq_pos_of_pos (hr_pos j))
    have hσj_lt : σj < Sj := div_lt_div_of_pos_right (hparams j).2.1 (sq_pos_of_pos (hr_pos j))
    have hSj_le1 : Sj ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (hr_pos j))]
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2
      rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this
    have hhr_pos : 0 < h j / r j := div_pos (hparams j).2.2.2.1 (hr_pos j)
    have hhr_le1 : h j / r j ≤ 1 := by
      rw [div_le_one (hr_pos j)]
      exact le_trans (hparams j).2.2.2.2 (le_trans (Real.sqrt_le_sqrt (hparams j).2.1.le) (hr_ge j))
    let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
      outerProd (z_rep s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
      outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep s y) i k +
      (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
    let p_sc : ℝ → Space3 → ℝ := fun s y => (r j) ^ (2 - 2 * a) * p_raw j ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
    let gradZ : ℝ → Space3 → Fin 3 → Space3 := fun s y k => (r j) ^ (2 - 2 * a) • gradW j ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) k
    rcases exists_joint_rieszPressure_L2 ns hσj_lt G_sc hG_sc_mem with ⟨p_G, hpG_mem, hpG_ae, hpG_bd⟩
    let p_B : ℝ → Space3 → ℝ := fun s y => p_sc s y - p_G s y
    have hpB_mem : MemLp (fun tx : ℝ × Space3 => p_B tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo σj Sj)).prod (volume : Measure Space3)) := hp_sc_mem.sub hpG_mem
    have hpB_ae : ∀ᵐ q ∂(volume.restrict (Set.Ioo σj Sj)),
        p_B q =ᵐ[volume] ns.rieszPressure (fun y p q' => (r j) ^ (2 * a) * outerProd (z_rep q y) (mollify ker (h j / r j) (z_rep q) y) p q') := by
      filter_upwards [hp_sc_riesz, hpG_ae] with q h1 h2
      filter_upwards [h1, h2] with y hy1 hy2
      dsimp [p_B, p_sc]; rw [hy1, hy2]; ring
    have hz_sl : ∀ s ∈ Set.Icc σj Sj, MemLp (z_rep s) 2 volume := fun s hs =>
      MemLp.ae_eq (hz_rep_ae s hs).symm (Lp.memLp (rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * s))).1)
    have hz_ball1 : ∀ s ∈ Set.Icc σj Sj, ∀ ρ : ℝ, 1 ≤ ρ →
        ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * d) := fun s hs ρ hρ =>
      hz_ball_bd s hs ρ (le_trans (le_trans (Real.sqrt_le_sqrt (le_trans hs.2 hSj_le1)) (by rw [Real.sqrt_one])) hρ) (by linarith)
    have hlei_bd : ∀ s_end ∈ Set.Icc σj Sj,
        (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) 1, ‖z_rep s_end y‖ ^ 2) +
          (∫ q in Set.Ioo σj s_end, ∫ y in Metric.ball (0 : Space3) 1, gradNormSq gradZ q y) ≤
        (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) 3, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2) +
          err_seq j := by
      intro s_end hs_end
      have hsub_end : Set.Ioo σj s_end ⊆ Set.Ioo σj Sj := Set.Ioo_subset_Ioo_right hs_end.2
      have hsub01 : Set.Ioo σj s_end ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hσj_pos.le (le_trans hs_end.2 hSj_le1)
      have h1_lei := hlei φ hφ_sm hφ_supp s_end hs_end
      have hφ_s : ∫ y : Space3, φ (s_end, y) * ‖z_rep s_end y‖ ^ 2 = ∫ y : Space3, χ y * ‖z_rep s_end y‖ ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [hφ_eq s_end ⟨le_trans hσj_pos.le hs_end.1, le_trans hs_end.2 hSj_le1⟩ y])
      have hφ_σ : ∫ y : Space3, φ (σj, y) * ‖z_rep σj y‖ ^ 2 = ∫ y : Space3, χ y * ‖z_rep σj y‖ ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [hφ_eq σj ⟨hσj_pos.le, le_trans hσj_lt.le hSj_le1⟩ y])
      have hlhs1 : ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep s_end y‖ ^ 2 ≤ ∫ y : Space3, χ y * ‖z_rep s_end y‖ ^ 2 := by
        have hsq := (memLp_two_iff_integrable_sq_norm (hz_sl s_end hs_end).aestronglyMeasurable).mp (hz_sl s_end hs_end)
        have hχ_sq : Integrable (fun y : Space3 => χ y * ‖z_rep s_end y‖ ^ 2) volume := by
          refine hsq.mono' (hχ_sm.continuous.aestronglyMeasurable.mul hsq.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hχ_01 y).1 (sq_nonneg _))]
          nlinarith [(hχ_01 y).2, sq_nonneg ‖z_rep s_end y‖]
        rw [← integral_indicator measurableSet_ball]
        refine integral_mono ((integrable_indicator_iff measurableSet_ball).mpr hsq.integrableOn) hχ_sq fun y => ?_
        by_cases hy : y ∈ Metric.ball (0 : Space3) 1
        · simp [Set.indicator, hy, hχ_1 y hy]
        · simp [Set.indicator, hy]; exact mul_nonneg (hχ_01 y).1 (sq_nonneg _)
      have hlhs2 : ∫ q in Set.Ioo σj s_end, ∫ y in Metric.ball (0 : Space3) 1, gradNormSq gradZ q y ≤
          ∫ q in Set.Ioo σj s_end, ∫ y : Space3, φ (q, y) * gradNormSq gradZ q y := by
        have hg_sq : Integrable (fun tx : ℝ × Space3 => gradNormSq gradZ tx.1 tx.2)
            ((volume.restrict (Set.Ioo σj s_end)).prod (volume : Measure Space3)) :=
          (integrable_finsetSum _ fun k _ => (memLp_two_iff_integrable_sq_norm (hgradZ_mem k).aestronglyMeasurable).mp (hgradZ_mem k)).mono_measure
            (Measure.prod_mono (Measure.restrict_mono hsub_end le_rfl) le_rfl)
        have hφg : Integrable (fun tx : ℝ × Space3 => φ tx * gradNormSq gradZ tx.1 tx.2)
            ((volume.restrict (Set.Ioo σj s_end)).prod (volume : Measure Space3)) := by
          refine hg_sq.mono' (hφ_sm.continuous.aestronglyMeasurable.mul hg_sq.aestronglyMeasurable) ?_
          have hae_q : ∀ᵐ tx ∂((volume.restrict (Set.Ioo σj s_end)).prod (volume : Measure Space3)), tx.1 ∈ Set.Ioo (0 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => hsub01 hq)
          filter_upwards [hae_q] with tx htx
          have hgn_nn : 0 ≤ gradNormSq gradZ tx.1 tx.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [hφ_eq tx.1 (Set.Ioo_subset_Icc_self htx) tx.2, Real.norm_of_nonneg (mul_nonneg (hχ_01 tx.2).1 hgn_nn)]
          exact mul_le_of_le_one_left hgn_nn (hχ_01 tx.2).2
        refine integral_mono_ae (hg_sq.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
          hφg.integral_prod_left ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, (integrable_prod_iff hg_sq.aestronglyMeasurable).mp hg_sq |>.1,
          (integrable_prod_iff hφg.aestronglyMeasurable).mp hφg |>.1] with q hq hg_q hφg_q
        rw [← integral_indicator measurableSet_ball]
        refine integral_mono ((integrable_indicator_iff measurableSet_ball).mpr hg_q.integrableOn) hφg_q fun y => ?_
        rw [hφ_eq q (Set.Ioo_subset_Icc_self (hsub01 hq)) y]
        by_cases hy : y ∈ Metric.ball (0 : Space3) 1
        · simp [Set.indicator, hy, hχ_1 y hy]
        · simp [Set.indicator, hy]; exact mul_nonneg (hχ_01 y).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hinit_le : ∫ y : Space3, χ y * ‖z_rep σj y‖ ^ 2 ≤
          ∫ y in Metric.ball (0 : Space3) 3, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2 := by
        have hsq_σ := (memLp_two_iff_integrable_sq_norm (hz_sl σj (Set.left_mem_Icc.mpr hσj_lt.le)).aestronglyMeasurable).mp
          (hz_sl σj (Set.left_mem_Icc.mpr hσj_lt.le))
        have hχ_sq : Integrable (fun y : Space3 => χ y * ‖z_rep σj y‖ ^ 2) volume := by
          refine hsq_σ.mono' (hχ_sm.continuous.aestronglyMeasurable.mul hsq_σ.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hχ_01 y).1 (sq_nonneg _))]; nlinarith [(hχ_01 y).2, sq_nonneg ‖z_rep σj y‖]
        have hae_w0 : z_rep σj =ᵐ[volume] fun y => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) := by
          have h1 := (hz_rep_ae σj (Set.left_mem_Icc.mpr hσj_lt.le)).trans
            (rescaleCenterH_ae a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * σj)))
          have hq_eq : (r j) ^ 2 * σj = ε j := mul_div_cancel₀ _ (sq_pos_of_pos (hr_pos j)).ne'
          rw [hq_eq, (hreg j).init_eq] at h1; exact h1
        have hstep1 : ∫ y : Space3, χ y * ‖z_rep σj y‖ ^ 2 ≤ ∫ y in Metric.ball (0 : Space3) 3, ‖z_rep σj y‖ ^ 2 := by
          rw [← integral_indicator measurableSet_ball]
          refine integral_mono hχ_sq ((integrable_indicator_iff measurableSet_ball).mpr hsq_σ.integrableOn) fun y => ?_
          by_cases hy : y ∈ Metric.ball (0 : Space3) 3
          · simp only [Set.indicator, hy, ↓reduceIte]; nlinarith [(hχ_01 y).2, sq_nonneg ‖z_rep σj y‖]
          · simp only [Set.indicator, hy, ↓reduceIte]
            rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hχ_sub3 h)), zero_mul]
        exact le_trans hstep1 (le_of_eq (integral_congr_ae (ae_restrict_of_ae (hae_w0.mono fun y hy => by dsimp only; rw [hy]))))
      let μe := (volume.restrict (Set.Ioo σj s_end)).prod (volume : Measure Space3)
      have hz_e := hz_rep_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_end le_rfl) le_rfl)
      have hg_e : ∀ k : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 k) 2 μe := fun k =>
        (hgradZ_mem k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_end le_rfl) le_rfl)
      have hG_e : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_sc tx.1 tx.2 i k) 2 μe := fun i k =>
        (hG_sc_mem i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_end le_rfl) le_rfl)
      have hpG_e := hpG_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_end le_rfl) le_rfl)
      have hpB_e := hpB_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_end le_rfl) le_rfl)
      have hnl := hnl_decay hσj_pos.le hσj_lt hSj_le1 (hr_pos j) (hr_le1 j) hhr_pos hhr_le1
        hz_rep_mem hz_sl hgradZ_mem hgradZ_weak hz_ball1 hgrad_ball_bd s_end hs_end
      let BG : ℝ := Real.sqrt (C_G * (M ^ 2 * (Sj ^ d - σj ^ d) + (r j) ^ (2 - 2 * d) * (Sj - σj)))
      have hBG_nn : 0 ≤ BG := Real.sqrt_nonneg _
      have hG_int_e : ∫ q in Set.Ioo σj s_end, ∫ y : Space3, tensorNormSq (G_sc q y) ≤ BG ^ 2 := by
        have h1 := hG_int_bd σj Sj le_rfl hσj_lt.le le_rfl
        have hts_e : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_sc tx.1 tx.2))
            ((volume.restrict (Set.Ioo σj Sj)).prod (volume : Measure Space3)) :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
            (memLp_two_iff_integrable_sq (hG_sc_mem i k).aestronglyMeasurable).mp (hG_sc_mem i k)
        have hmono := setIntegral_mono_set hts_e.integral_prod_left
          (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Filter.Eventually.of_forall hsub_end)
        have hnn_in : 0 ≤ C_G * (M ^ 2 * (Sj ^ d - σj ^ d) + (r j) ^ (2 - 2 * d) * (Sj - σj)) :=
          mul_nonneg hC_G.le (add_nonneg (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr (Real.rpow_le_rpow hσj_pos.le hσj_lt.le hd_pos.le)))
            (mul_nonneg (Real.rpow_nonneg (hr_pos j).le _) (sub_nonneg.mpr hσj_lt.le)))
        rw [Real.sq_sqrt hnn_in]; exact le_trans hmono h1
      have hI1 : Integrable (fun tx : ℝ × Space3 => (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2) μe := by
        have hsq := (memLp_two_iff_integrable_sq_norm hz_e.aestronglyMeasurable).mp hz_e
        refine (hsq.const_mul ((1 / 2 : ℝ) * MΔ)).mono' ((aestronglyMeasurable_const.mul (hz_e.aestronglyMeasurable.norm.pow 2)).mul
          (hΔχ_cont.comp continuous_snd).aestronglyMeasurable) (Filter.Eventually.of_forall fun tx => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
        have := mul_le_mul_of_nonneg_left (hMΔ_bd tx.2) (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2)
        linarith
      have hT1 : |∫ q in Set.Ioo σj s_end, ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * laplacianScalar χ y| ≤
          (1 / 2 : ℝ) * MΔ * M ^ 2 * (3 : ℝ) ^ (2 * d) * (Sj - σj) := by
        have hslice : ∀ᵐ q ∂(volume.restrict (Set.Ioo σj s_end)),
            |∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * laplacianScalar χ y| ≤ (1 / 2 : ℝ) * MΔ * M ^ 2 * (3 : ℝ) ^ (2 * d) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, (integrable_prod_iff hI1.aestronglyMeasurable).mp hI1 |>.1] with q hq hq_i
          have hsq_q := (memLp_two_iff_integrable_sq_norm (hz_sl q ⟨hq.1.le, le_trans hq.2.le hs_end.2⟩).aestronglyMeasurable).mp
            (hz_sl q ⟨hq.1.le, le_trans hq.2.le hs_end.2⟩)
          have hdom : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) 3) (fun y => (1 / 2 : ℝ) * MΔ * ‖z_rep q y‖ ^ 2) y) volume :=
            (integrable_indicator_iff measurableSet_ball).mpr (hsq_q.integrableOn.const_mul _)
          calc _ ≤ ∫ y : Space3, |(1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * laplacianScalar χ y| := abs_integral_le_integral_abs
            _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) 3) (fun y => (1 / 2 : ℝ) * MΔ * ‖z_rep q y‖ ^ 2) y := by
                refine integral_mono hq_i.abs hdom fun y => ?_
                by_cases hy : y ∈ Metric.ball (0 : Space3) 3
                · simp only [Set.indicator, hy, ↓reduceIte]; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
                  have := mul_le_mul_of_nonneg_left (hMΔ_bd y) (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2); linarith
                · simp only [Set.indicator, hy, ↓reduceIte]
                  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hΔχ_sub3 h)), mul_zero, abs_zero]
            _ = (1 / 2 : ℝ) * MΔ * ∫ y in Metric.ball (0 : Space3) 3, ‖z_rep q y‖ ^ 2 := by
                rw [integral_indicator measurableSet_ball, integral_const_mul]
            _ ≤ (1 / 2 : ℝ) * MΔ * (M ^ 2 * (3 : ℝ) ^ (2 * d)) :=
                mul_le_mul_of_nonneg_left (hz_ball1 q ⟨hq.1.le, le_trans hq.2.le hs_end.2⟩ 3 (by norm_num))
                  (mul_nonneg (by norm_num) (le_max_right MΔ0 0))
            _ = _ := by ring
        calc _ ≤ ∫ q in Set.Ioo σj s_end, |∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * laplacianScalar χ y| := abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Ioo σj s_end, ((1 / 2 : ℝ) * MΔ * M ^ 2 * (3 : ℝ) ^ (2 * d)) :=
              integral_mono_ae hI1.integral_prod_left.abs (integrableOn_const_lt_top _ measure_Ioo_lt_top) hslice
          _ = (1 / 2 : ℝ) * MΔ * M ^ 2 * (3 : ℝ) ^ (2 * d) * (s_end - σj) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_end.1), smul_eq_mul]; ring
          _ ≤ (1 / 2 : ℝ) * MΔ * M ^ 2 * (3 : ℝ) ^ (2 * d) * (Sj - σj) := by
              have hnn : 0 ≤ (1 / 2 : ℝ) * MΔ * M ^ 2 * (3 : ℝ) ^ (2 * d) :=
                mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right MΔ0 0)) (sq_nonneg M)) (Real.rpow_nonneg (by norm_num) _)
              exact mul_le_mul_of_nonneg_left (by linarith [hs_end.2]) hnn
      have hI2 : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)) μe := by
        refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
        have hgk : MemLp (fun tx : ℝ × Space3 => χ tx.2 * (gradZ tx.1 tx.2 k) i) 2 μe := by
          refine (hg_e k).norm.mono' ((hχ_sm.continuous.comp continuous_snd).aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hg_e k).aestronglyMeasurable))
            (Filter.Eventually.of_forall fun tx => ?_)
          change |χ tx.2 * (gradZ tx.1 tx.2 k) i| ≤ ‖gradZ tx.1 tx.2 k‖
          rw [abs_mul, abs_of_nonneg (hχ_01 tx.2).1]
          calc χ tx.2 * |(gradZ tx.1 tx.2 k) i| ≤ 1 * ‖gradZ tx.1 tx.2 k‖ :=
                mul_le_mul (hχ_01 tx.2).2 (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ tx.1 tx.2 k) i) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        exact (hG_e i k).integrable_mul hgk
      have hT2 : |∫ q in Set.Ioo σj s_end, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc q y i k * (χ y * (gradZ q y k) i)| ≤
          (M * (3 : ℝ) ^ d) * BG := by
        have hts_e : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_sc tx.1 tx.2)) μe :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
            (memLp_two_iff_integrable_sq (hG_e i k).aestronglyMeasurable).mp (hG_e i k)
        have hgrad_e : Integrable (fun tx : ℝ × Space3 => Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3)
            (fun tx => gradNormSq gradZ tx.1 tx.2) tx) μe :=
          (integrable_finsetSum _ fun k _ => (memLp_two_iff_integrable_sq_norm (hg_e k).aestronglyMeasurable).mp (hg_e k)).indicator
            (MeasurableSet.univ.prod measurableSet_ball)
        have hcs := integral_mul_le_rpow_holder (μ := μe) (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num)
          (f := fun tx => Real.sqrt (tensorNormSq (G_sc tx.1 tx.2)))
          (g := fun tx => Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => gradNormSq gradZ tx.1 tx.2) tx))
          (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
          (hts_e.congr (Filter.Eventually.of_forall fun tx => by
            dsimp only; rw [Real.rpow_two, Real.sq_sqrt (show 0 ≤ tensorNormSq (G_sc tx.1 tx.2) from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]))
          (hgrad_e.congr (Filter.Eventually.of_forall fun tx => by
            dsimp only; rw [Real.rpow_two, Real.sq_sqrt (by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp only [Set.indicator, h, ↓reduceIte, le_rfl]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)]))
          ((Real.continuous_sqrt.comp_aestronglyMeasurable hts_e.aestronglyMeasurable).mul
            (Real.continuous_sqrt.comp_aestronglyMeasurable hgrad_e.aestronglyMeasurable))
        have hpt2 : ∀ tx : ℝ × Space3, |∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)| ≤
            Real.sqrt (tensorNormSq (G_sc tx.1 tx.2)) *
              Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => gradNormSq gradZ tx.1 tx.2) tx) := fun tx => by
          by_cases hy : tx.2 ∈ Metric.ball (0 : Space3) 3
          · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, hy, ↓reduceIte]
            have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
              (fun p => G_sc tx.1 tx.2 p.1 p.2) (fun p => χ tx.2 * (gradZ tx.1 tx.2 p.2) p.1)
            have h2_le : ∑ p : Fin 3 × Fin 3, (χ tx.2 * (gradZ tx.1 tx.2 p.2) p.1) ^ 2 ≤ gradNormSq gradZ tx.1 tx.2 := by
              have heq : ∑ p : Fin 3 × Fin 3, (χ tx.2 * (gradZ tx.1 tx.2 p.2) p.1) ^ 2 = (χ tx.2) ^ 2 * gradNormSq gradZ tx.1 tx.2 := by
                unfold gradNormSq
                simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum]
                congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
              rw [heq]; have hχ2 : (χ tx.2) ^ 2 ≤ 1 := by nlinarith [(hχ_01 tx.2).1, (hχ_01 tx.2).2]
              exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hχ2
            have hts_nn : 0 ≤ tensorNormSq (G_sc tx.1 tx.2) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            have h1 : (∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)) ^ 2 ≤
                tensorNormSq (G_sc tx.1 tx.2) * gradNormSq gradZ tx.1 tx.2 := by
              rw [Fintype.sum_prod_type] at hsq
              have hts_eq : ∑ p : Fin 3 × Fin 3, (G_sc tx.1 tx.2 p.1 p.2) ^ 2 = tensorNormSq (G_sc tx.1 tx.2) := by
                rw [Fintype.sum_prod_type]; rfl
              rw [hts_eq] at hsq
              exact le_trans hsq (mul_le_mul_of_nonneg_left h2_le hts_nn)
            have hrt := Real.sqrt_le_sqrt h1
            rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hts_nn] at hrt
          · have h0 : χ tx.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχ_sub3 h))
            simp [h0]; positivity
        have hgrad_bd3 : ∫ tx : ℝ × Space3, Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => gradNormSq gradZ tx.1 tx.2) tx ∂μe ≤
            (M * (3 : ℝ) ^ d) ^ 2 := by
          have heq : ∫ tx : ℝ × Space3, Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => gradNormSq gradZ tx.1 tx.2) tx ∂μe =
              ∫ q in Set.Ioo σj s_end, ∫ y in Metric.ball (0 : Space3) 3, gradNormSq gradZ q y := by
            rw [integral_prod _ hgrad_e]
            refine setIntegral_congr_fun measurableSet_Ioo fun q _ => ?_
            rw [← integral_indicator measurableSet_ball]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, hy]
          rw [heq, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ d) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm d 2]
          have htot : Integrable (fun tx : ℝ × Space3 => gradNormSq gradZ tx.1 tx.2)
              ((volume.restrict (Set.Ioo σj Sj)).prod (volume.restrict (Metric.ball (0 : Space3) 3))) :=
            (integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ =>
              (memLp_two_iff_integrable_sq_norm (hgradZ_mem k).aestronglyMeasurable).mp (hgradZ_mem k)).mono_measure
              (Measure.prod_mono le_rfl Measure.restrict_le_self)
          exact le_trans (setIntegral_mono_set htot.integral_prod_left
            (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Filter.Eventually.of_forall hsub_end)) (hgrad_ball_bd 3 (by norm_num))
        rw [← integral_prod _ hI2]
        calc |∫ tx : ℝ × Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i) ∂μe|
            ≤ ∫ tx : ℝ × Space3, |∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)| ∂μe := abs_integral_le_integral_abs
          _ ≤ ∫ tx : ℝ × Space3, Real.sqrt (tensorNormSq (G_sc tx.1 tx.2)) *
                Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => gradNormSq gradZ tx.1 tx.2) tx) ∂μe :=
              integral_mono hI2.abs hcs.1 hpt2
          _ ≤ (∫ tx : ℝ × Space3, tensorNormSq (G_sc tx.1 tx.2) ∂μe) ^ (2 : ℝ)⁻¹ *
              (∫ tx : ℝ × Space3, Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => gradNormSq gradZ tx.1 tx.2) tx ∂μe) ^ (2 : ℝ)⁻¹ := by
              have h2 := hcs.2
              have he1 : (fun tx : ℝ × Space3 => Real.sqrt (tensorNormSq (G_sc tx.1 tx.2)) ^ (2 : ℝ)) = fun tx => tensorNormSq (G_sc tx.1 tx.2) :=
                funext fun tx => by rw [Real.rpow_two, Real.sq_sqrt (show 0 ≤ tensorNormSq (G_sc tx.1 tx.2) from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              have he2 : (fun tx : ℝ × Space3 => Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => gradNormSq gradZ tx.1 tx.2) tx) ^ (2 : ℝ)) =
                  fun tx => Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => gradNormSq gradZ tx.1 tx.2) tx :=
                funext fun tx => by rw [Real.rpow_two, Real.sq_sqrt (by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              rwa [he1, he2] at h2
          _ ≤ (BG ^ 2) ^ (2 : ℝ)⁻¹ * ((M * (3 : ℝ) ^ d) ^ 2) ^ (2 : ℝ)⁻¹ := by
              rw [integral_prod _ hts_e]
              exact mul_le_mul (Real.rpow_le_rpow (integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hG_int_e (by norm_num))
                (Real.rpow_le_rpow (integral_nonneg fun tx => by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hgrad_bd3 (by norm_num))
                (Real.rpow_nonneg (integral_nonneg fun tx => by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
                (Real.rpow_nonneg (sq_nonneg BG) _)
          _ = (M * (3 : ℝ) ^ d) * BG := by
              rw [← Real.rpow_natCast BG 2, ← Real.rpow_mul hBG_nn, ← Real.rpow_natCast (M * (3 : ℝ) ^ d) 2,
                ← Real.rpow_mul (mul_nonneg hM.le (Real.rpow_nonneg (by norm_num) d))]
              norm_num; ring
      have hz_bd3 : Integrable (fun tx : ℝ × Space3 => Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx) μe ∧
          ∫ tx : ℝ × Space3, Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx ∂μe ≤ (M * (3 : ℝ) ^ d) ^ 2 := by
        have hzi : Integrable (fun tx : ℝ × Space3 => Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx) μe :=
          ((memLp_two_iff_integrable_sq_norm hz_e.aestronglyMeasurable).mp hz_e).indicator (MeasurableSet.univ.prod measurableSet_ball)
        refine ⟨hzi, ?_⟩
        rw [integral_prod _ hzi, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ d) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm d 2]
        have heq : ∫ q in Set.Ioo σj s_end, ∫ y : Space3, Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx : ℝ × Space3 => ‖z_rep tx.1 tx.2‖ ^ 2) (q, y) =
            ∫ q in Set.Ioo σj s_end, ∫ y in Metric.ball (0 : Space3) 3, ‖z_rep q y‖ ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Ioo fun q _ => ?_
          rw [← integral_indicator measurableSet_ball]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, hy]
        rw [heq]
        have hconst : ∫ _ in Set.Ioo σj s_end, (M ^ 2 * (3 : ℝ) ^ (2 * d)) ≤ M ^ 2 * (3 : ℝ) ^ (2 * d) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_end.1), smul_eq_mul]
          have hlen : s_end - σj ≤ 1 := by linarith [hs_end.2, hSj_le1, hσj_pos]
          nlinarith [mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (2 * d))]
        have hi_t : IntegrableOn (fun q => ∫ y in Metric.ball (0 : Space3) 3, ‖z_rep q y‖ ^ 2) (Set.Ioo σj s_end) volume :=
          (((memLp_two_iff_integrable_sq_norm hz_e.aestronglyMeasurable).mp hz_e).mono_measure
            (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := Metric.ball (0 : Space3) 3)))).integral_prod_left
        exact le_trans (setIntegral_mono_on hi_t (integrableOn_const_lt_top _ measure_Ioo_lt_top) measurableSet_Ioo
          fun q hq => hz_ball1 q ⟨hq.1.le, le_trans hq.2.le hs_end.2⟩ 3 (by norm_num)) hconst
      have hI3 : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2)) μe := by
        refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
        have hzk : MemLp (fun tx : ℝ × Space3 => z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2) 2 μe := by
          refine (hz_e.norm.const_mul Mg).mono' (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_e.aestronglyMeasurable).mul
            (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hgradχ_cont).comp continuous_snd).aestronglyMeasurable) (Filter.Eventually.of_forall fun tx => ?_)
          change |z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2| ≤ Mg * ‖z_rep tx.1 tx.2‖
          rw [abs_mul, mul_comm]
          have hpd_le : |partialDerivScalar k χ tx.2| ≤ Mg :=
            le_trans (by simpa [gradScalar, Real.norm_eq_abs] using PiLp.norm_apply_le (gradScalar χ tx.2) k) (hMg_bd tx.2)
          exact mul_le_mul hpd_le (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_rep tx.1 tx.2) i) (abs_nonneg _) (le_max_right _ _)
        exact (hG_e i k).integrable_mul hzk
      have hT3 : |∫ q in Set.Ioo σj s_end, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc q y i k * (z_rep q y i * partialDerivScalar k χ y)| ≤
          Mg * (M * (3 : ℝ) ^ d) * BG := by
        have hts_e : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_sc tx.1 tx.2)) μe :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
            (memLp_two_iff_integrable_sq (hG_e i k).aestronglyMeasurable).mp (hG_e i k)
        have hcs := integral_mul_le_rpow_holder (μ := μe) (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num)
          (f := fun tx => Real.sqrt (tensorNormSq (G_sc tx.1 tx.2)))
          (g := fun tx => Mg * Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx))
          (fun _ => Real.sqrt_nonneg _) (fun _ => mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _))
          (hts_e.congr (Filter.Eventually.of_forall fun tx => by
            dsimp only; rw [Real.rpow_two, Real.sq_sqrt (show 0 ≤ tensorNormSq (G_sc tx.1 tx.2) from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]))
          ((hz_bd3.1.const_mul (Mg ^ 2)).congr (Filter.Eventually.of_forall fun tx => by
            dsimp only; rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp only [Set.indicator, h, ↓reduceIte, le_rfl, sq_nonneg])]))
          ((Real.continuous_sqrt.comp_aestronglyMeasurable hts_e.aestronglyMeasurable).mul
            (aestronglyMeasurable_const.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hz_bd3.1.aestronglyMeasurable)))
        have hpt3 : ∀ tx : ℝ × Space3, |∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2)| ≤
            Real.sqrt (tensorNormSq (G_sc tx.1 tx.2)) *
              (Mg * Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx)) := fun tx => by
          by_cases hy : tx.2 ∈ Metric.ball (0 : Space3) 3
          · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, hy, ↓reduceIte, Real.sqrt_sq (norm_nonneg _)]
            have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
              (fun p => G_sc tx.1 tx.2 p.1 p.2) (fun p => z_rep tx.1 tx.2 p.1 * partialDerivScalar p.2 χ tx.2)
            have h2_le : ∑ p : Fin 3 × Fin 3, (z_rep tx.1 tx.2 p.1 * partialDerivScalar p.2 χ tx.2) ^ 2 ≤ (Mg * ‖z_rep tx.1 tx.2‖) ^ 2 := by
              have h1 : ∑ i : Fin 3, (z_rep tx.1 tx.2 i) ^ 2 = ‖z_rep tx.1 tx.2‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
              have h2 : ∑ k : Fin 3, (partialDerivScalar k χ tx.2) ^ 2 = ‖gradScalar χ tx.2‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; simp [gradScalar, Real.norm_eq_abs, sq_abs]
              have heq : ∑ p : Fin 3 × Fin 3, (z_rep tx.1 tx.2 p.1 * partialDerivScalar p.2 χ tx.2) ^ 2 =
                  ‖z_rep tx.1 tx.2‖ ^ 2 * ‖gradScalar χ tx.2‖ ^ 2 := by
                rw [Fintype.sum_prod_type]
                calc ∑ i : Fin 3, ∑ k : Fin 3, (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2) ^ 2
                    = (∑ i : Fin 3, (z_rep tx.1 tx.2 i) ^ 2) * (∑ k : Fin 3, (partialDerivScalar k χ tx.2) ^ 2) := by
                      simp [Fin.sum_univ_three]; ring
                  _ = _ := by rw [h1, h2]
              rw [heq, mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMg_bd tx.2) 2) (sq_nonneg _)
            have hts_nn : 0 ≤ tensorNormSq (G_sc tx.1 tx.2) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            have h1 : (∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2)) ^ 2 ≤
                tensorNormSq (G_sc tx.1 tx.2) * (Mg * ‖z_rep tx.1 tx.2‖) ^ 2 := by
              rw [Fintype.sum_prod_type] at hsq
              have hts_eq : ∑ p : Fin 3 × Fin 3, (G_sc tx.1 tx.2 p.1 p.2) ^ 2 = tensorNormSq (G_sc tx.1 tx.2) := by
                rw [Fintype.sum_prod_type]; rfl
              rw [hts_eq] at hsq
              exact le_trans hsq (mul_le_mul_of_nonneg_left h2_le hts_nn)
            have hrt := Real.sqrt_le_sqrt h1
            rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hts_nn, Real.sqrt_sq (mul_nonneg (le_max_right _ _) (norm_nonneg _))] at hrt
          · have h0 : ∀ k : Fin 3, partialDerivScalar k χ tx.2 = 0 := fun k => by
              have hgv : gradScalar χ tx.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hgradχ_sub3 h))
              have := congrArg (fun v : Space3 => v k) hgv; simpa [gradScalar] using this
            simp [h0]
            exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (le_max_right Mg0 0) (Real.sqrt_nonneg _))
        rw [← integral_prod _ hI3]
        calc _ ≤ ∫ tx : ℝ × Space3, |∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2)| ∂μe := abs_integral_le_integral_abs
          _ ≤ ∫ tx : ℝ × Space3, Real.sqrt (tensorNormSq (G_sc tx.1 tx.2)) *
                (Mg * Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx)) ∂μe :=
              integral_mono hI3.abs hcs.1 hpt3
          _ ≤ (BG ^ 2) ^ (2 : ℝ)⁻¹ * (Mg ^ 2 * (M * (3 : ℝ) ^ d) ^ 2) ^ (2 : ℝ)⁻¹ := by
              have h2 := hcs.2
              have he1 : (fun tx : ℝ × Space3 => Real.sqrt (tensorNormSq (G_sc tx.1 tx.2)) ^ (2 : ℝ)) = fun tx => tensorNormSq (G_sc tx.1 tx.2) :=
                funext fun tx => by rw [Real.rpow_two, Real.sq_sqrt (show 0 ≤ tensorNormSq (G_sc tx.1 tx.2) from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              have he2 : (fun tx : ℝ × Space3 => (Mg * Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx)) ^ (2 : ℝ)) =
                  fun tx => Mg ^ 2 * Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx :=
                funext fun tx => by rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h, sq_nonneg])]
              rw [he1, he2, integral_prod _ hts_e, integral_const_mul] at h2
              exact le_trans h2 (mul_le_mul
                (Real.rpow_le_rpow (integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hG_int_e (by norm_num))
                (Real.rpow_le_rpow (mul_nonneg (sq_nonneg Mg) (integral_nonneg fun tx => by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h, sq_nonneg]))
                  (mul_le_mul_of_nonneg_left hz_bd3.2 (sq_nonneg Mg)) (by norm_num))
                (Real.rpow_nonneg (mul_nonneg (sq_nonneg Mg) (integral_nonneg fun tx => by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h, sq_nonneg])) _)
                (Real.rpow_nonneg (sq_nonneg BG) _))
          _ = Mg * (M * (3 : ℝ) ^ d) * BG := by
              rw [← mul_pow, ← Real.rpow_natCast BG 2, ← Real.rpow_mul hBG_nn,
                ← Real.rpow_natCast (Mg * (M * (3 : ℝ) ^ d)) 2,
                ← Real.rpow_mul (mul_nonneg (le_max_right Mg0 0) (mul_nonneg hM.le (Real.rpow_nonneg (by norm_num) d)))]
              norm_num; ring
      have hI4 : Integrable (fun tx : ℝ × Space3 => p_G tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) μe := by
        have hzg : MemLp (fun tx : ℝ × Space3 => inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) 2 μe := by
          refine (hz_e.norm.const_mul Mg).mono' (hz_e.aestronglyMeasurable.inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun tx => ?_)
          change |inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)| ≤ Mg * ‖z_rep tx.1 tx.2‖
          rw [mul_comm]; exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _))
        exact hpG_e.integrable_mul hzg
      have hT4 : |∫ q in Set.Ioo σj s_end, ∫ y : Space3, p_G q y * inner ℝ (z_rep q y) (gradScalar χ y)| ≤
          Mg * Real.sqrt ns.C_CZ2 * (M * (3 : ℝ) ^ d) * BG := by
        have hpG_sq_e := (memLp_two_iff_integrable_sq hpG_e.aestronglyMeasurable).mp hpG_e
        have hpG_bd_e : ∫ tx : ℝ × Space3, (p_G tx.1 tx.2) ^ 2 ∂μe ≤ (Real.sqrt ns.C_CZ2 * BG) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ns.C_CZ2_pos.le, integral_prod _ hpG_sq_e]
          have hpG_sq_S := (memLp_two_iff_integrable_sq hpG_mem.aestronglyMeasurable).mp hpG_mem
          have h1 : ∫ q in Set.Ioo σj s_end, ∫ y : Space3, (p_G q y) ^ 2 ≤ ∫ q in Set.Ioo σj Sj, ∫ y : Space3, (p_G q y) ^ 2 :=
            setIntegral_mono_set hpG_sq_S.integral_prod_left (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub_end)
          have h2 : ∫ q in Set.Ioo σj Sj, ∫ y : Space3, tensorNormSq (G_sc q y) ≤ BG ^ 2 := by
            have hnn_in : 0 ≤ C_G * (M ^ 2 * (Sj ^ d - σj ^ d) + (r j) ^ (2 - 2 * d) * (Sj - σj)) :=
              mul_nonneg hC_G.le (add_nonneg (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr (Real.rpow_le_rpow hσj_pos.le hσj_lt.le hd_pos.le)))
                (mul_nonneg (Real.rpow_nonneg (hr_pos j).le _) (sub_nonneg.mpr hσj_lt.le)))
            rw [Real.sq_sqrt hnn_in]; exact hG_int_bd σj Sj le_rfl hσj_lt.le le_rfl
          exact le_trans h1 (le_trans hpG_bd (mul_le_mul_of_nonneg_left h2 ns.C_CZ2_pos.le))
        have hcs := integral_mul_le_rpow_holder (μ := μe) (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num)
          (f := fun tx => |p_G tx.1 tx.2|)
          (g := fun tx => Mg * Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx))
          (fun _ => abs_nonneg _) (fun _ => mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _))
          (hpG_sq_e.congr (Filter.Eventually.of_forall fun tx => by dsimp only; rw [Real.rpow_two, sq_abs]))
          ((hz_bd3.1.const_mul (Mg ^ 2)).congr (Filter.Eventually.of_forall fun tx => by
            dsimp only; rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp only [Set.indicator, h, ↓reduceIte, le_rfl, sq_nonneg])]))
          (hpG_e.aestronglyMeasurable.norm.mul
            (aestronglyMeasurable_const.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hz_bd3.1.aestronglyMeasurable)))
        have hpt4 : ∀ tx : ℝ × Space3, |p_G tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)| ≤
            |p_G tx.1 tx.2| * (Mg * Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx)) := fun tx => by
          by_cases hy : tx.2 ∈ Metric.ball (0 : Space3) 3
          · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, hy, ↓reduceIte, Real.sqrt_sq (norm_nonneg _)]
            rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [mul_comm]; exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _))
          · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hgradχ_sub3 h)), inner_zero_right, mul_zero, abs_zero]
            exact mul_nonneg (abs_nonneg _) (mul_nonneg (le_max_right Mg0 0) (Real.sqrt_nonneg _))
        rw [← integral_prod _ hI4]
        calc _ ≤ ∫ tx : ℝ × Space3, |p_G tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)| ∂μe := abs_integral_le_integral_abs
          _ ≤ ∫ tx : ℝ × Space3, |p_G tx.1 tx.2| * (Mg * Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx)) ∂μe :=
              integral_mono hI4.abs hcs.1 hpt4
          _ ≤ ((Real.sqrt ns.C_CZ2 * BG) ^ 2) ^ (2 : ℝ)⁻¹ * (Mg ^ 2 * (M * (3 : ℝ) ^ d) ^ 2) ^ (2 : ℝ)⁻¹ := by
              have h2 := hcs.2
              have he1 : (fun tx : ℝ × Space3 => |p_G tx.1 tx.2| ^ (2 : ℝ)) = fun tx => (p_G tx.1 tx.2) ^ 2 :=
                funext fun tx => by rw [Real.rpow_two, sq_abs]
              have he2 : (fun tx : ℝ × Space3 => (Mg * Real.sqrt (Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx)) ^ (2 : ℝ)) =
                  fun tx => Mg ^ 2 * Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 3) (fun tx => ‖z_rep tx.1 tx.2‖ ^ 2) tx :=
                funext fun tx => by rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h, sq_nonneg])]
              rw [he1, he2, integral_const_mul] at h2
              exact le_trans h2 (mul_le_mul
                (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hpG_bd_e (by norm_num))
                (Real.rpow_le_rpow (mul_nonneg (sq_nonneg Mg) (integral_nonneg fun tx => by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h, sq_nonneg]))
                  (mul_le_mul_of_nonneg_left hz_bd3.2 (sq_nonneg Mg)) (by norm_num))
                (Real.rpow_nonneg (mul_nonneg (sq_nonneg Mg) (integral_nonneg fun tx => by by_cases h : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) 3 <;> simp [Set.indicator, h, sq_nonneg])) _)
                (Real.rpow_nonneg (sq_nonneg _) _))
          _ = Mg * Real.sqrt ns.C_CZ2 * (M * (3 : ℝ) ^ d) * BG := by
              rw [← mul_pow, ← Real.rpow_natCast (Real.sqrt ns.C_CZ2 * BG) 2, ← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg _) hBG_nn),
                ← Real.rpow_natCast (Mg * (M * (3 : ℝ) ^ d)) 2,
                ← Real.rpow_mul (mul_nonneg (le_max_right Mg0 0) (mul_nonneg hM.le (Real.rpow_nonneg (by norm_num) d)))]
              norm_num; ring
      have hI5 : Integrable (fun tx : ℝ × Space3 => p_B tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) μe := by
        have hzg : MemLp (fun tx : ℝ × Space3 => inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) 2 μe := by
          refine (hz_e.norm.const_mul Mg).mono' (hz_e.aestronglyMeasurable.inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun tx => ?_)
          change |inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)| ≤ Mg * ‖z_rep tx.1 tx.2‖
          rw [mul_comm]; exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _))
        exact hpB_e.integrable_mul hzg
      have hT5 := hnl.2 p_B hpB_ae hI5.integral_prod_left
      have htrilin_joint : Integrable (fun tx : ℝ × Space3 => (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 *
          inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)) μe := by
        rcases isCompact_Icc.exists_bound_of_continuousOn hzH_cont with ⟨Mz, hMz⟩
        let K : Space3 → ℝ := fun u => (h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)
        have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul (h j / r j)⁻¹))
        have hK_s : HasCompactSupport K :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) (h j / r j))
            (Set.Subset.trans (mollifier_kernel_support_subset ker hhr_pos) Metric.ball_subset_closedBall)
        have hK2 : MemLp K 2 volume := hK_c.memLp_of_hasCompactSupport hK_s
        let e : (ℝ × Space3) × Space3 ≃ᵐ (ℝ × Space3) × Space3 :=
          { toFun := fun p => ((p.1.1, p.2), p.1.2)
            invFun := fun p => ((p.1.1, p.2), p.1.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            measurable_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable
            measurable_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable }
        have hmp : MeasurePreserving e (μe.prod volume) (μe.prod volume) := by
          dsimp [μe, e]
          have h1 := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioo σj s_end)) (volume : Measure Space3) (volume : Measure Space3)
          have h2 := Measure.measurePreserving_swap (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
          exact (h1.symm.comp ((MeasurePreserving.id _).prod h2)).comp h1
        have hqmp : QuasiMeasurePreserving (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) (μe.prod volume) μe := by
          have hm_p : Measurable (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) :=
            (continuous_fst.comp continuous_fst).measurable.prodMk continuous_snd.measurable
          refine ⟨hm_p, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
          rw [Measure.map_apply hm_p hE]
          have hpre : (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) ⁻¹' E = e ⁻¹' (E ×ˢ Set.univ) := by ext; simp [e]
          rw [hpre, hmp.measure_preimage (hE.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, hE0, zero_mul]
        have hm_moll : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker (h j / r j) (z_rep tx.1) tx.2) μe :=
          ((hK_c.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable.smul
            (hz_e.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)).integral_prod_right'
        have hm_all : AEStronglyMeasurable (fun tx : ℝ × Space3 => (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 *
            inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)) μe :=
          ((hz_e.aestronglyMeasurable.norm.pow 2).const_mul (1 / 2 : ℝ)).mul
            ((hm_moll.const_smul ((r j) ^ (2 * a))).inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
        have hsq := (memLp_two_iff_integrable_sq_norm hz_e.aestronglyMeasurable).mp hz_e
        refine (hsq.const_mul ((1 / 2 : ℝ) * (r j) ^ (2 * a) * (‖hK2.toLp K‖ * max Mz 0) * Mg)).mono' hm_all ?_
        have hae_q : ∀ᵐ tx ∂μe, tx.1 ∈ Set.Ioo σj s_end :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hae_q] with tx htx
        rw [Real.norm_eq_abs, real_inner_smul_left, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg (hr_pos j).le _)]
        have hmoll_le : ‖mollify ker (h j / r j) (z_rep tx.1) tx.2‖ ≤ ‖hK2.toLp K‖ * max Mz 0 := by
          let zH_q := rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * tx.1))
          have hq_Icc : tx.1 ∈ Set.Icc σj Sj := ⟨htx.1.le, le_trans htx.2.le hs_end.2⟩
          have heq_m : mollify ker (h j / r j) (z_rep tx.1) tx.2 = mollify ker (h j / r j) zH_q.1 tx.2 := by
            unfold mollify; exact integral_congr_ae ((hz_rep_ae tx.1 hq_Icc).mono fun u hu => by dsimp only; rw [hu])
          rw [heq_m]
          have hnorm_le : ‖mollify ker (h j / r j) zH_q.1 tx.2‖ ≤ ∫ u : Space3, |K (tx.2 - u)| * ‖zH_q.1 u‖ := by
            unfold mollify
            refine le_trans (norm_integral_le_integral_norm _) (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only [K]; rw [norm_smul, Real.norm_eq_abs])))
          have hKu : MemLp (fun u : Space3 => |K (tx.2 - u)|) 2 volume :=
            (hK2.comp_measurePreserving (Measure.measurePreserving_sub_left volume tx.2)).norm
          let f1 := hKu.toLp _
          let f2 := (Lp.memLp zH_q.1).norm.toLp _
          have h12 : ∫ u : Space3, |K (tx.2 - u)| * ‖zH_q.1 u‖ = inner ℝ f1 f2 := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [hKu.coeFn_toLp, (Lp.memLp zH_q.1).norm.coeFn_toLp] with u hu1 hu2
            rw [hu1, hu2, real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
          have hn1 : ‖f1‖ = ‖hK2.toLp K‖ := by
            have hsq' : ‖f1‖ ^ 2 = ‖hK2.toLp K‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
              calc ∫ u : Space3, inner ℝ (f1 u) (f1 u) = ∫ u : Space3, (K (tx.2 - u)) ^ 2 :=
                    integral_congr_ae (hKu.coeFn_toLp.mono fun u hu => by dsimp only [f1] at hu ⊢; rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq_abs])
                _ = ∫ u : Space3, (K u) ^ 2 := integral_sub_left_eq_self (fun u => (K u) ^ 2) volume tx.2
                _ = ∫ u : Space3, inner ℝ ((hK2.toLp K) u) ((hK2.toLp K) u) :=
                    integral_congr_ae (hK2.coeFn_toLp.mono fun u hu => by dsimp only at hu ⊢; rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
            nlinarith [norm_nonneg f1, norm_nonneg (hK2.toLp K)]
          have hn2 : ‖f2‖ = ‖zH_q‖ := by
            have hsq' : ‖f2‖ ^ 2 = ‖zH_q‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def, energySpace_norm_sq_eq' zH_q]
              exact integral_congr_ae ((Lp.memLp zH_q.1).norm.coeFn_toLp.mono fun u hu => by dsimp only [f2] at hu ⊢; rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
            nlinarith [norm_nonneg f2, norm_nonneg zH_q]
          calc _ ≤ inner ℝ f1 f2 := h12 ▸ hnorm_le
            _ ≤ |inner ℝ f1 f2| := le_abs_self _
            _ ≤ ‖f1‖ * ‖f2‖ := abs_real_inner_le_norm f1 f2
            _ = ‖hK2.toLp K‖ * ‖zH_q‖ := by rw [hn1, hn2]
            _ ≤ ‖hK2.toLp K‖ * max Mz 0 := mul_le_mul_of_nonneg_left (le_trans (hMz tx.1 hq_Icc) (le_max_left _ _)) (norm_nonneg _)
        have h1 := le_trans (abs_real_inner_le_norm (mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2))
          (mul_le_mul hmoll_le (hMg_bd tx.2) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (le_max_right _ _)))
        have hnn_f : 0 ≤ (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * (r j) ^ (2 * a) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg (hr_pos j).le _)
        calc (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * ((r j) ^ (2 * a) * |inner ℝ (mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)|)
            = ((1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * (r j) ^ (2 * a)) * |inner ℝ (mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)| := by ring
          _ ≤ ((1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * (r j) ^ (2 * a)) * (‖hK2.toLp K‖ * max Mz 0 * Mg) := mul_le_mul_of_nonneg_left h1 hnn_f
          _ = (1 / 2 : ℝ) * (r j) ^ (2 * a) * (‖hK2.toLp K‖ * max Mz 0) * Mg * ‖z_rep tx.1 tx.2‖ ^ 2 := by ring
      have hrhs_split : ∫ q in Set.Ioo σj s_end, ∫ y : Space3,
            ((1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
                (timeDerivScalar φ q y + laplacianScalar (fun z => φ (q, z)) y
                  + inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep q) y) (gradScalar (fun z => φ (q, z)) y))
              + ∑ i : Fin 3, ∑ k : Fin 3,
                  G_sc q y i k * (φ (q, y) * (gradZ q y k) i +
                    (z_rep q y i) * partialDerivScalar k (fun z => φ (q, z)) y)
              + p_sc q y * inner ℝ (z_rep q y) (gradScalar (fun z => φ (q, z)) y)) =
          (∫ q in Set.Ioo σj s_end, ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * laplacianScalar χ y) +
          (∫ q in Set.Ioo σj s_end, ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep q) y) (gradScalar χ y)) +
          (∫ q in Set.Ioo σj s_end, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc q y i k * (χ y * (gradZ q y k) i)) +
          (∫ q in Set.Ioo σj s_end, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc q y i k * (z_rep q y i * partialDerivScalar k χ y)) +
          (∫ q in Set.Ioo σj s_end, ∫ y : Space3, p_G q y * inner ℝ (z_rep q y) (gradScalar χ y)) +
          (∫ q in Set.Ioo σj s_end, ∫ y : Space3, p_B q y * inner ℝ (z_rep q y) (gradScalar χ y)) := by
        have hsum_int : Integrable (fun tx : ℝ × Space3 =>
            (((((1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
              (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)) +
              ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)) +
              ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2)) +
              p_G tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) +
              p_B tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) μe :=
          ((((hI1.add htrilin_joint).add hI2).add hI3).add hI4).add hI5
        have hcongr_t : ∫ q in Set.Ioo σj s_end, ∫ y : Space3,
              ((1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
                  (timeDerivScalar φ q y + laplacianScalar (fun z => φ (q, z)) y
                    + inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep q) y) (gradScalar (fun z => φ (q, z)) y))
                + ∑ i : Fin 3, ∑ k : Fin 3,
                    G_sc q y i k * (φ (q, y) * (gradZ q y k) i +
                      (z_rep q y i) * partialDerivScalar k (fun z => φ (q, z)) y)
                + p_sc q y * inner ℝ (z_rep q y) (gradScalar (fun z => φ (q, z)) y)) =
            ∫ tx : ℝ × Space3,
              ((((((1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
                (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)) +
                ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)) +
                ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2)) +
                p_G tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) +
                p_B tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) ∂μe := by
          rw [integral_prod _ hsum_int]
          refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          have hq01 := hsub01 hq
          rw [hφ_td0 q hq01 y, hφ_lap q hq01 y, hφ_grad q hq01 y, hφ_eq q (Set.Ioo_subset_Icc_self hq01) y]
          simp_rw [hφ_pd q hq01 y]
          have hp_eq : p_sc q y = p_G q y + p_B q y := by dsimp [p_B]; ring
          rw [hp_eq]; simp only [Fin.sum_univ_three]; ring
        have hI12 : Integrable (fun tx : ℝ × Space3 =>
            (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
            (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)) μe :=
          hI1.add htrilin_joint
        have hI123 : Integrable (fun tx : ℝ × Space3 =>
            ((1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
            (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)) +
            ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)) μe :=
          hI12.add hI2
        have hI1234 : Integrable (fun tx : ℝ × Space3 =>
            (((1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
            (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)) +
            ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)) +
            ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2)) μe :=
          hI123.add hI3
        have hI12345 : Integrable (fun tx : ℝ × Space3 =>
            ((((1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
            (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep tx.1) tx.2) (gradScalar χ tx.2)) +
            ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (χ tx.2 * (gradZ tx.1 tx.2 k) i)) +
            ∑ i : Fin 3, ∑ k : Fin 3, G_sc tx.1 tx.2 i k * (z_rep tx.1 tx.2 i * partialDerivScalar k χ tx.2)) +
            p_G tx.1 tx.2 * inner ℝ (z_rep tx.1 tx.2) (gradScalar χ tx.2)) μe :=
          hI1234.add hI4
        rw [hcongr_t,
          integral_add hI12345 hI5,
          integral_add hI1234 hI4,
          integral_add hI123 hI3,
          integral_add hI12 hI2,
          integral_add hI1 htrilin_joint,
          integral_prod _ hI1, integral_prod _ htrilin_joint, integral_prod _ hI2,
          integral_prod _ hI3, integral_prod _ hI4, integral_prod _ hI5]
      rw [hφ_s, hφ_σ, hrhs_split] at h1_lei
      have hT1' := le_trans (le_abs_self _) hT1
      have hT2' := le_trans (le_abs_self _) hT2
      have hT3' := le_trans (le_abs_self _) hT3
      have hT4' := le_trans (le_abs_self _) hT4
      have hT5' := le_trans (le_abs_self _) hT5
      have hTtrilin' := le_trans (le_abs_self _) hnl.1
      dsimp [err_seq, σj, Sj, BG] at *
      linarith
    have hne : { val : ℝ | ∃ s ∈ Set.Icc σj Sj, val = ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep s y‖ ^ 2 }.Nonempty :=
      ⟨_, σj, Set.left_mem_Icc.mpr hσj_lt.le, rfl⟩
    rcases exists_lt_of_lt_csSup hne (sub_lt_self _ (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)))
      with ⟨_, ⟨s_near, hs_near, rfl⟩, hnear_lt⟩
    have hb1 := hlei_bd s_near hs_near
    have hb2 := hlei_bd Sj (Set.right_mem_Icc.mpr hσj_lt.le)
    have hnn1 : 0 ≤ ∫ q in Set.Ioo σj s_near, ∫ y in Metric.ball (0 : Space3) 1, gradNormSq gradZ q y :=
      integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep Sj y‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [hE_eq]; linarith
  have hinit_lim_le : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in Filter.atTop,
      ∫ y in Metric.ball (0 : Space3) 3, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2 ≤
        (2 / c1) ^ 2 + δ := by
    intro δ hδ
    have hsq_tend : Filter.Tendsto (fun j =>
        Real.sqrt (∫ y in Metric.ball (0 : Space3) 3, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2))
        Filter.atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hinit_tend; rwa [Real.sqrt_zero] at h1
    let η0 : ℝ := min 1 (δ / (2 * (2 / c1) + 1))
    have hη0 : 0 < η0 := lt_min zero_lt_one (by positivity)
    filter_upwards [hsq_tend.eventually (gt_mem_nhds hη0)] with j hj
    let μ3 := volume.restrict (Metric.ball (0 : Space3) 3)
    have hu_mem : MemLp (fun y => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)) 2 μ3 :=
      MemLp.restrict (Metric.ball (0 : Space3) 3) (MemLp.ae_eq (rescaleCenterH_ae a (r j) (hr_pos j) (cfg.centers i0) (w0 j))
        (Lp.memLp (rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w0 j)).1))
    have hzσ_mem : MemLp z_σ 2 μ3 := by
      by_cases hσ : 0 < σ
      · have heq : z_σ = fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) := by ext y; simp [z_σ, hσ]
        rw [heq]
        have hqmp : QuasiMeasurePreserving (fun y : Space3 => (Real.sqrt σ)⁻¹ • y) volume volume :=
          ⟨(continuous_const_smul _).measurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 => by
            rw [Measure.map_apply (continuous_const_smul _).measurable hE]
            have hpre : (fun y : Space3 => (Real.sqrt σ)⁻¹ • y) ⁻¹' E = Real.sqrt σ • E := by
              ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
              constructor
              · intro hy; exact ⟨(Real.sqrt σ)⁻¹ • y, hy, by rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]⟩
              · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]
            rw [hpre, Measure.addHaar_smul volume, hE0, mul_zero]⟩
        have hm := (Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
        have hsq := ((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable).mp
          (Lp.memLp (sp.embed f_lim).1)).comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hσ).ne')
        exact MemLp.restrict (Metric.ball (0 : Space3) 3) (((memLp_two_iff_integrable_sq_norm hm).mpr hsq).const_smul (σ ^ (a - (1 / 2 : ℝ))))
      · have heq : z_σ = 0 := by ext y; simp [z_σ, hσ]
        rw [heq]; exact MemLp.zero
    let uLp := hu_mem.toLp _
    let zLp := hzσ_mem.toLp z_σ
    have hu_sq : ‖uLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) 3, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hu_mem.coeFn_toLp.mono fun y hy => by dsimp only [uLp] at hy ⊢; rw [hy, real_inner_self_eq_norm_sq])
    have hz_sq : ‖zLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) 3, ‖z_σ y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hzσ_mem.coeFn_toLp.mono fun y hy => by dsimp only [zLp] at hy ⊢; rw [hy, real_inner_self_eq_norm_sq])
    have hdiff_eq : ‖uLp - zLp‖ = Real.sqrt (∫ y in Metric.ball (0 : Space3) 3, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) := by
      have hsq : ‖uLp - zLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) 3, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub uLp zLp, hu_mem.coeFn_toLp, hzσ_mem.coeFn_toLp] with y h1 h2 h3
        dsimp only [uLp, zLp] at h1 h2 h3 ⊢
        rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hz_le : ‖zLp‖ ≤ 2 / c1 := by
      have hpos : 0 ≤ 2 / c1 := by positivity
      nlinarith [norm_nonneg zLp, hz_σ_norm_le, hz_sq]
    have hu_tri : ‖uLp‖ ≤ 2 / c1 + η0 := by
      have h1 : ‖uLp‖ ≤ ‖zLp‖ + ‖uLp - zLp‖ := by
        calc ‖uLp‖ = ‖zLp + (uLp - zLp)‖ := by abel_nf
          _ ≤ ‖zLp‖ + ‖uLp - zLp‖ := norm_add_le _ _
      linarith [hdiff_eq]
    rw [← hu_sq]
    have hη_sq : η0 ^ 2 ≤ η0 := by have := min_le_left (1 : ℝ) (δ / (2 * (2 / c1) + 1)); nlinarith
    have hη_mul : (2 * (2 / c1) + 1) * η0 ≤ δ := by
      have h1 := min_le_right (1 : ℝ) (δ / (2 * (2 / c1) + 1))
      have hpos : 0 < 2 * (2 / c1) + 1 := by positivity
      calc (2 * (2 / c1) + 1) * η0 ≤ (2 * (2 / c1) + 1) * (δ / (2 * (2 / c1) + 1)) := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = δ := mul_div_cancel₀ δ hpos.ne'
    calc ‖uLp‖ ^ 2 ≤ (2 / c1 + η0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_tri 2
      _ = (2 / c1) ^ 2 + 2 * (2 / c1) * η0 + η0 ^ 2 := by ring
      _ ≤ (2 / c1) ^ 2 + (2 * (2 / c1) + 1) * η0 := by linarith
      _ ≤ (2 / c1) ^ 2 + δ := by linarith
  let gap : ℝ := M ^ 2 - (3 / 2 : ℝ) * (2 / c1) ^ 2
  have hgap : 0 < gap := sub_pos.mpr hM_gt
  have hinv_tend : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev_all := ((hinit_lim_le (gap / 6) (by positivity)).and
    ((herr_tend.eventually (gt_mem_nhds (by positivity : 0 < gap / 12))).and
     ((hinv_tend.eventually (gt_mem_nhds (by positivity : 0 < gap / 4))).and
      (Metric.tendsto_nhds.mp hE_lim (gap / 4) (by positivity)))))
  rcases hev_all.exists with ⟨j, hj_init, hj_err, hj_inv, hj_E⟩
  rw [Real.dist_eq] at hj_E
  have hEj := hE_le j
  have h1 := abs_sub_lt_iff.mp hj_E
  dsimp [gap] at *
  linarith

end NavierStokesPrevalence
