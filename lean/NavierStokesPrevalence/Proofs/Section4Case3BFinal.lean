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
public import NavierStokesPrevalence.Proofs.Section4Case3BHelpers
public import NavierStokesPrevalence.Proofs.Section4Case3B
public import NavierStokesPrevalence.Proofs.Section4Case3BMain

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology Classical

/-! ## Section 4 Case 3b Final Contradiction (`σ < S`) -/

set_option maxHeartbeats 2000000 in
/-- Local energy RHS limit lemma: along a post-Aubin-Lions subsequence with `u_j ∈ [σ_j, S_j]`
converging to `u_star ∈ [σ, S]`, the local energy RHS for `z_rep_j` tested against the spatial
cutoff `φ(s, y) = bump_t s * χ y` converges to `(1/2) ∫ χ |zH u_star|² + ∫_σ^{u_star} ∫ χ |gradZ_31|² ≤ (3/2) C_F`. -/
lemma case3b_local_energy_rhs_tendsto
    (c : CIJPProfileData) (ns : MollifiedNSFacts)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (g : EnergySpace) (i0 : Fin m)
    (hg0 : CenteredBound g (cfg.centers i0))
    {M C_G C_D C_F σ S u_star : ℝ} (hM : 0 < M) (hC_G : 0 < C_G) (hC_D : 0 < C_D) (hC_F : 0 < C_F)
    (hσ0 : 0 ≤ σ) (hσS : σ < S) (hS1 : S ≤ 1) (hu_mem : u_star ∈ Set.Icc σ S)
    {b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1} {ε h t r σ_seq S_seq u_seq : ℕ → ℝ}
    {f : ℕ → Fin m → sp.F} {f_lim : sp.F}
    {w0 : ℕ → EnergySpace} {w : ℕ → ℝ → EnergySpace}
    {z_rep : ℕ → ℝ → Space3 → Space3} {gradZ_seq : ℕ → ℝ → Space3 → Fin 3 → Space3}
    {p_sc : ℕ → ℝ → Space3 → ℝ}
    {z : ℝ → Space3 → Space3} {gradZ_lim : ℝ → Space3 → Fin 3 → Space3}
    {zH : ℝ → EnergySpace} {gradZ_31 : ℝ → Space3 → Fin 3 → Space3} {p_lim : ℝ → Space3 → ℝ}
    (hparams : ∀ j, 0 < ε j ∧ ε j < t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j))
    (hr_ge : ∀ j, Real.sqrt (t j) ≤ r j) (hr_le1 : ∀ j, r j ≤ 1)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds 0))
    (hσ_def : ∀ j, σ_seq j = ε j / (r j) ^ 2)
    (hS_def : ∀ j, S_seq j = t j / (r j) ^ 2)
    (hσ_tend : Filter.Tendsto σ_seq Filter.atTop (nhds σ))
    (hS_tend : Filter.Tendsto S_seq Filter.atTop (nhds S))
    (hu_mem_j : ∀ j, u_seq j ∈ Set.Icc (σ_seq j) (S_seq j))
    (hu_tend : Filter.Tendsto u_seq Filter.atTop (nhds u_star))
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hf_tend : Filter.Tendsto (fun j => f j i0) Filter.atTop (nhds f_lim))
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))
    (hw_init : ∀ j, w j (ε j) = w0 j)
    (hzH_cont_j : ∀ j, ContinuousOn (fun s => rescaleCenterH a (r j) (lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans (hparams j).1 (hparams j).2.1)) (hr_ge j)) (cfg.centers i0) (w j ((r j) ^ 2 * s))) (Set.Icc (σ_seq j) (S_seq j)))
    (hz_rep_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => z_rep j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)))
    (hz_rep_ae : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j),
      z_rep j s =ᵐ[volume] (rescaleCenterH a (r j) (lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans (hparams j).1 (hparams j).2.1)) (hr_ge j)) (cfg.centers i0) (w j ((r j) ^ 2 * s))).1)
    (hgrad_seq_mem : ∀ j, ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ_seq j tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)))
    (hgrad_seq_weak : ∀ j, ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (gradZ_seq j s y i) (η y) = -(∫ y : Space3, inner ℝ (z_rep j s y) (partialDerivVec i η y)))
    (hz_rep_ball : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ ρ : ℝ, 1 ≤ ρ →
      ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep j s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a)))
    (hgrad_seq_ball : ∀ j, ∀ ρ : ℝ, 1 ≤ ρ →
      ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq (gradZ_seq j) s y ≤
        M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a)))
    (hG_sc_mem : ∀ j, ∀ i k : Fin 3,
      let V_sc : ℝ → Space3 → Space3 := fun s y => r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
      let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
      let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => outerProd (z_rep j s y) (V_sc s y) i k + outerProd (V_sc s y) (z_rep j s y) i k + D_sc s y i k
      MemLp (fun tx : ℝ × Space3 => G_sc tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)))
    (hG_sc_int : ∀ j, ∀ s1 s2 : ℝ, σ_seq j ≤ s1 → s1 ≤ s2 → s2 ≤ S_seq j →
      let V_sc : ℝ → Space3 → Space3 := fun s y => r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
      let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
      let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => outerProd (z_rep j s y) (V_sc s y) i k + outerProd (V_sc s y) (z_rep j s y) i k + D_sc s y i k
      ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (G_sc s y) ≤
        C_G * (M ^ 2 * (s2 ^ ((1 : ℝ) / 2 + 2 * a) - s1 ^ ((1 : ℝ) / 2 + 2 * a)) +
          (r j) ^ (2 - 2 * ((1 : ℝ) / 2 + 2 * a)) * (s2 - s1)))
    (hD_sc_int : ∀ j, ∀ s1 s2 : ℝ, σ_seq j ≤ s1 → s1 ≤ s2 → s2 ≤ S_seq j →
      let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
      ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (D_sc s y) ≤
        C_D * (r j) ^ (2 - 2 * ((1 : ℝ) / 2 + 2 * a)) * (s2 - s1))
    (hp_sc_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => p_sc j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)))
    (hp_sc_riesz : ∀ j,
      let V_sc : ℝ → Space3 → Space3 := fun s y => r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
      let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
      let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => outerProd (z_rep j s y) (V_sc s y) i k + outerProd (V_sc s y) (z_rep j s y) i k + D_sc s y i k
      let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 * a) * outerProd (z_rep j s y) (mollify ker (h j / r j) (z_rep j s) y) i k
      ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
        p_sc j s =ᵐ[volume] fun y => ns.rieszPressure (B_sc s) y + ns.rieszPressure (G_sc s) y)
    (hlei_j : ∀ j, ∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ s ∈ Set.Icc (σ_seq j) (S_seq j),
        let V_sc : ℝ → Space3 → Space3 := fun s y => r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
        let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
        let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => outerProd (z_rep j s y) (V_sc s y) i k + outerProd (V_sc s y) (z_rep j s y) i k + D_sc s y i k
        ((1 / 2 : ℝ) * ∫ y : Space3, φ (s, y) * ‖z_rep j s y‖ ^ 2) +
          (∫ q in Set.Ioo (σ_seq j) s, ∫ y : Space3, φ (q, y) * gradNormSq (gradZ_seq j) q y) =
        ((1 / 2 : ℝ) * ∫ y : Space3, φ (σ_seq j, y) * ‖z_rep j (σ_seq j) y‖ ^ 2) +
          (∫ q in Set.Ioo (σ_seq j) s, ∫ y : Space3,
            ((1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 *
                (timeDerivScalar φ q y + laplacianScalar (fun z => φ (q, z)) y
                  + inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j q) y) (gradScalar (fun z => φ (q, z)) y))
              + ∑ i : Fin 3, ∑ k : Fin 3,
                  G_sc q y i k * (φ (q, y) * (gradZ_seq j q y k) i +
                    (z_rep j q y i) * partialDerivScalar k (fun z => φ (q, z)) y)
              + p_sc j q y * inner ℝ (z_rep j q y) (gradScalar (fun z => φ (q, z)) y))))
    (hz_st_lim : ∀ R : ℝ, 0 < R → MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))))
    (hz_strong_lim : ∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun j =>
        ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
          ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
           (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) Filter.atTop (nhds 0))
    (hgrad_weak_lim : ∀ (R : ℝ), 0 < R → ∀ (i : Fin 3) (φ : ℝ × Space3 → Space3),
      MemLp φ 2 ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) →
      Filter.Tendsto (fun j =>
        ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
          inner ℝ (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then gradZ_seq j s y i else 0) (φ (s, y)))
        Filter.atTop (nhds (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
          inner ℝ (if s ∈ Set.Ioo σ S then gradZ_lim s y i else 0) (φ (s, y)))))
    -- Properties of `(zH, gradZ_31, p_lim)` from `case3b_limit_pde_and_lemma31`
    (hzH_cont : ContinuousOn zH (Set.Icc σ S))
    (hzH_ae : ∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s)
    (hzH_init_ae : ((zH σ).1 : Space3 → Space3) =ᵐ[volume]
      fun y => if hσ : 0 < σ then σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) else 0)
    (hgrad31_mem : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ_31 tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)))
    (hgrad31_weak : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (gradZ_31 s y i) (η y) = -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y)))
    (hgrad_eq3 : ∀ i : Fin 3,
      (fun tx : ℝ × Space3 => gradZ_lim tx.1 tx.2 i) =ᵐ[(volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) 3))]
        (fun tx : ℝ × Space3 => gradZ_31 tx.1 tx.2 i))
    (hG_zH_mem : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => linearDriftTensor c z tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)))
    (hp_lim_mem : MemLp (fun tx : ℝ × Space3 => p_lim tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)))
    (hp_lim_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), p_lim s =ᵐ[volume] ns.rieszPressure (linearDriftTensor c z s))
    (hdist_zH : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
      ∫ s in Set.Ioo σ S, ∫ y : Space3,
        (-inner ℝ ((zH s).1 y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              linearDriftTensor c z s y i k * partialDerivScalar k (fun x => η (s, x) i) y
          - p_lim s y * divVec (fun x => η (s, x)) y) = 0)
    (hzH_CF : ∀ s ∈ Set.Icc σ S, ‖zH s‖ ^ 2 ≤ C_F)
    (hgrad31_CF : ∫ s in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ_31 s y ≤ C_F) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in Filter.atTop,
      ((1 / 2 : ℝ) * ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep j (u_seq j) y‖ ^ 2) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y in Metric.ball (0 : Space3) 1, gradNormSq (gradZ_seq j) q y) ≤
      (3 / 2 : ℝ) * C_F + δ := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have ha_23 : (23 / 100 : ℝ) < a := lt_of_le_of_lt c.lam_bounds.1 ha1
  have hr_pos : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans (hparams j).1 (hparams j).2.1)) (hr_ge j)
  have hdom_j : ∀ j, 0 < σ_seq j ∧ σ_seq j < S_seq j ∧ S_seq j ≤ 1 := fun j => by
    rw [hσ_def j, hS_def j]
    refine ⟨div_pos (hparams j).1 (sq_pos_of_pos (hr_pos j)), div_lt_div_of_pos_right (hparams j).2.1 (sq_pos_of_pos (hr_pos j)), ?_⟩
    rw [div_le_one (sq_pos_of_pos (hr_pos j))]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2
    rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this
  rcases exists_spatial_local_energy_cutoff with ⟨χ, φ, hχ_sm, hχ_supp, hχ_01, hχ_1, hχ_sub3,
    hφ_sm, hφ_supp, hφ_eq, hφ_td0, hφ_lap, hφ_grad, hφ_pd⟩
  -- Limiting local energy identity via `ns.parabolic_local_energy_identity` for `(zH, gradZ_31, 0, linearDriftTensor c z, p_lim)` at `u_star`!
  have hlei_lim := ns.parabolic_local_energy_identity σ S zH gradZ_31 (fun _ _ => 0)
    (linearDriftTensor c z) p_lim hσS hzH_cont hgrad31_mem hgrad31_weak
    aestronglyMeasurable_const ⟨0, fun _ _ _ => by simp⟩ (fun _ _ _ _ => by simp)
    hG_zH_mem hp_lim_mem
    (by intro η h1 h2 h3; rw [← hdist_zH η h1 h2 h3]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp [outerProd])
    φ hφ_sm hφ_supp u_star hu_mem
  -- The LHS of `hlei_lim` is `≤ (3 / 2) * C_F`!
  have hlim_le_CF :
      ((1 / 2 : ℝ) * ∫ y : Space3, φ (u_star, y) * ‖(zH u_star).1 y‖ ^ 2) +
        (∫ q in Set.Ioo σ u_star, ∫ y : Space3, φ (q, y) * gradNormSq gradZ_31 q y) ≤ (3 / 2 : ℝ) * C_F := by
    have h1 : ∫ y : Space3, φ (u_star, y) * ‖(zH u_star).1 y‖ ^ 2 ≤ C_F := by
      have hsq := (memLp_two_iff_integrable_sq_norm (Lp.memLp (zH u_star).1).aestronglyMeasurable).mp (Lp.memLp (zH u_star).1)
      have hφ_sq : Integrable (fun y : Space3 => φ (u_star, y) * ‖(zH u_star).1 y‖ ^ 2) volume := by
        refine hsq.mono' ((hφ_sm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hsq.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => ?_)
        rw [hφ_eq u_star ⟨le_trans hσ0 hu_mem.1, le_trans hu_mem.2 hS1⟩ y, Real.norm_of_nonneg (mul_nonneg (hχ_01 y).1 (sq_nonneg _))]
        nlinarith [(hχ_01 y).2, sq_nonneg ‖(zH u_star).1 y‖]
      calc ∫ y : Space3, φ (u_star, y) * ‖(zH u_star).1 y‖ ^ 2
          ≤ ∫ y : Space3, ‖(zH u_star).1 y‖ ^ 2 := integral_mono hφ_sq hsq fun y => by
            rw [hφ_eq u_star ⟨le_trans hσ0 hu_mem.1, le_trans hu_mem.2 hS1⟩ y]
            nlinarith [(hχ_01 y).2, sq_nonneg ‖(zH u_star).1 y‖]
        _ = ‖zH u_star‖ ^ 2 := (energySpace_norm_sq_eq' (zH u_star)).symm
        _ ≤ C_F := hzH_CF u_star hu_mem
    have h2 : ∫ q in Set.Ioo σ u_star, ∫ y : Space3, φ (q, y) * gradNormSq gradZ_31 q y ≤ C_F := by
      have hg_sq : Integrable (fun tx : ℝ × Space3 => gradNormSq gradZ_31 tx.1 tx.2)
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) :=
        integrable_finsetSum _ fun k _ => (memLp_two_iff_integrable_sq_norm (hgrad31_mem k).aestronglyMeasurable).mp (hgrad31_mem k)
      have hsub : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
      have hg_u := hg_sq.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have hφ_g : Integrable (fun tx : ℝ × Space3 => φ tx * gradNormSq gradZ_31 tx.1 tx.2)
          ((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) := by
        refine hg_u.mono' (hφ_sm.continuous.aestronglyMeasurable.mul hg_u.aestronglyMeasurable) ?_
        have hae_q : ∀ᵐ tx ∂((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)), tx.1 ∈ Set.Ioo (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioo).mono fun q hq =>
            Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1) hq)
        filter_upwards [hae_q] with tx htx
        have hgn : 0 ≤ gradNormSq gradZ_31 tx.1 tx.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [hφ_eq tx.1 (Set.Ioo_subset_Icc_self htx) tx.2, Real.norm_of_nonneg (mul_nonneg (hχ_01 tx.2).1 hgn)]
        nlinarith [(hχ_01 tx.2).2, hgn]
      calc ∫ q in Set.Ioo σ u_star, ∫ y : Space3, φ (q, y) * gradNormSq gradZ_31 q y
          ≤ ∫ q in Set.Ioo σ u_star, ∫ y : Space3, gradNormSq gradZ_31 q y := by
            refine integral_mono_ae hφ_g.integral_prod_left hg_u.integral_prod_left ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo, (integrable_prod_iff hφ_g.aestronglyMeasurable).mp hφ_g |>.1,
              (integrable_prod_iff hg_u.aestronglyMeasurable).mp hg_u |>.1] with q hq h1q h2q
            refine integral_mono h1q h2q fun y => ?_
            have hgn : 0 ≤ gradNormSq gradZ_31 q y := Finset.sum_nonneg fun _ _ => sq_nonneg _
            rw [hφ_eq q (Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1) hq)) y]
            nlinarith [(hχ_01 y).2, hgn]
        _ ≤ ∫ q in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ_31 q y :=
            setIntegral_mono_set hg_sq.integral_prod_left
              (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Filter.Eventually.of_forall hsub)
        _ ≤ C_F := hgrad31_CF
    linarith
  -- Now show the RHS of `hlei_j` at `u_seq j` converges to the RHS of `hlei_lim` at `u_star`!
  -- Apply `strong_L2_local_G_conv_and_riesz_weak` on `(σ_j, u_j) → (σ, u_star)`!
  have hG_conv_u := strong_L2_local_G_conv_and_riesz_weak c ns θ cfg ha1 ha2 i0 hM hC_G hC_D
    hr_pos hr_le1 hr_tend hdom_j hu_mem_j hσ_tend hS_tend hu_tend hσS hz_rep_mem hz_rep_ball
    hz_st_lim hz_strong_lim hG_sc_mem hG_sc_int hD_sc_int
  have hz_sub_u := tendsto_subinterval_z_strong_L2 (by norm_num : (0 : ℝ) < 3) hdom_j hu_mem_j
    hσ_tend hS_tend hu_tend hz_rep_mem (hz_st_lim 3 (by norm_num)) (hz_strong_lim 3 (by norm_num))
  rcases rescaled_nonlinear_local_energy_decay ns ker ha_23 ha2 hM χ hχ_sm hχ_supp with ⟨C_nl_err, _, hnl_decay⟩
  let μ013 := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) 3))
  let μ01 := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)
  have hΔχ_cont : Continuous (laplacianScalar χ) := by
    change Continuous (fun x => ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k χ) x)
    refine continuous_finsetSum _ fun k _ => ?_
    have h1 : ContDiff ℝ ∞ (partialDerivScalar k χ) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hχ_sm.fderiv_right (by simp))
    exact (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp (h1.continuous_fderiv (by simp))
  have hΔχ_supp : HasCompactSupport (laplacianScalar χ) := by
    refine HasCompactSupport.of_support_subset_isCompact hχ_supp.isCompact fun x hx => by
      by_contra hnot; apply hx; unfold laplacianScalar; refine Finset.sum_eq_zero fun k _ => ?_
      have hev2 : partialDerivScalar k χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
        have hevy : χ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        unfold partialDerivScalar; rw [hevy.fderiv_eq]; simp
      change fderiv ℝ (partialDerivScalar k χ) x (basis3 k) = 0; rw [hev2.fderiv_eq]; simp
  rcases hΔχ_supp.isCompact.exists_bound_of_continuousOn hΔχ_cont.continuousOn with ⟨MΔ0, hMΔ0⟩
  let MΔ : ℝ := max MΔ0 0
  have hMΔ_bd : ∀ y : Space3, |laplacianScalar χ y| ≤ MΔ := fun y => by
    by_cases hy : y ∈ tsupport (laplacianScalar χ)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMΔ0 y hy) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact le_max_right _ _
  have hΔχ_sub3 : tsupport (laplacianScalar χ) ⊆ Metric.ball (0 : Space3) 3 := by
    refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport χ)) hχ_sub3
    intro x hx; by_contra hnot; apply hx; unfold laplacianScalar; refine Finset.sum_eq_zero fun k _ => ?_
    have hev2 : partialDerivScalar k χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
      have hevy : χ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      unfold partialDerivScalar; rw [hevy.fderiv_eq]; simp
    change fderiv ℝ (partialDerivScalar k χ) x (basis3 k) = 0; rw [hev2.fderiv_eq]; simp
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
    exact hx (by ext i; unfold gradScalar partialDerivScalar; simp only [WithLp.equiv_symm_apply]; rw [hev.fderiv_eq]; simp)
  -- (1) Initial term `(1/2) ∫ χ |z_rep j (σ_seq j)|² → (1/2) ∫ χ |(zH σ).1|²`
  have hT_init : Filter.Tendsto (fun j => (1 / 2 : ℝ) * ∫ y : Space3, χ y * ‖z_rep j (σ_seq j) y‖ ^ 2)
      Filter.atTop (nhds ((1 / 2 : ℝ) * ∫ y : Space3, χ y * ‖(zH σ).1 y‖ ^ 2)) := by
    have hinit_s := rescaled_initial_trace_strong ha1 ha2 sp ker cfg g i0 hg0
      (fun j => (hparams j).1) hr_pos
      (fun j => le_trans (hparams j).2.1.le (by have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2; rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this))
      hr_tend (hσ_tend.congr hσ_def) hf_bd hf_tend hw0 3 (by norm_num)
    let μ3 := volume.restrict (Metric.ball (0 : Space3) 3)
    have hf_lim : MemLp (fun y : Space3 => Real.sqrt (χ y) • (zH σ).1 y) 2 μ3 :=
      ((Lp.memLp (zH σ).1).restrict (Metric.ball (0 : Space3) 3)).norm.mono'
        ((Real.continuous_sqrt.comp hχ_sm.continuous).aestronglyMeasurable.restrict.smul (Lp.memLp (zH σ).1).aestronglyMeasurable.restrict)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hle1 : Real.sqrt (χ y) ≤ 1 := le_trans (Real.sqrt_le_sqrt (hχ_01 y).2) (by rw [Real.sqrt_one])
          nlinarith [norm_nonneg ((zH σ).1 y)])
    have hf_seq : ∀ j, MemLp (fun y : Space3 => Real.sqrt (χ y) • z_rep j (σ_seq j) y) 2 μ3 := fun j =>
      let hm_j : MemLp (z_rep j (σ_seq j)) 2 volume :=
        MemLp.ae_eq (hz_rep_ae j (σ_seq j) (Set.left_mem_Icc.mpr (hdom_j j).2.1.le)).symm (Lp.memLp _)
      (hm_j.restrict (Metric.ball (0 : Space3) 3)).norm.mono'
        ((Real.continuous_sqrt.comp hχ_sm.continuous).aestronglyMeasurable.restrict.smul hm_j.aestronglyMeasurable.restrict)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hle1 : Real.sqrt (χ y) ≤ 1 := le_trans (Real.sqrt_le_sqrt (hχ_01 y).2) (by rw [Real.sqrt_one])
          nlinarith [norm_nonneg (z_rep j (σ_seq j) y)])
    let fL := hf_lim.toLp _
    let fJ : ℕ → MeasureTheory.Lp Space3 2 μ3 := fun j => (hf_seq j).toLp _
    have hdiff_tend : Filter.Tendsto (fun j => ‖fJ j - fL‖ ^ 2) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinit_s
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun j => ?_)
      have hae_w0 : z_rep j (σ_seq j) =ᵐ[volume] fun y => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) := by
        have h1 := (hz_rep_ae j (σ_seq j) (Set.left_mem_Icc.mpr (hdom_j j).2.1.le)).trans
          (rescaleCenterH_ae a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * σ_seq j)))
        have hmul : (r j) ^ 2 * σ_seq j = ε j := by rw [hσ_def j, mul_div_cancel₀ _ (sq_pos_of_pos (hr_pos j)).ne']
        rw [hmul, hw_init j] at h1; exact h1
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : IntegrableOn (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) -
          (if hσ : 0 < σ then σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) else 0)‖ ^ 2) (Metric.ball (0 : Space3) 3) := by
        have hm1 : MemLp (z_rep j (σ_seq j)) 2 μ3 :=
          (MemLp.ae_eq (hz_rep_ae j (σ_seq j) (Set.left_mem_Icc.mpr (hdom_j j).2.1.le)).symm (Lp.memLp _)).restrict (Metric.ball (0 : Space3) 3)
        have hm2 : MemLp (zH σ).1 2 μ3 := (Lp.memLp (zH σ).1).restrict (Metric.ball (0 : Space3) 3)
        refine ((memLp_two_iff_integrable_sq_norm (hm1.sub hm2).aestronglyMeasurable).mp (hm1.sub hm2)).congr ?_
        filter_upwards [ae_restrict_of_ae hae_w0, ae_restrict_of_ae hzH_init_ae] with y h1 h2
        rw [Pi.sub_apply, h1, h2]
      refine integral_mono_ae (L2.integrable_inner (fJ j - fL) (fJ j - fL)) h1 ?_
      filter_upwards [Lp.coeFn_sub (fJ j) fL, (hf_seq j).coeFn_toLp, hf_lim.coeFn_toLp,
        ae_restrict_of_ae hae_w0, ae_restrict_of_ae hzH_init_ae] with y hsub h1' h2' h3' h4'
      rw [hsub, Pi.sub_apply, h1', h2', real_inner_self_eq_norm_sq, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hχ_01 y).1, h3', h4']
      nlinarith [(hχ_01 y).2, sq_nonneg ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) -
        (if hσ : 0 < σ then σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) else 0)‖]
    have hnorm_tend : Filter.Tendsto (fun j => ‖fJ j‖ ^ 2) Filter.atTop (nhds (‖fL‖ ^ 2)) := by
      have hrt : Filter.Tendsto (fun j => ‖fJ j - fL‖) Filter.atTop (nhds 0) := by
        have h1 := (Real.continuous_sqrt.tendsto 0).comp hdiff_tend; rw [Real.sqrt_zero] at h1
        exact h1.congr fun j => Real.sqrt_sq (norm_nonneg _)
      exact ((tendsto_iff_norm_sub_tendsto_zero.mpr hrt).norm).pow 2
    have hfJ_eq : ∀ j, ‖fJ j‖ ^ 2 = ∫ y : Space3, χ y * ‖z_rep j (σ_seq j) y‖ ^ 2 := fun j => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : ∫ y in Metric.ball (0 : Space3) 3, inner ℝ (fJ j y) (fJ j y) =
          ∫ y in Metric.ball (0 : Space3) 3, χ y * ‖z_rep j (σ_seq j) y‖ ^ 2 :=
        integral_congr_ae ((hf_seq j).coeFn_toLp.mono fun y hy => by
          dsimp only [fJ]; rw [hy, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hχ_01 y).1])
      rw [h1, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Metric.ball (0 : Space3) 3
      · simp only [Set.indicator, hy, ↓reduceIte]
      · simp only [Set.indicator, hy, ↓reduceIte, image_eq_zero_of_notMem_tsupport (fun h => hy (hχ_sub3 h)), zero_mul]
    have hfL_eq : ‖fL‖ ^ 2 = ∫ y : Space3, χ y * ‖(zH σ).1 y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : ∫ y in Metric.ball (0 : Space3) 3, inner ℝ (fL y) (fL y) =
          ∫ y in Metric.ball (0 : Space3) 3, χ y * ‖(zH σ).1 y‖ ^ 2 :=
        integral_congr_ae (hf_lim.coeFn_toLp.mono fun y hy => by
          dsimp only [fL]; rw [hy, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hχ_01 y).1])
      rw [h1, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Metric.ball (0 : Space3) 3
      · simp only [Set.indicator, hy, ↓reduceIte]
      · simp only [Set.indicator, hy, ↓reduceIte, image_eq_zero_of_notMem_tsupport (fun h => hy (hχ_sub3 h)), zero_mul]
    rw [← hfL_eq]; exact (hnorm_tend.const_mul (1 / 2 : ℝ)).congr fun j => by rw [hfJ_eq j]
  -- (2) `∫_{σ_j}^{u_j} ∫ (1/2) |z_rep j|² Δχ → ∫_σ^{u_star} ∫ (1/2) |(zH).1|² Δχ`
  have hT_lap : Filter.Tendsto (fun j => ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * laplacianScalar χ y)
      Filter.atTop (nhds (∫ q in Set.Ioo σ u_star, ∫ y : Space3, (1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 * laplacianScalar χ y)) := by
    let zj_ext : ℕ → ℝ × Space3 → Space3 := fun j tx => if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0
    let zl_ext : ℝ × Space3 → Space3 := fun tx => if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0
    have hzj_m : ∀ j, MemLp (zj_ext j) 2 μ013 := fun j => by
      have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2)
      have hsubS : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
      have hind : zj_ext j = Set.indicator (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
        funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (u_seq j) <;>
          simp only [zj_ext, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
      rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
      have hrest : μ013.restrict (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) =
          (volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
        dsimp [μ013]
        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
          Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
      rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) Measure.restrict_le_self)
    have hzl_m : MemLp zl_ext 2 μ013 := by
      have hsub01 := Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1)
      have hsubS : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
      have hind : zl_ext = Set.indicator (Set.Ioo σ u_star ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
        funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ u_star <;>
          simp only [zl_ext, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
      rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
      have hrest : μ013.restrict (Set.Ioo σ u_star ×ˢ Set.univ) =
          (volume.restrict (Set.Ioo σ u_star)).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
        dsimp [μ013]
        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
          Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
      rw [hrest]; exact (hz_st_lim 3 (by norm_num)).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
    have hzl_bd : ∃ Bz : ℝ, 0 ≤ Bz ∧ ∀ j, ∫ tx : ℝ × Space3, ‖zj_ext j tx‖ ^ 2 ∂μ013 ≤ Bz ^ 2 := by
      refine ⟨M * (3 : ℝ) ^ d, mul_nonneg hM.le (Real.rpow_nonneg (by norm_num) d), fun j => ?_⟩
      have hsq := (memLp_two_iff_integrable_sq_norm (hzj_m j).aestronglyMeasurable).mp (hzj_m j)
      rw [integral_prod _ hsq, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ d) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm d 2]
      have hconst : ∫ _ in Set.Ioo (0 : ℝ) 1, (M ^ 2 * (3 : ℝ) ^ (2 * d)) = M ^ 2 * (3 : ℝ) ^ (2 * d) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
      rw [← hconst]; refine setIntegral_mono_on hsq.integral_prod_left (integrableOn_const_lt_top _ measure_Ioo_lt_top) measurableSet_Ioo fun q _ => ?_
      by_cases hq : q ∈ Set.Ioo (σ_seq j) (u_seq j)
      · simp only [zj_ext, hq, ↓reduceIte]; exact hz_rep_ball j q ⟨hq.1.le, le_trans hq.2.le (hu_mem_j j).2⟩ 3 (by norm_num)
      · simp only [zj_ext, hq, ↓reduceIte, norm_zero, zero_pow two_ne_zero, integral_zero]; exact mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (by norm_num) _)
    rcases hzl_bd with ⟨Bz, hBz_nn, hBz⟩
    have hΔzj_m : ∀ j, MemLp (fun tx : ℝ × Space3 => laplacianScalar χ tx.2 • zj_ext j tx) 2 μ013 := fun j =>
      ((hzj_m j).norm.const_mul MΔ).mono' ((hΔχ_cont.comp continuous_snd).aestronglyMeasurable.smul (hzj_m j).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hMΔ_bd tx.2) (norm_nonneg _))
    have hΔzl_m : MemLp (fun tx : ℝ × Space3 => laplacianScalar χ tx.2 • zl_ext tx) 2 μ013 :=
      (hzl_m.norm.const_mul MΔ).mono' ((hΔχ_cont.comp continuous_snd).aestronglyMeasurable.smul hzl_m.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hMΔ_bd tx.2) (norm_nonneg _))
    have hconv := tendsto_integral_strong_inner_weak (μ := μ013) (B := MΔ * Bz) (mul_nonneg (le_max_right _ _) hBz_nn)
      (f_seq := zj_ext) (f := zl_ext)
      (g_seq := fun j tx => laplacianScalar χ tx.2 • zj_ext j tx)
      (g := fun tx => laplacianScalar χ tx.2 • zl_ext tx)
      hzj_m hzl_m hΔzj_m hΔzl_m
      (by refine hz_sub_u.congr fun j => ?_
          have hI : Integrable (fun tx : ℝ × Space3 => ‖zj_ext j tx - zl_ext tx‖ ^ 2) μ013 :=
            (memLp_two_iff_integrable_sq_norm ((hzj_m j).sub hzl_m).aestronglyMeasurable).mp ((hzj_m j).sub hzl_m)
          exact (integral_prod _ hI).symm)
      (fun j => by
        rw [mul_pow]
        have h1 := (memLp_two_iff_integrable_sq_norm (hzj_m j).aestronglyMeasurable).mp (hzj_m j)
        calc ∫ tx : ℝ × Space3, ‖laplacianScalar χ tx.2 • zj_ext j tx‖ ^ 2 ∂μ013
            ≤ ∫ tx : ℝ × Space3, MΔ ^ 2 * ‖zj_ext j tx‖ ^ 2 ∂μ013 :=
              integral_mono ((memLp_two_iff_integrable_sq_norm (hΔzj_m j).aestronglyMeasurable).mp (hΔzj_m j)) (h1.const_mul _) fun tx => by
                rw [norm_smul, Real.norm_eq_abs, mul_pow]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hMΔ_bd tx.2) 2) (sq_nonneg _)
          _ = MΔ ^ 2 * ∫ tx : ℝ × Space3, ‖zj_ext j tx‖ ^ 2 ∂μ013 := integral_const_mul _ _
          _ ≤ MΔ ^ 2 * Bz ^ 2 := mul_le_mul_of_nonneg_left (hBz j) (sq_nonneg MΔ))
      (by
        have h0 := tendsto_integral_strong_inner_weak (μ := μ013) (B := ‖hΔzl_m.toLp _‖) (norm_nonneg _)
          hzj_m hzl_m (fun _ => hΔzl_m) hΔzl_m
          (by refine hz_sub_u.congr fun j => ?_
              have hI : Integrable (fun tx : ℝ × Space3 => ‖zj_ext j tx - zl_ext tx‖ ^ 2) μ013 :=
                (memLp_two_iff_integrable_sq_norm ((hzj_m j).sub hzl_m).aestronglyMeasurable).mp ((hzj_m j).sub hzl_m)
              exact (integral_prod _ hI).symm)
          (fun _ => by rw [← real_inner_self_eq_norm_sq, L2.inner_def]; exact le_of_eq (integral_congr_ae (hΔzl_m.coeFn_toLp.symm.mono fun tx htx => by dsimp only at htx ⊢; rw [htx, real_inner_self_eq_norm_sq])))
          tendsto_const_nhds
        refine h0.congr fun j => integral_congr_ae (Filter.Eventually.of_forall fun tx => ?_)
        dsimp only; rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm])
    -- Identify the `j`-th and limit integrals in `hconv.const_mul (1/2)`!
    have hlhs_eq : ∀ j, (1 / 2 : ℝ) * ∫ tx : ℝ × Space3, inner ℝ (laplacianScalar χ tx.2 • zj_ext j tx) (zj_ext j tx) ∂μ013 =
        ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * laplacianScalar χ y := fun j => by
      rw [← integral_const_mul, integral_prod _ ((memLp_integrable_inner (hΔzj_m j) (hzj_m j)).const_mul _)]
      have h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3, (1 / 2 : ℝ) * inner ℝ (laplacianScalar χ y • zj_ext j (q, y)) (zj_ext j (q, y)) =
          Set.indicator (Set.Ioo (σ_seq j) (u_seq j)) (fun q => ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * laplacianScalar χ y) q := fun q _ => by
        by_cases hq : q ∈ Set.Ioo (σ_seq j) (u_seq j)
        · simp only [Set.indicator, hq, zj_ext, ↓reduceIte]
          rw [← integral_indicator measurableSet_ball]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ Metric.ball (0 : Space3) 3
          · simp only [Set.indicator, hy, ↓reduceIte, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
          · simp only [Set.indicator, hy, ↓reduceIte]
            rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hΔχ_sub3 h)), mul_zero]
        · simp only [Set.indicator, hq, zj_ext, ↓reduceIte, smul_zero, inner_zero_right, mul_zero, integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2))]
    have hrhs_eq : (1 / 2 : ℝ) * ∫ tx : ℝ × Space3, inner ℝ (laplacianScalar χ tx.2 • zl_ext tx) (zl_ext tx) ∂μ013 =
        ∫ q in Set.Ioo σ u_star, ∫ y : Space3, (1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 * laplacianScalar χ y := by
      rw [← integral_const_mul, integral_prod _ ((memLp_integrable_inner hΔzl_m hzl_m).const_mul _)]
      have h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3, (1 / 2 : ℝ) * inner ℝ (laplacianScalar χ y • zl_ext (q, y)) (zl_ext (q, y)) =
          Set.indicator (Set.Ioo σ u_star) (fun q => ∫ y : Space3, (1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 * laplacianScalar χ y) q := fun q _ => by
        by_cases hq : q ∈ Set.Ioo σ u_star
        · simp only [Set.indicator, hq, zl_ext, ↓reduceIte]
          rw [← integral_indicator measurableSet_ball]
          refine integral_congr_ae ?_
          filter_upwards [hzH_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩] with y hy
          by_cases hyb : y ∈ Metric.ball (0 : Space3) 3
          · simp only [Set.indicator, hyb, ↓reduceIte, real_inner_smul_left, real_inner_self_eq_norm_sq, hy]; ring
          · simp only [Set.indicator, hyb, ↓reduceIte]
            rw [image_eq_zero_of_notMem_tsupport (fun h => hyb (hΔχ_sub3 h)), mul_zero]
        · simp only [Set.indicator, hq, zl_ext, ↓reduceIte, smul_zero, inner_zero_right, mul_zero, integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1))]
    rw [← hrhs_eq]; exact (hconv.const_mul (1 / 2 : ℝ)).congr hlhs_eq
  -- Common abbreviations for the extended tensors `G_j_ext` and `G_lim_ext` from `hG_conv_u`
  let G_sc_j : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun j s y i k =>
    let V_sc := r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
    let D_sc := (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
    outerProd (z_rep j s y) V_sc i k + outerProd V_sc (z_rep j s y) i k + D_sc
  let G_j_ext : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun j s y i k =>
    if s ∈ Set.Ioo (σ_seq j) (u_seq j) then G_sc_j j s y i k else 0
  let G_lim_ext : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
    if s ∈ Set.Ioo σ u_star then linearDriftTensor c z s y i k else 0
  have hG_zH_ae : ∀ q ∈ Set.Ioo σ u_star, ∀ i k : Fin 3,
      (fun y : Space3 => linearDriftTensor c z q y i k) =ᵐ[volume]
        fun y => linearDriftTensor c (fun s x => (zH s).1 x) q y i k := fun q hq i k => by
    filter_upwards [hzH_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩] with y hy
    unfold linearDriftTensor outerProd; dsimp only; rw [hy]
  -- (3) `∫_{σ_j}^{u_j} ∫ ∑ i k, G_sc_j : (χ gradZ_seq j) → ∫_σ^{u_star} ∫ ∑ i k, G_zH : (χ gradZ_31)`
  have hT_Ggrad : Filter.Tendsto (fun j =>
      ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i))
      Filter.atTop (nhds (∫ q in Set.Ioo σ u_star, ∫ y : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z q y i k * (χ y * (gradZ_31 q y k) i))) := by
    have hcomp : ∀ i k : Fin 3, Filter.Tendsto (fun j =>
        ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i))
        Filter.atTop (nhds (∫ q in Set.Ioo σ u_star, ∫ y : Space3,
          linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (χ y * (gradZ_31 q y k) i))) := by
      intro i k
      let f_seq : ℕ → ℝ × Space3 → ℝ := fun j tx => χ tx.2 * G_j_ext j tx.1 tx.2 i k
      let f_lim_t : ℝ × Space3 → ℝ := fun tx => χ tx.2 * G_lim_ext tx.1 tx.2 i k
      let g_seq : ℕ → ℝ × Space3 → ℝ := fun j tx => if tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j) then (gradZ_seq j tx.1 tx.2 k) i else 0
      let g_lim_t : ℝ × Space3 → ℝ := fun tx => if tx.1 ∈ Set.Ioo σ S then (gradZ_lim tx.1 tx.2 k) i else 0
      have hGj3 : ∀ j, MemLp (fun tx : ℝ × Space3 => G_j_ext j tx.1 tx.2 i k) 2 μ013 := fun j =>
        (hG_conv_u.1 j i k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hGl3 : MemLp (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) 2 μ013 :=
        (hG_conv_u.2.1 i k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hf_seq_m : ∀ j, MemLp (f_seq j) 2 μ013 := fun j =>
        (hGj3 j).norm.mono' ((hχ_sm.continuous.comp continuous_snd).aestronglyMeasurable.mul (hGj3 j).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |χ tx.2 * G_j_ext j tx.1 tx.2 i k| ≤ |G_j_ext j tx.1 tx.2 i k|
            rw [abs_mul, abs_of_nonneg (hχ_01 tx.2).1]
            nlinarith [(hχ_01 tx.2).2, abs_nonneg (G_j_ext j tx.1 tx.2 i k)])
      have hf_lim_m : MemLp f_lim_t 2 μ013 :=
        hGl3.norm.mono' ((hχ_sm.continuous.comp continuous_snd).aestronglyMeasurable.mul hGl3.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |χ tx.2 * G_lim_ext tx.1 tx.2 i k| ≤ |G_lim_ext tx.1 tx.2 i k|
            rw [abs_mul, abs_of_nonneg (hχ_01 tx.2).1]
            nlinarith [(hχ_01 tx.2).2, abs_nonneg (G_lim_ext tx.1 tx.2 i k)])
      have hg_seq_m : ∀ j, MemLp (g_seq j) 2 μ013 := fun j => by
        have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (hdom_j j).2.2
        have hind : g_seq j = Set.indicator (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) (fun tx => (gradZ_seq j tx.1 tx.2 k) i) := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (S_seq j) <;>
            simp only [g_seq, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ013.restrict (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
          dsimp [μ013]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]
        exact (((hgrad_seq_mem j k).norm).mono'
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hgrad_seq_mem j k).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ_seq j tx.1 tx.2 k) i)).mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hg_lim_ae31 : g_lim_t =ᵐ[μ013] fun tx => if tx.1 ∈ Set.Ioo σ S then (gradZ_31 tx.1 tx.2 k) i else 0 := by
        have hsub01 := Set.Ioo_subset_Ioo hσ0 hS1
        have hrest : μ013.restrict (Set.Ioo σ S ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
          dsimp [μ013]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        have h1 : ∀ᵐ tx ∂μ013, tx ∈ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) → gradZ_lim tx.1 tx.2 k = gradZ_31 tx.1 tx.2 k := by
          rw [← ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ), hrest]
          exact hgrad_eq3 k
        filter_upwards [h1] with tx htx
        by_cases hqS : tx.1 ∈ Set.Ioo σ S
        · simp only [g_lim_t, hqS, ↓reduceIte]; rw [htx ⟨hqS, trivial⟩]
        · simp only [g_lim_t, hqS, ↓reduceIte]
      have hg_lim_m : MemLp g_lim_t 2 μ013 := by
        refine MemLp.ae_eq hg_lim_ae31.symm ?_
        have hsub01 := Set.Ioo_subset_Ioo hσ0 hS1
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ S then (gradZ_31 tx.1 tx.2 k) i else 0) =
            Set.indicator (Set.Ioo σ S ×ˢ Set.univ) (fun tx => (gradZ_31 tx.1 tx.2 k) i) := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ S <;>
            simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ013.restrict (Set.Ioo σ S ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
          dsimp [μ013]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]
        exact (((hgrad31_mem k).norm).mono'
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hgrad31_mem k).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ_31 tx.1 tx.2 k) i)).mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hf_strong : Filter.Tendsto (fun j => ∫ tx : ℝ × Space3, (f_seq j tx - f_lim_t tx) ^ 2 ∂μ013) Filter.atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hG_conv_u.2.2.1 3 (by norm_num) i k)
          (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun j => ?_)
        have h1 : Integrable (fun tx : ℝ × Space3 => (f_seq j tx - f_lim_t tx) ^ 2) μ013 :=
          (memLp_two_iff_integrable_sq ((hf_seq_m j).sub hf_lim_m).aestronglyMeasurable).mp ((hf_seq_m j).sub hf_lim_m)
        have h2 : Integrable (fun tx : ℝ × Space3 => (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k) ^ 2) μ013 :=
          (memLp_two_iff_integrable_sq ((hGj3 j).sub hGl3).aestronglyMeasurable).mp ((hGj3 j).sub hGl3)
        rw [← integral_prod _ h2]
        refine integral_mono h1 h2 fun tx => ?_
        dsimp only [f_seq, f_lim_t]; rw [← mul_sub, mul_pow]
        have hχ2 : (χ tx.2) ^ 2 ≤ 1 := by nlinarith [(hχ_01 tx.2).1, (hχ_01 tx.2).2]
        nlinarith [sq_nonneg (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k)]
      have hg_bd : ∀ j, ∫ tx : ℝ × Space3, (g_seq j tx) ^ 2 ∂μ013 ≤ (M * (3 : ℝ) ^ d) ^ 2 := fun j => by
        have hsq := (memLp_two_iff_integrable_sq (hg_seq_m j).aestronglyMeasurable).mp (hg_seq_m j)
        have hgr_sq : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradZ_seq j) tx.1 tx.2)
            ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) 3))) :=
          integrable_finsetSum _ fun l _ =>
            ((memLp_two_iff_integrable_sq_norm (hgrad_seq_mem j l).aestronglyMeasurable).mp (hgrad_seq_mem j l)).mono_measure
              (Measure.prod_mono le_rfl Measure.restrict_le_self)
        rw [integral_prod _ hsq, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ d) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm d 2]
        have hrew : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3, (g_seq j (s, y)) ^ 2 =
            ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) 3, ((gradZ_seq j s y k) i) ^ 2 := by
          have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3, (g_seq j (s, y)) ^ 2 =
              Set.indicator (Set.Ioo (σ_seq j) (S_seq j)) (fun s => ∫ y in Metric.ball (0 : Space3) 3, ((gradZ_seq j s y k) i) ^ 2) s := fun s _ => by
            by_cases hs : s ∈ Set.Ioo (σ_seq j) (S_seq j) <;>
              simp only [g_seq, Set.indicator, hs, ↓reduceIte, zero_pow two_ne_zero, integral_zero]
          rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (hdom_j j).1.le (hdom_j j).2.2)]
        rw [hrew]
        have hcomp_le : ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) 3, ((gradZ_seq j s y k) i) ^ 2 ≤
            ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) 3, gradNormSq (gradZ_seq j) s y := by
          have hk_sq : Integrable (fun tx : ℝ × Space3 => ((gradZ_seq j tx.1 tx.2 k) i) ^ 2)
              ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) 3))) := by
            have h1 : Integrable (fun tx : ℝ × Space3 => ‖gradZ_seq j tx.1 tx.2 k‖ ^ 2)
                ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) 3))) :=
              ((memLp_two_iff_integrable_sq_norm (hgrad_seq_mem j k).aestronglyMeasurable).mp (hgrad_seq_mem j k)).mono_measure
                (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := Metric.ball (0 : Space3) 3)))
            refine h1.mono' (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
              ((hgrad_seq_mem j k).aestronglyMeasurable.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := Metric.ball (0 : Space3) 3))))).pow 2)
              (Filter.Eventually.of_forall fun tx => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ_seq j tx.1 tx.2 k) i) 2
          rw [← integral_prod _ hk_sq, ← integral_prod _ hgr_sq]
          refine integral_mono hk_sq hgr_sq fun tx => ?_
          unfold gradNormSq
          have h1 : ((gradZ_seq j tx.1 tx.2 k) i) ^ 2 ≤ ‖gradZ_seq j tx.1 tx.2 k‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ_seq j tx.1 tx.2 k) i) 2
          exact le_trans h1 (Finset.single_le_sum (f := fun l : Fin 3 => ‖gradZ_seq j tx.1 tx.2 l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
        exact le_trans hcomp_le (hgrad_seq_ball j 3 (by norm_num))
      have hg_weak : Filter.Tendsto (fun j => ∫ tx : ℝ × Space3, f_lim_t tx * g_seq j tx ∂μ013)
          Filter.atTop (nhds (∫ tx : ℝ × Space3, f_lim_t tx * g_lim_t tx ∂μ013)) := by
        have hφ_m : MemLp (fun tx : ℝ × Space3 => f_lim_t tx • basis3 i) 2 μ013 :=
          hf_lim_m.norm.mono' (hf_lim_m.aestronglyMeasurable.smul aestronglyMeasurable_const)
            (Filter.Eventually.of_forall fun tx => by
              rw [norm_smul, Real.norm_eq_abs]
              have hb1 : ‖basis3 i‖ = 1 := by
                unfold basis3; rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]; simp
              rw [hb1, mul_one])
        have hw := hgrad_weak_lim 3 (by norm_num) k (fun tx => f_lim_t tx • basis3 i) hφ_m
        have hbasis : ∀ v : Space3, inner ℝ v (basis3 i) = v i := fun v => by
          unfold basis3; rw [EuclideanSpace.inner_single_right]; simp
        have hlhs_w : ∀ j, ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3,
            inner ℝ (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then gradZ_seq j s y k else 0) (f_lim_t (s, y) • basis3 i) =
            ∫ tx : ℝ × Space3, f_lim_t tx * g_seq j tx ∂μ013 := fun j => by
          have hI : Integrable (fun tx : ℝ × Space3 => f_lim_t tx * g_seq j tx) μ013 :=
            hf_lim_m.integrable_mul (hg_seq_m j)
          rw [integral_prod _ hI]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ => setIntegral_congr_fun measurableSet_ball fun y _ => ?_
          rw [real_inner_smul_right]; by_cases hs : s ∈ Set.Ioo (σ_seq j) (S_seq j)
          · simp only [g_seq, hs, ↓reduceIte, hbasis]
          · simp only [g_seq, hs, ↓reduceIte, inner_zero_left, mul_zero]
        have hrhs_w : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3,
            inner ℝ (if s ∈ Set.Ioo σ S then gradZ_lim s y k else 0) (f_lim_t (s, y) • basis3 i) =
            ∫ tx : ℝ × Space3, f_lim_t tx * g_lim_t tx ∂μ013 := by
          have hI : Integrable (fun tx : ℝ × Space3 => f_lim_t tx * g_lim_t tx) μ013 :=
            hf_lim_m.integrable_mul hg_lim_m
          rw [integral_prod _ hI]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ => setIntegral_congr_fun measurableSet_ball fun y _ => ?_
          rw [real_inner_smul_right]; by_cases hs : s ∈ Set.Ioo σ S
          · simp only [g_lim_t, hs, ↓reduceIte, hbasis]
          · simp only [g_lim_t, hs, ↓reduceIte, inner_zero_left, mul_zero]
        rw [hrhs_w] at hw; exact hw.congr hlhs_w
      have hconv := tendsto_integral_strong_mul_weak (μ := μ013) (mul_nonneg hM.le (Real.rpow_nonneg (by norm_num) d))
        hf_seq_m hf_lim_m hg_seq_m hg_lim_m hf_strong hg_bd hg_weak
      have hlhs_eq : ∀ j, ∫ tx : ℝ × Space3, f_seq j tx * g_seq j tx ∂μ013 =
          ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i) := fun j => by
        have hI : Integrable (fun tx : ℝ × Space3 => f_seq j tx * g_seq j tx) μ013 :=
          (hf_seq_m j).integrable_mul (hg_seq_m j)
        rw [integral_prod _ hI]
        have h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3, f_seq j (q, y) * g_seq j (q, y) =
            Set.indicator (Set.Ioo (σ_seq j) (u_seq j))
              (fun q => ∫ y : Space3, G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i)) q := fun q _ => by
          by_cases hq : q ∈ Set.Ioo (σ_seq j) (u_seq j)
          · have hqS : q ∈ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2 hq
            simp only [Set.indicator, hq, hqS, f_seq, g_seq, G_j_ext, ↓reduceIte]
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ Metric.ball (0 : Space3) 3
            · simp only [Set.indicator, hy, ↓reduceIte]; ring
            · simp only [Set.indicator, hy, ↓reduceIte, image_eq_zero_of_notMem_tsupport (fun h => hy (hχ_sub3 h)), zero_mul, mul_zero]
          · simp only [Set.indicator, hq, f_seq, G_j_ext, ↓reduceIte, mul_zero, zero_mul, integral_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2))]
      have hrhs_eq : ∫ tx : ℝ × Space3, f_lim_t tx * g_lim_t tx ∂μ013 =
          ∫ q in Set.Ioo σ u_star, ∫ y : Space3,
            linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (χ y * (gradZ_31 q y k) i) := by
        have hae_eq : (fun tx : ℝ × Space3 => f_lim_t tx * g_lim_t tx) =ᵐ[μ013]
            fun tx => f_lim_t tx * (if tx.1 ∈ Set.Ioo σ S then (gradZ_31 tx.1 tx.2 k) i else 0) :=
          hg_lim_ae31.mono fun tx htx => by dsimp only; rw [htx]
        have hI : Integrable (fun tx : ℝ × Space3 => f_lim_t tx * (if tx.1 ∈ Set.Ioo σ S then (gradZ_31 tx.1 tx.2 k) i else 0)) μ013 :=
          (hf_lim_m.integrable_mul hg_lim_m).congr hae_eq
        rw [integral_congr_ae hae_eq, integral_prod _ hI]
        have h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
            ∫ y in Metric.ball (0 : Space3) 3, f_lim_t (q, y) * (if q ∈ Set.Ioo σ S then (gradZ_31 q y k) i else 0) =
            Set.indicator (Set.Ioo σ u_star)
              (fun q => ∫ y : Space3, linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (χ y * (gradZ_31 q y k) i)) q := fun q _ => by
          by_cases hq : q ∈ Set.Ioo σ u_star
          · have hqS : q ∈ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2 hq
            simp only [Set.indicator, hq, hqS, f_lim_t, G_lim_ext, ↓reduceIte]
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae ?_
            filter_upwards [hG_zH_ae q hq i k] with y hy
            by_cases hyb : y ∈ Metric.ball (0 : Space3) 3
            · simp only [Set.indicator, hyb, ↓reduceIte, hy]; ring
            · simp only [Set.indicator, hyb, ↓reduceIte, image_eq_zero_of_notMem_tsupport (fun h => hyb (hχ_sub3 h)), zero_mul, mul_zero]
          · simp only [Set.indicator, hq, f_lim_t, G_lim_ext, ↓reduceIte, mul_zero, zero_mul, integral_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1))]
      rw [← hrhs_eq]; exact hconv.congr hlhs_eq
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => hcomp i k
    have hmem_G_j : ∀ j (i k : Fin 3), Integrable (fun tx : ℝ × Space3 => G_sc_j j tx.1 tx.2 i k * (χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i))
        ((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) := fun j i k => by
      have hsub : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
      have h1 := (hG_sc_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i) 2
          ((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) := by
        have hg := (hgrad_seq_mem j k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
        refine hg.norm.mono' ((hχ_sm.continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun tx => ?_)
        change |χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i| ≤ ‖gradZ_seq j tx.1 tx.2 k‖
        rw [abs_mul, abs_of_nonneg (hχ_01 tx.2).1]
        exact le_trans (mul_le_mul (hχ_01 tx.2).2 (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ_seq j tx.1 tx.2 k) i) (abs_nonneg _) zero_le_one) (by rw [one_mul])
      exact h1.integrable_mul h2
    have hmem_G_l : ∀ i k : Fin 3, Integrable (fun tx : ℝ × Space3 => linearDriftTensor c z tx.1 tx.2 i k * (χ tx.2 * (gradZ_31 tx.1 tx.2 k) i))
        ((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) := fun i k => by
      have hsub : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
      have h1 := (hG_zH_mem i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => χ tx.2 * (gradZ_31 tx.1 tx.2 k) i) 2
          ((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) := by
        have hg := (hgrad31_mem k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
        refine hg.norm.mono' ((hχ_sm.continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun tx => ?_)
        change |χ tx.2 * (gradZ_31 tx.1 tx.2 k) i| ≤ ‖gradZ_31 tx.1 tx.2 k‖
        rw [abs_mul, abs_of_nonneg (hχ_01 tx.2).1]
        exact le_trans (mul_le_mul (hχ_01 tx.2).2 (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ_31 tx.1 tx.2 k) i) (abs_nonneg _) zero_le_one) (by rw [one_mul])
      exact h1.integrable_mul h2
    have hsum_j : ∀ j, (∑ i : Fin 3, ∑ k : Fin 3, ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i)) =
        ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i) := fun j => by
      have h1 : ∀ i : Fin 3, (∑ k : Fin 3, ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
          G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i)) =
          ∫ tx, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * (χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i)
          ∂((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) := fun i => by
        simp_rw [← integral_prod _ (hmem_G_j j i _)]
        exact (integral_finsetSum _ fun k _ => hmem_G_j j i k).symm
      simp_rw [h1]
      rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hmem_G_j j i k]
      exact integral_prod _ (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hmem_G_j j i k)
    have hsum_l : (∑ i : Fin 3, ∑ k : Fin 3, ∫ q in Set.Ioo σ u_star, ∫ y : Space3, linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (χ y * (gradZ_31 q y k) i)) =
        ∫ q in Set.Ioo σ u_star, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z q y i k * (χ y * (gradZ_31 q y k) i) := by
      have h1 : ∀ i : Fin 3, (∑ k : Fin 3, ∫ q in Set.Ioo σ u_star, ∫ y : Space3,
          linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (χ y * (gradZ_31 q y k) i)) =
          ∫ tx, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * (χ tx.2 * (gradZ_31 tx.1 tx.2 k) i)
          ∂((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) := fun i => by
        have hrew : ∀ k : Fin 3, (∫ q in Set.Ioo σ u_star, ∫ y : Space3,
            linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (χ y * (gradZ_31 q y k) i)) =
            ∫ tx, linearDriftTensor c z tx.1 tx.2 i k * (χ tx.2 * (gradZ_31 tx.1 tx.2 k) i)
            ∂((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) := fun k => by
          rw [integral_prod _ (hmem_G_l i k)]
          refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
          filter_upwards [hG_zH_ae q hq i k] with y hy; rw [hy]
        simp_rw [hrew]
        exact (integral_finsetSum _ fun k _ => hmem_G_l i k).symm
      simp_rw [h1]
      rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hmem_G_l i k]
      exact integral_prod _ (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hmem_G_l i k)
    rw [hsum_l] at hsum; exact hsum.congr hsum_j
  -- (4) `∫_{σ_j}^{u_j} ∫ ∑ i k, G_sc_j : (z_rep j ⊗ ∇χ) → ∫_σ^{u_star} ∫ ∑ i k, G_zH : (zH ⊗ ∇χ)`
  have hT_Gz : Filter.Tendsto (fun j =>
      ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y))
      Filter.atTop (nhds (∫ q in Set.Ioo σ u_star, ∫ y : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z q y i k * (((zH q).1 y i) * partialDerivScalar k χ y))) := by
    have hpd_eq_grad : ∀ k : Fin 3, ∀ y : Space3, partialDerivScalar k χ y = (gradScalar χ y) k := fun _ _ => rfl
    have hpd_cont : ∀ k : Fin 3, Continuous (partialDerivScalar k χ) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hgradχ_cont
    have hpd_bd : ∀ k : Fin 3, ∀ y : Space3, |partialDerivScalar k χ y| ≤ Mg := fun k y =>
      le_trans (by simpa [gradScalar, Real.norm_eq_abs] using PiLp.norm_apply_le (gradScalar χ y) k) (hMg_bd y)
    have hcomp : ∀ i k : Fin 3, Filter.Tendsto (fun j =>
        ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y))
        Filter.atTop (nhds (∫ q in Set.Ioo σ u_star, ∫ y : Space3,
          linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (((zH q).1 y i) * partialDerivScalar k χ y))) := by
      intro i k
      let f_seq : ℕ → ℝ × Space3 → ℝ := fun j tx => G_j_ext j tx.1 tx.2 i k
      let f_lim_t : ℝ × Space3 → ℝ := fun tx => G_lim_ext tx.1 tx.2 i k
      let g_seq : ℕ → ℝ × Space3 → ℝ := fun j tx => (if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 i else 0) * partialDerivScalar k χ tx.2
      let g_lim_t : ℝ × Space3 → ℝ := fun tx => (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 i else 0) * partialDerivScalar k χ tx.2
      have hf_seq_m : ∀ j, MemLp (f_seq j) 2 μ013 := fun j =>
        (hG_conv_u.1 j i k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hf_lim_m : MemLp f_lim_t 2 μ013 :=
        (hG_conv_u.2.1 i k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hzj3 : ∀ j, MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) 2 μ013 := fun j => by
        have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2)
        have hsubS : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) =
            Set.indicator (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (u_seq j) <;>
            simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ013.restrict (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
          dsimp [μ013]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) Measure.restrict_le_self)
      have hzl3 : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0) 2 μ013 := by
        have hsub01 := Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1)
        have hsubS : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0) =
            Set.indicator (Set.Ioo σ u_star ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ u_star <;>
            simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ013.restrict (Set.Ioo σ u_star ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo σ u_star)).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
          dsimp [μ013]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact (hz_st_lim 3 (by norm_num)).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
      have hg_seq_m : ∀ j, MemLp (g_seq j) 2 μ013 := fun j => by
        have hco : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 i else 0) =
            fun tx => (if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) i :=
          funext fun tx => by by_cases hs : tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) <;> simp [hs]
        refine ((hzj3 j).norm.const_mul Mg).mono'
          ((hco ▸ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hzj3 j).aestronglyMeasurable).mul
            ((hpd_cont k).comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => ?_)
        change |(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 i else 0) * partialDerivScalar k χ tx.2| ≤
          Mg * ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖
        rw [abs_mul]
        have h1 : |(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 i else 0)| ≤
            ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖ := by
          by_cases hs : tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j)
          · simp only [hs, ↓reduceIte]; exact by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_rep j tx.1 tx.2) i
          · simp [hs]
        calc _ ≤ ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖ * Mg :=
              mul_le_mul h1 (hpd_bd k tx.2) (abs_nonneg _) (norm_nonneg _)
          _ = _ := mul_comm _ _
      have hg_lim_m : MemLp g_lim_t 2 μ013 := by
        have hco : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 i else 0) =
            fun tx => (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0) i :=
          funext fun tx => by by_cases hs : tx.1 ∈ Set.Ioo σ u_star <;> simp [hs]
        refine (hzl3.norm.const_mul Mg).mono'
          ((hco ▸ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hzl3.aestronglyMeasurable).mul
            ((hpd_cont k).comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => ?_)
        change |(if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 i else 0) * partialDerivScalar k χ tx.2| ≤
          Mg * ‖if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0‖
        rw [abs_mul]
        have h1 : |(if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 i else 0)| ≤
            ‖if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0‖ := by
          by_cases hs : tx.1 ∈ Set.Ioo σ u_star
          · simp only [hs, ↓reduceIte]; exact by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z tx.1 tx.2) i
          · simp [hs]
        calc _ ≤ ‖if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0‖ * Mg :=
              mul_le_mul h1 (hpd_bd k tx.2) (abs_nonneg _) (norm_nonneg _)
          _ = _ := mul_comm _ _
      have hg_strong : Filter.Tendsto (fun j => ∫ tx : ℝ × Space3, (g_seq j tx - g_lim_t tx) ^ 2 ∂μ013) Filter.atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using hz_sub_u.const_mul (Mg ^ 2))
          (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun j => ?_)
        have h1 : Integrable (fun tx : ℝ × Space3 => (g_seq j tx - g_lim_t tx) ^ 2) μ013 :=
          (memLp_two_iff_integrable_sq ((hg_seq_m j).sub hg_lim_m).aestronglyMeasurable).mp ((hg_seq_m j).sub hg_lim_m)
        have h2_raw : Integrable (fun tx : ℝ × Space3 =>
            ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
             (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ ^ 2) μ013 :=
          (memLp_two_iff_integrable_sq_norm ((hzj3 j).sub hzl3).aestronglyMeasurable).mp ((hzj3 j).sub hzl3)
        have h2 : Integrable (fun tx : ℝ × Space3 =>
            Mg ^ 2 * ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
             (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ ^ 2) μ013 := h2_raw.const_mul (Mg ^ 2)
        have hprod_eq : ∫ tx : ℝ × Space3,
            ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
             (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ ^ 2 ∂μ013 =
            ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3,
              ‖(if s ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j s y else 0) -
               (if s ∈ Set.Ioo σ u_star then z s y else 0)‖ ^ 2 := integral_prod _ h2_raw
        rw [← hprod_eq, ← integral_const_mul]
        refine integral_mono h1 h2 fun tx => ?_
        dsimp only [g_seq, g_lim_t]; rw [← sub_mul, mul_pow]
        have h1' : ((if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 i else 0) -
            (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 i else 0)) ^ 2 ≤
            ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
             (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ ^ 2 := by
          rw [← sq_abs]
          have hco : (if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 i else 0) -
              (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 i else 0) =
              ((if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
               (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)) i := by
            by_cases h1 : tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) <;> by_cases h2 : tx.1 ∈ Set.Ioo σ u_star <;> simp [h1, h2]
          rw [hco]
          have hle := PiLp.norm_apply_le ((if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
              (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)) i
          rw [Real.norm_eq_abs] at hle
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        have h2' : (partialDerivScalar k χ tx.2) ^ 2 ≤ Mg ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpd_bd k tx.2) 2
        calc _ ≤ ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
              (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ ^ 2 * Mg ^ 2 :=
              mul_le_mul h1' h2' (sq_nonneg _) (sq_nonneg _)
          _ = _ := mul_comm _ _
      have hg_bd : ∀ j, ∫ tx : ℝ × Space3, (g_seq j tx) ^ 2 ∂μ013 ≤ (Mg * (M * (3 : ℝ) ^ d)) ^ 2 := fun j => by
        have hsq := (memLp_two_iff_integrable_sq (hg_seq_m j).aestronglyMeasurable).mp (hg_seq_m j)
        have hzsq := (memLp_two_iff_integrable_sq_norm (hzj3 j).aestronglyMeasurable).mp (hzj3 j)
        have hle1 : ∫ tx : ℝ × Space3, (g_seq j tx) ^ 2 ∂μ013 ≤ Mg ^ 2 * ∫ tx : ℝ × Space3, ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖ ^ 2 ∂μ013 := by
          rw [← integral_const_mul]
          refine integral_mono hsq (hzsq.const_mul _) fun tx => ?_
          dsimp only [g_seq]; rw [mul_pow]
          have h1' : (if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 i else 0) ^ 2 ≤
              ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖ ^ 2 := by
            by_cases hs : tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j)
            · simp only [hs, ↓reduceIte]; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_rep j tx.1 tx.2) i) 2
            · simp [hs]
          have h2' : (partialDerivScalar k χ tx.2) ^ 2 ≤ Mg ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpd_bd k tx.2) 2
          calc _ ≤ ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖ ^ 2 * Mg ^ 2 :=
                mul_le_mul h1' h2' (sq_nonneg _) (sq_nonneg _)
            _ = _ := mul_comm _ _
        have hz_bd : ∫ tx : ℝ × Space3, ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖ ^ 2 ∂μ013 ≤ (M * (3 : ℝ) ^ d) ^ 2 := by
          rw [integral_prod _ hzsq, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ d) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm d 2]
          have hconst : ∫ _ in Set.Ioo (0 : ℝ) 1, (M ^ 2 * (3 : ℝ) ^ (2 * d)) = M ^ 2 * (3 : ℝ) ^ (2 * d) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
          rw [← hconst]; refine setIntegral_mono_on hzsq.integral_prod_left (integrableOn_const_lt_top _ measure_Ioo_lt_top) measurableSet_Ioo fun q _ => ?_
          by_cases hq : q ∈ Set.Ioo (σ_seq j) (u_seq j)
          · simp only [hq, ↓reduceIte]; exact hz_rep_ball j q ⟨hq.1.le, le_trans hq.2.le (hu_mem_j j).2⟩ 3 (by norm_num)
          · simp only [hq, ↓reduceIte, norm_zero, zero_pow two_ne_zero, integral_zero]; exact mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (by norm_num) _)
        rw [mul_pow]; exact le_trans hle1 (mul_le_mul_of_nonneg_left hz_bd (sq_nonneg Mg))
      have hg_weak : Filter.Tendsto (fun j => ∫ tx : ℝ × Space3, f_lim_t tx * g_seq j tx ∂μ013)
          Filter.atTop (nhds (∫ tx : ℝ × Space3, f_lim_t tx * g_lim_t tx ∂μ013)) := by
        have h0 := tendsto_integral_strong_mul_weak (μ := μ013) (B := ‖hf_lim_m.toLp _‖) (norm_nonneg _)
          hg_seq_m hg_lim_m (fun _ => hf_lim_m) hf_lim_m hg_strong
          (fun _ => by rw [← real_inner_self_eq_norm_sq, L2.inner_def]; exact le_of_eq (integral_congr_ae (hf_lim_m.coeFn_toLp.symm.mono fun tx htx => by dsimp only; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])))
          tendsto_const_nhds
        refine (h0.congr fun j => integral_congr_ae (Filter.Eventually.of_forall fun tx => mul_comm _ _)).trans ?_
        rw [integral_congr_ae (Filter.Eventually.of_forall fun tx => mul_comm (g_lim_t tx) (f_lim_t tx))]
      have hconv := tendsto_integral_strong_mul_weak (μ := μ013)
        (mul_nonneg (le_max_right _ _) (mul_nonneg hM.le (Real.rpow_nonneg (by norm_num) d)))
        hf_seq_m hf_lim_m hg_seq_m hg_lim_m
        (by refine (hG_conv_u.2.2.1 3 (by norm_num) i k).congr fun j => ?_
            have hI : Integrable (fun tx : ℝ × Space3 => (f_seq j tx - f_lim_t tx) ^ 2) μ013 :=
              (memLp_two_iff_integrable_sq ((hf_seq_m j).sub hf_lim_m).aestronglyMeasurable).mp ((hf_seq_m j).sub hf_lim_m)
            exact (integral_prod _ hI).symm)
        hg_bd hg_weak
      have hlhs_eq : ∀ j, ∫ tx : ℝ × Space3, f_seq j tx * g_seq j tx ∂μ013 =
          ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y) := fun j => by
        have hI : Integrable (fun tx : ℝ × Space3 => f_seq j tx * g_seq j tx) μ013 :=
          (hf_seq_m j).integrable_mul (hg_seq_m j)
        rw [integral_prod _ hI]
        have h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3, f_seq j (q, y) * g_seq j (q, y) =
            Set.indicator (Set.Ioo (σ_seq j) (u_seq j))
              (fun q => ∫ y : Space3, G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y)) q := fun q _ => by
          by_cases hq : q ∈ Set.Ioo (σ_seq j) (u_seq j)
          · simp only [Set.indicator, hq, f_seq, g_seq, G_j_ext, ↓reduceIte]
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ Metric.ball (0 : Space3) 3
            · simp only [Set.indicator, hy, ↓reduceIte]
            · simp only [Set.indicator, hy, ↓reduceIte]
              have h0 : partialDerivScalar k χ y = 0 := by
                rw [hpd_eq_grad k y, image_eq_zero_of_notMem_tsupport (fun h => hy (hgradχ_sub3 h))]; rfl
              simp [h0]
          · simp only [Set.indicator, hq, f_seq, G_j_ext, ↓reduceIte, mul_zero, zero_mul, integral_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2))]
      have hrhs_eq : ∫ tx : ℝ × Space3, f_lim_t tx * g_lim_t tx ∂μ013 =
          ∫ q in Set.Ioo σ u_star, ∫ y : Space3,
            linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (((zH q).1 y i) * partialDerivScalar k χ y) := by
        have hI : Integrable (fun tx : ℝ × Space3 => f_lim_t tx * g_lim_t tx) μ013 :=
          hf_lim_m.integrable_mul hg_lim_m
        rw [integral_prod _ hI]
        have h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3, f_lim_t (q, y) * g_lim_t (q, y) =
            Set.indicator (Set.Ioo σ u_star)
              (fun q => ∫ y : Space3, linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (((zH q).1 y i) * partialDerivScalar k χ y)) q := fun q _ => by
          by_cases hq : q ∈ Set.Ioo σ u_star
          · simp only [Set.indicator, hq, f_lim_t, g_lim_t, G_lim_ext, ↓reduceIte]
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae ?_
            filter_upwards [hG_zH_ae q hq i k, hzH_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩] with y hyG hyz
            by_cases hyb : y ∈ Metric.ball (0 : Space3) 3
            · simp only [Set.indicator, hyb, ↓reduceIte, hyG, hyz]
            · simp only [Set.indicator, hyb, ↓reduceIte]
              have h0 : partialDerivScalar k χ y = 0 := by
                rw [hpd_eq_grad k y, image_eq_zero_of_notMem_tsupport (fun h => hyb (hgradχ_sub3 h))]; rfl
              simp [h0]
          · simp only [Set.indicator, hq, f_lim_t, G_lim_ext, ↓reduceIte, mul_zero, zero_mul, integral_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1))]
      rw [← hrhs_eq]; exact hconv.congr hlhs_eq
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => hcomp i k
    have hmem_Gz_j : ∀ j (i k : Fin 3), Integrable (fun tx : ℝ × Space3 => G_sc_j j tx.1 tx.2 i k * ((z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2))
        ((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) := fun j i k => by
      have hsub : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
      have h1 := (hG_sc_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have hz := (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => (z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2) 2
          ((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) :=
        (hz.norm.const_mul Mg).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable).mul
            ((hpd_cont k).comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |(z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2| ≤ Mg * ‖z_rep j tx.1 tx.2‖
            rw [abs_mul]
            calc _ ≤ ‖z_rep j tx.1 tx.2‖ * Mg :=
                  mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_rep j tx.1 tx.2) i) (hpd_bd k tx.2) (abs_nonneg _) (norm_nonneg _)
              _ = _ := mul_comm _ _)
      exact h1.integrable_mul h2
    rcases exists_joint_measurable_rep_of_continuousOn hσS (continuous_subtype_val.comp_continuousOn hzH_cont)
      with ⟨zH_rep, hzH_rep_mem, hzH_rep_ae⟩
    have hzH_mem_u : MemLp (fun tx : ℝ × Space3 => zH_rep tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) :=
      hzH_rep_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hu_mem.2) le_rfl) le_rfl)
    have hmem_Gz_l : ∀ i k : Fin 3, Integrable (fun tx : ℝ × Space3 => linearDriftTensor c z tx.1 tx.2 i k * ((zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2))
        ((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) := fun i k => by
      have hsub : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
      have h1 := (hG_zH_mem i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => (zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2) 2
          ((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) :=
        (hzH_mem_u.norm.const_mul Mg).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hzH_mem_u.aestronglyMeasurable).mul
            ((hpd_cont k).comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |(zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2| ≤ Mg * ‖zH_rep tx.1 tx.2‖
            rw [abs_mul]
            calc _ ≤ ‖zH_rep tx.1 tx.2‖ * Mg :=
                  mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zH_rep tx.1 tx.2) i) (hpd_bd k tx.2) (abs_nonneg _) (norm_nonneg _)
              _ = _ := mul_comm _ _)
      exact h1.integrable_mul h2
    have hsum_j : ∀ j, (∑ i : Fin 3, ∑ k : Fin 3, ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y)) =
        ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y) := fun j => by
      have h1 : ∀ i : Fin 3, (∑ k : Fin 3, ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
          G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y)) =
          ∫ tx, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * ((z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2)
          ∂((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) := fun i => by
        simp_rw [← integral_prod _ (hmem_Gz_j j i _)]
        exact (integral_finsetSum _ fun k _ => hmem_Gz_j j i k).symm
      simp_rw [h1]
      rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hmem_Gz_j j i k]
      exact integral_prod _ (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hmem_Gz_j j i k)
    have hsum_l : (∑ i : Fin 3, ∑ k : Fin 3, ∫ q in Set.Ioo σ u_star, ∫ y : Space3, linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (((zH q).1 y i) * partialDerivScalar k χ y)) =
        ∫ q in Set.Ioo σ u_star, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z q y i k * (((zH q).1 y i) * partialDerivScalar k χ y) := by
      have h1 : ∀ i : Fin 3, (∑ k : Fin 3, ∫ q in Set.Ioo σ u_star, ∫ y : Space3,
          linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (((zH q).1 y i) * partialDerivScalar k χ y)) =
          ∫ tx, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * ((zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2)
          ∂((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) := fun i => by
        have hrew : ∀ k : Fin 3, (∫ q in Set.Ioo σ u_star, ∫ y : Space3,
            linearDriftTensor c (fun s x => (zH s).1 x) q y i k * (((zH q).1 y i) * partialDerivScalar k χ y)) =
            ∫ tx, linearDriftTensor c z tx.1 tx.2 i k * ((zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2)
            ∂((volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)) := fun k => by
          rw [integral_prod _ (hmem_Gz_l i k)]
          refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
          filter_upwards [hG_zH_ae q hq i k, hzH_rep_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩] with y hyG hyz
          dsimp only [Function.comp_apply] at hyz ⊢; rw [hyG, hyz]
        simp_rw [hrew]
        exact (integral_finsetSum _ fun k _ => hmem_Gz_l i k).symm
      simp_rw [h1]
      rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hmem_Gz_l i k,
        integral_prod _ (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hmem_Gz_l i k)]
      refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
      filter_upwards [hzH_rep_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩] with y hyz
      dsimp only [Function.comp_apply] at hyz ⊢
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [hyz]
    rw [hsum_l] at hsum; exact hsum.congr hsum_j
  -- (5) Split `p_sc j = pG_S j + pB_S j` via `exists_joint_rieszPressure_L2` on `(σ_seq j, S_seq j)`!
  have hpG_ex : ∀ j, ∃ pG : ℝ → Space3 → ℝ,
      MemLp (fun tx : ℝ × Space3 => pG tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)) ∧
      ∀ᵐ q ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))), pG q =ᵐ[volume] ns.rieszPressure (G_sc_j j q) := fun j => by
    rcases exists_joint_rieszPressure_L2 ns (hdom_j j).2.1 (G_sc_j j) (hG_sc_mem j) with ⟨pG, hpG_m, hpG_ae, _⟩
    exact ⟨pG, hpG_m, hpG_ae⟩
  choose pG_S hpG_S_mem hpG_S_ae using hpG_ex
  let pB_S : ℕ → ℝ → Space3 → ℝ := fun j q y => p_sc j q y - pG_S j q y
  have hpB_S_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => pB_S j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)) := fun j =>
    (hp_sc_mem j).sub (hpG_S_mem j)
  have hpB_S_ae : ∀ j, ∀ᵐ q ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
      pB_S j q =ᵐ[volume] ns.rieszPressure (fun y i k => (r j) ^ (2 * a) * outerProd (z_rep j q y) (mollify ker (h j / r j) (z_rep j q) y) i k) := fun j => by
    filter_upwards [hp_sc_riesz j, hpG_S_ae j] with q h1 h2
    filter_upwards [h1, h2] with y hy1 hy2
    dsimp only [pB_S]; rw [hy1, hy2]; ring
  have hT_pG : Filter.Tendsto (fun j =>
      ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, pG_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y))
      Filter.atTop (nhds (∫ q in Set.Ioo σ u_star, ∫ y : Space3, p_lim q y * inner ℝ ((zH q).1 y) (gradScalar χ y))) := by
    let f_seq : ℕ → ℝ × Space3 → ℝ := fun j tx =>
      inner ℝ (if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) (gradScalar χ tx.2)
    let f_lim_t : ℝ × Space3 → ℝ := fun tx =>
      inner ℝ (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0) (gradScalar χ tx.2)
    let g_seq : ℕ → ℝ × Space3 → ℝ := fun j tx =>
      if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then pG_S j tx.1 tx.2 else 0
    let g_lim_t : ℝ × Space3 → ℝ := fun tx =>
      if tx.1 ∈ Set.Ioo σ u_star then p_lim tx.1 tx.2 else 0
    have hf_seq_m : ∀ j, MemLp (f_seq j) 2 μ01 := fun j => by
      have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2)
      have hsubS : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
      have hzj : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) 2 μ01 := by
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) =
            Set.indicator (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (u_seq j) <;>
            simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ01.restrict (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3) := by
          dsimp [μ01]
          conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure Space3))]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
      refine (hzj.norm.const_mul Mg).mono' (hzj.aestronglyMeasurable.inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => ?_)
      change |inner ℝ (if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) (gradScalar χ tx.2)| ≤
        Mg * ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖
      calc _ ≤ ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖ * ‖gradScalar χ tx.2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0‖ * Mg := mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _)
        _ = _ := mul_comm _ _
    have hf_lim_m : MemLp f_lim_t 2 μ01 := by
      have hsub01 := Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1)
      have hsubS : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
      have hind : f_lim_t = Set.indicator (Set.Ioo σ u_star ×ˢ Metric.ball (0 : Space3) 3)
          (fun tx => inner ℝ (z tx.1 tx.2) (gradScalar χ tx.2)) := by
        funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ u_star <;> by_cases hy : y ∈ Metric.ball (0 : Space3) 3
        · simp only [f_lim_t, Set.indicator, Set.mem_prod, hs, hy, and_self, ↓reduceIte]
        · simp only [f_lim_t, Set.indicator, Set.mem_prod, hs, hy, and_false, ↓reduceIte,
            image_eq_zero_of_notMem_tsupport (fun h => hy (hgradχ_sub3 h)), inner_zero_right]
        · simp only [f_lim_t, Set.indicator, Set.mem_prod, hs, hy, false_and, ↓reduceIte, inner_zero_left]
        · simp only [f_lim_t, Set.indicator, Set.mem_prod, hs, hy, and_self, ↓reduceIte, inner_zero_left]
      rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod measurableSet_ball).nullMeasurableSet]
      have hrest : μ01.restrict (Set.Ioo σ u_star ×ˢ Metric.ball (0 : Space3) 3) =
          (volume.restrict (Set.Ioo σ u_star)).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
        dsimp [μ01]
        conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure Space3))]
        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_ball),
          Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.inter_univ, ← Measure.prod_restrict]
      rw [hrest]
      have hz := (hz_st_lim 3 (by norm_num)).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
      refine (hz.norm.const_mul Mg).mono' (hz.aestronglyMeasurable.inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => ?_)
      change |inner ℝ (z tx.1 tx.2) (gradScalar χ tx.2)| ≤ Mg * ‖z tx.1 tx.2‖
      calc _ ≤ ‖z tx.1 tx.2‖ * ‖gradScalar χ tx.2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z tx.1 tx.2‖ * Mg := mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _)
        _ = _ := mul_comm _ _
    have hg_seq_m : ∀ j, MemLp (g_seq j) 2 μ01 := fun j => by
      have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2)
      have hsubS : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
      have hind : g_seq j = Set.indicator (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) (fun tx => pG_S j tx.1 tx.2) := by
        funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (u_seq j) <;>
          simp only [g_seq, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
      rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
      have hrest : μ01.restrict (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) =
          (volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3) := by
        dsimp [μ01]
        conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure Space3))]
        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
          Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hrest]; exact (hpG_S_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
    have hg_lim_m : MemLp g_lim_t 2 μ01 := by
      have hsub01 := Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1)
      have hsubS : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
      have hind : g_lim_t = Set.indicator (Set.Ioo σ u_star ×ˢ Set.univ) (fun tx => p_lim tx.1 tx.2) := by
        funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ u_star <;>
          simp only [g_lim_t, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
      rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
      have hrest : μ01.restrict (Set.Ioo σ u_star ×ˢ Set.univ) =
          (volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3) := by
        dsimp [μ01]
        conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure Space3))]
        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
          Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hrest]; exact hp_lim_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
    have hf_strong : Filter.Tendsto (fun j => ∫ tx : ℝ × Space3, (f_seq j tx - f_lim_t tx) ^ 2 ∂μ01) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using hz_sub_u.const_mul (Mg ^ 2))
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun j => ?_)
      have hsq : Integrable (fun tx : ℝ × Space3 => (f_seq j tx - f_lim_t tx) ^ 2) μ01 :=
        (memLp_two_iff_integrable_sq ((hf_seq_m j).sub hf_lim_m).aestronglyMeasurable).mp ((hf_seq_m j).sub hf_lim_m)
      rw [integral_prod _ hsq]
      have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ y : Space3, (f_seq j (s, y) - f_lim_t (s, y)) ^ 2 =
          ∫ y in Metric.ball (0 : Space3) 3, (f_seq j (s, y) - f_lim_t (s, y)) ^ 2 := fun s _ => by
        rw [← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Metric.ball (0 : Space3) 3
        · simp [Set.indicator, hy]
        · simp [Set.indicator, hy, f_seq, f_lim_t, image_eq_zero_of_notMem_tsupport (fun h => hy (hgradχ_sub3 h))]
      rw [setIntegral_congr_fun measurableSet_Ioo h1]
      have hzj3 : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) 2 μ013 := by
        have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2)
        have hsubS : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) =
            Set.indicator (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (u_seq j) <;>
            simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ013.restrict (Set.Ioo (σ_seq j) (u_seq j) ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
          dsimp [μ013]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) Measure.restrict_le_self)
      have hzl3 : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0) 2 μ013 := by
        have hsub01 := Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1)
        have hsubS : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0) =
            Set.indicator (Set.Ioo σ u_star ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ u_star <;>
            simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ013.restrict (Set.Ioo σ u_star ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo σ u_star)).prod (volume.restrict (Metric.ball (0 : Space3) 3)) := by
          dsimp [μ013]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact (hz_st_lim 3 (by norm_num)).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
      have hsq3 : Integrable (fun tx : ℝ × Space3 => (f_seq j tx - f_lim_t tx) ^ 2) μ013 :=
        hsq.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hzsq3_raw : Integrable (fun tx : ℝ × Space3 =>
          ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
           (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ ^ 2) μ013 :=
        (memLp_two_iff_integrable_sq_norm (hzj3.sub hzl3).aestronglyMeasurable).mp (hzj3.sub hzl3)
      have hzsq3 : Integrable (fun tx : ℝ × Space3 =>
          Mg ^ 2 * ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
           (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ ^ 2) μ013 := hzsq3_raw.const_mul (Mg ^ 2)
      have hprod_eq : ∫ tx : ℝ × Space3,
          ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
           (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ ^ 2 ∂μ013 =
          ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) 3,
            ‖(if s ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Ioo σ u_star then z s y else 0)‖ ^ 2 := integral_prod _ hzsq3_raw
      rw [← integral_prod _ hsq3, ← hprod_eq, ← integral_const_mul]
      refine integral_mono hsq3 hzsq3 fun tx => ?_
      dsimp only [f_seq, f_lim_t]; rw [← inner_sub_left, ← sq_abs]
      have hle : |inner ℝ ((if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
          (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)) (gradScalar χ tx.2)| ≤
          ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (u_seq j) then z_rep j tx.1 tx.2 else 0) -
           (if tx.1 ∈ Set.Ioo σ u_star then z tx.1 tx.2 else 0)‖ * Mg :=
        le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _))
      have hsq_le := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [mul_pow] at hsq_le; linarith
    let BpG : ℝ := Real.sqrt (ns.C_CZ2 * C_G * (M ^ 2 + 1))
    have hg_bd : ∀ j, ∫ tx : ℝ × Space3, (g_seq j tx) ^ 2 ∂μ01 ≤ BpG ^ 2 := fun j => by
      have hnn : 0 ≤ ns.C_CZ2 * C_G * (M ^ 2 + 1) := mul_nonneg (mul_nonneg ns.C_CZ2_pos.le hC_G.le) (by positivity)
      rw [Real.sq_sqrt hnn]
      have hsq := (memLp_two_iff_integrable_sq (hg_seq_m j).aestronglyMeasurable).mp (hg_seq_m j)
      have hG_ts : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_sc_j j tx.1 tx.2))
          ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)) :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
          (memLp_two_iff_integrable_sq (hG_sc_mem j i k).aestronglyMeasurable).mp (hG_sc_mem j i k)
      have hG_sl : ∀ᵐ q ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
          ∀ i k : Fin 3, MemLp (fun y : Space3 => G_sc_j j q y i k) 2 volume := by
        have hall : ∀ i k : Fin 3, ∀ᵐ q ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
            MemLp (fun y : Space3 => G_sc_j j q y i k) 2 volume := fun i k => by
          have h1 := (memLp_two_iff_integrable_sq (hG_sc_mem j i k).aestronglyMeasurable).mp (hG_sc_mem j i k)
          filter_upwards [(integrable_prod_iff h1.aestronglyMeasurable).mp h1 |>.1,
            ae_slice_aestronglyMeasurable (f := fun q y => G_sc_j j q y i k) (hG_sc_mem j i k).aestronglyMeasurable] with q hq1 hq2
          exact (memLp_two_iff_integrable_sq hq2).mpr hq1
        exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => hall i k
      rw [integral_prod _ hsq]
      have hrew : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3, (g_seq j (s, y)) ^ 2 =
          ∫ s in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, (pG_S j s y) ^ 2 := by
        have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ y : Space3, (g_seq j (s, y)) ^ 2 =
            Set.indicator (Set.Ioo (σ_seq j) (u_seq j)) (fun s => ∫ y : Space3, (pG_S j s y) ^ 2) s := fun s _ => by
          by_cases hs : s ∈ Set.Ioo (σ_seq j) (u_seq j) <;>
            simp only [g_seq, Set.indicator, hs, ↓reduceIte, zero_pow two_ne_zero, integral_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2))]
      rw [hrew]
      have hsub : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
      have hsq_u := ((memLp_two_iff_integrable_sq (hpG_S_mem j).aestronglyMeasurable).mp (hpG_S_mem j)).mono_measure
        (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have hts_u := hG_ts.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have hslice : ∀ᵐ q ∂(volume.restrict (Set.Ioo (σ_seq j) (u_seq j))),
          ∫ y : Space3, (pG_S j q y) ^ 2 ≤ ns.C_CZ2 * ∫ y : Space3, tensorNormSq (G_sc_j j q y) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hpG_S_ae j),
          ae_restrict_of_ae_restrict_of_subset hsub hG_sl] with q hq1 hq2
        have hpeq : ∫ y : Space3, (pG_S j q y) ^ 2 = ∫ y : Space3, (ns.rieszPressure (G_sc_j j q) y) ^ 2 :=
          integral_congr_ae (hq1.mono fun y hy => by dsimp only; rw [hy])
        rw [hpeq]
        exact (ns.rieszPressure_L2 (G_sc_j j q) hq2).2
      calc ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, (pG_S j q y) ^ 2
          ≤ ∫ q in Set.Ioo (σ_seq j) (u_seq j), ns.C_CZ2 * ∫ y : Space3, tensorNormSq (G_sc_j j q y) :=
            integral_mono_ae hsq_u.integral_prod_left (hts_u.integral_prod_left.const_mul _) hslice
        _ = ns.C_CZ2 * ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, tensorNormSq (G_sc_j j q y) := integral_const_mul _ _
        _ ≤ ns.C_CZ2 * (C_G * (M ^ 2 * ((u_seq j) ^ d - (σ_seq j) ^ d) + (r j) ^ (2 - 2 * d) * (u_seq j - σ_seq j))) :=
            mul_le_mul_of_nonneg_left (hG_sc_int j (σ_seq j) (u_seq j) le_rfl (hu_mem_j j).1 (hu_mem_j j).2) ns.C_CZ2_pos.le
        _ ≤ ns.C_CZ2 * C_G * (M ^ 2 + 1) := by
            have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
            have h2_2d : 0 < 2 - 2 * d := by dsimp [d]; linarith
            have hu1 : u_seq j ≤ 1 := le_trans (hu_mem_j j).2 (hdom_j j).2.2
            have hu0 : 0 ≤ u_seq j := le_trans (hdom_j j).1.le (hu_mem_j j).1
            have h1 : (u_seq j) ^ d - (σ_seq j) ^ d ≤ 1 := by
              have ha := Real.rpow_le_one hu0 hu1 hd_pos.le
              have hb := Real.rpow_nonneg (hdom_j j).1.le d
              linarith
            have h2 : (r j) ^ (2 - 2 * d) * (u_seq j - σ_seq j) ≤ 1 := by
              have ha := Real.rpow_le_one (hr_pos j).le (hr_le1 j) h2_2d.le
              have hb : u_seq j - σ_seq j ≤ 1 := by linarith [(hdom_j j).1]
              nlinarith [Real.rpow_nonneg (hr_pos j).le (2 - 2 * d), sub_nonneg.mpr (hu_mem_j j).1]
            have h3 : M ^ 2 * ((u_seq j) ^ d - (σ_seq j) ^ d) + (r j) ^ (2 - 2 * d) * (u_seq j - σ_seq j) ≤ M ^ 2 + 1 := by
              nlinarith [sq_nonneg M]
            have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg ns.C_CZ2_pos.le hC_G.le)
            linarith
    have hg_weak : Filter.Tendsto (fun j => ∫ tx : ℝ × Space3, f_lim_t tx * g_seq j tx ∂μ01)
        Filter.atTop (nhds (∫ tx : ℝ × Space3, f_lim_t tx * g_lim_t tx ∂μ01)) := by
      have hw := hG_conv_u.2.2.2 f_lim_t hf_lim_m
      have hlhs_w : ∀ j, ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3, ns.rieszPressure (G_j_ext j s) y * f_lim_t (s, y) =
          ∫ tx : ℝ × Space3, f_lim_t tx * g_seq j tx ∂μ01 := fun j => by
        have hI : Integrable (fun tx : ℝ × Space3 => f_lim_t tx * g_seq j tx) μ01 :=
          hf_lim_m.integrable_mul (hg_seq_m j)
        rw [integral_prod _ hI]
        refine integral_congr_ae ?_
        have hsubS : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
        have hae_u : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
            s ∈ Set.Ioo (σ_seq j) (u_seq j) → pG_S j s =ᵐ[volume] ns.rieszPressure (G_sc_j j s) := by
          have h1 := ae_restrict_of_ae_restrict_of_subset hsubS (hpG_S_ae j)
          rw [ae_restrict_iff' measurableSet_Ioo] at h1 ⊢
          filter_upwards [h1] with s hs _ hs2; exact hs hs2
        filter_upwards [hae_u] with s hs
        by_cases hsu : s ∈ Set.Ioo (σ_seq j) (u_seq j)
        · have hGe : G_j_ext j s = G_sc_j j s := by funext y i k; simp only [G_j_ext, hsu, ↓reduceIte]
          rw [hGe]
          refine integral_congr_ae ((hs hsu).symm.mono fun y hy => ?_)
          dsimp only; simp only [g_seq, hsu, ↓reduceIte, hy]; ring
        · have hG0 : G_j_ext j s = fun _ _ _ => 0 := by funext y i k; simp only [G_j_ext, hsu, ↓reduceIte]
          rw [hG0]
          refine integral_congr_ae ((rieszPressure_zero_ae ns).mono fun y hy => ?_)
          dsimp only; simp only [g_seq, hsu, ↓reduceIte, hy, zero_mul, mul_zero]
      have hrhs_w : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3, ns.rieszPressure (G_lim_ext s) y * f_lim_t (s, y) =
          ∫ tx : ℝ × Space3, f_lim_t tx * g_lim_t tx ∂μ01 := by
        have hI : Integrable (fun tx : ℝ × Space3 => f_lim_t tx * g_lim_t tx) μ01 :=
          hf_lim_m.integrable_mul hg_lim_m
        rw [integral_prod _ hI]
        refine integral_congr_ae ?_
        have hsubS : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
        have hae_u : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
            s ∈ Set.Ioo σ u_star → p_lim s =ᵐ[volume] ns.rieszPressure (linearDriftTensor c z s) := by
          have h1 := ae_restrict_of_ae_restrict_of_subset hsubS hp_lim_ae
          rw [ae_restrict_iff' measurableSet_Ioo] at h1 ⊢
          filter_upwards [h1] with s hs _ hs2; exact hs hs2
        filter_upwards [hae_u] with s hs
        by_cases hsu : s ∈ Set.Ioo σ u_star
        · have hGe : G_lim_ext s = linearDriftTensor c z s := by funext y i k; simp only [G_lim_ext, hsu, ↓reduceIte]
          rw [hGe]
          refine integral_congr_ae ((hs hsu).symm.mono fun y hy => ?_)
          dsimp only; simp only [g_lim_t, hsu, ↓reduceIte, hy]; ring
        · have hG0 : G_lim_ext s = fun _ _ _ => 0 := by funext y i k; simp only [G_lim_ext, hsu, ↓reduceIte]
          rw [hG0]
          refine integral_congr_ae ((rieszPressure_zero_ae ns).mono fun y hy => ?_)
          dsimp only; simp only [g_lim_t, hsu, ↓reduceIte, hy, zero_mul, mul_zero]
      rw [hrhs_w] at hw; exact hw.congr hlhs_w
    have hconv := tendsto_integral_strong_mul_weak (μ := μ01) (Real.sqrt_nonneg _)
      hf_seq_m hf_lim_m hg_seq_m hg_lim_m hf_strong hg_bd hg_weak
    have hlhs_eq : ∀ j, ∫ tx : ℝ × Space3, f_seq j tx * g_seq j tx ∂μ01 =
        ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, pG_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y) := fun j => by
      have hI : Integrable (fun tx : ℝ × Space3 => f_seq j tx * g_seq j tx) μ01 :=
        (hf_seq_m j).integrable_mul (hg_seq_m j)
      rw [integral_prod _ hI]
      have h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∫ y : Space3, f_seq j (q, y) * g_seq j (q, y) =
          Set.indicator (Set.Ioo (σ_seq j) (u_seq j))
            (fun q => ∫ y : Space3, pG_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y)) q := fun q _ => by
        by_cases hq : q ∈ Set.Ioo (σ_seq j) (u_seq j)
        · simp only [Set.indicator, hq, f_seq, g_seq, ↓reduceIte]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
        · simp only [Set.indicator, hq, g_seq, ↓reduceIte, mul_zero, integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2))]
    have hrhs_eq : ∫ tx : ℝ × Space3, f_lim_t tx * g_lim_t tx ∂μ01 =
        ∫ q in Set.Ioo σ u_star, ∫ y : Space3, p_lim q y * inner ℝ ((zH q).1 y) (gradScalar χ y) := by
      have hI : Integrable (fun tx : ℝ × Space3 => f_lim_t tx * g_lim_t tx) μ01 :=
        hf_lim_m.integrable_mul hg_lim_m
      rw [integral_prod _ hI]
      have h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∫ y : Space3, f_lim_t (q, y) * g_lim_t (q, y) =
          Set.indicator (Set.Ioo σ u_star)
            (fun q => ∫ y : Space3, p_lim q y * inner ℝ ((zH q).1 y) (gradScalar χ y)) q := fun q _ => by
        by_cases hq : q ∈ Set.Ioo σ u_star
        · simp only [Set.indicator, hq, f_lim_t, g_lim_t, ↓reduceIte]
          refine integral_congr_ae ?_
          filter_upwards [hzH_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩] with y hy
          rw [hy, mul_comm]
        · simp only [Set.indicator, hq, g_lim_t, ↓reduceIte, mul_zero, integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1))]
    rw [← hrhs_eq]; exact hconv.congr hlhs_eq
  -- (6) Nonlinear trilinear and `pB_S` terms vanish as `O(r_j^{2a}) → 0` via `hnl_decay`!
  have hhr_pos : ∀ j, 0 < h j / r j := fun j => div_pos (hparams j).2.2.2.1 (hr_pos j)
  have hhr_le1 : ∀ j, h j / r j ≤ 1 := fun j => by
    rw [div_le_one (hr_pos j)]
    exact le_trans (hparams j).2.2.2.2 (le_trans (Real.sqrt_le_sqrt (hparams j).2.1.le) (hr_ge j))
  have hz_sl_j : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), MemLp (z_rep j s) 2 volume := fun j s hs =>
    MemLp.ae_eq (hz_rep_ae j s hs).symm (Lp.memLp _)
  have hr2a_tend : Filter.Tendsto (fun j => C_nl_err * (r j) ^ (2 * a)) Filter.atTop (nhds 0) := by
    have h1 := ((Real.continuous_rpow_const (by linarith [c.lam_bounds.1] : 0 ≤ 2 * a)).tendsto 0).comp hr_tend
    rw [Real.zero_rpow (by linarith [c.lam_bounds.1])] at h1
    simpa using h1.const_mul C_nl_err
  have hT_trilin : Filter.Tendsto (fun j =>
      ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
        (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j q) y) (gradScalar χ y))
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr2a_tend
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun j => ?_))
    rw [Real.norm_eq_abs]
    exact (hnl_decay (hdom_j j).1.le (hdom_j j).2.1 (hdom_j j).2.2 (hr_pos j) (hr_le1 j) (hhr_pos j) (hhr_le1 j)
      (hz_rep_mem j) (hz_sl_j j) (hgrad_seq_mem j) (hgrad_seq_weak j) (hz_rep_ball j) (hgrad_seq_ball j) (u_seq j) (hu_mem_j j)).1
  have hT_pB : Filter.Tendsto (fun j =>
      ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, pB_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y))
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr2a_tend
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun j => ?_))
    rw [Real.norm_eq_abs]
    have hpB_int_u : IntegrableOn (fun q => ∫ y : Space3, pB_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y)) (Set.Ioo (σ_seq j) (u_seq j)) := by
      have hsub : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
      have h1 := (hpB_S_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have hz := (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)) 2
          ((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) :=
        (hz.norm.const_mul Mg).mono' (hz.aestronglyMeasurable.inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)| ≤ Mg * ‖z_rep j tx.1 tx.2‖
            calc _ ≤ ‖z_rep j tx.1 tx.2‖ * ‖gradScalar χ tx.2‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖z_rep j tx.1 tx.2‖ * Mg := mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _)
              _ = _ := mul_comm _ _)
      exact (h1.integrable_mul h2).integral_prod_left
    exact (hnl_decay (hdom_j j).1.le (hdom_j j).2.1 (hdom_j j).2.2 (hr_pos j) (hr_le1 j) (hhr_pos j) (hhr_le1 j)
      (hz_rep_mem j) (hz_sl_j j) (hgrad_seq_mem j) (hgrad_seq_weak j) (hz_rep_ball j) (hgrad_seq_ball j) (u_seq j) (hu_mem_j j)).2
      (pB_S j) (hpB_S_ae j) hpB_int_u
  -- Combine Terms (1)+(2)+(3)+(4)+(5)+(6a)+(6b) with `hlei_j` and `hlei_lim`!
  have hRHS_lim_eq :
      ((1 / 2 : ℝ) * ∫ y : Space3, φ (σ, y) * ‖(zH σ).1 y‖ ^ 2) +
        (∫ q in Set.Ioo σ u_star, ∫ y : Space3,
          ((1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 *
              (timeDerivScalar φ q y + laplacianScalar (fun x => φ (q, x)) y
                + inner ℝ (0 : Space3) (gradScalar (fun x => φ (q, x)) y))
            + ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c z q y i k *
                  (φ (q, y) * (gradZ_31 q y k) i +
                    ((zH q).1 y i) * partialDerivScalar k (fun x => φ (q, x)) y)
            + p_lim q y * inner ℝ ((zH q).1 y) (gradScalar (fun x => φ (q, x)) y))) =
      ((1 / 2 : ℝ) * ∫ y : Space3, χ y * ‖(zH σ).1 y‖ ^ 2) +
      (∫ q in Set.Ioo σ u_star, ∫ y : Space3, (1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 * laplacianScalar χ y) +
      (∫ q in Set.Ioo σ u_star, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
        linearDriftTensor c z q y i k * (χ y * (gradZ_31 q y k) i)) +
      (∫ q in Set.Ioo σ u_star, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
        linearDriftTensor c z q y i k * (((zH q).1 y i) * partialDerivScalar k χ y)) +
      (∫ q in Set.Ioo σ u_star, ∫ y : Space3, p_lim q y * inner ℝ ((zH q).1 y) (gradScalar χ y)) := by
    have hinit_eq : ∫ y : Space3, φ (σ, y) * ‖(zH σ).1 y‖ ^ 2 = ∫ y : Space3, χ y * ‖(zH σ).1 y‖ ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [hφ_eq σ ⟨hσ0, le_trans hσS.le hS1⟩ y])
    rw [hinit_eq]
    let μu := (volume.restrict (Set.Ioo σ u_star)).prod (volume : Measure Space3)
    have hsub : Set.Ioo σ u_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hu_mem.2
    rcases exists_joint_measurable_rep_of_continuousOn hσS (continuous_subtype_val.comp_continuousOn hzH_cont)
      with ⟨zH_rep, hzH_rep_mem, hzH_rep_ae⟩
    have hzH_m : MemLp (fun tx : ℝ × Space3 => zH_rep tx.1 tx.2) 2 μu :=
      hzH_rep_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hI_lap : Integrable (fun tx : ℝ × Space3 => (1 / 2 : ℝ) * ‖zH_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2) μu := by
      have hsq := (memLp_two_iff_integrable_sq_norm hzH_m.aestronglyMeasurable).mp hzH_m
      refine (hsq.const_mul ((1 / 2 : ℝ) * MΔ)).mono' (((hzH_m.aestronglyMeasurable.norm.pow 2).const_mul (1 / 2 : ℝ)).mul
        (hΔχ_cont.comp continuous_snd).aestronglyMeasurable) (Filter.Eventually.of_forall fun tx => ?_)
      change |(1 / 2 : ℝ) * ‖zH_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2| ≤ (1 / 2 : ℝ) * MΔ * ‖zH_rep tx.1 tx.2‖ ^ 2
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left (hMΔ_bd tx.2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖zH_rep tx.1 tx.2‖))
      linarith
    have hI_Gg : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3,
        linearDriftTensor c z tx.1 tx.2 i k * (χ tx.2 * (gradZ_31 tx.1 tx.2 k) i)) μu := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      have h1 := (hG_zH_mem i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have hg := (hgrad31_mem k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => χ tx.2 * (gradZ_31 tx.1 tx.2 k) i) 2 μu :=
        hg.norm.mono' ((hχ_sm.continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun tx => by
            change |χ tx.2 * (gradZ_31 tx.1 tx.2 k) i| ≤ ‖gradZ_31 tx.1 tx.2 k‖
            rw [abs_mul, abs_of_nonneg (hχ_01 tx.2).1]
            exact le_trans (mul_le_mul (hχ_01 tx.2).2 (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ_31 tx.1 tx.2 k) i) (abs_nonneg _) zero_le_one) (by rw [one_mul]))
      exact h1.integrable_mul h2
    have hI_Gz : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3,
        linearDriftTensor c z tx.1 tx.2 i k * ((zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2)) μu := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      have h1 := (hG_zH_mem i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => (zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2) 2 μu :=
        (hzH_m.norm.const_mul Mg).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hzH_m.aestronglyMeasurable).mul
            (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hgradχ_cont).comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |(zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2| ≤ Mg * ‖zH_rep tx.1 tx.2‖
            rw [abs_mul]
            calc _ ≤ ‖zH_rep tx.1 tx.2‖ * Mg :=
                  mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zH_rep tx.1 tx.2) i)
                    (le_trans (by simpa [gradScalar, Real.norm_eq_abs] using PiLp.norm_apply_le (gradScalar χ tx.2) k) (hMg_bd tx.2)) (abs_nonneg _) (norm_nonneg _)
              _ = _ := mul_comm _ _)
      exact h1.integrable_mul h2
    have hI_p : Integrable (fun tx : ℝ × Space3 => p_lim tx.1 tx.2 * inner ℝ (zH_rep tx.1 tx.2) (gradScalar χ tx.2)) μu := by
      have h1 := hp_lim_mem.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => inner ℝ (zH_rep tx.1 tx.2) (gradScalar χ tx.2)) 2 μu :=
        (hzH_m.norm.const_mul Mg).mono' (hzH_m.aestronglyMeasurable.inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |inner ℝ (zH_rep tx.1 tx.2) (gradScalar χ tx.2)| ≤ Mg * ‖zH_rep tx.1 tx.2‖
            calc _ ≤ ‖zH_rep tx.1 tx.2‖ * ‖gradScalar χ tx.2‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖zH_rep tx.1 tx.2‖ * Mg := mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _)
              _ = _ := mul_comm _ _)
      exact h1.integrable_mul h2
    have hrew : ∫ q in Set.Ioo σ u_star, ∫ y : Space3,
          ((1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 *
              (timeDerivScalar φ q y + laplacianScalar (fun x => φ (q, x)) y
                + inner ℝ (0 : Space3) (gradScalar (fun x => φ (q, x)) y))
            + ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c z q y i k *
                  (φ (q, y) * (gradZ_31 q y k) i +
                    ((zH q).1 y i) * partialDerivScalar k (fun x => φ (q, x)) y)
            + p_lim q y * inner ℝ ((zH q).1 y) (gradScalar (fun x => φ (q, x)) y)) =
        ∫ q in Set.Ioo σ u_star, ∫ y : Space3,
          (((1 / 2 : ℝ) * ‖zH_rep q y‖ ^ 2 * laplacianScalar χ y +
            ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z q y i k * (χ y * (gradZ_31 q y k) i)) +
            ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z q y i k * ((zH_rep q y i) * partialDerivScalar k χ y)) +
            p_lim q y * inner ℝ (zH_rep q y) (gradScalar χ y) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
      filter_upwards [hzH_rep_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩] with y hy
      have hq01_o : q ∈ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hσ0 (le_trans hu_mem.2 hS1) hq
      have hq01 : q ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hq01_o
      dsimp only [Function.comp_apply] at hy
      rw [hφ_td0 q hq01_o y, hφ_lap q hq01_o y, hφ_grad q hq01_o y, hφ_eq q hq01 y, inner_zero_left, zero_add, add_zero, ← hy]
      have hsum_sp : (∑ i : Fin 3, ∑ k : Fin 3,
          linearDriftTensor c z q y i k *
            (χ y * (gradZ_31 q y k) i + (zH_rep q y i) * partialDerivScalar k (fun x => φ (q, x)) y)) =
          (∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z q y i k * (χ y * (gradZ_31 q y k) i)) +
          (∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z q y i k * ((zH_rep q y i) * partialDerivScalar k χ y)) := by
        simp_rw [hφ_pd q hq01_o y _, mul_add, Finset.sum_add_distrib]
      rw [hsum_sp]; ring
    have heq_lap : ∫ q in Set.Ioo σ u_star, ∫ y : Space3, (1 / 2 : ℝ) * ‖zH_rep q y‖ ^ 2 * laplacianScalar χ y =
        ∫ q in Set.Ioo σ u_star, ∫ y : Space3, (1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 * laplacianScalar χ y :=
      setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae
        ((hzH_rep_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩).mono fun y hy => by dsimp only [Function.comp_apply] at hy ⊢; rw [hy])
    have heq_Gz : ∫ q in Set.Ioo σ u_star, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
          linearDriftTensor c z q y i k * ((zH_rep q y i) * partialDerivScalar k χ y) =
        ∫ q in Set.Ioo σ u_star, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
          linearDriftTensor c z q y i k * (((zH q).1 y i) * partialDerivScalar k χ y) :=
      setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae
        ((hzH_rep_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩).mono fun y hy => by
          dsimp only [Function.comp_apply] at hy ⊢
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [hy])
    have heq_p : ∫ q in Set.Ioo σ u_star, ∫ y : Space3, p_lim q y * inner ℝ (zH_rep q y) (gradScalar χ y) =
        ∫ q in Set.Ioo σ u_star, ∫ y : Space3, p_lim q y * inner ℝ ((zH q).1 y) (gradScalar χ y) :=
      setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae
        ((hzH_rep_ae q ⟨hq.1.le, le_trans hq.2.le hu_mem.2⟩).mono fun y hy => by dsimp only [Function.comp_apply] at hy ⊢; rw [hy])
    have hI_12 : Integrable (fun tx : ℝ × Space3 =>
        (1 / 2 : ℝ) * ‖zH_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
        ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * (χ tx.2 * (gradZ_31 tx.1 tx.2 k) i)) μu := hI_lap.add hI_Gg
    have hI_123 : Integrable (fun tx : ℝ × Space3 =>
        ((1 / 2 : ℝ) * ‖zH_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
          ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * (χ tx.2 * (gradZ_31 tx.1 tx.2 k) i)) +
        ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * ((zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2)) μu := hI_12.add hI_Gz
    have hI_1234 : Integrable (fun tx : ℝ × Space3 =>
        (((1 / 2 : ℝ) * ‖zH_rep tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
          ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * (χ tx.2 * (gradZ_31 tx.1 tx.2 k) i)) +
        ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * ((zH_rep tx.1 tx.2 i) * partialDerivScalar k χ tx.2)) +
        p_lim tx.1 tx.2 * inner ℝ (zH_rep tx.1 tx.2) (gradScalar χ tx.2)) μu := hI_123.add hI_p
    rw [hrew, ← integral_prod _ hI_1234, integral_add hI_123 hI_p, integral_add hI_12 hI_Gz, integral_add hI_lap hI_Gg,
      integral_prod _ hI_lap, integral_prod _ hI_Gg, integral_prod _ hI_Gz, integral_prod _ hI_p,
      heq_lap, heq_Gz, heq_p]
    ring
  have hRHS_j_eq : ∀ j,
      ((1 / 2 : ℝ) * ∫ y : Space3, φ (σ_seq j, y) * ‖z_rep j (σ_seq j) y‖ ^ 2) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
          ((1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 *
              (timeDerivScalar φ q y + laplacianScalar (fun x => φ (q, x)) y
                + inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j q) y) (gradScalar (fun x => φ (q, x)) y))
            + ∑ i : Fin 3, ∑ k : Fin 3,
                G_sc_j j q y i k * (φ (q, y) * (gradZ_seq j q y k) i +
                  (z_rep j q y i) * partialDerivScalar k (fun x => φ (q, x)) y)
            + p_sc j q y * inner ℝ (z_rep j q y) (gradScalar (fun x => φ (q, x)) y))) =
      ((1 / 2 : ℝ) * ∫ y : Space3, χ y * ‖z_rep j (σ_seq j) y‖ ^ 2) +
      (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * laplacianScalar χ y) +
      (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
        (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j q) y) (gradScalar χ y)) +
      (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
        G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i)) +
      (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
        G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y)) +
      (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, pG_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y)) +
      (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, pB_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y)) := fun j => by
    have hinit_eq : ∫ y : Space3, φ (σ_seq j, y) * ‖z_rep j (σ_seq j) y‖ ^ 2 = ∫ y : Space3, χ y * ‖z_rep j (σ_seq j) y‖ ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        dsimp only; rw [hφ_eq (σ_seq j) ⟨(hdom_j j).1.le, le_trans (hdom_j j).2.1.le (hdom_j j).2.2⟩ y])
    rw [hinit_eq]
    let μu := (volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)
    have hsub : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
    have hz_u := (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hI_lap : Integrable (fun tx : ℝ × Space3 => (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2) μu := by
      have hsq := (memLp_two_iff_integrable_sq_norm hz_u.aestronglyMeasurable).mp hz_u
      refine (hsq.const_mul ((1 / 2 : ℝ) * MΔ)).mono' (((hz_u.aestronglyMeasurable.norm.pow 2).const_mul (1 / 2 : ℝ)).mul
        (hΔχ_cont.comp continuous_snd).aestronglyMeasurable) (Filter.Eventually.of_forall fun tx => ?_)
      change |(1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2| ≤ (1 / 2 : ℝ) * MΔ * ‖z_rep j tx.1 tx.2‖ ^ 2
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left (hMΔ_bd tx.2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖z_rep j tx.1 tx.2‖))
      linarith
    have hI_tri : Integrable (fun tx : ℝ × Space3 => (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 *
        inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)) μu := by
      have hsq := (memLp_two_iff_integrable_sq_norm hz_u.aestronglyMeasurable).mp hz_u
      -- Uniform pointwise bound on `mollify ker (h_sc) (z_rep j q) y` via Cauchy-Schwarz against `‖z_rep j q‖_{L²}`!
      have hB_moll : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ q ∈ Set.Icc (σ_seq j) (S_seq j), ∀ y : Space3,
          ‖mollify ker (h j / r j) (z_rep j q) y‖ ≤ Cm := by
        have hker_L2 : Integrable (fun u : Space3 => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) ^ 2) volume := by
          have hsupp_sc : HasCompactSupport (fun u : Space3 => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) ^ 2) := by
            refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) (h j / r j)) fun u hu => ?_
            have hkj : ker.j ((h j / r j)⁻¹ • u) ≠ 0 := fun h0 => hu (by
              change ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) ^ 2 = 0
              rw [h0, mul_zero, zero_pow two_ne_zero])
            have hmem := ker.supp_ball (subset_tsupport ker.j hkj)
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hhr_pos j).le)] at hmem
            rw [Metric.mem_closedBall, dist_zero_right]
            have hmul := mul_le_mul_of_nonneg_left hmem.le (hhr_pos j).le
            rwa [← mul_assoc, mul_inv_cancel₀ (hhr_pos j).ne', one_mul, mul_one] at hmul
          exact ((ker.smooth.continuous.comp (continuous_const_smul _)).const_mul _ |>.pow 2).integrable_of_hasCompactSupport hsupp_sc
        rcases isCompact_Icc.exists_bound_of_continuousOn (continuous_norm.comp_continuousOn (hzH_cont_j j)) with ⟨Bz_j, hBz_j⟩
        refine ⟨Real.sqrt (∫ u : Space3, ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) ^ 2) * max Bz_j 0,
          mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _), fun q hq y => ?_⟩
        have hK_m : MemLp (fun x : Space3 => (h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))) 2 volume := by
          have hsq_K : Integrable (fun x : Space3 => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))) ^ 2) volume := by
            have h1 : (fun x : Space3 => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))) ^ 2) =
                fun x => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (-(x - y)))) ^ 2 :=
              funext fun x => by congr 3; abel_nf
            rw [h1]; exact (hker_L2.comp_neg).comp_sub_right y
          exact (memLp_two_iff_integrable_sq (((ker.smooth.continuous.comp (continuous_const_smul _)).const_mul _).comp (continuous_const.sub continuous_id) |>.aestronglyMeasurable)).mpr hsq_K
        have hz_n : ‖(hz_sl_j j q hq).toLp _‖ ≤ max Bz_j 0 := by
          have heq : ‖(hz_sl_j j q hq).toLp _‖ = ‖rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * q))‖ := by
            have h1 : ‖(hz_sl_j j q hq).toLp _‖ ^ 2 = ‖rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * q))‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def, energySpace_norm_sq_eq']
              refine integral_congr_ae ?_
              filter_upwards [(hz_sl_j j q hq).coeFn_toLp, hz_rep_ae j q hq] with x hx1 hx2
              rw [hx1, real_inner_self_eq_norm_sq, hx2]
            nlinarith [norm_nonneg ((hz_sl_j j q hq).toLp _), norm_nonneg (rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * q)))]
          rw [heq]; exact le_trans (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hBz_j q hq) (le_max_left _ _)
        unfold mollify
        have hcs := integral_mul_le_rpow_holder (μ := volume) (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num)
          (f := fun x => |(h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))|)
          (g := fun x => ‖z_rep j q x‖)
          (fun _ => abs_nonneg _) (fun _ => norm_nonneg _)
          (by simpa only [Real.rpow_two, sq_abs] using (memLp_two_iff_integrable_sq hK_m.aestronglyMeasurable).mp hK_m)
          (by simpa only [Real.rpow_two] using (memLp_two_iff_integrable_sq_norm (hz_sl_j j q hq).aestronglyMeasurable).mp (hz_sl_j j q hq))
          (hK_m.aestronglyMeasurable.norm.mul (hz_sl_j j q hq).aestronglyMeasurable.norm)
        have hker_eq : ∫ x : Space3, |(h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))| ^ (2 : ℝ) =
            ∫ u : Space3, ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) ^ 2 := by
          simp_rw [Real.rpow_two, sq_abs]
          have h1 : (fun x : Space3 => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))) ^ 2) =
              fun x => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (-(x - y)))) ^ 2 := by ext x; congr 3; abel_nf
          rw [h1, integral_sub_right_eq_self (fun u => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (-u))) ^ 2) y,
            integral_neg_eq_self (fun u => ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) ^ 2)]
        have hz_eq : ∫ x : Space3, ‖z_rep j q x‖ ^ (2 : ℝ) = ‖(hz_sl_j j q hq).toLp _‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae ((hz_sl_j j q hq).coeFn_toLp.symm.mono fun x hx => by dsimp only; rw [hx, real_inner_self_eq_norm_sq, Real.rpow_two])
        calc ‖∫ x : Space3, ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))) • z_rep j q x‖
            ≤ ∫ x : Space3, ‖((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))) • z_rep j q x‖ := norm_integral_le_integral_norm _
          _ = ∫ x : Space3, |(h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))| * ‖z_rep j q x‖ :=
              integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [norm_smul, Real.norm_eq_abs])
          _ ≤ (∫ x : Space3, |(h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • (y - x))| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
                (∫ x : Space3, ‖z_rep j q x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by simpa only [one_div] using hcs.2
          _ = Real.sqrt (∫ u : Space3, ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) ^ 2) * ‖(hz_sl_j j q hq).toLp _‖ := by
              rw [hker_eq, hz_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
          _ ≤ Real.sqrt (∫ u : Space3, ((h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) ^ 2) * max Bz_j 0 :=
              mul_le_mul_of_nonneg_left hz_n (Real.sqrt_nonneg _)
      rcases hB_moll with ⟨Cm, hCm_nn, hCm⟩
      have hm_moll : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker (h j / r j) (z_rep j tx.1) tx.2) μu := by
        let K : Space3 → ℝ := fun u => (h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)
        have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul (h j / r j)⁻¹))
        let e : (ℝ × Space3) × Space3 ≃ᵐ (ℝ × Space3) × Space3 :=
          { toFun := fun p => ((p.1.1, p.2), p.1.2)
            invFun := fun p => ((p.1.1, p.2), p.1.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
            measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst) }
        have hmp : MeasurePreserving e (μu.prod (volume : Measure Space3)) (μu.prod (volume : Measure Space3)) := by
          dsimp [μu, e]
          have h1 := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioo (σ_seq j) (u_seq j))) (volume : Measure Space3) (volume : Measure Space3)
          have h2 := Measure.measurePreserving_swap (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
          exact (h1.symm.comp ((MeasurePreserving.id _).prod h2)).comp h1
        have hqmp : QuasiMeasurePreserving (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) (μu.prod (volume : Measure Space3)) μu := by
          have hm_p : Measurable (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) :=
            (continuous_fst.comp continuous_fst).measurable.prodMk continuous_snd.measurable
          refine ⟨hm_p, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
          rw [Measure.map_apply hm_p hE]
          have hpre : (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) ⁻¹' E = e ⁻¹' (E ×ˢ Set.univ) := by ext; simp [e]
          rw [hpre, hmp.measure_preimage (hE.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, hE0, zero_mul]
        have hzm : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => z_rep j p.1.1 p.2) (μu.prod (volume : Measure Space3)) :=
          hz_u.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
        have hKm : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => K (p.1.2 - p.2)) (μu.prod (volume : Measure Space3)) :=
          (hK_c.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable
        exact (hKm.smul hzm).integral_prod_right'
      refine (hsq.const_mul ((1 / 2 : ℝ) * (r j) ^ (2 * a) * Cm * Mg)).mono'
        (((hz_u.aestronglyMeasurable.norm.pow 2).const_mul (1 / 2 : ℝ)).mul
          ((hm_moll.const_smul ((r j) ^ (2 * a))).inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)) ?_
      have hae_q : ∀ᵐ tx ∂μu, tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) :=
        Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioo).mono fun q hq =>
          ⟨hq.1.le, le_trans hq.2.le (hu_mem_j j).2⟩)
      filter_upwards [hae_q] with tx htx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _),
        real_inner_smul_left, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hr_pos j).le _)]
      have h1 : |inner ℝ (mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)| ≤ Cm * Mg :=
        le_trans (abs_real_inner_le_norm _ _) (mul_le_mul (hCm tx.1 htx tx.2) (hMg_bd tx.2) (norm_nonneg _) hCm_nn)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖z_rep j tx.1 tx.2‖)) (Real.rpow_nonneg (hr_pos j).le (2 * a)))
      calc (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * ((r j) ^ (2 * a) * |inner ℝ (mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)|)
          = ((1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * (r j) ^ (2 * a)) * |inner ℝ (mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)| := by ring
        _ ≤ ((1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * (r j) ^ (2 * a)) * (Cm * Mg) := h2
        _ = (1 / 2 : ℝ) * (r j) ^ (2 * a) * Cm * Mg * ‖z_rep j tx.1 tx.2‖ ^ 2 := by ring
    have hI_Gg : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * (χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i)) μu := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      have h1 := (hG_sc_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have hg := (hgrad_seq_mem j k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i) 2 μu :=
        hg.norm.mono' ((hχ_sm.continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun tx => by
            change |χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i| ≤ ‖gradZ_seq j tx.1 tx.2 k‖
            rw [abs_mul, abs_of_nonneg (hχ_01 tx.2).1]
            exact le_trans (mul_le_mul (hχ_01 tx.2).2 (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradZ_seq j tx.1 tx.2 k) i) (abs_nonneg _) zero_le_one) (by rw [one_mul]))
      exact h1.integrable_mul h2
    have hI_Gz : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * ((z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2)) μu := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      have h1 := (hG_sc_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => (z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2) 2 μu :=
        (hz_u.norm.const_mul Mg).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_u.aestronglyMeasurable).mul
            (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hgradχ_cont).comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |(z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2| ≤ Mg * ‖z_rep j tx.1 tx.2‖
            rw [abs_mul]
            calc _ ≤ ‖z_rep j tx.1 tx.2‖ * Mg :=
                  mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_rep j tx.1 tx.2) i)
                    (le_trans (by simpa [gradScalar, Real.norm_eq_abs] using PiLp.norm_apply_le (gradScalar χ tx.2) k) (hMg_bd tx.2)) (abs_nonneg _) (norm_nonneg _)
              _ = _ := mul_comm _ _)
      exact h1.integrable_mul h2
    have hI_pG : Integrable (fun tx : ℝ × Space3 => pG_S j tx.1 tx.2 * inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)) μu := by
      have h1 := (hpG_S_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)) 2 μu :=
        (hz_u.norm.const_mul Mg).mono' (hz_u.aestronglyMeasurable.inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)| ≤ Mg * ‖z_rep j tx.1 tx.2‖
            calc _ ≤ ‖z_rep j tx.1 tx.2‖ * ‖gradScalar χ tx.2‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖z_rep j tx.1 tx.2‖ * Mg := mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _)
              _ = _ := mul_comm _ _)
      exact h1.integrable_mul h2
    have hI_pB : Integrable (fun tx : ℝ × Space3 => pB_S j tx.1 tx.2 * inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)) μu := by
      have h1 := (hpB_S_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
      have h2 : MemLp (fun tx : ℝ × Space3 => inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)) 2 μu :=
        (hz_u.norm.const_mul Mg).mono' (hz_u.aestronglyMeasurable.inner (hgradχ_cont.comp continuous_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            change |inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)| ≤ Mg * ‖z_rep j tx.1 tx.2‖
            calc _ ≤ ‖z_rep j tx.1 tx.2‖ * ‖gradScalar χ tx.2‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖z_rep j tx.1 tx.2‖ * Mg := mul_le_mul_of_nonneg_left (hMg_bd tx.2) (norm_nonneg _)
              _ = _ := mul_comm _ _)
      exact h1.integrable_mul h2
    have hrew : ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
          ((1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 *
              (timeDerivScalar φ q y + laplacianScalar (fun x => φ (q, x)) y
                + inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j q) y) (gradScalar (fun x => φ (q, x)) y))
            + ∑ i : Fin 3, ∑ k : Fin 3,
                G_sc_j j q y i k * (φ (q, y) * (gradZ_seq j q y k) i +
                  (z_rep j q y i) * partialDerivScalar k (fun x => φ (q, x)) y)
            + p_sc j q y * inner ℝ (z_rep j q y) (gradScalar (fun x => φ (q, x)) y)) =
        ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
          ((((((1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * laplacianScalar χ y +
            (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j q) y) (gradScalar χ y)) +
            ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i)) +
            ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y)) +
            pG_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y)) +
            pB_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hq01_o : q ∈ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2) hq
      have hq01 : q ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hq01_o
      dsimp only
      rw [hφ_td0 q hq01_o y, hφ_lap q hq01_o y, hφ_grad q hq01_o y, hφ_eq q hq01 y, zero_add]
      have hsum_sp : (∑ i : Fin 3, ∑ k : Fin 3,
          G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i + (z_rep j q y i) * partialDerivScalar k (fun x => φ (q, x)) y)) =
          (∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i)) +
          (∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y)) := by
        simp_rw [hφ_pd q hq01_o y _, mul_add, Finset.sum_add_distrib]
      have hp_sp : p_sc j q y = pG_S j q y + pB_S j q y := by dsimp [pB_S]; ring
      rw [hsum_sp, hp_sp]; ring
    have hI_12 : Integrable (fun tx : ℝ × Space3 =>
        (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
        (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)) μu := hI_lap.add hI_tri
    have hI_123 : Integrable (fun tx : ℝ × Space3 =>
        ((1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
          (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)) +
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * (χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i)) μu := hI_12.add hI_Gg
    have hI_1234 : Integrable (fun tx : ℝ × Space3 =>
        (((1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
          (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)) +
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * (χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i)) +
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * ((z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2)) μu := hI_123.add hI_Gz
    have hI_12345 : Integrable (fun tx : ℝ × Space3 =>
        ((((1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
          (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)) +
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * (χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i)) +
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * ((z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2)) +
        pG_S j tx.1 tx.2 * inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)) μu := hI_1234.add hI_pG
    have hI_123456 : Integrable (fun tx : ℝ × Space3 =>
        (((((1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * laplacianScalar χ tx.2 +
          (1 / 2 : ℝ) * ‖z_rep j tx.1 tx.2‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j tx.1) tx.2) (gradScalar χ tx.2)) +
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * (χ tx.2 * (gradZ_seq j tx.1 tx.2 k) i)) +
        ∑ i : Fin 3, ∑ k : Fin 3, G_sc_j j tx.1 tx.2 i k * ((z_rep j tx.1 tx.2 i) * partialDerivScalar k χ tx.2)) +
        pG_S j tx.1 tx.2 * inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)) +
        pB_S j tx.1 tx.2 * inner ℝ (z_rep j tx.1 tx.2) (gradScalar χ tx.2)) μu := hI_12345.add hI_pB
    rw [hrew, ← integral_prod _ hI_123456, integral_add hI_12345 hI_pB, integral_add hI_1234 hI_pG,
      integral_add hI_123 hI_Gz, integral_add hI_12 hI_Gg, integral_add hI_lap hI_tri,
      integral_prod _ hI_lap, integral_prod _ hI_tri, integral_prod _ hI_Gg,
      integral_prod _ hI_Gz, integral_prod _ hI_pG, integral_prod _ hI_pB]
    ring
  have hLHS_tend : Filter.Tendsto (fun j =>
      ((1 / 2 : ℝ) * ∫ y : Space3, φ (u_seq j, y) * ‖z_rep j (u_seq j) y‖ ^ 2) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, φ (q, y) * gradNormSq (gradZ_seq j) q y))
      Filter.atTop (nhds (((1 / 2 : ℝ) * ∫ y : Space3, φ (u_star, y) * ‖(zH u_star).1 y‖ ^ 2) +
        (∫ q in Set.Ioo σ u_star, ∫ y : Space3, φ (q, y) * gradNormSq gradZ_31 q y))) := by
    have hsum := (((((hT_init.add hT_lap).add hT_trilin).add hT_Ggrad).add hT_Gz).add hT_pG).add hT_pB
    rw [add_zero, add_zero] at hsum
    have hsum2 : Filter.Tendsto (fun j =>
        (((1 / 2 : ℝ) * ∫ y : Space3, χ y * ‖z_rep j (σ_seq j) y‖ ^ 2) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * laplacianScalar χ y) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3,
          (1 / 2 : ℝ) * ‖z_rep j q y‖ ^ 2 * inner ℝ ((r j) ^ (2 * a) • mollify ker (h j / r j) (z_rep j q) y) (gradScalar χ y)) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
          G_sc_j j q y i k * (χ y * (gradZ_seq j q y k) i)) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
          G_sc_j j q y i k * ((z_rep j q y i) * partialDerivScalar k χ y)) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, pG_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y)) +
        (∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, pB_S j q y * inner ℝ (z_rep j q y) (gradScalar χ y))))
        Filter.atTop (nhds (
          ((1 / 2 : ℝ) * ∫ y : Space3, χ y * ‖(zH σ).1 y‖ ^ 2) +
          (∫ q in Set.Ioo σ u_star, ∫ y : Space3, (1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 * laplacianScalar χ y) +
          (∫ q in Set.Ioo σ u_star, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
            linearDriftTensor c z q y i k * (χ y * (gradZ_31 q y k) i)) +
          (∫ q in Set.Ioo σ u_star, ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3,
            linearDriftTensor c z q y i k * (((zH q).1 y i) * partialDerivScalar k χ y)) +
          (∫ q in Set.Ioo σ u_star, ∫ y : Space3, p_lim q y * inner ℝ ((zH q).1 y) (gradScalar χ y)))) := hsum
    rw [← hRHS_lim_eq, ← hlei_lim] at hsum2
    exact hsum2.congr fun j => by rw [← hRHS_j_eq j, ← hlei_j j φ hφ_sm hφ_supp (u_seq j) (hu_mem_j j)]
  intro δ hδ
  filter_upwards [hLHS_tend.eventually (gt_mem_nhds (by linarith [hlim_le_CF] :
    ((1 / 2 : ℝ) * ∫ y : Space3, φ (u_star, y) * ‖(zH u_star).1 y‖ ^ 2) +
      (∫ q in Set.Ioo σ u_star, ∫ y : Space3, φ (q, y) * gradNormSq gradZ_31 q y) < (3 / 2 : ℝ) * C_F + δ))] with j hj
  have h1 : ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep j (u_seq j) y‖ ^ 2 ≤ ∫ y : Space3, φ (u_seq j, y) * ‖z_rep j (u_seq j) y‖ ^ 2 := by
    have hsq := (memLp_two_iff_integrable_sq_norm (hz_sl_j j (u_seq j) (hu_mem_j j)).aestronglyMeasurable).mp (hz_sl_j j (u_seq j) (hu_mem_j j))
    have hφ_sq : Integrable (fun y : Space3 => φ (u_seq j, y) * ‖z_rep j (u_seq j) y‖ ^ 2) volume := by
      refine hsq.mono' ((hφ_sm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hsq.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => ?_)
      rw [hφ_eq (u_seq j) ⟨le_trans (hdom_j j).1.le (hu_mem_j j).1, le_trans (hu_mem_j j).2 (hdom_j j).2.2⟩ y,
        Real.norm_of_nonneg (mul_nonneg (hχ_01 y).1 (sq_nonneg _))]
      nlinarith [(hχ_01 y).2, sq_nonneg ‖z_rep j (u_seq j) y‖]
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono ((integrable_indicator_iff measurableSet_ball).mpr hsq.integrableOn) hφ_sq fun y => ?_
    rw [hφ_eq (u_seq j) ⟨le_trans (hdom_j j).1.le (hu_mem_j j).1, le_trans (hu_mem_j j).2 (hdom_j j).2.2⟩ y]
    by_cases hy : y ∈ Metric.ball (0 : Space3) 1
    · simp only [Set.indicator, hy, ↓reduceIte, hχ_1 y hy, one_mul, le_rfl]
    · simp only [Set.indicator, hy, ↓reduceIte]; exact mul_nonneg (hχ_01 y).1 (sq_nonneg _)
  have h2 : ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y in Metric.ball (0 : Space3) 1, gradNormSq (gradZ_seq j) q y ≤
      ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y : Space3, φ (q, y) * gradNormSq (gradZ_seq j) q y := by
    have hsub : Set.Ioo (σ_seq j) (u_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hu_mem_j j).2
    have hgsq : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradZ_seq j) tx.1 tx.2)
        ((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) :=
      integrable_finsetSum _ fun k _ =>
        ((memLp_two_iff_integrable_sq_norm (hgrad_seq_mem j k).aestronglyMeasurable).mp (hgrad_seq_mem j k)).mono_measure
          (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hφ_g : Integrable (fun tx : ℝ × Space3 => φ tx * gradNormSq (gradZ_seq j) tx.1 tx.2)
        ((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) := by
      refine hgsq.mono' (hφ_sm.continuous.aestronglyMeasurable.mul hgsq.aestronglyMeasurable) ?_
      have hae_q : ∀ᵐ tx ∂((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)), tx.1 ∈ Set.Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioo).mono fun q hq =>
          ⟨le_trans (hdom_j j).1.le hq.1.le, le_trans hq.2.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2)⟩)
      filter_upwards [hae_q] with tx htx
      have hgn : 0 ≤ gradNormSq (gradZ_seq j) tx.1 tx.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [hφ_eq tx.1 htx tx.2, Real.norm_of_nonneg (mul_nonneg (hχ_01 tx.2).1 hgn)]
      nlinarith [(hχ_01 tx.2).2, hgn]
    have hind_g : Integrable (fun tx : ℝ × Space3 => Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 1)
        (fun tx => gradNormSq (gradZ_seq j) tx.1 tx.2) tx)
        ((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) :=
      hgsq.indicator (MeasurableSet.univ.prod measurableSet_ball)
    have hrew_l : ∫ q in Set.Ioo (σ_seq j) (u_seq j), ∫ y in Metric.ball (0 : Space3) 1, gradNormSq (gradZ_seq j) q y =
        ∫ tx, Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) 1) (fun tx => gradNormSq (gradZ_seq j) tx.1 tx.2) tx
        ∂((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)) := by
      rw [integral_prod _ hind_g]
      refine setIntegral_congr_fun measurableSet_Ioo fun q _ => ?_
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Metric.ball (0 : Space3) 1 <;> simp [Set.indicator, hy]
    rw [hrew_l, ← integral_prod _ hφ_g]
    refine integral_mono_ae hind_g hφ_g ?_
    have hae_q : ∀ᵐ tx ∂((volume.restrict (Set.Ioo (σ_seq j) (u_seq j))).prod (volume : Measure Space3)), tx.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioo).mono fun q hq =>
        ⟨le_trans (hdom_j j).1.le hq.1.le, le_trans hq.2.le (le_trans (hu_mem_j j).2 (hdom_j j).2.2)⟩)
    filter_upwards [hae_q] with tx htx
    rw [hφ_eq tx.1 htx tx.2]
    by_cases hy : tx.2 ∈ Metric.ball (0 : Space3) 1
    · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, hy, ↓reduceIte, hχ_1 tx.2 hy, one_mul, le_rfl]
    · simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, hy, ↓reduceIte]
      exact mul_nonneg (hχ_01 tx.2).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

set_option maxHeartbeats 1200000 in
/-- Case 3 Subcase 3b (`σ < S`) contradiction: if `r_j → 0`, `ε_j / r_j² → σ`, `t_j / r_j² → S`
with `0 ≤ σ < S ≤ 1`, `E_{r_j}(t_j) → M²`, and `(9 / 2) * C_F < M²`, then Aubin-Lions
compactness + Lemma 3.1 + local energy limit yield `M² ≤ (9 / 2) * C_F < M²`, contradiction! -/
lemma case3b_sigma_lt_S_contradiction
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts) (ns : MollifiedNSFacts)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (g : EnergySpace) (i0 : Fin m)
    (hg0 : CenteredBound g (cfg.centers i0))
    {C_F M σ S : ℝ} (hC_F_pos : 0 < C_F) (hM : 0 < M)
    (hM_gt : (9 / 2 : ℝ) * C_F < M ^ 2)
    (hσ0 : 0 ≤ σ) (hσS : σ < S) (hS1 : S ≤ 1)
    (hL31 : ∀ (σ S C_grow : ℝ), 0 ≤ σ → σ < S → S ≤ 1 → 0 ≤ C_grow →
      ∀ (z : ℝ → Space3 → Space3) (initF : Option sp.F),
        SatisfiesLinearizedEq c σ S z → HasLinearGrowthBound a σ S C_grow z →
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
            ‖zH s‖ ^ 2 ≤ C_F * S ^ ((1 : ℝ) / 2 + 2 * a) * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2) ∧
          (∫ s in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ s y ≤
            C_F * S ^ ((1 : ℝ) / 2 + 2 * a) * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2))
    {b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1} {ε h t r : ℕ → ℝ}
    {f : ℕ → Fin m → sp.F} {f_lim : sp.F}
    {w0 : ℕ → EnergySpace} {w : ℕ → ℝ → EnergySpace}
    {gradW : ℕ → ℝ → Space3 → Fin 3 → Space3} {p_raw : ℕ → ℝ → Space3 → ℝ}
    (hparams : ∀ j, 0 < ε j ∧ ε j < t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j))
    (hr_ge : ∀ j, Real.sqrt (t j) ≤ r j) (hr_le1 : ∀ j, r j ≤ 1)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds 0))
    (hσ_tend : Filter.Tendsto (fun j => ε j / (r j) ^ 2) Filter.atTop (nhds σ))
    (hS_tend : Filter.Tendsto (fun j => t j / (r j) ^ 2) Filter.atTop (nhds S))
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
    (hlyap_t : ∀ j, sp.lyapNorm (rescaledProjCoord sp (w j) (cfg.centers i0) (t j)) ≤ 1)
    (hE_lim : Filter.Tendsto (fun j => centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (t j))
      Filter.atTop (nhds (M ^ 2))) :
    False := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have h2_2d : 0 < 2 - 2 * d := by dsimp [d]; linarith
  have ha_23 : (23 / 100 : ℝ) < a := lt_of_le_of_lt c.lam_bounds.1 ha1
  have hr_pos : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans (hparams j).1 (hparams j).2.1)) (hr_ge j)
  let σ_seq : ℕ → ℝ := fun j => ε j / (r j) ^ 2
  let S_seq : ℕ → ℝ := fun j => t j / (r j) ^ 2
  have hdom_j : ∀ j, 0 < σ_seq j ∧ σ_seq j < S_seq j ∧ S_seq j ≤ 1 := fun j => by
    refine ⟨div_pos (hparams j).1 (sq_pos_of_pos (hr_pos j)), div_lt_div_of_pos_right (hparams j).2.1 (sq_pos_of_pos (hr_pos j)), ?_⟩
    rw [div_le_one (sq_pos_of_pos (hr_pos j))]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2
    rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this
  -- Apply `rescaled_single_step_pde_and_bounds` uniformly across `j`!
  rcases rescaled_single_step_pde_and_bounds c ns θ ker cfg ha1 ha2 i0 with ⟨C_G, C_D, hC_G, hC_D, hstep⟩
  have hstep_j := fun j => hstep (b j) M (ε j) (h j) (t j) (r j) (w0 j) (w j) (gradW j) (p_raw j)
    hM (hparams j).1 (hparams j).2.1 (hparams j).2.2.1 (hparams j).2.2.2.1 (hparams j).2.2.2.2
    (hr_ge j) (hr_le1 j) (hreg j) (hboot j)
  choose z_rep hz_all using hstep_j
  let gradZ_seq : ℕ → ℝ → Space3 → Fin 3 → Space3 := fun j s y k =>
    (r j) ^ (2 - 2 * a) • gradW j ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) k
  let p_sc : ℕ → ℝ → Space3 → ℝ := fun j s y =>
    (r j) ^ (2 - 2 * a) * p_raw j ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
  have hzH_cont_j : ∀ j, ContinuousOn (fun s => rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * s)))
      (Set.Icc (σ_seq j) (S_seq j)) := fun j => (hz_all j).1
  have hz_rep_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => z_rep j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)) := fun j => (hz_all j).2.1
  have hz_rep_ae : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j),
      z_rep j s =ᵐ[volume] (rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * s))).1 := fun j => (hz_all j).2.2.1
  have hgradZ_mem : ∀ j, ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ_seq j tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)) := fun j => (hz_all j).2.2.2.1
  have hgradZ_weak : ∀ j, ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (gradZ_seq j s y i) (η y) = -(∫ y : Space3, inner ℝ (z_rep j s y) (partialDerivVec i η y)) := fun j => (hz_all j).2.2.2.2.1
  have hE_eq : ∀ j, centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (t j) =
      sSup { val : ℝ | ∃ s ∈ Set.Icc (σ_seq j) (S_seq j), val = ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep j s y‖ ^ 2 } +
      ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) 1, gradNormSq (gradZ_seq j) s y := fun j => (hz_all j).2.2.2.2.2.1
  have hz_ball_bd : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ ρ : ℝ, Real.sqrt s ≤ ρ → 0 < ρ →
      ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep j s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * d) := fun j => (hz_all j).2.2.2.2.2.2.1
  have hgrad_ball_bd : ∀ j, ∀ ρ : ℝ, 1 ≤ ρ →
      ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq (gradZ_seq j) s y ≤ M ^ 2 * ρ ^ (2 * d) := fun j => (hz_all j).2.2.2.2.2.2.2.1
  have hG_sc_mem := fun j => (hz_all j).2.2.2.2.2.2.2.2.1
  have hG_int_bd := fun j => (hz_all j).2.2.2.2.2.2.2.2.2.1
  have hD_int_bd := fun j => (hz_all j).2.2.2.2.2.2.2.2.2.2.1
  have hp_sc_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => p_sc j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)) := fun j => (hz_all j).2.2.2.2.2.2.2.2.2.2.2.1
  have hdist_sc := fun j => (hz_all j).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_sc_riesz := fun j => (hz_all j).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlei_j := fun j => (hz_all j).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hz_ball1 : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ ρ : ℝ, 1 ≤ ρ →
      ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep j s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * d) := fun j s hs ρ hρ => by
    have hsq_le : Real.sqrt s ≤ 1 := le_trans (Real.sqrt_le_sqrt (le_trans hs.2 (hdom_j j).2.2)) (by rw [Real.sqrt_one])
    exact hz_ball_bd j s hs ρ (le_trans hsq_le hρ) (by linarith)
  -- Apply `ns.local_aubin_lions_compactness` on `(z_rep, gradZ_seq)`!
  have hAL := ns.local_aubin_lions_compactness σ_seq S_seq σ S z_rep gradZ_seq
    (fun j => ⟨(hdom_j j).1.le, (hdom_j j).2.1.le, (hdom_j j).2.2⟩) hσ_tend hS_tend
    (fun j R _ => ⟨(hz_rep_mem j).aestronglyMeasurable.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self),
      fun i => (hgradZ_mem j i).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)⟩)
    hgradZ_weak
    (fun R _ => by
      refine ⟨M ^ 2 * (max R 1) ^ (2 * d), fun j => ⟨fun s hs => ⟨?_, ?_⟩, ?_⟩⟩
      · exact (MemLp.ae_eq (hz_rep_ae j s hs).symm (Lp.memLp _)).restrict (Metric.ball (0 : Space3) R)
      · have hsub : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (max R 1) :=
          Metric.ball_subset_ball (le_max_left R 1)
        have hzm : MemLp (z_rep j s) 2 volume := MemLp.ae_eq (hz_rep_ae j s hs).symm (Lp.memLp _)
        have hsq := (memLp_two_iff_integrable_sq_norm hzm.aestronglyMeasurable).mp hzm
        exact le_trans (setIntegral_mono_set hsq.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hsub)) (hz_ball1 j s hs (max R 1) (le_max_right R 1))
      · have hsub : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (max R 1) :=
          Metric.ball_subset_ball (le_max_left R 1)
        have hgr : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradZ_seq j) tx.1 tx.2)
            ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) (max R 1)))) :=
          integrable_finsetSum _ fun k _ =>
            ((memLp_two_iff_integrable_sq_norm (hgradZ_mem j k).aestronglyMeasurable).mp (hgradZ_mem j k)).mono_measure
              (Measure.prod_mono le_rfl Measure.restrict_le_self)
        have hgrR : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradZ_seq j) tx.1 tx.2)
            ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
          hgr.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
        have hle : ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) R, gradNormSq (gradZ_seq j) s y ≤
            ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) (max R 1), gradNormSq (gradZ_seq j) s y := by
          refine integral_mono_ae hgrR.integral_prod_left hgr.integral_prod_left ?_
          filter_upwards [(integrable_prod_iff hgr.aestronglyMeasurable).mp hgr |>.1] with s hs
          exact setIntegral_mono_set hs (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Filter.Eventually.of_forall hsub)
        exact le_trans hle (hgrad_ball_bd j (max R 1) (le_max_right R 1)))
    (fun η hη => by
      have hη_mem : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
      refine ⟨fun j => ?_, fun ε_eq hε_eq => ?_⟩
      · have hcont_ip : ContinuousOn (fun s => inner ℝ (rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * s))).1 (hη_mem.toLp η))
            (Set.Icc (σ_seq j) (S_seq j)) :=
          (continuous_id.inner continuous_const).comp_continuousOn (continuous_subtype_val.comp_continuousOn (hzH_cont_j j))
        refine hcont_ip.congr fun s hs => ?_
        dsimp only; rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hz_rep_ae j s hs, hη_mem.coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2]
      · rcases rescaled_test_equicontinuity_bound ns ker ha_23 ha2 hM hC_G η hη with ⟨C_eq, hC_eq, heq_bd⟩
        let ρ0 : ℝ := min (1 / 2 : ℝ) ((ε_eq / (4 * C_eq)) ^ ((5 : ℝ) / 2))
        have hρ0_pos : 0 < ρ0 := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hε_eq (by positivity)) _)
        refine ⟨ρ0, hρ0_pos, fun j s1 hs1 s2 hs2 hdist => ?_⟩
        have hhr_pos : 0 < h j / r j := div_pos (hparams j).2.2.2.1 (hr_pos j)
        have hhr_le1 : h j / r j ≤ 1 := by
          rw [div_le_one (hr_pos j)]
          exact le_trans (hparams j).2.2.2.2 (le_trans (Real.sqrt_le_sqrt (hparams j).2.1.le) (hr_ge j))
        have hG_tot : ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3,
            tensorNormSq (fun i k =>
              let V_sc := r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
              let D_sc := (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
              outerProd (z_rep j s y) V_sc i k + outerProd V_sc (z_rep j s y) i k + D_sc) ≤ C_G * (M ^ 2 + 1) := by
          have h1 := hG_int_bd j (σ_seq j) (S_seq j) le_rfl (hdom_j j).2.1.le le_rfl
          have hS_d : (S_seq j) ^ d - (σ_seq j) ^ d ≤ 1 := by
            have ha := Real.rpow_le_one (le_trans (hdom_j j).1.le (hdom_j j).2.1.le) (hdom_j j).2.2 hd_pos.le
            have hb := Real.rpow_nonneg (hdom_j j).1.le d; linarith
          have hr_t : (r j) ^ (2 - 2 * d) * (S_seq j - σ_seq j) ≤ 1 := by
            have ha := Real.rpow_le_one (hr_pos j).le (hr_le1 j) h2_2d.le
            have hb : S_seq j - σ_seq j ≤ 1 := by linarith [(hdom_j j).1, (hdom_j j).2.2]
            nlinarith [Real.rpow_nonneg (hr_pos j).le (2 - 2 * d), sub_nonneg.mpr (hdom_j j).2.1.le]
          have h2 : M ^ 2 * ((S_seq j) ^ d - (σ_seq j) ^ d) + (r j) ^ (2 - 2 * d) * (S_seq j - σ_seq j) ≤ M ^ 2 + 1 := by
            nlinarith [sq_nonneg M]
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC_G.le)
        have hbd := heq_bd (hdom_j j).1.le (hdom_j j).2.1 (hdom_j j).2.2 (hr_pos j) (hr_le1 j) hhr_pos hhr_le1
          (hzH_cont_j j) (hz_rep_mem j) (hz_rep_ae j) (hgradZ_mem j) (hgradZ_weak j) (hz_ball1 j) (hgrad_ball_bd j)
          (hG_sc_mem j) hG_tot (hp_sc_mem j) (hdist_sc j) (hp_sc_riesz j) s2 hs2 s1 hs1
        have hlt1 : |s1 - s2| ≤ 1 := le_trans (le_of_lt hdist) (le_trans (min_le_left _ _) (by norm_num))
        have h1 : |s1 - s2| ≤ |s1 - s2| ^ ((2 : ℝ) / 5) := by
          conv_lhs => rw [← Real.rpow_one |s1 - s2|]
          exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hlt1 (by norm_num) (by norm_num)
        have h2 : |s1 - s2| ^ ((1 : ℝ) / 2) ≤ |s1 - s2| ^ ((2 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hlt1 (by norm_num) (by norm_num)
        have h3 : |s1 - s2| ^ ((2 : ℝ) / 5) < ε_eq / (4 * C_eq) := by
          have hlt2 : |s1 - s2| < (ε_eq / (4 * C_eq)) ^ ((5 : ℝ) / 2) := lt_of_lt_of_le hdist (min_le_right _ _)
          have hpow := Real.rpow_lt_rpow (abs_nonneg _) hlt2 (by norm_num : (0 : ℝ) < 2 / 5)
          rw [← Real.rpow_mul (div_nonneg hε_eq.le (by positivity)), show ((5 : ℝ) / 2) * (2 / 5) = 1 by norm_num, Real.rpow_one] at hpow
          exact hpow
        have hsum_lt : |s1 - s2| + |s1 - s2| ^ ((1 : ℝ) / 2) + |s1 - s2| ^ ((2 : ℝ) / 5) < 3 * (ε_eq / (4 * C_eq)) := by linarith
        calc |(∫ y : Space3, inner ℝ (z_rep j s1 y) (η y)) - (∫ y : Space3, inner ℝ (z_rep j s2 y) (η y))|
            ≤ C_eq * (|s1 - s2| + |s1 - s2| ^ ((1 : ℝ) / 2) + |s1 - s2| ^ ((2 : ℝ) / 5)) := hbd
          _ < C_eq * (3 * (ε_eq / (4 * C_eq))) := mul_lt_mul_of_pos_left hsum_lt hC_eq
          _ = (3 / 4 : ℝ) * ε_eq := by field_simp [hC_eq.ne']
          _ < ε_eq := by linarith)
  rcases hAL with ⟨sub, hsub_mono, z, gradZ_lim, hz_sl_lim, hz_st_lim, hgrad_lim_mem, hgrad_lim_weak,
    hz_weak_lim, hz_strong_lim, hgrad_weak_lim⟩
  -- Pass to the Aubin-Lions subsequence `sub` and call `case3b_limit_pde_and_lemma31`!
  have hL := case3b_limit_pde_and_lemma31 c hf ns θ ker cfg ha1 ha2 sp g i0 hg0 hC_F_pos hL31
    hM hC_G hC_D hσ0 hσS hS1
    (b := fun j => b (sub j)) (ε := fun j => ε (sub j)) (h := fun j => h (sub j))
    (t := fun j => t (sub j)) (r := fun j => r (sub j))
    (σ_seq := fun j => σ_seq (sub j)) (S_seq := fun j => S_seq (sub j))
    (f := fun j => f (sub j)) (f_lim := f_lim)
    (w0 := fun j => w0 (sub j)) (w := fun j => w (sub j))
    (z_rep := fun j => z_rep (sub j)) (gradZ_seq := fun j => gradZ_seq (sub j))
    (p_sc := fun j => p_sc (sub j)) (z := z) (gradZ_lim := gradZ_lim)
    (fun j => hparams (sub j)) (fun j => hr_ge (sub j)) (fun j => hr_le1 (sub j))
    (hr_tend.comp hsub_mono.tendsto_atTop) (fun _ => rfl) (fun _ => rfl)
    (hσ_tend.comp hsub_mono.tendsto_atTop) (hS_tend.comp hsub_mono.tendsto_atTop)
    (fun j => hf_bd (sub j)) (hf_tend.comp hsub_mono.tendsto_atTop)
    (fun j => hw0 (sub j)) (fun j => (hreg (sub j)).init_eq) (fun j => hlyap_t (sub j))
    (fun j => hz_rep_mem (sub j)) (fun j => hz_rep_ae (sub j))
    (fun j => hgradZ_mem (sub j)) (fun j => hgradZ_weak (sub j))
    (fun j => hz_ball_bd (sub j)) (fun j => hgrad_ball_bd (sub j))
    (fun j => hG_sc_mem (sub j)) (fun j => hG_int_bd (sub j)) (fun j => hD_int_bd (sub j))
    (fun j => hp_sc_mem (sub j)) (fun j => hdist_sc (sub j)) (fun j => hp_sc_riesz (sub j))
    hz_sl_lim hz_st_lim hgrad_lim_mem hgrad_lim_weak hz_weak_lim hz_strong_lim
  rcases hL with ⟨zH, gradZ_31, p_lim, hzH_cont, hzH_ae, hzH_init_ae, hgrad31_mem, hgrad31_weak,
    hgrad_eq3, hG_zH_mem, hp_lim_mem, hp_lim_ae, hdist_zH, hzH_CF, hgrad31_CF⟩
  -- For each `j`, pick a near-supremizer `u_seq j ∈ [σ_seq (sub j), S_seq (sub j)]` within `1 / (j + 1)`!
  have hu_ex : ∀ j : ℕ, ∃ u ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j)),
      sSup { val : ℝ | ∃ s ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j)),
        val = ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep (sub j) s y‖ ^ 2 } ≤
      (∫ y in Metric.ball (0 : Space3) 1, ‖z_rep (sub j) u y‖ ^ 2) + 1 / ((j : ℝ) + 1) := by
    intro j
    let Tset : Set ℝ := { val : ℝ | ∃ s ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j)),
      val = ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep (sub j) s y‖ ^ 2 }
    have hTne : Tset.Nonempty := ⟨_, σ_seq (sub j), Set.left_mem_Icc.mpr (hdom_j (sub j)).2.1.le, rfl⟩
    have hTbd : BddAbove Tset := ⟨M ^ 2 * (1 : ℝ) ^ (2 * d), by
      rintro _ ⟨s, hs, rfl⟩; exact hz_ball1 (sub j) s hs 1 le_rfl⟩
    have hlt : sSup Tset - 1 / ((j : ℝ) + 1) < sSup Tset := by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    rcases exists_lt_of_lt_csSup hTne hlt with ⟨val, ⟨u, hu, rfl⟩, hval⟩
    exact ⟨u, hu, by linarith⟩
  choose u_seq hu_mem_j hu_sup using hu_ex
  -- Extract a further subsequence `sub2` where `u_seq (sub2 j) → u_star ∈ [σ, S]`!
  have hu_01 : ∀ j, u_seq j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨le_trans (hdom_j (sub j)).1.le (hu_mem_j j).1, le_trans (hu_mem_j j).2 (hdom_j (sub j)).2.2⟩
  rcases isCompact_Icc.tendsto_subseq hu_01 with ⟨u_star, _, sub2, hsub2_mono, hu_tend⟩
  have hsub12_mono : StrictMono (sub ∘ sub2) := hsub_mono.comp hsub2_mono
  have hu_mem : u_star ∈ Set.Icc σ S :=
    ⟨le_of_tendsto_of_tendsto ((hσ_tend.comp hsub_mono.tendsto_atTop).comp hsub2_mono.tendsto_atTop) hu_tend
        (Filter.Eventually.of_forall fun j => (hu_mem_j (sub2 j)).1),
     le_of_tendsto_of_tendsto hu_tend ((hS_tend.comp hsub_mono.tendsto_atTop).comp hsub2_mono.tendsto_atTop)
        (Filter.Eventually.of_forall fun j => (hu_mem_j (sub2 j)).2)⟩
  -- Apply `case3b_local_energy_rhs_tendsto` at `u_seq ∘ sub2 → u_star` AND at `S_seq ∘ sub ∘ sub2 → S`!
  let δ : ℝ := (M ^ 2 - (9 / 2 : ℝ) * C_F) / 6
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hE_u := case3b_local_energy_rhs_tendsto c ns θ ker cfg ha1 ha2 sp g i0 hg0
    hM hC_G hC_D hC_F_pos hσ0 hσS hS1 hu_mem
    (b := fun j => b (sub (sub2 j))) (ε := fun j => ε (sub (sub2 j))) (h := fun j => h (sub (sub2 j)))
    (t := fun j => t (sub (sub2 j))) (r := fun j => r (sub (sub2 j)))
    (σ_seq := fun j => σ_seq (sub (sub2 j))) (S_seq := fun j => S_seq (sub (sub2 j)))
    (u_seq := fun j => u_seq (sub2 j))
    (f := fun j => f (sub (sub2 j))) (f_lim := f_lim)
    (w0 := fun j => w0 (sub (sub2 j))) (w := fun j => w (sub (sub2 j)))
    (z_rep := fun j => z_rep (sub (sub2 j))) (gradZ_seq := fun j => gradZ_seq (sub (sub2 j)))
    (p_sc := fun j => p_sc (sub (sub2 j))) (z := z) (gradZ_lim := gradZ_lim)
    (zH := zH) (gradZ_31 := gradZ_31) (p_lim := p_lim)
    (fun j => hparams (sub (sub2 j))) (fun j => hr_ge (sub (sub2 j))) (fun j => hr_le1 (sub (sub2 j)))
    (hr_tend.comp hsub12_mono.tendsto_atTop) (fun _ => rfl) (fun _ => rfl)
    (hσ_tend.comp hsub12_mono.tendsto_atTop) (hS_tend.comp hsub12_mono.tendsto_atTop)
    (fun j => hu_mem_j (sub2 j)) hu_tend
    (fun j => hf_bd (sub (sub2 j))) (hf_tend.comp hsub12_mono.tendsto_atTop)
    (fun j => hw0 (sub (sub2 j))) (fun j => (hreg (sub (sub2 j))).init_eq)
    (fun j => hzH_cont_j (sub (sub2 j)))
    (fun j => hz_rep_mem (sub (sub2 j))) (fun j => hz_rep_ae (sub (sub2 j)))
    (fun j => hgradZ_mem (sub (sub2 j))) (fun j => hgradZ_weak (sub (sub2 j)))
    (fun j => hz_ball1 (sub (sub2 j))) (fun j => hgrad_ball_bd (sub (sub2 j)))
    (fun j => hG_sc_mem (sub (sub2 j))) (fun j => hG_int_bd (sub (sub2 j))) (fun j => hD_int_bd (sub (sub2 j)))
    (fun j => hp_sc_mem (sub (sub2 j))) (fun j => hp_sc_riesz (sub (sub2 j))) (fun j => hlei_j (sub (sub2 j)))
    hz_st_lim (fun R hR => (hz_strong_lim R hR).comp hsub2_mono.tendsto_atTop)
    (fun R hR i φ hφ => (hgrad_weak_lim R hR i φ hφ).comp hsub2_mono.tendsto_atTop)
    hzH_cont hzH_ae hzH_init_ae hgrad31_mem hgrad31_weak hgrad_eq3 hG_zH_mem hp_lim_mem hp_lim_ae hdist_zH hzH_CF hgrad31_CF
    δ hδ
  have hE_S := case3b_local_energy_rhs_tendsto c ns θ ker cfg ha1 ha2 sp g i0 hg0
    hM hC_G hC_D hC_F_pos hσ0 hσS hS1 (Set.right_mem_Icc.mpr hσS.le)
    (b := fun j => b (sub (sub2 j))) (ε := fun j => ε (sub (sub2 j))) (h := fun j => h (sub (sub2 j)))
    (t := fun j => t (sub (sub2 j))) (r := fun j => r (sub (sub2 j)))
    (σ_seq := fun j => σ_seq (sub (sub2 j))) (S_seq := fun j => S_seq (sub (sub2 j)))
    (u_seq := fun j => S_seq (sub (sub2 j)))
    (f := fun j => f (sub (sub2 j))) (f_lim := f_lim)
    (w0 := fun j => w0 (sub (sub2 j))) (w := fun j => w (sub (sub2 j)))
    (z_rep := fun j => z_rep (sub (sub2 j))) (gradZ_seq := fun j => gradZ_seq (sub (sub2 j)))
    (p_sc := fun j => p_sc (sub (sub2 j))) (z := z) (gradZ_lim := gradZ_lim)
    (zH := zH) (gradZ_31 := gradZ_31) (p_lim := p_lim)
    (fun j => hparams (sub (sub2 j))) (fun j => hr_ge (sub (sub2 j))) (fun j => hr_le1 (sub (sub2 j)))
    (hr_tend.comp hsub12_mono.tendsto_atTop) (fun _ => rfl) (fun _ => rfl)
    (hσ_tend.comp hsub12_mono.tendsto_atTop) (hS_tend.comp hsub12_mono.tendsto_atTop)
    (fun j => Set.right_mem_Icc.mpr (hdom_j (sub (sub2 j))).2.1.le) (hS_tend.comp hsub12_mono.tendsto_atTop)
    (fun j => hf_bd (sub (sub2 j))) (hf_tend.comp hsub12_mono.tendsto_atTop)
    (fun j => hw0 (sub (sub2 j))) (fun j => (hreg (sub (sub2 j))).init_eq)
    (fun j => hzH_cont_j (sub (sub2 j)))
    (fun j => hz_rep_mem (sub (sub2 j))) (fun j => hz_rep_ae (sub (sub2 j)))
    (fun j => hgradZ_mem (sub (sub2 j))) (fun j => hgradZ_weak (sub (sub2 j)))
    (fun j => hz_ball1 (sub (sub2 j))) (fun j => hgrad_ball_bd (sub (sub2 j)))
    (fun j => hG_sc_mem (sub (sub2 j))) (fun j => hG_int_bd (sub (sub2 j))) (fun j => hD_int_bd (sub (sub2 j)))
    (fun j => hp_sc_mem (sub (sub2 j))) (fun j => hp_sc_riesz (sub (sub2 j))) (fun j => hlei_j (sub (sub2 j)))
    hz_st_lim (fun R hR => (hz_strong_lim R hR).comp hsub2_mono.tendsto_atTop)
    (fun R hR i φ hφ => (hgrad_weak_lim R hR i φ hφ).comp hsub2_mono.tendsto_atTop)
    hzH_cont hzH_ae hzH_init_ae hgrad31_mem hgrad31_weak hgrad_eq3 hG_zH_mem hp_lim_mem hp_lim_ae hdist_zH hzH_CF hgrad31_CF
    δ hδ
  have h1_j0 : Filter.Tendsto (fun j : ℕ => 1 / ((sub2 j : ℝ) + 1)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hsub2_mono.tendsto_atTop
  have hE_ev : ∀ᶠ j in Filter.atTop,
      centeredEnergy (w (sub (sub2 j))) (gradW (sub (sub2 j))) (cfg.centers i0) a
        (ε (sub (sub2 j))) (r (sub (sub2 j))) (t (sub (sub2 j))) ≤ (9 / 2 : ℝ) * C_F + 4 * δ := by
    filter_upwards [hE_u, hE_S, h1_j0.eventually (gt_mem_nhds hδ)] with j hju hjS hj1
    have hnn_g1 : 0 ≤ ∫ q in Set.Ioo (σ_seq (sub (sub2 j))) (u_seq (sub2 j)),
        ∫ y in Metric.ball (0 : Space3) 1, gradNormSq (gradZ_seq (sub (sub2 j))) q y :=
      integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_z2 : 0 ≤ (1 / 2 : ℝ) * ∫ y in Metric.ball (0 : Space3) 1,
        ‖z_rep (sub (sub2 j)) (S_seq (sub (sub2 j))) y‖ ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    have hz_le : ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep (sub (sub2 j)) (u_seq (sub2 j)) y‖ ^ 2 ≤ 3 * C_F + 2 * δ := by linarith
    have hg_le : ∫ q in Set.Ioo (σ_seq (sub (sub2 j))) (S_seq (sub (sub2 j))),
        ∫ y in Metric.ball (0 : Space3) 1, gradNormSq (gradZ_seq (sub (sub2 j))) q y ≤ (3 / 2 : ℝ) * C_F + δ := by linarith
    rw [hE_eq (sub (sub2 j))]
    linarith [hu_sup (sub2 j)]
  have hlim_le : M ^ 2 ≤ (9 / 2 : ℝ) * C_F + 4 * δ :=
    le_of_tendsto (hE_lim.comp hsub12_mono.tendsto_atTop) hE_ev
  dsimp [δ] at hlim_le; linarith

end NavierStokesPrevalence
