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

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology Classical

/-! ## Section 4 Case 3 Subcase 3b Main: Limit Linearized PDE + Lemma 3.1 + Local Energy Limit -/

/-- Helper: a.e. `s ∈ (0, 1)` avoids any two fixed points `a, b : ℝ`. -/
private lemma ae_ne_pair_Ioo_main (a b : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ a ∧ s ≠ b := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  have hsub : {s : ℝ | ¬(s ≠ a ∧ s ≠ b)} ⊆ ({a, b} : Set ℝ) := by
    intro s hs; simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hs
    rcases hs with rfl | rfl <;> simp
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

/-- Helper: given a continuous compactly supported function `η` with `tsupport η ⊆ Set.Ioo σ S ×ˢ Set.univ`,
there exist `δ1, δ2` with `σ < δ1`, `δ2 < S`, and `tsupport η ⊆ Set.Icc δ1 δ2 ×ˢ Set.univ`. -/
lemma exists_time_margin_Ioo {σ S : ℝ} (hσS : σ < S)
    {η : ℝ × Space3 → Space3} (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) :
    ∃ δ1 δ2 : ℝ, σ < δ1 ∧ δ2 < S ∧ tsupport η ⊆ Set.Icc δ1 δ2 ×ˢ (Set.univ : Set Space3) := by
  by_cases hne : (tsupport η).Nonempty
  · have hK : IsCompact (Prod.fst '' tsupport η) := hη_supp.isCompact.image continuous_fst
    have hK_ne : (Prod.fst '' tsupport η).Nonempty := hne.image Prod.fst
    rcases hK.exists_isMinOn hK_ne continuousOn_id with ⟨δ1, hδ1_mem, hδ1_min⟩
    rcases hK.exists_isMaxOn hK_ne continuousOn_id with ⟨δ2, hδ2_mem, hδ2_max⟩
    rcases hδ1_mem with ⟨p1, hp1, rfl⟩
    rcases hδ2_mem with ⟨p2, hp2, rfl⟩
    refine ⟨p1.1, p2.1, (hη_sub hp1).1.1, (hη_sub hp2).1.2, ?_⟩
    rintro ⟨s, y⟩ hsy
    exact ⟨⟨hδ1_min ⟨(s, y), hsy, rfl⟩, hδ2_max ⟨(s, y), hsy, rfl⟩⟩, trivial⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨(2 * σ + S) / 3, (σ + 2 * S) / 3, by linarith, by linarith, ?_⟩
    rw [hne]; exact Set.empty_subset _

set_option maxHeartbeats 1600000 in
/-- Given a post-Aubin-Lions convergent sequence on `[σ_j, S_j] → [σ, S]` (`0 ≤ σ < S ≤ 1`),
constructs the limiting `C([σ, S]; H) ∩ L²([σ, S]; H¹)` solution `(zH, gradZ_31, p_lim)`
obeying the full distributional PDE (with Riesz pressure `p_lim`), `lemma_3_1_proof`'s uniform
`C_F` bounds (independent of `M`), and `gradZ_lim =ᵐ gradZ_31` on `(σ, S) × B_3`. -/
lemma case3b_limit_pde_and_lemma31
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts) (ns : MollifiedNSFacts)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (g : EnergySpace) (i0 : Fin m)
    (hg0 : CenteredBound g (cfg.centers i0))
    {C_F : ℝ} (hC_F_pos : 0 < C_F)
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
    {M C_G C_D σ S : ℝ} (hM : 0 < M) (hC_G : 0 < C_G) (hC_D : 0 < C_D)
    (hσ0 : 0 ≤ σ) (hσS : σ < S) (hS1 : S ≤ 1)
    {b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1} {ε h t r σ_seq S_seq : ℕ → ℝ}
    {f : ℕ → Fin m → sp.F} {f_lim : sp.F}
    {w0 : ℕ → EnergySpace} {w : ℕ → ℝ → EnergySpace}
    {z_rep : ℕ → ℝ → Space3 → Space3} {gradZ_seq : ℕ → ℝ → Space3 → Fin 3 → Space3}
    {p_sc : ℕ → ℝ → Space3 → ℝ}
    {z : ℝ → Space3 → Space3} {gradZ_lim : ℝ → Space3 → Fin 3 → Space3}
    (hparams : ∀ j, 0 < ε j ∧ ε j < t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j))
    (hr_ge : ∀ j, Real.sqrt (t j) ≤ r j) (hr_le1 : ∀ j, r j ≤ 1)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds 0))
    (hσ_def : ∀ j, σ_seq j = ε j / (r j) ^ 2)
    (hS_def : ∀ j, S_seq j = t j / (r j) ^ 2)
    (hσ_tend : Filter.Tendsto σ_seq Filter.atTop (nhds σ))
    (hS_tend : Filter.Tendsto S_seq Filter.atTop (nhds S))
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hf_tend : Filter.Tendsto (fun j => f j i0) Filter.atTop (nhds f_lim))
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))
    (hw_init : ∀ j, w j (ε j) = w0 j)
    (hlyap_t : ∀ j, sp.lyapNorm (rescaledProjCoord sp (w j) (cfg.centers i0) (t j)) ≤ 1)
    (hz_rep_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => z_rep j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)))
    (hz_rep_ae : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j),
      z_rep j s =ᵐ[volume] (rescaleCenterH a (r j) (lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans (hparams j).1 (hparams j).2.1)) (hr_ge j)) (cfg.centers i0) (w j ((r j) ^ 2 * s))).1)
    (hgrad_seq_mem : ∀ j, ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ_seq j tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)))
    (hgrad_seq_weak : ∀ j, ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (gradZ_seq j s y i) (η y) = -(∫ y : Space3, inner ℝ (z_rep j s y) (partialDerivVec i η y)))
    (hz_rep_ball : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ ρ : ℝ, Real.sqrt s ≤ ρ → 0 < ρ →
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
    (hdist_sc : ∀ j,
      let V_sc : ℝ → Space3 → Space3 := fun s y => r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
      let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
      let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => outerProd (z_rep j s y) (V_sc s y) i k + outerProd (V_sc s y) (z_rep j s y) i k + D_sc s y i k
      let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 * a) * outerProd (z_rep j s y) (mollify ker (h j / r j) (z_rep j s) y) i k
      ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo (σ_seq j) (S_seq j) ×ˢ (Set.univ : Set Space3) →
        ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3,
          (-inner ℝ (z_rep j s y) (timeDerivVec η s y + laplacianVec (fun z => η (s, z)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η (s, z) i) y
            - p_sc j s y * divVec (fun z => η (s, z)) y) = 0)
    (hp_sc_riesz : ∀ j,
      let V_sc : ℝ → Space3 → Space3 := fun s y => r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
      let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
      let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => outerProd (z_rep j s y) (V_sc s y) i k + outerProd (V_sc s y) (z_rep j s y) i k + D_sc s y i k
      let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => (r j) ^ (2 * a) * outerProd (z_rep j s y) (mollify ker (h j / r j) (z_rep j s) y) i k
      ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
        p_sc j s =ᵐ[volume] fun y => ns.rieszPressure (B_sc s) y + ns.rieszPressure (G_sc s) y)
    -- Aubin-Lions limit conclusions for `(z, gradZ_lim)`
    (hz_sl_lim : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hz_st_lim : ∀ R : ℝ, 0 < R → MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))))
    (hgrad_lim_mem : ∀ R : ℝ, 0 < R → ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ_lim tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))))
    (hgrad_lim_weak : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (gradZ_lim s y i) (η y) = -(∫ y : Space3, inner ℝ (z s y) (partialDerivVec i η y)))
    (hz_weak_lim : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
      ∀ (q_seq : ℕ → ℝ) (s : ℝ),
        (∀ j, q_seq j ∈ Set.Icc (σ_seq j) (S_seq j)) →
        Filter.Tendsto q_seq Filter.atTop (nhds s) →
        Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ (z_rep j (q_seq j) y) (η y))
          Filter.atTop (nhds (∫ y : Space3, inner ℝ (z s y) (η y))))
    (hz_strong_lim : ∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun j =>
        ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
          ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
           (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) Filter.atTop (nhds 0)) :
    ∃ (zH : ℝ → EnergySpace) (gradZ_31 : ℝ → Space3 → Fin 3 → Space3) (p_lim : ℝ → Space3 → ℝ),
      ContinuousOn zH (Set.Icc σ S) ∧
      (∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s) ∧
      (((zH σ).1 : Space3 → Space3) =ᵐ[volume]
        fun y => if hσ : 0 < σ then σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) else 0) ∧
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ_31 tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
        ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ y : Space3, inner ℝ (gradZ_31 s y i) (η y) = -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) ∧
      (∀ i : Fin 3,
        (fun tx : ℝ × Space3 => gradZ_lim tx.1 tx.2 i) =ᵐ[(volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) 3))]
          (fun tx : ℝ × Space3 => gradZ_31 tx.1 tx.2 i)) ∧
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => linearDriftTensor c z tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
      MemLp (fun tx : ℝ × Space3 => p_lim tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), p_lim s =ᵐ[volume] ns.rieszPressure (linearDriftTensor c z s)) ∧
      (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
        ∫ s in Set.Ioo σ S, ∫ y : Space3,
          (-inner ℝ ((zH s).1 y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                linearDriftTensor c z s y i k * partialDerivScalar k (fun x => η (s, x) i) y
            - p_lim s y * divVec (fun x => η (s, x)) y) = 0) ∧
      (∀ s ∈ Set.Icc σ S, ‖zH s‖ ^ 2 ≤ C_F) ∧
      (∫ s in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ_31 s y ≤ C_F) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have hd_lt1 : d < 1 := by dsimp [d]; linarith
  have ha_23 : (23 / 100 : ℝ) < a := lt_of_le_of_lt c.lam_bounds.1 ha1
  have hr_pos : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans (hparams j).1 (hparams j).2.1)) (hr_ge j)
  have hdom_j : ∀ j, 0 < σ_seq j ∧ σ_seq j < S_seq j ∧ S_seq j ≤ 1 := fun j => by
    rw [hσ_def j, hS_def j]
    refine ⟨div_pos (hparams j).1 (sq_pos_of_pos (hr_pos j)), div_lt_div_of_pos_right (hparams j).2.1 (sq_pos_of_pos (hr_pos j)), ?_⟩
    rw [div_le_one (sq_pos_of_pos (hr_pos j))]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2
    rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this
  have hS_pos : 0 < S := lt_of_le_of_lt hσ0 hσS
  -- (A) `HasLinearGrowthBound a σ S M z`:
  have hgrow : HasLinearGrowthBound a σ S M z := by
    intro s hs1 hs2 R hR_ge hR_pos
    have hstrict_bd : ∀ R' : ℝ, Real.sqrt s < R' → 0 < R' →
        ∫ y in Metric.ball (0 : Space3) R', ‖z s y‖ ^ 2 ≤ (M * R' ^ d) ^ 2 := by
      intro R' hR'_gt hR'_pos
      let q_seq : ℕ → ℝ := fun j => max (σ_seq j) (min (S_seq j) s)
      have hq_mem : ∀ j, q_seq j ∈ Set.Icc (σ_seq j) (S_seq j) := fun j =>
        ⟨le_max_left _ _, max_le (hdom_j j).2.1.le (min_le_left _ _)⟩
      have hq_tend : Filter.Tendsto q_seq Filter.atTop (nhds s) := by
        have h1 : Filter.Tendsto (fun j => min (S_seq j) s) Filter.atTop (nhds (min S s)) :=
          hS_tend.min tendsto_const_nhds
        rw [min_eq_right hs2] at h1
        have h2 : Filter.Tendsto q_seq Filter.atTop (nhds (max σ s)) := hσ_tend.max h1
        rwa [max_eq_right hs1] at h2
      have hsqrt_q : Filter.Tendsto (fun j => Real.sqrt (q_seq j)) Filter.atTop (nhds (Real.sqrt s)) :=
        (Real.continuous_sqrt.tendsto s).comp hq_tend
      rcases Filter.eventually_atTop.mp (hsqrt_q.eventually (gt_mem_nhds hR'_gt)) with ⟨N0, hN0⟩
      have hbd_N : ∀ j : ℕ, ∫ y in Metric.ball (0 : Space3) R', ‖z_rep (j + N0) (q_seq (j + N0)) y‖ ^ 2 ≤ (M * R' ^ d) ^ 2 := by
        intro j
        rw [mul_pow, ← Real.rpow_natCast (R' ^ d) 2, ← Real.rpow_mul hR'_pos.le, Nat.cast_ofNat, mul_comm d 2]
        exact hz_rep_ball (j + N0) (q_seq (j + N0)) (hq_mem (j + N0)) R' (hN0 (j + N0) (Nat.le_add_left N0 j)).le hR'_pos
      have hmem_N : ∀ j : ℕ, MemLp (z_rep (j + N0) (q_seq (j + N0))) 2 (volume.restrict (Metric.ball (0 : Space3) R')) := fun j =>
        (MemLp.ae_eq (hz_rep_ae (j + N0) (q_seq (j + N0)) (hq_mem (j + N0))).symm (Lp.memLp _)).restrict (Metric.ball (0 : Space3) R')
      refine ball_L2_le_of_weak_compact_test_lim hR'_pos (mul_nonneg hM.le (Real.rpow_nonneg hR'_pos.le d))
        hmem_N hbd_N (hz_sl_lim s ⟨hs1, hs2⟩ R' hR'_pos) (fun η hη _ => ?_)
      exact ((hz_weak_lim η hη).2 q_seq s hq_mem hq_tend).comp (tendsto_add_atTop_nat N0)
    have hseq_bd : ∀ n : ℕ, ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (M * (R + 1 / ((n : ℝ) + 1)) ^ d) ^ 2 := by
      intro n
      have hR'_gt : Real.sqrt s < R + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hR'_pos : 0 < R + 1 / ((n : ℝ) + 1) := by positivity
      have hsub : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (R + 1 / ((n : ℝ) + 1)) :=
        Metric.ball_subset_ball (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have hint := (memLp_two_iff_integrable_sq_norm (hz_sl_lim s ⟨hs1, hs2⟩ (R + 1 / ((n : ℝ) + 1)) hR'_pos).aestronglyMeasurable).mp
        (hz_sl_lim s ⟨hs1, hs2⟩ (R + 1 / ((n : ℝ) + 1)) hR'_pos)
      exact le_trans (setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub))
        (hstrict_bd _ hR'_gt hR'_pos)
    have htend_rhs : Filter.Tendsto (fun n : ℕ => (M * (R + 1 / ((n : ℝ) + 1)) ^ d) ^ 2) Filter.atTop (nhds ((M * R ^ d) ^ 2)) := by
      have h1 : Filter.Tendsto (fun n : ℕ => R + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds R) := by
        simpa using (tendsto_const_nhds (x := R)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ((Real.continuous_rpow_const hd_pos.le).tendsto R).comp h1
      exact (h2.const_mul M).pow 2
    exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hseq_bd)
  -- (B) `HasLinearInitialTrace sp σ S z initF` (`initF := if σ = 0 then none else some f_lim`):
  let z_σ : Space3 → Space3 := fun y =>
    if hσ : 0 < σ then σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) else 0
  let initF : Option sp.F := if σ = 0 then none else some f_lim
  have htrace : HasLinearInitialTrace sp σ S z initF := by
    refine ⟨by dsimp [initF]; split_ifs with h0 <;> simp [h0], fun η hη => ?_⟩
    refine ⟨(hz_weak_lim η hη.1).1, ?_, ?_⟩
    · -- `σ = 0` initial trace: `∫ ⟨z 0, η⟩ = 0`!
      intro hσ_eq0
      rcases hη.1.2.isCompact.isBounded.subset_closedBall (0 : Space3) with ⟨R0, hR0⟩
      let R : ℝ := max R0 1 + 1
      have hR : 0 < R := by positivity
      have hη_sub : tsupport η ⊆ Metric.ball (0 : Space3) R :=
        Set.Subset.trans hR0 (Metric.closedBall_subset_ball (by dsimp [R]; linarith [le_max_left R0 1]))
      have hinit_s := rescaled_initial_trace_strong ha1 ha2 sp ker cfg g i0 hg0
        (fun j => (hparams j).1) hr_pos
        (fun j => le_trans (hparams j).2.1.le (by have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2; rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this))
        hr_tend (hσ_tend.congr hσ_def) hf_bd hf_tend hw0 R hR
      have hpair_z0 := (hz_weak_lim η hη.1).2 σ_seq σ (fun j => Set.left_mem_Icc.mpr (hdom_j j).2.1.le) hσ_tend
      rw [hσ_eq0] at hpair_z0
      have hpair_to0 : Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ (z_rep j (σ_seq j) y) (η y)) Filter.atTop (nhds 0) := by
        have hη_mem : MemLp η 2 (volume.restrict (Metric.ball (0 : Space3) R)) :=
          (hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2).restrict (Metric.ball (0 : Space3) R)
        let ηLp := hη_mem.toLp η
        have hrt0 : Filter.Tendsto (fun j =>
            Real.sqrt (∫ y in Metric.ball (0 : Space3) R, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) * ‖ηLp‖)
            Filter.atTop (nhds 0) := by
          have h1 := (Real.continuous_sqrt.tendsto 0).comp hinit_s
          rw [Real.sqrt_zero] at h1; simpa [z_σ] using h1.mul_const ‖ηLp‖
        rw [Metric.tendsto_nhds]; intro δ hδ
        filter_upwards [hrt0.eventually (gt_mem_nhds hδ)] with j hj
        rw [Real.dist_eq, sub_zero]
        have hae_w0 : z_rep j (σ_seq j) =ᵐ[volume] fun y => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) := by
          have h1 := (hz_rep_ae j (σ_seq j) (Set.left_mem_Icc.mpr (hdom_j j).2.1.le)).trans
            (rescaleCenterH_ae a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * σ_seq j)))
          have hmul : (r j) ^ 2 * σ_seq j = ε j := by rw [hσ_def j, mul_div_cancel₀ _ (sq_pos_of_pos (hr_pos j)).ne']
          rw [hmul, hw_init j] at h1; exact h1
        have hzσ0 : ∀ y : Space3, z_σ y = 0 := fun y => by simp [z_σ, hσ_eq0]
        have hu_mem : MemLp (z_rep j (σ_seq j)) 2 (volume.restrict (Metric.ball (0 : Space3) R)) :=
          (MemLp.ae_eq (hz_rep_ae j (σ_seq j) (Set.left_mem_Icc.mpr (hdom_j j).2.1.le)).symm (Lp.memLp _)).restrict (Metric.ball (0 : Space3) R)
        let uLp := hu_mem.toLp (z_rep j (σ_seq j))
        have hpeq : ∫ y : Space3, inner ℝ (z_rep j (σ_seq j) y) (η y) = inner ℝ uLp ηLp := by
          have h1 : (fun y : Space3 => inner ℝ (z_rep j (σ_seq j) y) (η y)) =
              Set.indicator (Metric.ball (0 : Space3) R) (fun y => inner ℝ (z_rep j (σ_seq j) y) (η y)) := by
            ext y; by_cases hy : y ∈ Metric.ball (0 : Space3) R
            · simp [Set.indicator, hy]
            · simp [Set.indicator, hy, image_eq_zero_of_notMem_tsupport (fun h => hy (hη_sub h))]
          rw [h1, integral_indicator measurableSet_ball, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hu_mem.coeFn_toLp, hη_mem.coeFn_toLp] with y h1 h2
          dsimp only [uLp, ηLp]; rw [h1, h2]
        have hun : ‖uLp‖ = Real.sqrt (∫ y in Metric.ball (0 : Space3) R, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) := by
          have hsq : ‖uLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hu_mem.coeFn_toLp, ae_restrict_of_ae hae_w0] with y h1 h2
            dsimp only [uLp]; rw [h1, h2, hzσ0 y, sub_zero, real_inner_self_eq_norm_sq]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        rw [hpeq]; calc |inner ℝ uLp ηLp| ≤ ‖uLp‖ * ‖ηLp‖ := abs_real_inner_le_norm _ _
          _ < δ := by rwa [hun]
      exact tendsto_nhds_unique hpair_z0 hpair_to0
    · -- `σ > 0` initial trace: `∫ ⟨z σ, η⟩ = ∫ ⟨z_σ, η⟩`!
      intro f0 hf0 hσ_pos
      have hf0_eq : f0 = f_lim := by
        dsimp [initF] at hf0; rw [if_neg hσ_pos.ne'] at hf0; exact (Option.some.inj hf0).symm
      rw [hf0_eq]
      rcases hη.1.2.isCompact.isBounded.subset_closedBall (0 : Space3) with ⟨R0, hR0⟩
      let R : ℝ := max R0 1 + 1
      have hR : 0 < R := by positivity
      have hη_sub : tsupport η ⊆ Metric.ball (0 : Space3) R :=
        Set.Subset.trans hR0 (Metric.closedBall_subset_ball (by dsimp [R]; linarith [le_max_left R0 1]))
      have hinit_s := rescaled_initial_trace_strong ha1 ha2 sp ker cfg g i0 hg0
        (fun j => (hparams j).1) hr_pos
        (fun j => le_trans (hparams j).2.1.le (by have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2; rwa [Real.sq_sqrt (lt_trans (hparams j).1 (hparams j).2.1).le] at this))
        hr_tend (hσ_tend.congr hσ_def) hf_bd hf_tend hw0 R hR
      have hpair_zσ := (hz_weak_lim η hη.1).2 σ_seq σ (fun j => Set.left_mem_Icc.mpr (hdom_j j).2.1.le) hσ_tend
      have hpair_to_lim : Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ (z_rep j (σ_seq j) y) (η y)) Filter.atTop
          (nhds (∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)) (η y))) := by
        have hη_mem : MemLp η 2 (volume.restrict (Metric.ball (0 : Space3) R)) :=
          (hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2).restrict (Metric.ball (0 : Space3) R)
        let ηLp := hη_mem.toLp η
        have hrt0 : Filter.Tendsto (fun j =>
            Real.sqrt (∫ y in Metric.ball (0 : Space3) R, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) * ‖ηLp‖)
            Filter.atTop (nhds 0) := by
          have h1 := (Real.continuous_sqrt.tendsto 0).comp hinit_s
          rw [Real.sqrt_zero] at h1; simpa [z_σ] using h1.mul_const ‖ηLp‖
        rw [Metric.tendsto_nhds]; intro δ hδ
        filter_upwards [hrt0.eventually (gt_mem_nhds hδ)] with j hj
        rw [Real.dist_eq]
        have hae_w0 : z_rep j (σ_seq j) =ᵐ[volume] fun y => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) := by
          have h1 := (hz_rep_ae j (σ_seq j) (Set.left_mem_Icc.mpr (hdom_j j).2.1.le)).trans
            (rescaleCenterH_ae a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * σ_seq j)))
          have hmul : (r j) ^ 2 * σ_seq j = ε j := by rw [hσ_def j, mul_div_cancel₀ _ (sq_pos_of_pos (hr_pos j)).ne']
          rw [hmul, hw_init j] at h1; exact h1
        have hzσ_eq : ∀ y : Space3, z_σ y = σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) := fun y => by simp [z_σ, hσ_pos]
        have hu_mem : MemLp (z_rep j (σ_seq j)) 2 (volume.restrict (Metric.ball (0 : Space3) R)) :=
          (MemLp.ae_eq (hz_rep_ae j (σ_seq j) (Set.left_mem_Icc.mpr (hdom_j j).2.1.le)).symm (Lp.memLp _)).restrict (Metric.ball (0 : Space3) R)
        have hzσ_mem : MemLp z_σ 2 (volume.restrict (Metric.ball (0 : Space3) R)) := by
          have heq : z_σ = fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) := funext hzσ_eq
          rw [heq]
          have hqmp : QuasiMeasurePreserving (fun y : Space3 => (Real.sqrt σ)⁻¹ • y) volume volume :=
            ⟨(continuous_const_smul _).measurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 => by
              rw [Measure.map_apply (continuous_const_smul _).measurable hE]
              have hpre : (fun y : Space3 => (Real.sqrt σ)⁻¹ • y) ⁻¹' E = Real.sqrt σ • E := by
                ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
                constructor
                · intro hy; exact ⟨_, hy, by rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hσ_pos).ne', one_smul]⟩
                · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hσ_pos).ne', one_smul]
              rw [hpre, Measure.addHaar_smul volume, hE0, mul_zero]⟩
          have hm := (Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
          have hsq := ((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable).mp
            (Lp.memLp (sp.embed f_lim).1)).comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hσ_pos).ne')
          exact (((memLp_two_iff_integrable_sq_norm hm).mpr hsq).const_smul (σ ^ (a - (1 / 2 : ℝ)))).restrict (Metric.ball (0 : Space3) R)
        let dLp := (hu_mem.sub hzσ_mem).toLp _
        have hpeq : (∫ y : Space3, inner ℝ (z_rep j (σ_seq j) y) (η y)) -
            (∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)) (η y)) =
            inner ℝ dLp ηLp := by
          have h1 : ∫ y : Space3, inner ℝ (z_rep j (σ_seq j) y) (η y) =
              ∫ y in Metric.ball (0 : Space3) R, inner ℝ (z_rep j (σ_seq j) y) (η y) := by
            rw [← integral_indicator measurableSet_ball]
            exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
              by_cases hy : y ∈ Metric.ball (0 : Space3) R
              · simp [Set.indicator, hy]
              · simp [Set.indicator, hy, image_eq_zero_of_notMem_tsupport (fun h => hy (hη_sub h))])
          have h2 : ∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)) (η y) =
              ∫ y in Metric.ball (0 : Space3) R, inner ℝ (z_σ y) (η y) := by
            rw [← integral_indicator measurableSet_ball]
            exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
              by_cases hy : y ∈ Metric.ball (0 : Space3) R
              · simp [Set.indicator, hy, hzσ_eq y]
              · simp [Set.indicator, hy, image_eq_zero_of_notMem_tsupport (fun h => hy (hη_sub h))])
          rw [h1, h2, ← integral_sub (memLp_integrable_inner hu_mem hη_mem) (memLp_integrable_inner hzσ_mem hη_mem), L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(hu_mem.sub hzσ_mem).coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2
          dsimp only [dLp, ηLp]; rw [hy1, hy2, Pi.sub_apply, inner_sub_left]
        have hdn : ‖dLp‖ = Real.sqrt (∫ y in Metric.ball (0 : Space3) R, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) := by
          have hsq : ‖dLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [(hu_mem.sub hzσ_mem).coeFn_toLp, ae_restrict_of_ae hae_w0] with y h1 h2
            dsimp only [dLp]; rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        rw [hpeq]; calc |inner ℝ dLp ηLp| ≤ ‖dLp‖ * ‖ηLp‖ := abs_real_inner_le_norm _ _
          _ < δ := by rwa [hdn]
      exact tendsto_nhds_unique hpair_zσ hpair_to_lim
  -- (C) Apply `strong_L2_local_G_conv_and_riesz_weak` on `(σ_j, S_j) → (σ, S)` and build `p_lim` via `exists_joint_rieszPressure_L2`!
  have hz_ball1 : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ ρ : ℝ, 1 ≤ ρ →
      ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep j s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * d) := fun j s hs ρ hρ =>
    hz_rep_ball j s hs ρ (le_trans (le_trans (Real.sqrt_le_sqrt (le_trans hs.2 (hdom_j j).2.2)) (by rw [Real.sqrt_one])) hρ) (by linarith)
  have hG_conv := strong_L2_local_G_conv_and_riesz_weak c ns θ cfg ha1 ha2 i0 hM hC_G hC_D
    hr_pos hr_le1 hr_tend hdom_j (fun j => Set.right_mem_Icc.mpr (hdom_j j).2.1.le)
    hσ_tend hS_tend hS_tend hσS hz_rep_mem hz_ball1 hz_st_lim hz_strong_lim hG_sc_mem hG_sc_int hD_sc_int
  have hG_lim_σS : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => linearDriftTensor c z tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) := fun i k => by
    have h1 := (hG_conv.2.1 i k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hσ0 hS1) le_rfl) le_rfl)
    refine MemLp.ae_eq ?_ h1
    have hae_s : ∀ᵐ tx ∂((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)), tx.1 ∈ Set.Ioo σ S :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae_s] with tx htx; simp [htx]
  rcases exists_joint_rieszPressure_L2 ns hσS (linearDriftTensor c z) hG_lim_σS with ⟨p_lim, hp_lim_mem, hp_lim_ae, _⟩
  -- (D) Full distributional PDE for `(z, linearDriftTensor c z, p_lim)` for ALL `η ∈ C_c^∞((σ, S) × ℝ³)`!
  have hdist_full : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
      ∫ s in Set.Ioo σ S, ∫ y : Space3,
        (-inner ℝ (z s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z s y i k * partialDerivScalar k (fun x => η (s, x) i) y
          - p_lim s y * divVec (fun x => η (s, x)) y) = 0 := by
    intro η hη_sm hη_supp hη_sub
    rcases exists_time_margin_Ioo hσS hη_supp hη_sub with ⟨δ1, δ2, hσδ1, hδ2S, hη_sub_Icc⟩
    rcases hη_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × Space3) with ⟨R0, hR0⟩
    let R : ℝ := max R0 2 + 1
    have hR_ge2 : 2 ≤ R := by dsimp [R]; linarith [le_max_right R0 2]
    have hR_pos : 0 < R := by linarith
    have hη_ball : ∀ s : ℝ, ∀ y : Space3, y ∉ Metric.ball (0 : Space3) R → (s, y) ∉ tsupport η := fun s y hy hm => by
      have hb := hR0 hm; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
      have hy_ge : R ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy
      dsimp [R] at hy_ge; linarith [le_max_right ‖s‖ ‖y‖, le_max_left R0 2]
    -- Show each of the 5 terms in `hdist_sc j η` converges to the corresponding limiting term (or `0` for `B_sc` and `p_B`)!
    -- For large `j`, `σ_seq j < δ1` and `δ2 < S_seq j`, so `tsupport η ⊆ Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ`!
    have hev_dom : ∀ᶠ j in Filter.atTop, σ_seq j < δ1 ∧ δ2 < S_seq j :=
      (hσ_tend.eventually (gt_mem_nhds hσδ1)).and (hS_tend.eventually (lt_mem_nhds hδ2S))
    -- Wait: define the test derivatives as `MemLp 2` functions on `(0, 1) × ℝ³`!
    let ψ_tdlap : ℝ × Space3 → Space3 := fun tx => timeDerivVec η tx.1 tx.2 + laplacianVec (fun x => η (tx.1, x)) tx.2
    let ψ_pd : Fin 3 → Fin 3 → ℝ × Space3 → ℝ := fun i k tx => partialDerivScalar k (fun x => η (tx.1, x) i) tx.2
    let ψ_div : ℝ × Space3 → ℝ := fun tx => divVec (fun x => η (tx.1, x)) tx.2
    have hψ_pd_cont : ∀ i k : Fin 3, Continuous (ψ_pd i k) := fun i k => by
      -- `partialDerivScalar k (fun x => η (tx.1, x) i) tx.2 = fderiv ℝ (fun tx => η tx i) tx (0, basis3 k)`!
      have h1 : ψ_pd i k = fun tx => fderiv ℝ (fun p : ℝ × Space3 => η p i) tx (0, basis3 k) := by
        ext ⟨s, y⟩; dsimp [ψ_pd, partialDerivScalar]
        have hd1 : DifferentiableAt ℝ (fun p : ℝ × Space3 => η p i) (s, y) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη_sm).differentiable (by simp) (s, y)
        have hd2 : HasFDerivAt (fun x : Space3 => (s, x)) (ContinuousLinearMap.inr ℝ ℝ Space3) y :=
          (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
        have hcomp := (hd1.hasFDerivAt.comp y hd2).fderiv
        change fderiv ℝ ((fun p : ℝ × Space3 => η p i) ∘ fun x => (s, x)) y (basis3 k) = _
        rw [hcomp]; rfl
      rw [h1]
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).continuous.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη_sm).continuous_fderiv (by simp))
    have hψ_div_cont : Continuous ψ_div := continuous_finsetSum _ fun i _ => hψ_pd_cont i i
    have hψ_tdlap_cont : Continuous ψ_tdlap := by
      have htd_eq : (fun tx : ℝ × Space3 => timeDerivVec η tx.1 tx.2) = fun tx => fderiv ℝ η tx (1, 0) := by
        funext ⟨s, y⟩; unfold timeDerivVec
        have hd1 : DifferentiableAt ℝ η (s, y) := hη_sm.differentiable (by simp) (s, y)
        have hd2 : HasDerivAt (fun t : ℝ => (t, y)) (1, (0 : Space3)) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
        change deriv (η ∘ fun t : ℝ => (t, y)) s = _
        exact (hd1.hasFDerivAt.comp_hasDerivAt s hd2).deriv
      have htd_c : Continuous (fun tx : ℝ × Space3 => timeDerivVec η tx.1 tx.2) := by
        rw [htd_eq]; exact (ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).continuous.comp (hη_sm.continuous_fderiv (by simp))
      have hlap_c : Continuous (fun tx : ℝ × Space3 => laplacianVec (fun x => η (tx.1, x)) tx.2) := by
        have hcomp : ∀ i : Fin 3, Continuous (fun tx : ℝ × Space3 => laplacianVec (fun x => η (tx.1, x)) tx.2 i) := fun i => by
          change Continuous (fun tx : ℝ × Space3 => ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun x => η (tx.1, x) i)) tx.2)
          refine continuous_finsetSum _ fun k _ => ?_
          have h1 : (fun tx : ℝ × Space3 => partialDerivScalar k (partialDerivScalar k (fun x => η (tx.1, x) i)) tx.2) =
              fun tx => fderiv ℝ (fun p : ℝ × Space3 => fderiv ℝ (fun q => η q i) p (0, basis3 k)) tx (0, basis3 k) := by
            funext ⟨s, y⟩
            have hinner : partialDerivScalar k (fun x => η (s, x) i) =
                (fun p : ℝ × Space3 => fderiv ℝ (fun q => η q i) p (0, basis3 k)) ∘ (fun x : Space3 => (s, x)) := by
              funext x; unfold partialDerivScalar
              have hd1 : DifferentiableAt ℝ (fun q : ℝ × Space3 => η q i) (s, x) :=
                ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη_sm).differentiable (by simp) (s, x)
              have hd2 : HasFDerivAt (fun x' : Space3 => (s, x')) (ContinuousLinearMap.inr ℝ ℝ Space3) x :=
                (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
              change fderiv ℝ ((fun q => η q i) ∘ fun x' => (s, x')) x (basis3 k) = _
              rw [(hd1.hasFDerivAt.comp x hd2).fderiv]; rfl
            change fderiv ℝ (partialDerivScalar k (fun x => η (s, x) i)) y (basis3 k) = _
            rw [hinner]
            have hsm1 : ContDiff ℝ ∞ (fun p : ℝ × Space3 => fderiv ℝ (fun q => η q i) p (0, basis3 k)) :=
              (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).contDiff.comp
                (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη_sm).fderiv_right (by simp))
            have hd1 : DifferentiableAt ℝ (fun p : ℝ × Space3 => fderiv ℝ (fun q => η q i) p (0, basis3 k)) (s, y) :=
              hsm1.differentiable (by simp) (s, y)
            have hd2 : HasFDerivAt (fun x' : Space3 => (s, x')) (ContinuousLinearMap.inr ℝ ℝ Space3) y :=
              (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
            rw [(hd1.hasFDerivAt.comp y hd2).fderiv]; rfl
          rw [h1]
          have hsm1 : ContDiff ℝ ∞ (fun p : ℝ × Space3 => fderiv ℝ (fun q => η q i) p (0, basis3 k)) :=
            (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).contDiff.comp
              (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη_sm).fderiv_right (by simp))
          exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).continuous.comp (hsm1.continuous_fderiv (by simp))
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi hcomp)
      exact htd_c.add hlap_c
    have hψ_vanish : ∀ tx : ℝ × Space3, tx ∉ tsupport η →
        ψ_tdlap tx = 0 ∧ (∀ i k, ψ_pd i k tx = 0) ∧ ψ_div tx = 0 := fun ⟨s, y⟩ hnot => by
      have hnb := (isClosed_tsupport η).isOpen_compl.mem_nhds hnot
      have htd0 : timeDerivVec η s y = 0 := by
        have hev : (fun t' : ℝ => η (t', y)) =ᶠ[𝓝 s] (fun _ => (0 : Space3)) := by
          filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hnb] with t' ht'
          exact image_eq_zero_of_notMem_tsupport ht'
        unfold timeDerivVec; rw [hev.deriv_eq]; simp
      have hpd0 : ∀ i k : Fin 3, ψ_pd i k (s, y) = 0 := fun i k => by
        have hev : (fun x : Space3 => η (s, x) i) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnb] with x hx
          have h0 : η (s, x) = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [h0]; rfl
        dsimp [ψ_pd, partialDerivScalar]; rw [hev.fderiv_eq]; simp
      have hlap0 : laplacianVec (fun x => η (s, x)) y = 0 := by
        ext i; unfold laplacianVec laplacianScalar
        change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun x => η (s, x) i)) y = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hev2 : partialDerivScalar k (fun x => η (s, x) i) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnb] with x hx
          have hevx : (fun z : Space3 => η (s, z) i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ((isClosed_tsupport η).isOpen_compl.mem_nhds hx)] with z hz
            have h0 : η (s, z) = 0 := image_eq_zero_of_notMem_tsupport hz
            rw [h0]; rfl
          unfold partialDerivScalar; rw [hevx.fderiv_eq]; simp
        change fderiv ℝ (partialDerivScalar k (fun x => η (s, x) i)) y (basis3 k) = 0
        rw [hev2.fderiv_eq]; simp
      have hdiv0 : ψ_div (s, y) = 0 := by dsimp [ψ_div]; unfold divVec; exact Finset.sum_eq_zero fun i _ => hpd0 i i
      exact ⟨by dsimp [ψ_tdlap]; rw [htd0, hlap0, add_zero], hpd0, hdiv0⟩
    have hψ_div_supp : HasCompactSupport ψ_div :=
      HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun tx htx => by
        by_contra hnot; exact htx (hψ_vanish tx hnot).2.2
    have hψ_tdlap_supp : HasCompactSupport ψ_tdlap :=
      HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun tx htx => by
        by_contra hnot; exact htx (hψ_vanish tx hnot).1
    have hψ_pd_supp : ∀ i k : Fin 3, HasCompactSupport (ψ_pd i k) := fun i k =>
      HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun tx htx => by
        by_contra hnot; exact htx ((hψ_vanish tx hnot).2.1 i k)
    -- Pass to the limit on `(0, 1) × ℝ³`!
    -- Term 1: `∫_0^1 ∫_{B_R} -⟨1_{[σ_j, S_j]} z_j, ψ_tdlap⟩ → ∫_σ^S ∫ -⟨z, ψ_tdlap⟩`
    let μ01R := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))
    have hμ01R_le : μ01R ≤ (volume : Measure (ℝ × Space3)) := by
      dsimp [μ01R]; rw [Measure.volume_eq_prod]; exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    have ht1 : Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        inner ℝ (if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) (ψ_tdlap (s, y)))
        Filter.atTop (nhds (∫ s in Set.Ioo σ S, ∫ y : Space3, inner ℝ (z s y) (ψ_tdlap (s, y)))) := by
      have hψ_m : MemLp ψ_tdlap 2 μ01R :=
        (hψ_tdlap_cont.memLp_of_hasCompactSupport hψ_tdlap_supp).mono_measure hμ01R_le
      have hz_lim_01 : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) 2 μ01R := by
        have hsub := Set.Ioo_subset_Ioo hσ0 hS1
        have hae : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) =ᵐ[μ01R]
            Set.indicator (Set.Ioo σ S ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_ne_pair_Ioo_main σ S)] with tx ⟨h1, h2⟩
          by_cases hs : tx.1 ∈ Set.Ioo σ S
          · simp [Set.indicator, hs, Set.Ioo_subset_Icc_self hs]
          · have hnot : tx.1 ∉ Set.Icc σ S := fun hc => hs ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
            simp [Set.indicator, hs, hnot]
        refine MemLp.ae_eq hae.symm ?_
        rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ01R.restrict (Set.Ioo σ S ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
          dsimp [μ01R]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact hz_st_lim R hR_pos
      have hz_j_01 : ∀ j, MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) 2 μ01R := fun j => by
        have hsub := Set.Ioo_subset_Ioo (hdom_j j).1.le (hdom_j j).2.2
        have hae : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) =ᵐ[μ01R]
            Set.indicator (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_ne_pair_Ioo_main (σ_seq j) (S_seq j))] with tx ⟨h1, h2⟩
          by_cases hs : tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j)
          · simp [Set.indicator, hs, Set.Ioo_subset_Icc_self hs]
          · have hnot : tx.1 ∉ Set.Icc (σ_seq j) (S_seq j) := fun hc => hs ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
            simp [Set.indicator, hs, hnot]
        refine MemLp.ae_eq hae.symm ?_
        rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : μ01R.restrict (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
          dsimp [μ01R]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hconv1 := tendsto_integral_strong_inner_weak (μ := μ01R) (B := ‖hψ_m.toLp ψ_tdlap‖) (norm_nonneg _)
        hz_j_01 hz_lim_01 (fun _ => hψ_m) hψ_m
        (by refine (hz_strong_lim R hR_pos).congr fun j => ?_
            have hI : Integrable (fun tx : ℝ × Space3 =>
                ‖(if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) -
                 (if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0)‖ ^ 2) μ01R :=
              (memLp_two_iff_integrable_sq_norm ((hz_j_01 j).sub hz_lim_01).aestronglyMeasurable).mp ((hz_j_01 j).sub hz_lim_01)
            exact (integral_prod _ hI).symm)
        (fun _ => by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact le_of_eq (integral_congr_ae (hψ_m.coeFn_toLp.symm.mono fun tx htx => by
            dsimp only; rw [htx, real_inner_self_eq_norm_sq])))
        tendsto_const_nhds
      have hlhs_eq : ∀ j, ∫ tx : ℝ × Space3, inner ℝ (ψ_tdlap tx) (if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) ∂μ01R =
          ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R, inner ℝ (if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) (ψ_tdlap (s, y)) := fun j => by
        rw [integral_prod _ (memLp_integrable_inner hψ_m (hz_j_01 j))]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => integral_congr_ae (Filter.Eventually.of_forall fun y => real_inner_comm _ _)
      have hrhs_eq : ∫ tx : ℝ × Space3, inner ℝ (ψ_tdlap tx) (if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) ∂μ01R =
          ∫ s in Set.Ioo σ S, ∫ y : Space3, inner ℝ (z s y) (ψ_tdlap (s, y)) := by
        rw [integral_prod _ (memLp_integrable_inner hψ_m hz_lim_01)]
        have h1 : ∀ s : ℝ, ∫ y in Metric.ball (0 : Space3) R, inner ℝ (ψ_tdlap (s, y)) (if s ∈ Set.Icc σ S then z s y else 0) =
            Set.indicator (Set.Ioo σ S) (fun s => ∫ y : Space3, inner ℝ (z s y) (ψ_tdlap (s, y))) s := fun s => by
          by_cases hs : s ∈ Set.Ioo σ S
          · simp only [Set.indicator, hs, Set.Ioo_subset_Icc_self hs, ↓reduceIte]
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ Metric.ball (0 : Space3) R
            · simp [Set.indicator, hy, real_inner_comm]
            · simp only [Set.indicator, hy, ↓reduceIte, (hψ_vanish (s, y) (hη_ball s y hy)).1, inner_zero_right]
          · simp only [Set.indicator, hs, ↓reduceIte]
            refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
            have hnot : (s, y) ∉ tsupport η := fun hm => hs (hη_sub hm).1
            dsimp only; rw [(hψ_vanish (s, y) hnot).1, inner_zero_left]; rfl
        simp_rw [h1]
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hσ0 hS1)]
      rw [hrhs_eq] at hconv1
      exact hconv1.congr hlhs_eq
    -- Term 2: `G_sc : ∇η → linearDriftTensor c z : ∇η` (via `hG_conv.2.2.1` + `tendsto_integral_strong_mul_weak`)!
    have ht2 : ∀ i k : Fin 3, Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then
          outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
          outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
          (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
        else 0) * ψ_pd i k (s, y))
        Filter.atTop (nhds (∫ s in Set.Ioo σ S, ∫ y : Space3, linearDriftTensor c z s y i k * ψ_pd i k (s, y))) := by
      intro i k
      have hψ_m : MemLp (ψ_pd i k) 2 μ01R :=
        ((hψ_pd_cont i k).memLp_of_hasCompactSupport (hψ_pd_supp i k)).mono_measure hμ01R_le
      have hGj_R : ∀ j, MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j) then
          outerProd (z_rep j tx.1 tx.2) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) i k +
          outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) (z_rep j tx.1 tx.2) i k +
          (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) i k
        else 0) 2 μ01R := fun j => (hG_conv.1 j i k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hGL_R : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ S then linearDriftTensor c z tx.1 tx.2 i k else 0) 2 μ01R :=
        (hG_conv.2.1 i k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hconv2 := tendsto_integral_strong_mul_weak (μ := μ01R) (B := ‖hψ_m.toLp (ψ_pd i k)‖) (norm_nonneg _)
        hGj_R hGL_R (fun _ => hψ_m) hψ_m
        (by refine (hG_conv.2.2.1 R hR_pos i k).congr fun j => ?_
            have hI : Integrable (fun tx : ℝ × Space3 =>
                ((if tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j) then
                  outerProd (z_rep j tx.1 tx.2) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) i k +
                  outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) (z_rep j tx.1 tx.2) i k +
                  (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) i k
                else 0) - (if tx.1 ∈ Set.Ioo σ S then linearDriftTensor c z tx.1 tx.2 i k else 0)) ^ 2) μ01R :=
              (memLp_two_iff_integrable_sq ((hGj_R j).sub hGL_R).aestronglyMeasurable).mp ((hGj_R j).sub hGL_R)
            exact (integral_prod _ hI).symm)
        (fun _ => by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact le_of_eq (integral_congr_ae (hψ_m.coeFn_toLp.symm.mono fun tx htx => by
            dsimp only; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])))
        tendsto_const_nhds
      have hlhs_eq : ∀ j, ∫ tx : ℝ × Space3, (if tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j) then
          outerProd (z_rep j tx.1 tx.2) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) i k +
          outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) (z_rep j tx.1 tx.2) i k +
          (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) i k
        else 0) * ψ_pd i k tx ∂μ01R =
          ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R, (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then
            outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
            outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
            (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
          else 0) * ψ_pd i k (s, y) := fun j => by
        have hI : Integrable (fun tx : ℝ × Space3 => (if tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j) then
            outerProd (z_rep j tx.1 tx.2) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) i k +
            outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) (z_rep j tx.1 tx.2) i k +
            (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) i k
          else 0) * ψ_pd i k tx) μ01R := (hGj_R j).integrable_mul hψ_m
        exact integral_prod _ hI
      have hrhs_eq : ∫ tx : ℝ × Space3, (if tx.1 ∈ Set.Ioo σ S then linearDriftTensor c z tx.1 tx.2 i k else 0) * ψ_pd i k tx ∂μ01R =
          ∫ s in Set.Ioo σ S, ∫ y : Space3, linearDriftTensor c z s y i k * ψ_pd i k (s, y) := by
        have hI : Integrable (fun tx : ℝ × Space3 => (if tx.1 ∈ Set.Ioo σ S then linearDriftTensor c z tx.1 tx.2 i k else 0) * ψ_pd i k tx) μ01R :=
          hGL_R.integrable_mul hψ_m
        rw [integral_prod _ hI]
        have h1 : ∀ s : ℝ, ∫ y in Metric.ball (0 : Space3) R, (if s ∈ Set.Ioo σ S then linearDriftTensor c z s y i k else 0) * ψ_pd i k (s, y) =
            Set.indicator (Set.Ioo σ S) (fun s => ∫ y : Space3, linearDriftTensor c z s y i k * ψ_pd i k (s, y)) s := fun s => by
          by_cases hs : s ∈ Set.Ioo σ S
          · simp only [Set.indicator, hs, ↓reduceIte]
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ Metric.ball (0 : Space3) R
            · simp [Set.indicator, hy]
            · simp [Set.indicator, hy, (hψ_vanish (s, y) (hη_ball s y hy)).2.1 i k]
          · simp only [Set.indicator, hs, ↓reduceIte, zero_mul, integral_zero]
        simp_rw [h1]
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hσ0 hS1)]
      rw [hrhs_eq] at hconv2
      exact hconv2.congr hlhs_eq
    -- Term 3: `p_G * div η → p_lim * div η` (via `hG_conv.2.2.2` with `φ = ψ_div`)!
    have ht3 : Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3,
        ns.rieszPressure (fun y i k => if s ∈ Set.Ioo (σ_seq j) (S_seq j) then
          outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
          outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
          (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
        else 0) y * ψ_div (s, y))
        Filter.atTop (nhds (∫ s in Set.Ioo σ S, ∫ y : Space3, p_lim s y * ψ_div (s, y))) := by
      have hμ01_le : (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3) ≤ (volume : Measure (ℝ × Space3)) := by
        rw [Measure.volume_eq_prod]; exact Measure.prod_mono Measure.restrict_le_self le_rfl
      have hψ_01 : MemLp ψ_div 2 ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) :=
        (hψ_div_cont.memLp_of_hasCompactSupport hψ_div_supp).mono_measure hμ01_le
      have hraw := hG_conv.2.2.2 ψ_div hψ_01
      have hrhs_eq : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3,
            ns.rieszPressure (fun y i k => if s ∈ Set.Ioo σ S then linearDriftTensor c z s y i k else 0) y * ψ_div (s, y) =
          ∫ s in Set.Ioo σ S, ∫ y : Space3, p_lim s y * ψ_div (s, y) := by
        have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
            ∫ y : Space3, ns.rieszPressure (fun y i k => if s ∈ Set.Ioo σ S then linearDriftTensor c z s y i k else 0) y * ψ_div (s, y) =
            Set.indicator (Set.Ioo σ S) (fun s => ∫ y : Space3, ns.rieszPressure (linearDriftTensor c z s) y * ψ_div (s, y)) s := fun s _ => by
          by_cases hs : s ∈ Set.Ioo σ S
          · simp only [Set.indicator, hs, ↓reduceIte]
          · simp only [Set.indicator, hs, ↓reduceIte]
            exact integral_eq_zero_of_ae ((rieszPressure_zero_ae ns).mono fun y hy => by dsimp only; rw [hy, zero_mul]; rfl)
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hσ0 hS1)]
        refine integral_congr_ae (hp_lim_ae.mono fun s hs => ?_)
        exact integral_congr_ae (hs.symm.mono fun y hy => by dsimp only; rw [hy])
      rwa [hrhs_eq] at hraw
    -- Term 4 & 5: `B_sc : ∇η → 0` and `p_B * div η → 0` (both `O(r_j^{2a})`)!
    rcases hψ_div_supp.isCompact.exists_bound_of_continuousOn hψ_div_cont.continuousOn with ⟨Mdiv0, hMdiv0⟩
    let Mdiv : ℝ := max Mdiv0 0
    have hMdiv_bd : ∀ tx : ℝ × Space3, |ψ_div tx| ≤ Mdiv := fun tx => by
      by_cases htx : tx ∈ tsupport ψ_div
      · exact le_trans (by simpa [Real.norm_eq_abs] using hMdiv0 tx htx) (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport htx, abs_zero]; exact le_max_right _ _
    have hMpd_ex : ∀ i k : Fin 3, ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ tx : ℝ × Space3, |ψ_pd i k tx| ≤ M0 := fun i k => by
      rcases (hψ_pd_supp i k).isCompact.exists_bound_of_continuousOn (hψ_pd_cont i k).continuousOn with ⟨M0, hM0⟩
      refine ⟨max M0 0, le_max_right _ _, fun tx => ?_⟩
      by_cases htx : tx ∈ tsupport (ψ_pd i k)
      · exact le_trans (by simpa [Real.norm_eq_abs] using hM0 tx htx) (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport htx, abs_zero]; exact le_max_right _ _
    choose Mpd hMpd_nn hMpd_bd using hMpd_ex
    rcases rescaled_L10_3_and_B_pressure_bounds ns ker ha_23 ha2 hR_ge2 hM with ⟨C_nl, C_far, hC_nl, hC_far, hL10_bd⟩
    let volR : ℝ := (volume (Metric.ball (0 : Space3) R)).toReal
    have hvolR_nn : 0 ≤ volR := ENNReal.toReal_nonneg
    have hr2a_tend : Filter.Tendsto (fun j => (r j) ^ (2 * a)) Filter.atTop (nhds 0) := by
      have h1 := ((Real.continuous_rpow_const (by linarith [c.lam_bounds.1] : 0 ≤ 2 * a)).tendsto 0).comp hr_tend
      rwa [Real.zero_rpow (by linarith [c.lam_bounds.1])] at h1
    have hsum_zero : ∀ᶠ j in Filter.atTop,
        |-(∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
            inner ℝ (if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) (ψ_tdlap (s, y)))
          - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
              (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then
                outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
                outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
                (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
              else 0) * ψ_pd i k (s, y))
          - (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3,
              ns.rieszPressure (fun y i k => if s ∈ Set.Ioo (σ_seq j) (S_seq j) then
                outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
                outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
                (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
              else 0) y * ψ_div (s, y))| ≤
        ((∑ i : Fin 3, ∑ k : Fin 3, Mpd i k) * M ^ 2 * (R + 1) ^ (2 * d) +
          Mdiv * volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * C_nl) ^ ((3 : ℝ) / 5) +
          Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3))) * (r j) ^ (2 * a) := by
      filter_upwards [hev_dom] with j ⟨hj1, hj2⟩
      have hη_sub_j : tsupport η ⊆ Set.Ioo (σ_seq j) (S_seq j) ×ˢ (Set.univ : Set Space3) :=
        Set.Subset.trans hη_sub_Icc (Set.prod_mono (fun s hs => ⟨lt_of_lt_of_le hj1 hs.1, lt_of_le_of_lt hs.2 hj2⟩) le_rfl)
      have hdist_j := hdist_sc j η hη_sm hη_supp hη_sub_j
      have hhr_pos : 0 < h j / r j := div_pos (hparams j).2.2.2.1 (hr_pos j)
      have hhr_le1 : h j / r j ≤ 1 := by
        rw [div_le_one (hr_pos j)]
        exact le_trans (hparams j).2.2.2.2 (le_trans (Real.sqrt_le_sqrt (hparams j).2.1.le) (hr_ge j))
      have hz_sl_j : ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), MemLp (z_rep j s) 2 volume := fun s hs =>
        MemLp.ae_eq (hz_rep_ae j s hs).symm (Lp.memLp _)
      have ⟨⟨hGN_j, hGN_bd_j⟩, _, hBin_j, hBout_j, hspl_j⟩ :=
        hL10_bd (hdom_j j).1.le (hdom_j j).2.1 (hdom_j j).2.2 (hr_pos j) (hr_le1 j) hhr_pos hhr_le1
          (hz_rep_mem j) hz_sl_j (hgrad_seq_mem j) (hgrad_seq_weak j) (hz_ball1 j) (hgrad_seq_ball j)
      let G_j : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
        outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
        outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
        (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
      let B_j : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
        (r j) ^ (2 * a) * outerProd (z_rep j s y) (mollify ker (h j / r j) (z_rep j s) y) i k
      rcases exists_joint_rieszPressure_L2 ns (hdom_j j).2.1 G_j (hG_sc_mem j) with ⟨pG_j, hpG_j_mem, hpG_j_ae, _⟩
      let pB_j : ℝ → Space3 → ℝ := fun s y => p_sc j s y - pG_j s y
      have hpB_j_mem : MemLp (fun tx : ℝ × Space3 => pB_j tx.1 tx.2) 2
          ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)) := (hp_sc_mem j).sub hpG_j_mem
      have hpB_j_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))), pB_j s =ᵐ[volume] ns.rieszPressure (B_j s) := by
        filter_upwards [hp_sc_riesz j, hpG_j_ae] with s h1 h2
        filter_upwards [h1, h2] with y hy1 hy2; dsimp [pB_j]; rw [hy1, hy2]; ring
      let μj := (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)
      have hμj_le : μj ≤ (volume : Measure (ℝ × Space3)) := by
        dsimp [μj]; rw [Measure.volume_eq_prod]; exact Measure.prod_mono Measure.restrict_le_self le_rfl
      have hψtd_j : MemLp ψ_tdlap 2 μj := (hψ_tdlap_cont.memLp_of_hasCompactSupport hψ_tdlap_supp).mono_measure hμj_le
      have hψpd_j : ∀ i k, MemLp (ψ_pd i k) 2 μj := fun i k => ((hψ_pd_cont i k).memLp_of_hasCompactSupport (hψ_pd_supp i k)).mono_measure hμj_le
      have hψdiv_j : MemLp ψ_div 2 μj := (hψ_div_cont.memLp_of_hasCompactSupport hψ_div_supp).mono_measure hμj_le
      have hI_z_pos : Integrable (fun tx : ℝ × Space3 => inner ℝ (z_rep j tx.1 tx.2) (ψ_tdlap tx)) μj :=
        memLp_integrable_inner (hz_rep_mem j) hψtd_j
      have hI_z : Integrable (fun tx : ℝ × Space3 => -inner ℝ (z_rep j tx.1 tx.2) (ψ_tdlap tx)) μj := hI_z_pos.neg
      have hI_G : ∀ i k, Integrable (fun tx : ℝ × Space3 => G_j tx.1 tx.2 i k * ψ_pd i k tx) μj := fun i k =>
        (hG_sc_mem j i k).integrable_mul (hψpd_j i k)
      have hI_pG : Integrable (fun tx : ℝ × Space3 => pG_j tx.1 tx.2 * ψ_div tx) μj := hpG_j_mem.integrable_mul hψdiv_j
      have hI_pB : Integrable (fun tx : ℝ × Space3 => pB_j tx.1 tx.2 * ψ_div tx) μj := hpB_j_mem.integrable_mul hψdiv_j
      have hI_B : ∀ i k, Integrable (fun tx : ℝ × Space3 => B_j tx.1 tx.2 i k * ψ_pd i k tx) μj := by
        intro i k
        have hK_c : Continuous (fun u : Space3 => (h j / r j) ^ (-(3 : ℝ)) * ker.j ((h j / r j)⁻¹ • u)) :=
          continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul (h j / r j)⁻¹))
        let e : (ℝ × Space3) × Space3 ≃ᵐ (ℝ × Space3) × Space3 :=
          { toFun := fun p => ((p.1.1, p.2), p.1.2)
            invFun := fun p => ((p.1.1, p.2), p.1.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            measurable_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable
            measurable_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable }
        have hmp : MeasurePreserving e (μj.prod volume) (μj.prod volume) := by
          dsimp [μj, e]
          have h1 := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))) (volume : Measure Space3) (volume : Measure Space3)
          have h2 := Measure.measurePreserving_swap (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
          exact (h1.symm.comp ((MeasurePreserving.id _).prod h2)).comp h1
        have hqmp : QuasiMeasurePreserving (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) (μj.prod volume) μj := by
          have hm_p : Measurable (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) :=
            (continuous_fst.comp continuous_fst).measurable.prodMk continuous_snd.measurable
          refine ⟨hm_p, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
          rw [Measure.map_apply hm_p hE]
          have hpre : (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) ⁻¹' E = e ⁻¹' (E ×ˢ Set.univ) := by ext; simp [e]
          rw [hpre, hmp.measure_preimage (hE.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, hE0, zero_mul]
        have hm_moll : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker (h j / r j) (z_rep j tx.1) tx.2) μj :=
          ((hK_c.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable.smul
            ((hz_rep_mem j).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)).integral_prod_right'
        have hm_moll_mem : MemLp (fun tx : ℝ × Space3 => mollify ker (h j / r j) (z_rep j tx.1) tx.2) 2 μj := by
          refine (memLp_two_iff_integrable_sq_norm hm_moll).mpr ?_
          have hsq_z := (memLp_two_iff_integrable_sq_norm (hz_rep_mem j).aestronglyMeasurable).mp (hz_rep_mem j)
          refine (integrable_prod_iff (hm_moll.norm.pow 2)).mpr ⟨?_, ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hms := (integral_mollify_sq_le ker hhr_pos (hz_sl_j s (Set.Ioo_subset_Icc_self hs))).1
            exact (memLp_two_iff_integrable_sq_norm hms.aestronglyMeasurable).mp hms
          · refine hsq_z.integral_prod_left.mono' (hm_moll.norm.pow 2).norm.integral_prod_right' ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            have hpt : ∫ y : Space3, ‖((fun x : ℝ × Space3 => ‖mollify ker (h j / r j) (z_rep j x.1) x.2‖) ^ 2) (s, y)‖ =
                ∫ y : Space3, ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2 :=
              integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; exact Real.norm_of_nonneg (sq_nonneg _))
            rw [hpt]
            exact (integral_mollify_sq_le ker hhr_pos (hz_sl_j s (Set.Ioo_subset_Icc_self hs))).2
        have hzi : MemLp (fun tx : ℝ × Space3 => z_rep j tx.1 tx.2 i) 2 μj :=
          (hz_rep_mem j).norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hz_rep_mem j).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun tx => PiLp.norm_apply_le _ i)
        have hmk : MemLp (fun tx : ℝ × Space3 => mollify ker (h j / r j) (z_rep j tx.1) tx.2 k) 2 μj :=
          hm_moll_mem.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hm_moll_mem.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun tx => PiLp.norm_apply_le _ k)
        have hprod := (hzi.integrable_mul hmk).const_mul ((r j) ^ (2 * a))
        refine (hprod.abs.const_mul (Mpd i k)).mono' (hprod.aestronglyMeasurable.mul (hψ_pd_cont i k).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => ?_)
        change |B_j tx.1 tx.2 i k * ψ_pd i k tx| ≤ Mpd i k * |(r j) ^ (2 * a) * (z_rep j tx.1 tx.2 i * mollify ker (h j / r j) (z_rep j tx.1) tx.2 k)|
        dsimp [B_j, outerProd]; rw [abs_mul, mul_comm (Mpd i k)]
        exact mul_le_mul_of_nonneg_left (hMpd_bd i k tx) (abs_nonneg _)
      -- Relate `hdist_j = 0` to the linear sum + nonlinear terms `B_j` and `pB_j`!
      have hdist_split :
          -(∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
              inner ℝ (if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) (ψ_tdlap (s, y)))
          - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
              (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then G_j s y i k else 0) * ψ_pd i k (s, y))
          - (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3,
              ns.rieszPressure (fun y i k => if s ∈ Set.Ioo (σ_seq j) (S_seq j) then G_j s y i k else 0) y * ψ_div (s, y)) =
          (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, B_j s y i k * ψ_pd i k (s, y)) +
          (∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, pB_j s y * ψ_div (s, y)) := by
        have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (hdom_j j).2.2
        have hEq1 : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
              inner ℝ (if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) (ψ_tdlap (s, y)) =
            ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, inner ℝ (z_rep j s y) (ψ_tdlap (s, y)) := by
          have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
              ∫ y in Metric.ball (0 : Space3) R, inner ℝ (if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) (ψ_tdlap (s, y)) =
              Set.indicator (Set.Ioo (σ_seq j) (S_seq j)) (fun s => ∫ y : Space3, inner ℝ (z_rep j s y) (ψ_tdlap (s, y))) s := fun s _ => by
            by_cases hs : s ∈ Set.Ioo (σ_seq j) (S_seq j)
            · simp only [Set.indicator, hs, Set.Ioo_subset_Icc_self hs, ↓reduceIte]
              rw [← integral_indicator measurableSet_ball]
              refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
              by_cases hy : y ∈ Metric.ball (0 : Space3) R
              · simp [Set.indicator, hy]
              · simp only [Set.indicator, hy, ↓reduceIte, (hψ_vanish (s, y) (hη_ball s y hy)).1, inner_zero_right]
            · simp only [Set.indicator, hs, ↓reduceIte]
              refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
              have hnot : (s, y) ∉ tsupport η := fun hm => hs (hη_sub_j hm).1
              dsimp only; rw [(hψ_vanish (s, y) hnot).1, inner_zero_right]; rfl
          rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub01]
        have hEq2 : ∀ i k : Fin 3, ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
              (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then G_j s y i k else 0) * ψ_pd i k (s, y) =
            ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, G_j s y i k * ψ_pd i k (s, y) := fun i k => by
          have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
              ∫ y in Metric.ball (0 : Space3) R, (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then G_j s y i k else 0) * ψ_pd i k (s, y) =
              Set.indicator (Set.Ioo (σ_seq j) (S_seq j)) (fun s => ∫ y : Space3, G_j s y i k * ψ_pd i k (s, y)) s := fun s _ => by
            by_cases hs : s ∈ Set.Ioo (σ_seq j) (S_seq j)
            · simp only [Set.indicator, hs, ↓reduceIte]
              rw [← integral_indicator measurableSet_ball]
              refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
              by_cases hy : y ∈ Metric.ball (0 : Space3) R
              · simp [Set.indicator, hy]
              · simp [Set.indicator, hy, (hψ_vanish (s, y) (hη_ball s y hy)).2.1 i k]
            · simp only [Set.indicator, hs, ↓reduceIte, zero_mul, integral_zero]
          rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub01]
        have hEq3 : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3,
              ns.rieszPressure (fun y i k => if s ∈ Set.Ioo (σ_seq j) (S_seq j) then G_j s y i k else 0) y * ψ_div (s, y) =
            ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, pG_j s y * ψ_div (s, y) := by
          have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
              ∫ y : Space3, ns.rieszPressure (fun y i k => if s ∈ Set.Ioo (σ_seq j) (S_seq j) then G_j s y i k else 0) y * ψ_div (s, y) =
              Set.indicator (Set.Ioo (σ_seq j) (S_seq j)) (fun s => ∫ y : Space3, ns.rieszPressure (G_j s) y * ψ_div (s, y)) s := fun s _ => by
            by_cases hs : s ∈ Set.Ioo (σ_seq j) (S_seq j)
            · simp only [Set.indicator, hs, ↓reduceIte]
            · simp only [Set.indicator, hs, ↓reduceIte]
              exact integral_eq_zero_of_ae ((rieszPressure_zero_ae ns).mono fun y hy => by dsimp only; rw [hy, zero_mul]; rfl)
          rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub01]
          refine integral_congr_ae (hpG_j_ae.mono fun s hs => ?_)
          exact integral_congr_ae (hs.symm.mono fun y hy => by dsimp only; rw [hy])
        rw [hEq1, hEq3]; simp_rw [hEq2]
        have hI_BG : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3, (B_j tx.1 tx.2 i k + G_j tx.1 tx.2 i k) * ψ_pd i k tx) μj :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
            ((hI_B i k).add (hI_G i k)).congr (Filter.Eventually.of_forall fun tx => by dsimp only [Pi.add_apply]; ring)
        have hI_p : Integrable (fun tx : ℝ × Space3 => p_sc j tx.1 tx.2 * ψ_div tx) μj := (hp_sc_mem j).integrable_mul hψdiv_j
        have hI_zBG : Integrable (fun tx : ℝ × Space3 => -inner ℝ (z_rep j tx.1 tx.2) (ψ_tdlap tx) -
            (∑ i : Fin 3, ∑ k : Fin 3, (B_j tx.1 tx.2 i k + G_j tx.1 tx.2 i k) * ψ_pd i k tx)) μj := hI_z.sub hI_BG
        have hI_all : Integrable (fun tx : ℝ × Space3 => -inner ℝ (z_rep j tx.1 tx.2) (ψ_tdlap tx) -
            (∑ i : Fin 3, ∑ k : Fin 3, (B_j tx.1 tx.2 i k + G_j tx.1 tx.2 i k) * ψ_pd i k tx) - p_sc j tx.1 tx.2 * ψ_div tx) μj := hI_zBG.sub hI_p
        have hdist_eq : ∫ tx : ℝ × Space3, (-inner ℝ (z_rep j tx.1 tx.2) (ψ_tdlap tx) -
            (∑ i : Fin 3, ∑ k : Fin 3, (B_j tx.1 tx.2 i k + G_j tx.1 tx.2 i k) * ψ_pd i k tx) - p_sc j tx.1 tx.2 * ψ_div tx) ∂μj = 0 := by
          rw [integral_prod _ hI_all]; exact hdist_j
        have hsplit_all :
            -(∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, inner ℝ (z_rep j s y) (ψ_tdlap (s, y)))
            - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, B_j s y i k * ψ_pd i k (s, y))
            - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, G_j s y i k * ψ_pd i k (s, y))
            - (∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, pG_j s y * ψ_div (s, y))
            - (∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, pB_j s y * ψ_div (s, y)) = 0 := by
          rw [← hdist_eq, integral_sub hI_zBG hI_p, integral_sub hI_z hI_BG, integral_neg,
            integral_prod _ hI_z_pos]
          have hBG_sp : ∫ tx : ℝ × Space3, (∑ i : Fin 3, ∑ k : Fin 3, (B_j tx.1 tx.2 i k + G_j tx.1 tx.2 i k) * ψ_pd i k tx) ∂μj =
              (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, B_j s y i k * ψ_pd i k (s, y)) +
              (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, G_j s y i k * ψ_pd i k (s, y)) := by
            rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ((hI_B i k).add (hI_G i k)).congr (Filter.Eventually.of_forall fun tx => by dsimp only [Pi.add_apply]; ring)]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum _ fun k _ => ((hI_B i k).add (hI_G i k)).congr (Filter.Eventually.of_forall fun tx => by dsimp only [Pi.add_apply]; ring), ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1 := integral_add (hI_B i k) (hI_G i k)
            rw [integral_prod _ (hI_B i k), integral_prod _ (hI_G i k)] at h1
            rw [← h1]; exact integral_congr_ae (Filter.Eventually.of_forall fun tx => by ring)
          have hp_sp : ∫ tx : ℝ × Space3, p_sc j tx.1 tx.2 * ψ_div tx ∂μj =
              (∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, pG_j s y * ψ_div (s, y)) +
              (∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, pB_j s y * ψ_div (s, y)) := by
            have h1 := integral_add hI_pG hI_pB
            rw [integral_prod _ hI_pG, integral_prod _ hI_pB] at h1
            rw [← h1]; exact integral_congr_ae (Filter.Eventually.of_forall fun tx => by dsimp [pB_j]; ring)
          rw [hBG_sp, hp_sp]; ring
        linarith
      rw [hdist_split]
      -- Bound `|∑∫ B_j * ψ_pd|` and `|∫ pB_j * ψ_div|` by `O(r_j^{2a})`!
      have hB_bd : |∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, B_j s y i k * ψ_pd i k (s, y)| ≤
          (∑ i : Fin 3, ∑ k : Fin 3, Mpd i k) * M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a) := by
        have hterm : ∀ i k : Fin 3, |∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, B_j s y i k * ψ_pd i k (s, y)| ≤
            Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a)) := fun i k => by
          have hslice : ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
              |∫ y : Space3, B_j s y i k * ψ_pd i k (s, y)| ≤ Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a)) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo, (integrable_prod_iff (hI_B i k).aestronglyMeasurable).mp (hI_B i k) |>.1] with s hs hs_i
            have hz_s := hz_sl_j s (Set.Ioo_subset_Icc_self hs)
            have hm_s := (integral_mollify_sq_le ker hhr_pos hz_s).1
            have hdom_y : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) R)
                (fun y => Mpd i k * (r j) ^ (2 * a) * ((1 / 2 : ℝ) * ‖z_rep j s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2)) y) volume :=
              (integrable_indicator_iff measurableSet_ball).mpr
                ((((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn.const_mul _).add
                  (((memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp hm_s).integrableOn.const_mul _) |>.const_mul _)
            have hpt : ∀ y : Space3, |B_j s y i k * ψ_pd i k (s, y)| ≤
                Set.indicator (Metric.ball (0 : Space3) R)
                  (fun y => Mpd i k * (r j) ^ (2 * a) * ((1 / 2 : ℝ) * ‖z_rep j s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2)) y := fun y => by
              by_cases hy : y ∈ Metric.ball (0 : Space3) R
              · simp only [Set.indicator, hy, ↓reduceIte, B_j, outerProd]
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hr_pos j) _)]
                have ha1' : |z_rep j s y i| * |mollify ker (h j / r j) (z_rep j s) y k| ≤
                    (1 / 2 : ℝ) * ‖z_rep j s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2 := by
                  have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_rep j s y) i)
                    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mollify ker (h j / r j) (z_rep j s) y) k)
                    (abs_nonneg _) (norm_nonneg _)
                  nlinarith [sq_nonneg (‖z_rep j s y‖ - ‖mollify ker (h j / r j) (z_rep j s) y‖)]
                have h2 : (r j) ^ (2 * a) * (|z_rep j s y i| * |mollify ker (h j / r j) (z_rep j s) y k|) * |ψ_pd i k (s, y)| ≤
                    (r j) ^ (2 * a) * ((1 / 2 : ℝ) * ‖z_rep j s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2) * Mpd i k :=
                  mul_le_mul (mul_le_mul_of_nonneg_left ha1' (Real.rpow_nonneg (hr_pos j).le _))
                    (hMpd_bd i k (s, y)) (abs_nonneg _)
                    (mul_nonneg (Real.rpow_nonneg (hr_pos j).le _)
                      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))))
                linarith
              · simp only [Set.indicator, hy, ↓reduceIte]
                rw [(hψ_vanish (s, y) (hη_ball s y hy)).2.1 i k, mul_zero, abs_zero]
            have hm_b : ∫ y in Metric.ball (0 : Space3) R, ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2 ≤ M ^ 2 * (R + 1) ^ (2 * d) :=
              le_trans (integral_ball_mollify_sq_le ker hhr_pos hR_pos (0 : Space3) hz_s)
                (le_trans (setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn
                  (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith))))
                  (hz_ball1 j s (Set.Ioo_subset_Icc_self hs) (R + 1) (by linarith)))
            have hz_b : ∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y‖ ^ 2 ≤ M ^ 2 * (R + 1) ^ (2 * d) :=
              le_trans (setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn
                (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith))))
                (hz_ball1 j s (Set.Ioo_subset_Icc_self hs) (R + 1) (by linarith))
            calc _ ≤ ∫ y : Space3, |B_j s y i k * ψ_pd i k (s, y)| := abs_integral_le_integral_abs
              _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R)
                    (fun y => Mpd i k * (r j) ^ (2 * a) * ((1 / 2 : ℝ) * ‖z_rep j s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2)) y :=
                  integral_mono hs_i.abs hdom_y hpt
              _ = Mpd i k * (r j) ^ (2 * a) * ((1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y‖ ^ 2) +
                    (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2)) := by
                  rw [integral_indicator measurableSet_ball, integral_const_mul,
                    integral_add (((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn.const_mul _)
                      (((memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp hm_s).integrableOn.const_mul _),
                    integral_const_mul, integral_const_mul]
              _ ≤ Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a)) := by
                  have h1 : (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y‖ ^ 2) +
                      (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2) ≤
                      M ^ 2 * (R + 1) ^ (2 * d) := by linarith
                  calc Mpd i k * (r j) ^ (2 * a) * ((1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y‖ ^ 2) +
                        (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖mollify ker (h j / r j) (z_rep j s) y‖ ^ 2))
                      ≤ Mpd i k * (r j) ^ (2 * a) * (M ^ 2 * (R + 1) ^ (2 * d)) :=
                        mul_le_mul_of_nonneg_left h1 (mul_nonneg (hMpd_nn i k) (Real.rpow_nonneg (hr_pos j).le _))
                    _ = Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a)) := by ring
          have hconst_le : ∫ _ in Set.Ioo (σ_seq j) (S_seq j), (Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a))) ≤
              Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a)) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (hdom_j j).2.1.le), smul_eq_mul]
            have hlen : S_seq j - σ_seq j ≤ 1 := by linarith [(hdom_j j).1, (hdom_j j).2.2]
            have hnn : 0 ≤ Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a)) :=
              mul_nonneg (hMpd_nn i k) (mul_nonneg (mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (hr_pos j).le _))
            nlinarith
          calc _ ≤ ∫ s in Set.Ioo (σ_seq j) (S_seq j), |∫ y : Space3, B_j s y i k * ψ_pd i k (s, y)| := abs_integral_le_integral_abs
            _ ≤ ∫ _ in Set.Ioo (σ_seq j) (S_seq j), (Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a))) :=
                integral_mono_ae (hI_B i k).integral_prod_left.abs (integrableOn_const_lt_top _ measure_Ioo_lt_top) hslice
            _ ≤ _ := hconst_le
        calc _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, |∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, B_j s y i k * ψ_pd i k (s, y)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, Mpd i k * (M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm i k
          _ = (∑ i : Fin 3, ∑ k : Fin 3, Mpd i k) * M ^ 2 * (R + 1) ^ (2 * d) * (r j) ^ (2 * a) := by
              simp_rw [← Finset.sum_mul]; ring
      have hpB_bd : |∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, pB_j s y * ψ_div (s, y)| ≤
          (Mdiv * volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * C_nl) ^ ((3 : ℝ) / 5) +
           Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3))) * (r j) ^ (2 * a) := by
        let B_in : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q => if y ∈ Metric.ball (0 : Space3) (2 * R) then B_j s y p q else 0
        let B_out : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q => if y ∈ Metric.ball (0 : Space3) (2 * R) then 0 else B_j s y p q
        let f53 : ℝ → ℝ := fun s => Mdiv * volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a) *
          (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5)
        have hconst1 : ∫ _ in Metric.ball (0 : Space3) R, (1 : ℝ) = volR := by rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
        have hslice_pB : ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))),
            |∫ y : Space3, pB_j s y * ψ_div (s, y)| ≤ f53 s + Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hpB_j_ae, hspl_j, hBin_j,
            (integrable_prod_iff hI_pB.aestronglyMeasurable).mp hI_pB |>.1] with s hs hpB_s hspl_s hBin_s hs_i
          have hBout_s := hBout_j s (Set.Ioo_subset_Icc_self hs)
          have hBin_mem : MemLp (ns.rieszPressure (B_in s)) ((5 : ℝ≥0∞) / 3) volume := hBin_s.2.1
          have hBin_bd : ∫ y : Space3, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3) ≤
              ns.C_CZ53 * ((r j) ^ (2 * a)) ^ ((5 : ℝ) / 3) * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3) := hBin_s.2.2
          have hBout_far : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Space3) R)),
              |ns.rieszPressure (B_out s) y| ≤ C_far * M ^ 2 * R ^ (2 * d - 3) * (r j) ^ (2 * a) := hBout_s.2
          have h1_in : Integrable (fun y : Space3 => |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3)) volume := by
            have hp_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
            have hp_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
            have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
            refine ⟨(Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 3)).comp_aestronglyMeasurable hBin_mem.aestronglyMeasurable.norm, ?_⟩
            rw [HasFiniteIntegral]
            have hlt := hBin_mem.eLpNorm_lt_top
            rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_neT hBin_mem.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm, htoReal] at hlt
            have hfin : ∫⁻ y : Space3, ‖ns.rieszPressure (B_in s) y‖ₑ ^ ((5 : ℝ) / 3) < ⊤ := by
              by_contra htop; rw [not_lt, top_le_iff] at htop
              rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
            have heq : (fun y : Space3 => ‖|ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3)‖ₑ) =
                fun y => ‖ns.rieszPressure (B_in s) y‖ₑ ^ ((5 : ℝ) / 3) := by
              ext y; rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
                ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 3), ← Real.enorm_eq_ofReal_abs]
            rwa [heq]
          have h1_ball : IntegrableOn (fun _ : Space3 => (1 : ℝ) ^ ((5 : ℝ) / 2)) (Metric.ball (0 : Space3) R) := by
            simpa only [Real.one_rpow] using integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top
          have hin_h := integral_mul_le_rpow_holder (μ := volume.restrict (Metric.ball (0 : Space3) R))
            (p := (5 : ℝ) / 3) (q := (5 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
            (fun y => abs_nonneg (ns.rieszPressure (B_in s) y)) (fun _ => zero_le_one)
            h1_in.integrableOn h1_ball
            (hBin_mem.aestronglyMeasurable.norm.restrict.mul aestronglyMeasurable_const)
          have hin_int : Integrable (fun y : Space3 => |ns.rieszPressure (B_in s) y|) (volume.restrict (Metric.ball (0 : Space3) R)) := by
            simpa only [mul_one] using hin_h.1
          have hdom : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) R)
              (fun y => Mdiv * (|ns.rieszPressure (B_in s) y| + C_far * M ^ 2 * R ^ (2 * d - 3) * (r j) ^ (2 * a))) y) volume :=
            (integrable_indicator_iff measurableSet_ball).mpr ((hin_int.add (integrableOn_const_lt_top _ measure_ball_lt_top)).const_mul Mdiv)
          have hae_pt : ∀ᵐ y : Space3, |pB_j s y * ψ_div (s, y)| ≤
              Set.indicator (Metric.ball (0 : Space3) R)
                (fun y => Mdiv * (|ns.rieszPressure (B_in s) y| + C_far * M ^ 2 * R ^ (2 * d - 3) * (r j) ^ (2 * a))) y := by
            have hfar_ae := (ae_restrict_iff' measurableSet_ball).mp hBout_far
            filter_upwards [hpB_s.trans hspl_s, hfar_ae] with y hyp hfar
            by_cases hy : y ∈ Metric.ball (0 : Space3) R
            · simp only [Set.indicator, hy, ↓reduceIte]; rw [hyp, abs_mul, mul_comm]
              exact mul_le_mul (hMdiv_bd (s, y)) (le_trans (abs_add_le _ _) (add_le_add le_rfl (hfar hy))) (abs_nonneg _) (le_max_right _ _)
            · simp only [Set.indicator, hy, ↓reduceIte]; rw [(hψ_vanish (s, y) (hη_ball s y hy)).2.2, mul_zero, abs_zero]
          have hin_le : ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in s) y| ≤
              volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a) *
                (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5) := by
            have h2 := hin_h.2
            simp only [mul_one, Real.one_rpow, hconst1] at h2
            rw [show ((5 : ℝ) / 3)⁻¹ = (3 : ℝ) / 5 by norm_num, show ((5 : ℝ) / 2)⁻¹ = (2 : ℝ) / 5 by norm_num, mul_comm] at h2
            have h3 : (∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) ≤
                (r j) ^ (2 * a) * (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5) := by
              have hle1 : ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3) ≤
                  ((r j) ^ (2 * a)) ^ ((5 : ℝ) / 3) * (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3)) := by
                have hle0 : ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3) ≤
                    ns.C_CZ53 * ((r j) ^ (2 * a)) ^ ((5 : ℝ) / 3) * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3) :=
                  le_trans (setIntegral_le_integral h1_in (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hBin_bd
                linarith
              calc _ ≤ (((r j) ^ (2 * a)) ^ ((5 : ℝ) / 3) * (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3))) ^ ((3 : ℝ) / 5) :=
                    Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hle1 (by norm_num)
                _ = ((r j) ^ (2 * a)) * (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5) := by
                    rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (hr_pos j).le _) _) (mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)),
                      ← Real.rpow_mul (Real.rpow_nonneg (hr_pos j).le _)]; norm_num
            have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hvolR_nn ((2 : ℝ) / 5))
            rw [← mul_assoc] at h4; linarith
          have hconst_far : ∫ _ in Metric.ball (0 : Space3) R, (C_far * M ^ 2 * R ^ (2 * d - 3) * (r j) ^ (2 * a)) =
              volR * (C_far * M ^ 2 * R ^ (2 * d - 3) * (r j) ^ (2 * a)) := by rw [setIntegral_const, Measure.real, smul_eq_mul]
          calc _ ≤ ∫ y : Space3, |pB_j s y * ψ_div (s, y)| := abs_integral_le_integral_abs
            _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R)
                  (fun y => Mdiv * (|ns.rieszPressure (B_in s) y| + C_far * M ^ 2 * R ^ (2 * d - 3) * (r j) ^ (2 * a))) y :=
                integral_mono_ae hs_i.abs hdom hae_pt
            _ = Mdiv * ((∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in s) y|) +
                  volR * (C_far * M ^ 2 * R ^ (2 * d - 3) * (r j) ^ (2 * a))) := by
                rw [integral_indicator measurableSet_ball, integral_const_mul,
                  integral_add hin_int (integrableOn_const_lt_top _ measure_ball_lt_top), hconst_far]
            _ ≤ f53 s + Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a) := by
                have hmul := mul_le_mul_of_nonneg_left hin_le (le_max_right Mdiv0 0)
                have hrew : Mdiv * (volR * (C_far * M ^ 2 * R ^ (2 * d - 3) * (r j) ^ (2 * a))) =
                    Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a) := by ring
                rw [mul_add, hrew]; dsimp [f53]; linarith
        have hf53_pow : IntegrableOn (fun s => (f53 s) ^ ((5 : ℝ) / 3)) (Set.Ioo (σ_seq j) (S_seq j)) := by
          have hpt : (fun s => (f53 s) ^ ((5 : ℝ) / 3)) = fun s =>
              (Mdiv * volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a)) ^ ((5 : ℝ) / 3) *
                (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3)) := funext fun s => by
            have hnn1 : 0 ≤ Mdiv * volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a) :=
              mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _)) (Real.rpow_nonneg (hr_pos j).le _)
            have hnn2 : 0 ≤ ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3) :=
              mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
            dsimp [f53]; rw [Real.mul_rpow hnn1 (Real.rpow_nonneg hnn2 _), ← Real.rpow_mul hnn2]; norm_num
          rw [hpt]; exact (hGN_j.integral_prod_left.const_mul _).const_mul _
        have h1_ioo : IntegrableOn (fun _ : ℝ => (1 : ℝ) ^ ((5 : ℝ) / 2)) (Set.Ioo (σ_seq j) (S_seq j)) := by
          simpa only [Real.one_rpow] using integrableOn_const_lt_top (1 : ℝ) measure_Ioo_lt_top
        have hf53_h := integral_mul_le_rpow_holder (μ := volume.restrict (Set.Ioo (σ_seq j) (S_seq j)))
          (p := (5 : ℝ) / 3) (q := (5 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
          (fun s => mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _)) (Real.rpow_nonneg (hr_pos j).le _))
            (Real.rpow_nonneg (mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _))
          (fun _ => zero_le_one) hf53_pow h1_ioo
          ((((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)).comp_aestronglyMeasurable
            (hGN_j.integral_prod_left.aestronglyMeasurable.const_mul _)).const_mul _).mul aestronglyMeasurable_const)
        have hf53_int : Integrable f53 (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))) := by
          simpa only [mul_one] using hf53_h.1
        have hf53_int_le : ∫ s in Set.Ioo (σ_seq j) (S_seq j), f53 s ≤
            Mdiv * volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * C_nl) ^ ((3 : ℝ) / 5) * (r j) ^ (2 * a) := by
          have h2 := hf53_h.2
          have hlen1 : ∫ _ in Set.Ioo (σ_seq j) (S_seq j), (1 : ℝ) ≤ 1 := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (hdom_j j).2.1.le), smul_eq_mul, mul_one]
            linarith [(hdom_j j).1, (hdom_j j).2.2]
          simp only [mul_one, Real.one_rpow] at h2
          rw [show ((5 : ℝ) / 3)⁻¹ = (3 : ℝ) / 5 by norm_num, show ((5 : ℝ) / 2)⁻¹ = (2 : ℝ) / 5 by norm_num] at h2
          have hpow1 : (∫ _ in Set.Ioo (σ_seq j) (S_seq j), (1 : ℝ)) ^ ((2 : ℝ) / 5) ≤ 1 :=
            Real.rpow_le_one (integral_nonneg fun _ => zero_le_one) hlen1 (by norm_num)
          have hpow2 : ∫ s in Set.Ioo (σ_seq j) (S_seq j), (f53 s) ^ ((5 : ℝ) / 3) ≤
              (Mdiv * volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a)) ^ ((5 : ℝ) / 3) * (ns.C_CZ53 * C_nl) := by
            have hpt : (fun s => (f53 s) ^ ((5 : ℝ) / 3)) = fun s =>
                (Mdiv * volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a)) ^ ((5 : ℝ) / 3) *
                  (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3)) := funext fun s => by
              have hnn1 : 0 ≤ Mdiv * volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a) :=
                mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _)) (Real.rpow_nonneg (hr_pos j).le _)
              have hnn2 : 0 ≤ ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep j s y‖ ^ ((10 : ℝ) / 3) :=
                mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
              dsimp [f53]; rw [Real.mul_rpow hnn1 (Real.rpow_nonneg hnn2 _), ← Real.rpow_mul hnn2]; norm_num
            rw [hpt, integral_const_mul, integral_const_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGN_bd_j ns.C_CZ53_pos.le)
              (Real.rpow_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _)) (Real.rpow_nonneg (hr_pos j).le _)) _)
          have hnn1 : 0 ≤ Mdiv * volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a) :=
            mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _)) (Real.rpow_nonneg (hr_pos j).le _)
          have hf53_nn : ∀ s, 0 ≤ f53 s := fun s =>
            mul_nonneg hnn1 (Real.rpow_nonneg (mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)
          calc _ ≤ (∫ s in Set.Ioo (σ_seq j) (S_seq j), (f53 s) ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) * 1 :=
                le_trans h2 (mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg (integral_nonneg fun s => Real.rpow_nonneg (hf53_nn s) _) _))
            _ ≤ ((Mdiv * volR ^ ((2 : ℝ) / 5) * (r j) ^ (2 * a)) ^ ((5 : ℝ) / 3) * (ns.C_CZ53 * C_nl)) ^ ((3 : ℝ) / 5) := by
                rw [mul_one]; exact Real.rpow_le_rpow (integral_nonneg fun s => Real.rpow_nonneg (hf53_nn s) _) hpow2 (by norm_num)
            _ = Mdiv * volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * C_nl) ^ ((3 : ℝ) / 5) * (r j) ^ (2 * a) := by
                rw [Real.mul_rpow (Real.rpow_nonneg hnn1 _) (mul_nonneg ns.C_CZ53_pos.le hC_nl.le), ← Real.rpow_mul hnn1]; norm_num; ring
        have hconst_out : ∫ _ in Set.Ioo (σ_seq j) (S_seq j), (Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a)) ≤
            Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (hdom_j j).2.1.le), smul_eq_mul]
          have hlen : S_seq j - σ_seq j ≤ 1 := by linarith [(hdom_j j).1, (hdom_j j).2.2]
          have hnn : 0 ≤ Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a) :=
            mul_nonneg (mul_nonneg (mul_nonneg (le_max_right Mdiv0 0) hvolR_nn)
              (mul_nonneg (mul_nonneg hC_far.le (sq_nonneg M)) (Real.rpow_nonneg hR_pos.le _))) (Real.rpow_nonneg (hr_pos j).le _)
          nlinarith
        have hadd_pB : Integrable (fun s => f53 s + Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a))
            (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))) :=
          hf53_int.add (integrableOn_const_lt_top _ measure_Ioo_lt_top)
        calc _ ≤ ∫ s in Set.Ioo (σ_seq j) (S_seq j), |∫ y : Space3, pB_j s y * ψ_div (s, y)| := abs_integral_le_integral_abs
          _ ≤ ∫ s in Set.Ioo (σ_seq j) (S_seq j), (f53 s + Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a)) :=
              integral_mono_ae hI_pB.integral_prod_left.abs hadd_pB hslice_pB
          _ = (∫ s in Set.Ioo (σ_seq j) (S_seq j), f53 s) +
              (∫ _ in Set.Ioo (σ_seq j) (S_seq j), (Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (r j) ^ (2 * a))) :=
              integral_add hf53_int (integrableOn_const_lt_top _ measure_Ioo_lt_top)
          _ ≤ (Mdiv * volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * C_nl) ^ ((3 : ℝ) / 5) +
                Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3))) * (r j) ^ (2 * a) := by linarith
      have htri := abs_add_le
        (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, B_j s y i k * ψ_pd i k (s, y))
        (∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y : Space3, pB_j s y * ψ_div (s, y))
      linarith
    have hlhs_tend : Filter.Tendsto (fun j =>
        -(∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
            inner ℝ (if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) (ψ_tdlap (s, y)))
          - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
              (if s ∈ Set.Ioo (σ_seq j) (S_seq j) then
                outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
                outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
                (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
              else 0) * ψ_pd i k (s, y))
          - (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3,
              ns.rieszPressure (fun y i k => if s ∈ Set.Ioo (σ_seq j) (S_seq j) then
                outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
                outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
                (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
              else 0) y * ψ_div (s, y)))
        Filter.atTop (nhds (
          -(∫ s in Set.Ioo σ S, ∫ y : Space3, inner ℝ (z s y) (ψ_tdlap (s, y)))
          - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo σ S, ∫ y : Space3, linearDriftTensor c z s y i k * ψ_pd i k (s, y))
          - (∫ s in Set.Ioo σ S, ∫ y : Space3, p_lim s y * ψ_div (s, y)))) :=
      (ht1.neg.sub (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun k _ => ht2 i k)).sub ht3
    have hrhs_tend0 : Filter.Tendsto (fun j =>
        ((∑ i : Fin 3, ∑ k : Fin 3, Mpd i k) * M ^ 2 * (R + 1) ^ (2 * d) +
          Mdiv * volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * C_nl) ^ ((3 : ℝ) / 5) +
          Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3))) * (r j) ^ (2 * a)) Filter.atTop (nhds 0) := by
      simpa using hr2a_tend.const_mul _
    have habs_le0 : |-(∫ s in Set.Ioo σ S, ∫ y : Space3, inner ℝ (z s y) (ψ_tdlap (s, y)))
          - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo σ S, ∫ y : Space3, linearDriftTensor c z s y i k * ψ_pd i k (s, y))
          - (∫ s in Set.Ioo σ S, ∫ y : Space3, p_lim s y * ψ_div (s, y))| ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs_tend.abs hrhs_tend0 hsum_zero
    have hval0 : -(∫ s in Set.Ioo σ S, ∫ y : Space3, inner ℝ (z s y) (ψ_tdlap (s, y)))
          - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo σ S, ∫ y : Space3, linearDriftTensor c z s y i k * ψ_pd i k (s, y))
          - (∫ s in Set.Ioo σ S, ∫ y : Space3, p_lim s y * ψ_div (s, y)) = 0 :=
      abs_nonpos_iff.mp habs_le0
    let μσS := (volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)
    have hμσS_le : μσS ≤ (volume : Measure (ℝ × Space3)) := by
      dsimp [μσS]; rw [Measure.volume_eq_prod]; exact Measure.prod_mono Measure.restrict_le_self le_rfl
    have hψtd_σS : MemLp ψ_tdlap 2 μσS := (hψ_tdlap_cont.memLp_of_hasCompactSupport hψ_tdlap_supp).mono_measure hμσS_le
    have hψpd_σS : ∀ i k, MemLp (ψ_pd i k) 2 μσS := fun i k => ((hψ_pd_cont i k).memLp_of_hasCompactSupport (hψ_pd_supp i k)).mono_measure hμσS_le
    have hψdiv_σS : MemLp ψ_div 2 μσS := (hψ_div_cont.memLp_of_hasCompactSupport hψ_div_supp).mono_measure hμσS_le
    have hI_z_lim_pos : Integrable (fun tx : ℝ × Space3 => inner ℝ (z tx.1 tx.2) (ψ_tdlap tx)) μσS := by
      have hind : (fun tx : ℝ × Space3 => inner ℝ (z tx.1 tx.2) (ψ_tdlap tx)) =
          Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) R) (fun tx => inner ℝ (z tx.1 tx.2) (ψ_tdlap tx)) := by
        ext ⟨s, y⟩; by_cases hy : y ∈ Metric.ball (0 : Space3) R
        · simp [Set.indicator, hy]
        · simp [Set.indicator, hy, (hψ_vanish (s, y) (hη_ball s y hy)).1]
      rw [hind, integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_ball)]
      have hrest : μσS.restrict (Set.univ ×ˢ Metric.ball (0 : Space3) R) =
          (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
        dsimp [μσS]
        conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure Space3))]
        rw [Measure.prod_restrict, Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_ball),
          Set.prod_inter_prod, Set.univ_inter, Set.inter_univ, ← Measure.prod_restrict]
      change Integrable _ (μσS.restrict (Set.univ ×ˢ Metric.ball (0 : Space3) R))
      rw [hrest]
      exact memLp_integrable_inner (hz_st_lim R hR_pos) (hψtd_σS.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
    have hI_z_lim : Integrable (fun tx : ℝ × Space3 => -inner ℝ (z tx.1 tx.2) (ψ_tdlap tx)) μσS := hI_z_lim_pos.neg
    have hI_G_ik : ∀ i k : Fin 3, Integrable (fun tx : ℝ × Space3 => linearDriftTensor c z tx.1 tx.2 i k * ψ_pd i k tx) μσS :=
      fun i k => (hG_lim_σS i k).integrable_mul (hψpd_σS i k)
    have hI_G_lim : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * ψ_pd i k tx) μσS :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hI_G_ik i k
    have hI_p_lim : Integrable (fun tx : ℝ × Space3 => p_lim tx.1 tx.2 * ψ_div tx) μσS :=
      hp_lim_mem.integrable_mul hψdiv_σS
    have hI_zG_lim : Integrable (fun tx : ℝ × Space3 => -inner ℝ (z tx.1 tx.2) (ψ_tdlap tx) -
        ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * ψ_pd i k tx) μσS := hI_z_lim.sub hI_G_lim
    have hI_all_lim : Integrable (fun tx : ℝ × Space3 => -inner ℝ (z tx.1 tx.2) (ψ_tdlap tx) -
        ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z tx.1 tx.2 i k * ψ_pd i k tx - p_lim tx.1 tx.2 * ψ_div tx) μσS :=
      hI_zG_lim.sub hI_p_lim
    have hcomb : ∫ s in Set.Ioo σ S, ∫ y : Space3,
          (-inner ℝ (z s y) (ψ_tdlap (s, y))
            - ∑ i : Fin 3, ∑ k : Fin 3, linearDriftTensor c z s y i k * ψ_pd i k (s, y)
            - p_lim s y * ψ_div (s, y)) =
        -(∫ s in Set.Ioo σ S, ∫ y : Space3, inner ℝ (z s y) (ψ_tdlap (s, y)))
        - (∑ i : Fin 3, ∑ k : Fin 3, ∫ s in Set.Ioo σ S, ∫ y : Space3, linearDriftTensor c z s y i k * ψ_pd i k (s, y))
        - (∫ s in Set.Ioo σ S, ∫ y : Space3, p_lim s y * ψ_div (s, y)) := by
      rw [← integral_prod _ hI_all_lim, integral_sub hI_zG_lim hI_p_lim, integral_sub hI_z_lim hI_G_lim,
        integral_neg, integral_prod _ hI_z_lim_pos, integral_prod _ hI_p_lim,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hI_G_ik i k]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun k _ => hI_G_ik i k]
        exact Finset.sum_congr rfl fun k _ => integral_prod _ (hI_G_ik i k)
    rw [hcomb]; exact hval0
  -- (E) `SatisfiesLinearizedEq c σ S z` + call `hL31` + get `ContinuousOn zH` via `hf.forced_heat_liouville` + `gradZ_lim =ᵐ gradZ_31`!
  have hlin : SatisfiesLinearizedEq c σ S z := by
    refine ⟨hz_sl_lim, ?_, ?_⟩
    · intro s hs φ hφ
      let q_seq : ℕ → ℝ := fun j => max (σ_seq j) (min (S_seq j) s)
      have hq_mem : ∀ j, q_seq j ∈ Set.Icc (σ_seq j) (S_seq j) := fun j =>
        ⟨le_max_left _ _, max_le (hdom_j j).2.1.le (min_le_left _ _)⟩
      have hq_tend : Filter.Tendsto q_seq Filter.atTop (nhds s) := by
        have h1 : Filter.Tendsto (fun j => min (S_seq j) s) Filter.atTop (nhds (min S s)) := hS_tend.min tendsto_const_nhds
        rw [min_eq_right hs.2] at h1
        have h2 : Filter.Tendsto q_seq Filter.atTop (nhds (max σ s)) := hσ_tend.max h1
        rwa [max_eq_right hs.1] at h2
      have hgrad_φ : IsSmoothCompactVec (gradScalar φ) :=
        ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
          (contDiff_pi.mpr fun i => (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).contDiff.comp (hφ.1.fderiv_right (by simp))),
          hasCompactSupport_gradScalar hφ⟩
      have hpair := (hz_weak_lim (gradScalar φ) hgrad_φ).2 q_seq s hq_mem hq_tend
      have hzero : ∀ j, ∫ y : Space3, inner ℝ (z_rep j (q_seq j) y) (gradScalar φ y) = 0 := fun j => by
        have h1 := (rescaleCenterH a (r j) (hr_pos j) (cfg.centers i0) (w j ((r j) ^ 2 * q_seq j))).2 φ hφ
        rw [← h1]
        exact integral_congr_ae ((hz_rep_ae j (q_seq j) (hq_mem j)).mono fun y hy => by dsimp only; rw [hy])
      simp_rw [hzero] at hpair
      exact tendsto_nhds_unique hpair tendsto_const_nhds
    · intro η hη1 hη2 hη3 hdiv0
      have h1 := hdist_full η hη1 hη2 hη3
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; rw [hdiv0 s y, mul_zero, sub_zero]
  rcases hL31 σ S M hσ0 hσS hS1 hM.le z initF hlin hgrow htrace
    with ⟨zH, ZH, gradZ_31, hzH_ae, hzH_0, hzH_σ, hZH_ae, hgrad31_mem, hgrad31_weak, _, _, _, hzH_bd, hgrad31_bd⟩
  have hlyap_S : sp.lyapNorm (sp.P (ZH S).1) ≤ 1 := by
    refine rescaledProjCoord_tendsto_P_ZH sp (cfg.centers i0) hS_pos hr_pos
      (fun j => by rw [hS_def j, mul_div_cancel₀ _ (sq_pos_of_pos (hr_pos j)).ne'])
      (fun j => lt_trans (hdom_j j).1 (hdom_j j).2.1) hS_tend
      (fun j => (hz_rep_ae j (S_seq j) (Set.right_mem_Icc.mpr (hdom_j j).2.1.le)).trans
        (by
          have hmul_S : (r j) ^ 2 * S_seq j = t j := by rw [hS_def j, mul_div_cancel₀ _ (sq_pos_of_pos (hr_pos j)).ne']
          rw [hmul_S]; exact rescaleCenterH_ae a (r j) (hr_pos j) (cfg.centers i0) (w j (t j))))
      (hZH_ae S (Set.right_mem_Icc.mpr hσS.le) hS_pos)
      (fun R hR => ⟨M * (max R 1) ^ d, mul_nonneg hM.le (Real.rpow_nonneg (by positivity) d), fun j => by
        have hzmS : MemLp (z_rep j (S_seq j)) 2 volume :=
          MemLp.ae_eq (hz_rep_ae j (S_seq j) (Set.right_mem_Icc.mpr (hdom_j j).2.1.le)).symm (Lp.memLp _)
        refine ⟨hzmS.restrict (Metric.ball (0 : Space3) R), ?_⟩
        rw [mul_pow, ← Real.rpow_natCast ((max R 1) ^ d) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm d 2]
        have hsub : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (max R 1) := Metric.ball_subset_ball (le_max_left R 1)
        have hsq : IntegrableOn (fun y : Space3 => ‖z_rep j (S_seq j) y‖ ^ 2) (Metric.ball (0 : Space3) (max R 1)) :=
          ((memLp_two_iff_integrable_sq_norm hzmS.aestronglyMeasurable).mp hzmS).integrableOn
        exact le_trans (setIntegral_mono_set hsq (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub))
          (hz_ball1 j (S_seq j) (Set.right_mem_Icc.mpr (hdom_j j).2.1.le) (max R 1) (le_max_right R 1))⟩)
      (fun η hη => (hz_weak_lim η hη).2 S_seq S (fun j => Set.right_mem_Icc.mpr (hdom_j j).2.1.le) hS_tend)
      hlyap_t
  have hS_d_le1 : S ^ d ≤ 1 := Real.rpow_le_one hS_pos.le hS1 hd_pos.le
  have hprod_le1 : S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 ≤ 1 := by
    have hly_nn : 0 ≤ sp.lyapNorm (sp.P (ZH S).1) := Real.sqrt_nonneg _
    have hly2 : (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 ≤ 1 := by nlinarith
    have h1' : S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 ≤ 1 * 1 := mul_le_mul hS_d_le1 hly2 (sq_nonneg _) zero_le_one
    linarith
  have hzH_CF : ∀ s ∈ Set.Icc σ S, ‖zH s‖ ^ 2 ≤ C_F := fun s hs => by
    have h1 := hzH_bd s hs
    have : C_F * S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 ≤ C_F * 1 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le1 hC_F_pos.le
    linarith
  have hgrad31_CF : ∫ s in Set.Ioo σ S, ∫ y : Space3, gradNormSq gradZ_31 s y ≤ C_F := by
    have h1 := hgrad31_bd
    have : C_F * S ^ d * (sp.lyapNorm (sp.P (ZH S).1)) ^ 2 ≤ C_F * 1 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le1 hC_F_pos.le
    linarith
  have hzH_cont : ContinuousOn zH (Set.Icc σ S) := by
    have hpoly : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
        ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (M * (1 + R ^ d)) ^ 2 := fun s hs R hR => by
      by_cases hle : Real.sqrt s ≤ R
      · exact le_trans (hgrow s hs.1 hs.2 R hle hR)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hM.le) 2)
      · push Not at hle
        have h1 : Real.sqrt s ≤ 1 := le_trans (Real.sqrt_le_sqrt (le_trans hs.2 hS1)) (by rw [Real.sqrt_one])
        have hsub : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) 1 := Metric.ball_subset_ball (le_trans hle.le h1)
        have hint := (memLp_two_iff_integrable_sq_norm (hz_sl_lim s hs 1 zero_lt_one).aestronglyMeasurable).mp (hz_sl_lim s hs 1 zero_lt_one)
        calc ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2
            ≤ ∫ y in Metric.ball (0 : Space3) 1, ‖z s y‖ ^ 2 := setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
          _ ≤ (M * (1 : ℝ) ^ d) ^ 2 := hgrow s hs.1 hs.2 1 h1 zero_lt_one
          _ ≤ (M * (1 + R ^ d)) ^ 2 := by
              rw [Real.one_rpow, mul_one]
              exact pow_le_pow_left₀ hM.le (by nlinarith [Real.rpow_nonneg hR.le d]) 2
    rcases hf.forced_heat_liouville σ S d M (linearDriftTensor c z) z (zH σ)
      hσ0 hσS hS1 hd_pos hd_lt1 hM.le hG_lim_σS hlin hpoly
      (fun η hη => ⟨(hz_weak_lim η hη.1).1, integral_congr_ae ((hzH_ae σ (Set.left_mem_Icc.mpr hσS.le)).symm.mono fun y hy => by dsimp only; rw [hy])⟩)
      with ⟨zH', _, hzH'_cont, _, hzH'_ae, _, _, _⟩
    refine hzH'_cont.congr fun s hs => ?_
    apply Subtype.ext; apply Lp.ext
    exact (hzH_ae s hs).trans (hzH'_ae s hs).symm
  have hgrad_eq : ∀ i : Fin 3,
      (fun tx : ℝ × Space3 => gradZ_lim tx.1 tx.2 i) =ᵐ[(volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) 3))]
        (fun tx : ℝ × Space3 => gradZ_31 tx.1 tx.2 i) :=
    weak_grad_ae_eq_on_ball (by norm_num : (0 : ℝ) < 3) (hgrad_lim_mem 3 (by norm_num))
      (fun i => (hgrad31_mem i).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
      hgrad_lim_weak
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo, hgrad31_weak] with s hs hws i η hη
          rw [hws i η hη]; congr 1
          exact integral_congr_ae ((hzH_ae s (Set.Ioo_subset_Icc_self hs)).mono fun y hy => by dsimp only; rw [hy]))
  have hdist_zH : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
      ∫ s in Set.Ioo σ S, ∫ y : Space3,
        (-inner ℝ ((zH s).1 y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              linearDriftTensor c z s y i k * partialDerivScalar k (fun x => η (s, x) i) y
          - p_lim s y * divVec (fun x => η (s, x)) y) = 0 := by
    intro η h1 h2 h3
    rw [← hdist_full η h1 h2 h3]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_congr_ae ?_
    filter_upwards [hzH_ae s (Set.Ioo_subset_Icc_self hs)] with y hy
    rw [hy]
  have hzH_init_ae : ((zH σ).1 : Space3 → Space3) =ᵐ[volume] z_σ := by
    by_cases hσ_pos : 0 < σ
    · have hif : initF = some f_lim := by dsimp [initF]; rw [ite_eq_right_iff.mpr fun h => absurd h hσ_pos.ne']
      refine (hzH_σ f_lim hif hσ_pos).trans (Filter.Eventually.of_forall fun y => ?_)
      simp [z_σ, hσ_pos]
    · have hσ_eq0 : σ = 0 := le_antisymm (not_lt.mp hσ_pos) hσ0
      have h0 : zH σ = 0 := by rw [hσ_eq0]; exact hzH_0 hσ_eq0
      rw [h0]
      filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with y hy
      change ((0 : L2Field) : Space3 → Space3) y = z_σ y
      rw [hy]; simp [z_σ, hσ_pos]
  exact ⟨zH, gradZ_31, p_lim, hzH_cont, hzH_ae, hzH_init_ae, hgrad31_mem, hgrad31_weak, hgrad_eq,
    hG_lim_σS, hp_lim_mem, hp_lim_ae, hdist_zH, hzH_CF, hgrad31_CF⟩

end NavierStokesPrevalence
