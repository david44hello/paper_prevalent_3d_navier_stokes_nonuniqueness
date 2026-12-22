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

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology Classical

/-! ## Section 4 Case 3 Strong Local `L²` Convergence of `G_j → linearDriftTensor c z` & Weak Global Riesz Pressure -/

lemma rescaled_multiDefectTensor_continuousOn
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (x0 : Space3) {a r σ s : ℝ} (hr : 0 < r) (hσ : 0 < σ) (p q : Fin 3) :
    ContinuousOn (fun tx : ℝ × Space3 => r ^ (2 - 2 * a) * multiDefectTensor c θ cfg b (r ^ 2 * tx.1) (x0 + r • tx.2) p q)
      (Set.Ioo σ s ×ˢ (Set.univ : Set Space3)) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hDc := multiDefectTensor_continuousOn c θ cfg b (ε := r ^ 2 * σ) (t := r ^ 2 * s) (mul_pos hr2 hσ) p q
  have hmap : ContinuousOn (fun tx : ℝ × Space3 => (r ^ 2 * tx.1, x0 + r • tx.2))
      (Set.Ioo σ s ×ˢ (Set.univ : Set Space3)) := by
    have hc1 : Continuous (fun tx : ℝ × Space3 => r ^ 2 * tx.1) := by fun_prop
    have hc2 : Continuous (fun tx : ℝ × Space3 => x0 + r • tx.2) := by fun_prop
    exact (hc1.prodMk hc2).continuousOn
  have hcomp : ContinuousOn ((fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 p q) ∘
      (fun tx : ℝ × Space3 => (r ^ 2 * tx.1, x0 + r • tx.2)))
      (Set.Ioo σ s ×ˢ (Set.univ : Set Space3)) :=
    hDc.comp hmap fun tx htx => ⟨⟨mul_lt_mul_of_pos_left htx.1.1 hr2, mul_lt_mul_of_pos_left htx.1.2 hr2⟩, trivial⟩
  exact hcomp.const_mul (r ^ (2 - 2 * a))

set_option maxHeartbeats 1200000 in
/-- Strong local `L²((0, 1) × B_R)` convergence of `1_{(σ_j, s_j)} G_sc_j → 1_{(σ, s_*)} (linearDriftTensor c z)`,
plus global `L²((0, 1) × ℝ³)` membership and weak `L²` convergence of `ns.rieszPressure (1_{(σ_j, s_j)} G_sc_j)`. -/
lemma strong_L2_local_G_conv_and_riesz_weak
    (c : CIJPProfileData) (ns : MollifiedNSFacts)
    (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (i0 : Fin m)
    {M C_G C_D : ℝ} (hM : 0 < M) (hC_G : 0 < C_G) (hC_D : 0 < C_D)
    {b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1} {r σ_seq S_seq s_seq : ℕ → ℝ}
    {σ S s_star : ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_le1 : ∀ j, r j ≤ 1)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds 0))
    (hdom_j : ∀ j, 0 < σ_seq j ∧ σ_seq j < S_seq j ∧ S_seq j ≤ 1)
    (hs_mem_j : ∀ j, s_seq j ∈ Set.Icc (σ_seq j) (S_seq j))
    (hσ_tend : Filter.Tendsto σ_seq Filter.atTop (nhds σ))
    (hS_tend : Filter.Tendsto S_seq Filter.atTop (nhds S))
    (hs_tend : Filter.Tendsto s_seq Filter.atTop (nhds s_star))
    (hσS : σ < S)
    {z_rep : ℕ → ℝ → Space3 → Space3} {z : ℝ → Space3 → Space3}
    (hz_rep_mem : ∀ j, MemLp (fun tx : ℝ × Space3 => z_rep j tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume : Measure Space3)))
    (hz_rep_ball : ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ ρ : ℝ, 1 ≤ ρ →
      ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep j s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a)))
    (hz_mem : ∀ R : ℝ, 0 < R → MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))))
    (hz_strong : ∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun j =>
        ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
          ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
           (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) Filter.atTop (nhds 0))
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
        C_D * (r j) ^ (2 - 2 * ((1 : ℝ) / 2 + 2 * a)) * (s2 - s1)) :
    let G_j_ext : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun j s y i k =>
      if s ∈ Set.Ioo (σ_seq j) (s_seq j) then
        let V_sc := r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
        let D_sc := (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
        outerProd (z_rep j s y) V_sc i k + outerProd V_sc (z_rep j s y) i k + D_sc
      else 0
    let G_lim_ext : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
      if s ∈ Set.Ioo σ s_star then linearDriftTensor c z s y i k else 0
    -- (1) Global `L²((0, 1) × ℝ³)` membership of `G_j_ext j` and `G_lim_ext`
    (∀ j, ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_j_ext j tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3))) ∧
    (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3))) ∧
    -- (2) Strong local `L²((0, 1) × B_R)` convergence for every `R > 0`
    (∀ R : ℝ, 0 < R → ∀ i k : Fin 3,
      Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2) Filter.atTop (nhds 0)) ∧
    -- (3) Weak `L²((0, 1) × ℝ³)` convergence of `ns.rieszPressure (G_j_ext j s) ⇀ ns.rieszPressure (G_lim_ext s)`
    (∀ φ : ℝ × Space3 → ℝ, MemLp φ 2 ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) →
      Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3,
          ns.rieszPressure (G_j_ext j s) y * φ (s, y))
        Filter.atTop (nhds (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3,
          ns.rieszPressure (G_lim_ext s) y * φ (s, y)))) := by
  dsimp only
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have h2_2d_pos : 0 < 2 - 2 * d := by dsimp [d]; linarith
  have hσ_nn : 0 ≤ σ := ge_of_tendsto hσ_tend (Filter.Eventually.of_forall fun j => (hdom_j j).1.le)
  have hS_le1 : S ≤ 1 := le_of_tendsto hS_tend (Filter.Eventually.of_forall fun j => (hdom_j j).2.2)
  have hs_ge_σ : σ ≤ s_star := le_of_tendsto_of_tendsto hσ_tend hs_tend (Filter.Eventually.of_forall fun j => (hs_mem_j j).1)
  have hs_le_S : s_star ≤ S := le_of_tendsto_of_tendsto hs_tend hS_tend (Filter.Eventually.of_forall fun j => (hs_mem_j j).2)
  let μ01 : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)
  let G_j_ext : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun j s y i k =>
    if s ∈ Set.Ioo (σ_seq j) (s_seq j) then
      let V_sc := r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
      let D_sc := (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k
      outerProd (z_rep j s y) V_sc i k + outerProd V_sc (z_rep j s y) i k + D_sc
    else 0
  let G_lim_ext : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
    if s ∈ Set.Ioo σ s_star then linearDriftTensor c z s y i k else 0
  -- Global `MemLp 2` and uniform `L²` bound for `G_j_ext j`.
  have hGj_mem : ∀ j, ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_j_ext j tx.1 tx.2 i k) 2 μ01 := by
    intro j i k
    have hsub : Set.Ioo (σ_seq j) (s_seq j) ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hs_mem_j j).2 (hdom_j j).2.2)
    have hsub_S : Set.Ioo (σ_seq j) (s_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) :=
      Set.Ioo_subset_Ioo_right (hs_mem_j j).2
    have h1 := (hG_sc_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_S le_rfl) le_rfl)
    have hind : (fun tx : ℝ × Space3 => G_j_ext j tx.1 tx.2 i k) =
        Set.indicator (Set.Ioo (σ_seq j) (s_seq j) ×ˢ (Set.univ : Set Space3))
          (fun tx => outerProd (z_rep j tx.1 tx.2) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) i k +
            outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2)) (z_rep j tx.1 tx.2) i k +
            (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) i k) := by
      ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (s_seq j) <;> simp only [G_j_ext, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
    rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
    have hrest : μ01.restrict (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) =
        (volume.restrict (Set.Ioo (σ_seq j) (s_seq j))).prod (volume : Measure Space3) := by
      dsimp [μ01]
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ)]
      have heq : Set.Ioo (σ_seq j) (s_seq j) ×ˢ (Set.univ : Set Space3) ∩ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ =
          Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ := by
        ext ⟨s, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, and_iff_left_iff_imp]
        exact fun hs => hsub hs
      rw [heq, ← Measure.restrict_prod_eq_prod_univ]
    rwa [hrest]
  have hGj_ts_bd : ∀ j, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ s in Set.Ioo (0 : ℝ) δ, ∫ y : Space3, tensorNormSq (G_j_ext j s y) ≤
        C_G * (M ^ 2 * δ ^ d + (r j) ^ (2 - 2 * d)) := by
    intro j δ hδ hδ1
    have hsub_tot : Set.Ioo (σ_seq j) (s_seq j) ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hs_mem_j j).2 (hdom_j j).2.2)
    have hG_ts_01 : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_j_ext j tx.1 tx.2)) μ01 :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq (hGj_mem j i k).aestronglyMeasurable).mp (hGj_mem j i k)
    by_cases hδ_le : δ ≤ σ_seq j
    · have hzero : ∫ s in Set.Ioo (0 : ℝ) δ, ∫ y : Space3, tensorNormSq (G_j_ext j s y) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hnot : s ∉ Set.Ioo (σ_seq j) (s_seq j) := fun h => by linarith [hs.2, h.1]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        unfold tensorNormSq G_j_ext; simp [hnot]
      rw [hzero]
      exact mul_nonneg hC_G.le (add_nonneg (mul_nonneg (sq_nonneg M) (Real.rpow_nonneg hδ.le d)) (Real.rpow_nonneg (hr_pos j).le _))
    · push Not at hδ_le
      let s2 : ℝ := min (s_seq j) δ
      have hs2_ge : σ_seq j ≤ s2 := le_min (hs_mem_j j).1 hδ_le.le
      have hs2_le_S : s2 ≤ S_seq j := le_trans (min_le_left _ _) (hs_mem_j j).2
      have hsub_int : Set.Ioo (0 : ℝ) δ ∩ Set.Ioo (σ_seq j) (s_seq j) = Set.Ioo (σ_seq j) s2 := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, s2, lt_min_iff]
        constructor
        · rintro ⟨⟨_, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h3, h4, h2⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨lt_trans (hdom_j j).1 h1, h3⟩, ⟨h1, h2⟩⟩
      have heq_set : ∫ s in Set.Ioo (0 : ℝ) δ, ∫ y : Space3, tensorNormSq (G_j_ext j s y) =
          ∫ s in Set.Ioo (σ_seq j) s2, ∫ y : Space3, tensorNormSq (G_j_ext j s y) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        by_cases h1 : s ∈ Set.Ioo (σ_seq j) s2
        · have h2 : s ∈ Set.Ioo (0 : ℝ) δ := by
            have := hsub_int.symm ▸ h1; exact this.1
          simp [Set.indicator, h1, h2]
        · by_cases h2 : s ∈ Set.Ioo (0 : ℝ) δ
          · have hnot : s ∉ Set.Ioo (σ_seq j) (s_seq j) := fun h => h1 (hsub_int ▸ ⟨h2, h⟩)
            simp only [Set.indicator, h1, h2, ↓reduceIte]
            refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
            unfold tensorNormSq G_j_ext; simp [hnot]
          · simp [Set.indicator, h1, h2]
      rw [heq_set]
      have hcongr : ∫ s in Set.Ioo (σ_seq j) s2, ∫ y : Space3, tensorNormSq (G_j_ext j s y) =
          ∫ s in Set.Ioo (σ_seq j) s2, ∫ y : Space3, tensorNormSq (fun i k =>
            outerProd (z_rep j s y) (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) i k +
            outerProd (r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) (z_rep j s y) i k +
            (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have hmem : s ∈ Set.Ioo (σ_seq j) (s_seq j) := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        unfold tensorNormSq G_j_ext; simp [hmem]
      rw [hcongr]
      have hbd := hG_sc_int j (σ_seq j) s2 le_rfl hs2_ge hs2_le_S
      have hs2_d : s2 ^ d - (σ_seq j) ^ d ≤ δ ^ d := by
        have h1 : s2 ^ d ≤ δ ^ d := Real.rpow_le_rpow (le_trans (hdom_j j).1.le hs2_ge) (min_le_right _ _) hd_pos.le
        linarith [Real.rpow_nonneg (hdom_j j).1.le d]
      have hs2_len : s2 - σ_seq j ≤ 1 := by linarith [min_le_right (s_seq j) δ, (hdom_j j).1]
      calc _ ≤ C_G * (M ^ 2 * (s2 ^ d - (σ_seq j) ^ d) + (r j) ^ (2 - 2 * d) * (s2 - σ_seq j)) := hbd
        _ ≤ C_G * (M ^ 2 * δ ^ d + (r j) ^ (2 - 2 * d) * 1) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hs2_d (sq_nonneg M))
              (mul_le_mul_of_nonneg_left hs2_len (Real.rpow_nonneg (hr_pos j).le _))) hC_G.le
        _ = C_G * (M ^ 2 * δ ^ d + (r j) ^ (2 - 2 * d)) := by ring
  -- Measurability of `G_lim_ext` on `(0, 1) × ℝ³`.
  have hGlim_meas : ∀ i k : Fin 3, AEStronglyMeasurable (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) μ01 := by
    intro i k
    -- First show `z` is `AEStronglyMeasurable` on `(Ioo σ S) × ℝ³` by gluing `B_{n + 1}`!
    have hz_meas_all : AEStronglyMeasurable (fun tx : ℝ × Space3 => z tx.1 tx.2)
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) := by
      have h_eq : (fun tx : ℝ × Space3 => z tx.1 tx.2) = fun tx =>
          ∑' n : ℕ, Set.indicator (Set.univ ×ˢ (Metric.ball (0 : Space3) ((n : ℝ) + 1) \
            (if n = 0 then ∅ else Metric.ball (0 : Space3) (n : ℝ)))) (fun tx => z tx.1 tx.2) tx := by
        ext tx
        classical
        obtain ⟨n0, hn0⟩ := exists_nat_gt ‖tx.2‖
        let k0 : ℕ := Nat.floor ‖tx.2‖
        have hk0_mem : tx.2 ∈ Metric.ball (0 : Space3) ((k0 : ℝ) + 1) \ (if k0 = 0 then ∅ else Metric.ball (0 : Space3) (k0 : ℝ)) := by
          refine ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact Nat.lt_floor_add_one ‖tx.2‖), ?_⟩
          split_ifs with h0
          · exact Set.notMem_empty _
          · simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact Nat.floor_le (norm_nonneg _)
        rw [tsum_eq_single k0]
        · simp [Set.indicator, hk0_mem]
        · intro n hn
          have hnot : tx.2 ∉ Metric.ball (0 : Space3) ((n : ℝ) + 1) \ (if n = 0 then ∅ else Metric.ball (0 : Space3) (n : ℝ)) := by
            rintro ⟨h1, h2⟩
            rw [Metric.mem_ball, dist_zero_right] at h1
            rcases lt_or_gt_of_ne hn with hlt | hgt
            · have : (n : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith [Nat.floor_le (norm_nonneg tx.2)]
            · have hn0' : n ≠ 0 := by omega
              simp only [hn0', ↓reduceIte, Metric.mem_ball, dist_zero_right, not_lt] at h2
              have : (k0 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith [Nat.lt_floor_add_one ‖tx.2‖]
          simp [Set.indicator, hnot]
      -- Even simpler: `tendsto_ae` of `1_{B_{n+1}} z` gives `aestronglyMeasurable_of_tendsto_ae`!
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (f := fun n : ℕ => Set.indicator (Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1)) (fun tx : ℝ × Space3 => z tx.1 tx.2)) ?_ ?_
      · intro n
        have hrest : ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)).restrict
            (Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1)) =
            (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) ((n : ℝ) + 1))) := by
          rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_ball),
            Set.prod_inter_prod, Set.univ_inter, Set.inter_univ, Measure.prod_restrict]
        exact (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod measurableSet_ball)).mpr
          (by rw [hrest]; exact (hz_mem ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable)
      · refine Filter.Eventually.of_forall fun tx => ?_
        obtain ⟨N0, hN0⟩ := exists_nat_gt ‖tx.2‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N0] with n hn
        have hmem : tx ∈ Set.univ ×ˢ Metric.ball (0 : Space3) ((n : ℝ) + 1) :=
          ⟨trivial, Metric.mem_ball.mpr (by rw [dist_zero_right]; have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)⟩
        simp [Set.indicator, hmem]
    have huStar_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => uStar c tx.1 tx.2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) := by
      have h1 : μ01 = (volume : Measure (ℝ × Space3)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
        dsimp [μ01]; rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
      change AEStronglyMeasurable (fun tx : ℝ × Space3 => uStar c tx.1 tx.2) μ01
      rw [h1]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
      unfold uStar
      have hsr : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
        (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun tx htx => (Real.sqrt_pos.mpr htx.1.1).ne'
      exact hsr.smul (c.U_smooth.continuous.comp_continuousOn (hsr.smul continuous_snd.continuousOn))
    have hind : (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) =
        Set.indicator (Set.Ioo σ s_star ×ˢ (Set.univ : Set Space3)) (fun tx => linearDriftTensor c z tx.1 tx.2 i k) := by
      ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ s_star <;> simp only [G_lim_ext, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
    rw [hind, aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
    have hsub01 : Set.Ioo σ s_star ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hσ_nn (le_trans hs_le_S hS_le1)
    have hsubσS : Set.Ioo σ s_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hs_le_S
    have hrest : μ01.restrict (Set.Ioo σ s_star ×ˢ Set.univ) =
        (volume.restrict (Set.Ioo σ s_star)).prod (volume : Measure Space3) := by
      dsimp [μ01]
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.restrict_prod_eq_prod_univ]
    rw [hrest]
    have hz_m := hz_meas_all.mono_measure (Measure.prod_mono (Measure.restrict_mono hsubσS le_rfl) le_rfl)
    have hu_m := huStar_m.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub01 le_rfl) le_rfl)
    have hzi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_m
    have hzk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hz_m
    have hui := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hu_m
    have huk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hu_m
    exact (hui.mul hzk).add (hzi.mul huk)
  -- Step A: For ANY `0 < δ < 1` and `R > 0`, `G_j_ext j → G_lim_ext` strongly in `L²((δ, 1) × B_R)`!
  rcases rescaled_V_uniform_conv c θ cfg i0 with ⟨r_cut, hr_cut, _, hV_err⟩
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  have hconv_pos_strip : ∀ (δ R : ℝ), 0 < δ → δ < 1 → 0 < R → ∀ i k : Fin 3,
      MemLp (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo δ 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
      Filter.Tendsto (fun j => ∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R,
        (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2) Filter.atTop (nhds 0) := by
    intro δ R hδ hδ1 hR i k
    let μδR := (volume.restrict (Set.Ioo δ 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))
    have hR1 : 1 ≤ max R 1 := le_max_right R 1
    -- `uStar` is bounded by `CU / √δ` on `(δ, 1) × ℝ³`!
    have hu_bd_δ : ∀ s ∈ Set.Ioo δ 1, ∀ y : Space3, ‖uStar c s y‖ ≤ CU / Real.sqrt δ := fun s hs y => by
      have hs_pos : 0 < s := lt_trans hδ hs.1
      unfold uStar; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s))]
      have h1 := hU_bd ((Real.sqrt s)⁻¹ • y)
      have h2 : CU / (1 + ‖(Real.sqrt s)⁻¹ • y‖) ≤ CU := div_le_self hCU.le (by linarith [norm_nonneg ((Real.sqrt s)⁻¹ • y)])
      calc (Real.sqrt s)⁻¹ * ‖c.U ((Real.sqrt s)⁻¹ • y)‖ ≤ (Real.sqrt s)⁻¹ * CU := mul_le_mul_of_nonneg_left (le_trans h1 h2) (inv_nonneg.mpr (Real.sqrt_nonneg s))
        _ ≤ (Real.sqrt δ)⁻¹ * CU := mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hs.1.le)) hCU.le
        _ = CU / Real.sqrt δ := by rw [div_eq_inv_mul]
    -- `G_lim_ext ∈ L²((δ, 1) × B_R)`.
    have hGlim_δR : MemLp (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) 2 μδR := by
      have hzm_01 : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0) 2
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0) =
            Set.indicator (Set.Ioo σ s_star ×ˢ (Set.univ : Set Space3)) (fun tx => z tx.1 tx.2) := by
          ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ s_star <;> simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hsub01 : Set.Ioo σ s_star ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hσ_nn (le_trans hs_le_S hS_le1)
        have hsubσS : Set.Ioo σ s_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hs_le_S
        have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
            (Set.Ioo σ s_star ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo σ s_star)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact (hz_mem R hR).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubσS le_rfl) le_rfl)
      have hzm_δ := hzm_01.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hδ.le) le_rfl) le_rfl)
      refine (hzm_δ.norm.const_mul (2 * (CU / Real.sqrt δ))).mono'
        ((hGlim_meas i k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hδ.le) le_rfl) Measure.restrict_le_self)) ?_
      have hae_s : ∀ᵐ tx ∂μδR, tx.1 ∈ Set.Ioo δ 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hae_s] with tx htx
      change |G_lim_ext tx.1 tx.2 i k| ≤ 2 * (CU / Real.sqrt δ) * ‖if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0‖
      by_cases hs : tx.1 ∈ Set.Ioo σ s_star
      · simp only [G_lim_ext, hs, ↓reduceIte, linearDriftTensor, outerProd]
        have hu := hu_bd_δ tx.1 htx tx.2
        have h1 : |uStar c tx.1 tx.2 i * z tx.1 tx.2 k| ≤ (CU / Real.sqrt δ) * ‖z tx.1 tx.2‖ := by
          rw [abs_mul]; exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (uStar c tx.1 tx.2) i) hu)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z tx.1 tx.2) k) (abs_nonneg _) (by positivity)
        have h2 : |z tx.1 tx.2 i * uStar c tx.1 tx.2 k| ≤ (CU / Real.sqrt δ) * ‖z tx.1 tx.2‖ := by
          rw [abs_mul, mul_comm]; exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (uStar c tx.1 tx.2) k) hu)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z tx.1 tx.2) i) (abs_nonneg _) (by positivity)
        linarith [abs_add_le (uStar c tx.1 tx.2 i * z tx.1 tx.2 k) (z tx.1 tx.2 i * uStar c tx.1 tx.2 k)]
      · simp only [G_lim_ext, hs, ↓reduceIte, abs_zero, norm_zero, mul_zero, le_rfl]
    refine ⟨hGlim_δR, ?_⟩
    -- On `(δ, 1) × B_R`, split `G_j_ext - G_lim_ext` into:
    -- (a) `1_{(σ_j, s_j)} (z_j ⊗ (V_j - u_*) + (V_j - u_*) ⊗ z_j)` -> `O((r_j^{2λ} + r_j)²)`
    -- (b) `(1_{(σ_j, s_j)} z_j - 1_{(σ, s_*)} z) ⊗ u_* + u_* ⊗ (...)` -> `≤ 2 (CU/√δ)² ‖1_{(σ_j, s_j)} z_j - 1_{(σ, s_*)} z‖²`
    -- (c) `1_{(σ_j, s_j)} D_sc_j` -> `≤ C_D r_j^{2 - 2d}`!
    rcases hV_err δ R hδ hR with ⟨C_err, hC_err, hV_unif⟩
    have hz_sub_tend : Filter.Tendsto (fun j =>
        ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
          ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
           (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2) Filter.atTop (nhds 0) := by
      -- Compare `1_{(σ_j, s_j)} z_j - 1_{(σ, s_*)} z` against `1_{[σ_j, S_j]} z_j - 1_{[σ, S]} z` plus the indicator difference `|1_{(σ_j, s_j)} - 1_{(σ, s_*)}|`!
      have hsymm_tend : Filter.Tendsto (fun j =>
          2 * (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
            ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
          2 * (∫ s in Set.Ioo (0 : ℝ) 1,
            (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
             else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2)))
          Filter.atTop (nhds 0) := by
        have h1 := (hz_strong R hR).const_mul 2
        have hz_sq_01 : IntegrableOn (fun s => ∫ y in Metric.ball (0 : Space3) R,
            ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
          have hz_i := (memLp_two_iff_integrable_sq_norm (hz_mem R hR).aestronglyMeasurable).mp (hz_mem R hR) |>.integral_prod_left
          have hind : (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
              Set.indicator (Set.Ioo σ S) (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2) := by
            have hne_end : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ ∧ s ≠ S := by
              have h0 : volume ({σ, S} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
              have h1 : ∀ᵐ s : ℝ, s ∉ ({σ, S} : Set ℝ) := by
                rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h0
              filter_upwards [ae_restrict_of_ae h1] with s hs
              exact ⟨fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
            filter_upwards [hne_end] with s ⟨hns1, hns2⟩
            by_cases h : s ∈ Set.Ioo σ S
            · simp [Set.indicator, h, Set.Ioo_subset_Icc_self h]
            · have hnot : s ∉ Set.Icc σ S := fun hc => h ⟨lt_of_le_of_ne hc.1 hns1.symm, lt_of_le_of_ne hc.2 hns2⟩
              simp [Set.indicator, h, hnot]
          refine ((integrable_indicator_iff measurableSet_Ioo).mpr hz_i).integrableOn.congr_fun_ae ?_
          exact hind.symm
        have h2 : Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1,
            (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
             else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2))
            Filter.atTop (nhds 0) := by
          have h0 : Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1,
              (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
               else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2))
              Filter.atTop (nhds (∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ))) := by
            refine tendsto_integral_of_dominated_convergence
              (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) ?_ hz_sq_01 ?_ ?_
            · intro j
              have hm_set : MeasurableSet { s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star } := by
                have heq : { s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star } =
                    (Set.Ioo (σ_seq j) (s_seq j) ∩ Set.Ioo σ s_star) ∪ ((Set.Ioo (σ_seq j) (s_seq j))ᶜ ∩ (Set.Ioo σ s_star)ᶜ) := by
                  ext s; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
                rw [heq]; exact (measurableSet_Ioo.inter measurableSet_Ioo).union (measurableSet_Ioo.compl.inter measurableSet_Ioo.compl)
              have hind_eq : (fun s => if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
                  else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) =
                  Set.indicator ({ s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star })ᶜ
                    (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
                ext s; by_cases hs : (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) <;>
                  simp only [Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, hs, not_true_eq_false, not_false_eq_true, ↓reduceIte]
              rw [hind_eq]; exact hz_sq_01.aestronglyMeasurable.indicator hm_set.compl
            · intro j; filter_upwards with s
              by_cases hs : (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star)
              · simp only [hs, ↓reduceIte, norm_zero]; exact integral_nonneg fun _ => sq_nonneg _
              · simp only [hs, ↓reduceIte]; rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
            · have hne_end : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ ∧ s ≠ s_star := by
                have h0 : volume ({σ, s_star} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
                have h1 : ∀ᵐ s : ℝ, s ∉ ({σ, s_star} : Set ℝ) := by
                  rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h0
                filter_upwards [ae_restrict_of_ae h1] with s hs
                exact ⟨fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
              filter_upwards [hne_end] with s ⟨hns1, hns2⟩
              refine tendsto_const_nhds.congr' ?_
              by_cases hmem : s ∈ Set.Ioo σ s_star
              · filter_upwards [hσ_tend.eventually (gt_mem_nhds hmem.1), hs_tend.eventually (lt_mem_nhds hmem.2)] with j hj1 hj2
                have hm_j : s ∈ Set.Ioo (σ_seq j) (s_seq j) := ⟨hj1, hj2⟩
                simp [hmem, hm_j]
              · have hcase : s < σ ∨ s_star < s := by
                  rcases lt_or_gt_of_ne hns1 with hlt | hgt
                  · exact Or.inl hlt
                  · rcases lt_or_gt_of_ne hns2 with hlt2 | hgt2
                    · exact absurd ⟨hgt, hlt2⟩ hmem
                    · exact Or.inr hgt2
                rcases hcase with hlt | hgt
                · filter_upwards [hσ_tend.eventually (lt_mem_nhds hlt)] with j hj
                  have hm_j : s ∉ Set.Ioo (σ_seq j) (s_seq j) := fun h => by linarith [h.1]
                  simp [hmem, hm_j]
                · filter_upwards [hs_tend.eventually (gt_mem_nhds hgt)] with j hj
                  have hm_j : s ∉ Set.Ioo (σ_seq j) (s_seq j) := fun h => by linarith [h.2]
                  simp [hmem, hm_j]
          simpa using h0
        simpa using h1.add (h2.const_mul 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsymm_tend
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun j => ?_)
      have hdom_s : IntegrableOn (fun s =>
          2 * (∫ y in Metric.ball (0 : Space3) R,
            ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
          2 * (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
             else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2)) (Set.Ioo (0 : ℝ) 1) := by
        -- Both summands are integrable on `(0, 1)`.
        have h1_int : IntegrableOn (fun s => ∫ y in Metric.ball (0 : Space3) R,
            ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
          have ha_m : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) 2
              ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
            have hsub := Set.Ioo_subset_Ioo (hdom_j j).1.le (hdom_j j).2.2
            have hae : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) =ᵐ[(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))]
                Set.indicator (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
              have hne : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ_seq j ∧ s ≠ S_seq j := by
                have h0 : volume ({σ_seq j, S_seq j} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
                filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ∉ ({σ_seq j, S_seq j} : Set ℝ) by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h0)] with s hs
                exact ⟨fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
              filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with tx ⟨h1, h2⟩
              by_cases hs : tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j)
              · simp [Set.indicator, hs, Set.Ioo_subset_Icc_self hs]
              · have hnot : tx.1 ∉ Set.Icc (σ_seq j) (S_seq j) := fun hc => hs ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
                simp [Set.indicator, hs, hnot]
            refine MemLp.ae_eq hae.symm ?_
            rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
            have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
                (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) =
                (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
              rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
                Set.prod_inter_prod, Set.inter_eq_left.mpr hsub, Set.univ_inter, ← Measure.prod_restrict]
            rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
          have hb_m : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) 2
              ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
            have hsub := Set.Ioo_subset_Ioo hσ_nn hS_le1
            have hae : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) =ᵐ[(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))]
                Set.indicator (Set.Ioo σ S ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
              have hne : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ ∧ s ≠ S := by
                have h0 : volume ({σ, S} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
                filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ∉ ({σ, S} : Set ℝ) by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h0)] with s hs
                exact ⟨fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
              filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with tx ⟨h1, h2⟩
              by_cases hs : tx.1 ∈ Set.Ioo σ S
              · simp [Set.indicator, hs, Set.Ioo_subset_Icc_self hs]
              · have hnot : tx.1 ∉ Set.Icc σ S := fun hc => hs ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
                simp [Set.indicator, hs, hnot]
            refine MemLp.ae_eq hae.symm ?_
            rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
            have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
                (Set.Ioo σ S ×ˢ Set.univ) =
                (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
              rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
                Set.prod_inter_prod, Set.inter_eq_left.mpr hsub, Set.univ_inter, ← Measure.prod_restrict]
            rw [hrest]; exact hz_mem R hR
          exact ((memLp_two_iff_integrable_sq_norm (ha_m.sub hb_m).aestronglyMeasurable).mp (ha_m.sub hb_m)).integral_prod_left
        have h2_int : IntegrableOn (fun s => if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
            else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
          have hz_sq_01 : IntegrableOn (fun s => ∫ y in Metric.ball (0 : Space3) R,
              ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
            have hz_i := ((memLp_two_iff_integrable_sq_norm (hz_mem R hR).aestronglyMeasurable).mp (hz_mem R hR)).integral_prod_left
            refine ((integrable_indicator_iff measurableSet_Ioo).mpr hz_i).integrableOn.congr_fun_ae ?_
            have hne : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ ∧ s ≠ S := by
              have h0 : volume ({σ, S} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
              filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ∉ ({σ, S} : Set ℝ) by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h0)] with s hs
              exact ⟨fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
            filter_upwards [hne] with s ⟨h1, h2⟩
            by_cases h : s ∈ Set.Ioo σ S
            · simp [Set.indicator, h, Set.Ioo_subset_Icc_self h]
            · have hnot : s ∉ Set.Icc σ S := fun hc => h ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
              simp [Set.indicator, h, hnot]
          have hm_set : MeasurableSet { s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star } := by
            have heq : { s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star } =
                (Set.Ioo (σ_seq j) (s_seq j) ∩ Set.Ioo σ s_star) ∪ ((Set.Ioo (σ_seq j) (s_seq j))ᶜ ∩ (Set.Ioo σ s_star)ᶜ) := by
              ext s; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
            rw [heq]; exact (measurableSet_Ioo.inter measurableSet_Ioo).union (measurableSet_Ioo.compl.inter measurableSet_Ioo.compl)
          have hind_eq : (fun s => if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
              else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) =
              Set.indicator ({ s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star })ᶜ
                (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
            ext s; by_cases hs : (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) <;>
              simp only [Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, hs, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          refine hz_sq_01.mono' (by rw [hind_eq]; exact hz_sq_01.aestronglyMeasurable.indicator hm_set.compl) ?_
          filter_upwards with s
          by_cases hs : (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star)
          · simp only [hs, ↓reduceIte, norm_zero]; exact integral_nonneg fun _ => sq_nonneg _
          · simp only [hs, ↓reduceIte]; rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        exact (h1_int.const_mul 2).add (h2_int.const_mul 2)
      -- Clean pointwise inequality on `(0, 1) × B_R` (working directly on the product integral avoids per-slice integrability!):
      have hsub_mem_j : ∀ j, MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) 2
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := fun j => by
        have hsub01 := Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hs_mem_j j).2 (hdom_j j).2.2)
        have hsubS : Set.Ioo (σ_seq j) (s_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hs_mem_j j).2
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) =
            Set.indicator (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
          ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (s_seq j) <;> simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
            (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo (σ_seq j) (s_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) Measure.restrict_le_self)
      have hsub_mem_lim : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0) 2
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
        have hsub01 := Set.Ioo_subset_Ioo hσ_nn (le_trans hs_le_S hS_le1)
        have hsubS : Set.Ioo σ s_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hs_le_S
        have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0) =
            Set.indicator (Set.Ioo σ s_star ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
          ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ s_star <;> simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
        rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
            (Set.Ioo σ s_star ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo σ s_star)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact (hz_mem R hR).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
      have hlhs_prod := (memLp_two_iff_integrable_sq_norm ((hsub_mem_j j).sub hsub_mem_lim).aestronglyMeasurable).mp
        ((hsub_mem_j j).sub hsub_mem_lim)
      have ha_m : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) 2
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
        have hsub := Set.Ioo_subset_Ioo (hdom_j j).1.le (hdom_j j).2.2
        have hae : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) =ᵐ[(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))]
            Set.indicator (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
          have hne : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ_seq j ∧ s ≠ S_seq j := by
            have h0 : volume ({σ_seq j, S_seq j} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
            filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ∉ ({σ_seq j, S_seq j} : Set ℝ) by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h0)] with s hs
            exact ⟨fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with tx ⟨h1, h2⟩
          by_cases hs : tx.1 ∈ Set.Ioo (σ_seq j) (S_seq j)
          · simp [Set.indicator, hs, Set.Ioo_subset_Icc_self hs]
          · have hnot : tx.1 ∉ Set.Icc (σ_seq j) (S_seq j) := fun hc => hs ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
            simp [Set.indicator, hs, hnot]
        refine MemLp.ae_eq hae.symm ?_
        rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest_a : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
            (Set.Ioo (σ_seq j) (S_seq j) ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest_a]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hb_m : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) 2
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
        have hsub := Set.Ioo_subset_Ioo hσ_nn hS_le1
        have hae : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0) =ᵐ[(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))]
            Set.indicator (Set.Ioo σ S ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
          have hne : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ≠ σ ∧ s ≠ S := by
            have h0 : volume ({σ, S} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
            filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ∉ ({σ, S} : Set ℝ) by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h0)] with s hs
            exact ⟨fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with tx ⟨h1, h2⟩
          by_cases hs : tx.1 ∈ Set.Ioo σ S
          · simp [Set.indicator, hs, Set.Ioo_subset_Icc_self hs]
          · have hnot : tx.1 ∉ Set.Icc σ S := fun hc => hs ⟨lt_of_le_of_ne hc.1 h1.symm, lt_of_le_of_ne hc.2 h2⟩
            simp [Set.indicator, hs, hnot]
        refine MemLp.ae_eq hae.symm ?_
        rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
        have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
            (Set.Ioo σ S ×ˢ Set.univ) =
            (volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.inter_eq_left.mpr hsub, Set.univ_inter, ← Measure.prod_restrict]
        rw [hrest]; exact hz_mem R hR
      have hrhs1_prod : Integrable (fun tx : ℝ × Space3 =>
          ‖(if tx.1 ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j tx.1 tx.2 else 0) -
           (if tx.1 ∈ Set.Icc σ S then z tx.1 tx.2 else 0)‖ ^ 2)
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
        (memLp_two_iff_integrable_sq_norm (ha_m.sub hb_m).aestronglyMeasurable).mp (ha_m.sub hb_m)
      have hrhs2_prod := (memLp_two_iff_integrable_sq_norm hb_m.aestronglyMeasurable).mp hb_m
      have hpt_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          ∫ y in Metric.ball (0 : Space3) R,
            ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2 ≤
          2 * (∫ y in Metric.ball (0 : Space3) R,
            ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
          2 * (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
             else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
        filter_upwards [(integrable_prod_iff hlhs_prod.aestronglyMeasurable).mp hlhs_prod |>.1,
          (integrable_prod_iff hrhs1_prod.aestronglyMeasurable).mp hrhs1_prod |>.1,
          (integrable_prod_iff hrhs2_prod.aestronglyMeasurable).mp hrhs2_prod |>.1] with s h1s h2s h3s
        by_cases h1 : s ∈ Set.Ioo (σ_seq j) (s_seq j)
        · have h1c : s ∈ Set.Icc (σ_seq j) (S_seq j) := ⟨h1.1.le, le_trans h1.2.le (hs_mem_j j).2⟩
          by_cases h2 : s ∈ Set.Ioo σ s_star
          · have h2c : s ∈ Set.Icc σ S := ⟨h2.1.le, le_trans h2.2.le hs_le_S⟩
            simp only [h1, h2, h1c, h2c, ↓reduceIte, iff_self, mul_zero, add_zero]
            linarith [integral_nonneg (μ := volume.restrict (Metric.ball (0 : Space3) R)) fun y : Space3 => sq_nonneg ‖z_rep j s y - z s y‖]
          · simp only [h1, h2, h1c, ↓reduceIte, sub_zero, true_iff]
            have h1s' : IntegrableOn (fun y : Space3 => ‖z_rep j s y‖ ^ 2) (Metric.ball (0 : Space3) R) := by
              simpa only [IntegrableOn, Pi.sub_apply, h1, h2, ↓reduceIte, sub_zero] using h1s
            have h2s' : IntegrableOn (fun y : Space3 => ‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) (Metric.ball (0 : Space3) R) := by
              simpa only [IntegrableOn, h1c, ↓reduceIte] using h2s
            calc ∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y‖ ^ 2
                ≤ ∫ y in Metric.ball (0 : Space3) R, (2 * ‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2 +
                    2 * ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
                  refine integral_mono h1s' ((h2s'.const_mul 2).add (h3s.const_mul 2)) fun y => ?_
                  have htri : ‖z_rep j s y‖ ≤ ‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ + ‖if s ∈ Set.Icc σ S then z s y else 0‖ := by
                    calc ‖z_rep j s y‖ = ‖(z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)) + (if s ∈ Set.Icc σ S then z s y else 0)‖ := by abel_nf
                      _ ≤ _ := norm_add_le _ _
                  nlinarith [sq_nonneg (‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ - ‖if s ∈ Set.Icc σ S then z s y else 0‖),
                    norm_nonneg (z_rep j s y), norm_nonneg (z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)),
                    norm_nonneg (if s ∈ Set.Icc σ S then z s y else 0)]
              _ = 2 * (∫ y in Metric.ball (0 : Space3) R, ‖z_rep j s y - (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
                  2 * (∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
                  rw [integral_add (h2s'.const_mul 2) (h3s.const_mul 2), integral_const_mul, integral_const_mul]
        · by_cases h2 : s ∈ Set.Ioo σ s_star
          · have h2c : s ∈ Set.Icc σ S := ⟨h2.1.le, le_trans h2.2.le hs_le_S⟩
            simp only [h1, h2, h2c, ↓reduceIte, zero_sub, norm_neg, false_iff, not_true_eq_false]
            linarith [integral_nonneg (μ := volume.restrict (Metric.ball (0 : Space3) R)) fun y : Space3 => sq_nonneg ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) - z s y‖,
              integral_nonneg (μ := volume.restrict (Metric.ball (0 : Space3) R)) fun y : Space3 => sq_nonneg ‖z s y‖]
          · simp only [h1, h2, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero, iff_self, mul_zero, add_zero]
            exact mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _)
      calc ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
              ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
               (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2
          ≤ ∫ s in Set.Ioo (0 : ℝ) 1,
              (2 * (∫ y in Metric.ball (0 : Space3) R,
                ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
                 (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
              2 * (if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
                else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2)) :=
            integral_mono_ae hlhs_prod.integral_prod_left hdom_s hpt_ae
        _ = 2 * (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
              ‖(if s ∈ Set.Icc (σ_seq j) (S_seq j) then z_rep j s y else 0) -
               (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2) +
            2 * (∫ s in Set.Ioo (0 : ℝ) 1,
              if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
              else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
            have h1_i := hrhs1_prod.integral_prod_left
            have h2_i : IntegrableOn (fun s => if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
                else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
              have hm_set : MeasurableSet { s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star } := by
                have heq : { s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star } =
                    (Set.Ioo (σ_seq j) (s_seq j) ∩ Set.Ioo σ s_star) ∪ ((Set.Ioo (σ_seq j) (s_seq j))ᶜ ∩ (Set.Ioo σ s_star)ᶜ) := by
                  ext s; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
                rw [heq]; exact (measurableSet_Ioo.inter measurableSet_Ioo).union (measurableSet_Ioo.compl.inter measurableSet_Ioo.compl)
              have hind_eq : (fun s => if (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) then (0 : ℝ)
                  else ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) =
                  Set.indicator ({ s : ℝ | s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star })ᶜ
                    (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Icc σ S then z s y else 0‖ ^ 2) := by
                ext s; by_cases hs : (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star) <;>
                  simp only [Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, hs, not_true_eq_false, not_false_eq_true, ↓reduceIte]
              refine hrhs2_prod.integral_prod_left.mono' (by rw [hind_eq]; exact hrhs2_prod.integral_prod_left.aestronglyMeasurable.indicator hm_set.compl) ?_
              filter_upwards with s
              by_cases hs : (s ∈ Set.Ioo (σ_seq j) (s_seq j) ↔ s ∈ Set.Ioo σ s_star)
              · simp only [hs, ↓reduceIte, norm_zero]; exact integral_nonneg fun _ => sq_nonneg _
              · simp only [hs, ↓reduceIte]; rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
            rw [integral_add (h1_i.const_mul 2) (h2_i.const_mul 2), integral_const_mul, integral_const_mul]
    -- Now bound `∫_δ^1 ∫_{B_R} (G_j_ext - G_lim_ext)²` for sufficiently large `j` (`r_j * R ≤ r_cut ∧ r_j ≤ r_cut`)!
    have hev_small : ∀ᶠ j in Filter.atTop, r j * R ≤ r_cut ∧ r j ≤ r_cut := by
      have h1 : Filter.Tendsto (fun j => r j * R) Filter.atTop (nhds 0) := by simpa using hr_tend.mul_const R
      exact (h1.eventually (gt_mem_nhds hr_cut)).and (hr_tend.eventually (gt_mem_nhds hr_cut)) |>.mono fun j hj => ⟨hj.1.le, hj.2.le⟩
    have hrhs_tend : Filter.Tendsto (fun j =>
        12 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * (M ^ 2 * (max R 1) ^ (2 * d)) +
        12 * (CU / Real.sqrt δ) ^ 2 * (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
          ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
           (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2) +
        3 * C_D * (r j) ^ (2 - 2 * d)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j => (r j) ^ (2 * c.lam) + r j) Filter.atTop (nhds 0) := by
        have ha := ((Real.continuous_rpow_const (by linarith [c.lam_bounds.1] : 0 ≤ 2 * c.lam)).tendsto 0).comp hr_tend
        rw [Real.zero_rpow (by linarith [c.lam_bounds.1])] at ha
        simpa using ha.add hr_tend
      have h1' : Filter.Tendsto (fun j => 12 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * (M ^ 2 * (max R 1) ^ (2 * d))) Filter.atTop (nhds 0) := by
        simpa using (((h1.const_mul C_err).pow 2).const_mul 12).mul_const (M ^ 2 * (max R 1) ^ (2 * d))
      have h2' : Filter.Tendsto (fun j => 12 * (CU / Real.sqrt δ) ^ 2 *
          (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
            ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2)) Filter.atTop (nhds 0) := by
        simpa using hz_sub_tend.const_mul (12 * (CU / Real.sqrt δ) ^ 2)
      have h3' : Filter.Tendsto (fun j => 3 * C_D * (r j) ^ (2 - 2 * d)) Filter.atTop (nhds 0) := by
        have ha := ((Real.continuous_rpow_const h2_2d_pos.le).tendsto 0).comp hr_tend
        rw [Real.zero_rpow h2_2d_pos.ne'] at ha
        simpa using ha.const_mul (3 * C_D)
      simpa using (h1'.add h2').add h3'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    filter_upwards [hev_small] with j ⟨hrR, hr1⟩
    let D_j_ext : ℝ → Space3 → ℝ := fun s y =>
      if s ∈ Set.Ioo (σ_seq j) (s_seq j) then (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) i k else 0
    have hGj_δR : MemLp (fun tx : ℝ × Space3 => G_j_ext j tx.1 tx.2 i k) 2 μδR :=
      (hGj_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hδ.le) le_rfl) Measure.restrict_le_self)
    have hdiff_sq : Integrable (fun tx : ℝ × Space3 => (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k) ^ 2) μδR :=
      (memLp_two_iff_integrable_sq (hGj_δR.sub hGlim_δR).aestronglyMeasurable).mp (hGj_δR.sub hGlim_δR)
    -- Pointwise bound on `(δ, 1) × B_R`:
    have hz_j_01 : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) 2
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
      have hsub01 : Set.Ioo (σ_seq j) (s_seq j) ⊆ Set.Ioo (0 : ℝ) 1 :=
        Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hs_mem_j j).2 (hdom_j j).2.2)
      have hsubS : Set.Ioo (σ_seq j) (s_seq j) ⊆ Set.Ioo (σ_seq j) (S_seq j) := Set.Ioo_subset_Ioo_right (hs_mem_j j).2
      have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) =
          Set.indicator (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) (fun tx => z_rep j tx.1 tx.2) := by
        ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (s_seq j) <;>
          simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
      rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
      have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
          (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) =
          (volume.restrict (Set.Ioo (σ_seq j) (s_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
          Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
      rw [hrest]; exact (hz_rep_mem j).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) Measure.restrict_le_self)
    have hz_lim_01 : MemLp (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0) 2
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
      have hsub01 : Set.Ioo σ s_star ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hσ_nn (le_trans hs_le_S hS_le1)
      have hsubS : Set.Ioo σ s_star ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hs_le_S
      have hind : (fun tx : ℝ × Space3 => if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0) =
          Set.indicator (Set.Ioo σ s_star ×ˢ Set.univ) (fun tx => z tx.1 tx.2) := by
        ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo σ s_star <;>
          simp only [Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte]
      rw [hind, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
      have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))).restrict
          (Set.Ioo σ s_star ×ˢ Set.univ) =
          (volume.restrict (Set.Ioo σ s_star)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
          Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.prod_restrict]
      rw [hrest]; exact (hz_mem R hR).mono_measure (Measure.prod_mono (Measure.restrict_mono hsubS le_rfl) le_rfl)
    have hD_cont_all : ∀ p q : Fin 3, ContinuousOn
        (fun tx : ℝ × Space3 => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) p q)
        (Set.Ioo (σ_seq j) (s_seq j) ×ˢ (Set.univ : Set Space3)) := fun p q =>
      rescaled_multiDefectTensor_continuousOn c θ cfg (b j) (cfg.centers i0) (hr_pos j) (hdom_j j).1 p q
    have hD_int_and_bd : Integrable (fun tx : ℝ × Space3 => (D_j_ext tx.1 tx.2) ^ 2) μδR ∧
        ∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R, (D_j_ext s y) ^ 2 ≤ C_D * (r j) ^ (2 - 2 * d) := by
      have hm_D : AEStronglyMeasurable (fun tx : ℝ × Space3 => (D_j_ext tx.1 tx.2) ^ 2) μδR := by
        have hind : (fun tx : ℝ × Space3 => (D_j_ext tx.1 tx.2) ^ 2) =
            Set.indicator (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ)
              (fun tx => ((r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) i k) ^ 2) := by
          ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioo (σ_seq j) (s_seq j) <;>
            simp only [D_j_ext, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, hs, ↓reduceIte, zero_pow two_ne_zero]
        rw [hind, aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
        have h1 : μδR.restrict (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) =
            (volume : Measure (ℝ × Space3)).restrict ((Set.Ioo (σ_seq j) (s_seq j) ∩ Set.Ioo δ 1) ×ˢ Metric.ball (0 : Space3) R) := by
          dsimp [μδR]
          rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.univ_inter, Measure.volume_eq_prod]
        rw [h1]
        have hcont_on : ContinuousOn (fun tx : ℝ × Space3 => ((r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) i k) ^ 2)
            ((Set.Ioo (σ_seq j) (s_seq j) ∩ Set.Ioo δ 1) ×ˢ Metric.ball (0 : Space3) R) :=
          ((hD_cont_all i k).mono (Set.prod_mono Set.inter_subset_left (Set.subset_univ _))).pow 2
        exact hcont_on.aestronglyMeasurable ((measurableSet_Ioo.inter measurableSet_Ioo).prod measurableSet_ball)
      have hD_fin : ∫⁻ tx : ℝ × Space3, ENNReal.ofReal ((D_j_ext tx.1 tx.2) ^ 2) ∂μδR ≤
          ENNReal.ofReal (C_D * (r j) ^ (2 - 2 * d)) := by
        have hsub01 : Set.Ioo (σ_seq j) (s_seq j) ⊆ Set.Ioo (0 : ℝ) 1 :=
          Set.Ioo_subset_Ioo (hdom_j j).1.le (le_trans (hs_mem_j j).2 (hdom_j j).2.2)
        have h1 := hD_sc_int j (σ_seq j) (s_seq j) le_rfl (hs_mem_j j).1 (hs_mem_j j).2
        have hlen : s_seq j - σ_seq j ≤ 1 := by linarith [(hs_mem_j j).2, (hdom_j j).2.2, (hdom_j j).1]
        have hD_all : ∫ s in Set.Ioo (σ_seq j) (s_seq j), ∫ y : Space3,
            tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q) ≤
            C_D * (r j) ^ (2 - 2 * d) :=
          le_trans h1 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlen (mul_nonneg hC_D.le (Real.rpow_nonneg (hr_pos j).le _)))
        have hpt_lin : ∀ tx : ℝ × Space3, ENNReal.ofReal ((D_j_ext tx.1 tx.2) ^ 2) ≤
            Set.indicator (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ)
              (fun tx => ENNReal.ofReal (tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) p q))) tx := fun tx => by
          by_cases hs : tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j)
          · simp only [D_j_ext, hs, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, ↓reduceIte]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold tensorNormSq
            exact le_trans
              (Finset.single_le_sum
                (f := fun q : Fin 3 => ((r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) i q) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
              (Finset.single_le_sum
                (f := fun p : Fin 3 => ∑ q : Fin 3, ((r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) p q) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          · simp only [D_j_ext, hs, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, ↓reduceIte, zero_pow two_ne_zero, ENNReal.ofReal_zero]
            exact le_rfl
        rcases multiDefectTensor_L2_bound c θ cfg with ⟨C_D', _, hCD_sl⟩
        have hr2_le1 : (r j) ^ 2 ≤ 1 := by nlinarith [hr_pos j, hr_le1 j]
        have hslice_int : ∀ s ∈ Set.Ioo (σ_seq j) (s_seq j),
            Integrable (fun y : Space3 => tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q)) volume := fun s hs => by
          have hq_pos : 0 < (r j) ^ 2 * s := mul_pos (sq_pos_of_pos (hr_pos j)) (lt_trans (hdom_j j).1 hs.1)
          have hq_le1 : (r j) ^ 2 * s ≤ 1 := by
            have hs1 : s ≤ 1 := le_trans hs.2.le (le_trans (hs_mem_j j).2 (hdom_j j).2.2)
            nlinarith [sq_nonneg (r j), lt_trans (hdom_j j).1 hs.1]
          have hDs := (hCD_sl (b j) ((r j) ^ 2 * s) hq_pos hq_le1).1
          have hhorig : Integrable (fun x : Space3 => tensorNormSq (multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) x)) volume :=
            integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
              (memLp_two_iff_integrable_sq (hDs p q).aestronglyMeasurable).mp (hDs p q)
          have hpt : (fun y : Space3 => tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q)) =
              fun y => ((r j) ^ (2 - 2 * a)) ^ 2 * tensorNormSq (multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) := by
            ext y; unfold tensorNormSq; simp_rw [mul_pow, ← Finset.mul_sum]
          rw [hpt]; exact ((hhorig.comp_add_left (cfg.centers i0)).comp_smul (hr_pos j).ne').const_mul _
        have hm_t : AEStronglyMeasurable (fun tx : ℝ × Space3 => tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) p q))
            ((volume.restrict (Set.Ioo (σ_seq j) (s_seq j))).prod (volume : Measure Space3)) := by
          have hcont_t : ContinuousOn (fun tx : ℝ × Space3 => tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) p q))
              (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) :=
            continuousOn_finsetSum (Finset.univ : Finset (Fin 3)) fun p _ =>
              continuousOn_finsetSum (Finset.univ : Finset (Fin 3)) fun q _ => (hD_cont_all p q).pow 2
          have h1 : (volume.restrict (Set.Ioo (σ_seq j) (s_seq j))).prod (volume : Measure Space3) =
              (volume : Measure (ℝ × Space3)).restrict (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) := by
            rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
          rw [h1]; exact hcont_t.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
        calc ∫⁻ tx : ℝ × Space3, ENNReal.ofReal ((D_j_ext tx.1 tx.2) ^ 2) ∂μδR
            ≤ ∫⁻ tx : ℝ × Space3, Set.indicator (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ)
                (fun tx => ENNReal.ofReal (tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * tx.1) (cfg.centers i0 + r j • tx.2) p q))) tx ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) :=
              le_trans (lintegral_mono hpt_lin) (lintegral_mono' (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hδ.le) le_rfl) Measure.restrict_le_self) le_rfl)
          _ = ∫⁻ s in Set.Ioo (σ_seq j) (s_seq j), ∫⁻ y : Space3,
                ENNReal.ofReal (tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q)) := by
              rw [lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
              have hrest : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)).restrict (Set.Ioo (σ_seq j) (s_seq j) ×ˢ Set.univ) =
                  (volume.restrict (Set.Ioo (σ_seq j) (s_seq j))).prod (volume : Measure Space3) := by
                rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
                  Set.prod_inter_prod, Set.inter_eq_left.mpr hsub01, Set.univ_inter, ← Measure.restrict_prod_eq_prod_univ]
              rw [hrest, lintegral_prod]
              exact hm_t.aemeasurable.ennreal_ofReal
          _ = ∫⁻ s in Set.Ioo (σ_seq j) (s_seq j), ENNReal.ofReal (∫ y : Space3,
                tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q)) := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
              exact (ofReal_integral_eq_lintegral_ofReal (hslice_int s hs)
                (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
          _ ≤ ENNReal.ofReal (C_D * (r j) ^ (2 - 2 * d)) := by
              have hCD_t : IntegrableOn (fun s => ∫ y : Space3,
                  tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q))
                  (Set.Ioo (σ_seq j) (s_seq j)) := by
                have hpt_bd : ∀ s ∈ Set.Ioo (σ_seq j) (s_seq j), ∫ y : Space3,
                    tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q) ≤
                    C_D' * (r j) ^ (2 - 2 * d) := fun s hs => by
                  have hq_pos : 0 < (r j) ^ 2 * s := mul_pos (sq_pos_of_pos (hr_pos j)) (lt_trans (hdom_j j).1 hs.1)
                  have hq_le1 : (r j) ^ 2 * s ≤ 1 := by
                    have hs1 : s ≤ 1 := le_trans hs.2.le (le_trans (hs_mem_j j).2 (hdom_j j).2.2)
                    nlinarith [sq_nonneg (r j), lt_trans (hdom_j j).1 hs.1]
                  have hpt : (fun y : Space3 => tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q)) =
                      fun y => ((r j) ^ (2 - 2 * a)) ^ 2 * tensorNormSq (multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)) := by
                    ext y; unfold tensorNormSq; simp_rw [mul_pow, ← Finset.mul_sum]
                  rw [hpt, integral_const_mul,
                    space3_smul_integral (r j) (hr_pos j) (fun z => tensorNormSq (multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + z))),
                    smul_eq_mul, integral_add_left_eq_self (fun x => tensorNormSq (multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) x)) (cfg.centers i0)]
                  have hpow : ((r j) ^ (2 - 2 * a)) ^ 2 * (r j) ^ (-(3 : ℝ)) = (r j) ^ (2 - 2 * d) := by
                    rw [← Real.rpow_natCast ((r j) ^ _) 2, ← Real.rpow_mul (hr_pos j).le, ← Real.rpow_add (hr_pos j)]
                    congr 1; dsimp [d]; norm_num; ring
                  rw [← mul_assoc, hpow, mul_comm]; exact mul_le_mul_of_nonneg_right (hCD_sl (b j) _ hq_pos hq_le1).2 (Real.rpow_nonneg (hr_pos j).le _)
                refine (integrableOn_const_lt_top (C_D' * (r j) ^ (2 - 2 * d)) measure_Ioo_lt_top).mono' hm_t.integral_prod_right' ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                have hnn_s : 0 ≤ ∫ y : Space3, tensorNormSq (fun p q => (r j) ^ (2 - 2 * a) * multiDefectTensor c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y) p q) :=
                  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                rw [Real.norm_of_nonneg hnn_s]
                exact hpt_bd s hs
              rw [← ofReal_integral_eq_lintegral_ofReal hCD_t (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal hD_all
      have hD_int_δR : Integrable (fun tx : ℝ × Space3 => (D_j_ext tx.1 tx.2) ^ 2) μδR := by
        refine ⟨hm_D, ?_⟩
        rw [HasFiniteIntegral]
        have heq : (fun tx : ℝ × Space3 => ‖(D_j_ext tx.1 tx.2) ^ 2‖ₑ) = fun tx => ENNReal.ofReal ((D_j_ext tx.1 tx.2) ^ 2) :=
          funext fun tx => Real.enorm_eq_ofReal (sq_nonneg _)
        rw [heq]; exact lt_of_le_of_lt hD_fin ENNReal.ofReal_lt_top
      refine ⟨hD_int_δR, ?_⟩
      rw [← integral_prod _ hD_int_δR]
      rw [← ofReal_integral_eq_lintegral_ofReal hD_int_δR (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hD_fin
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_D.le (Real.rpow_nonneg (hr_pos j).le _))).mp hD_fin
    have hD_int_δR := hD_int_and_bd.1
    have hD_bd_δR := hD_int_and_bd.2
    have hpt_Gdiff : ∀ s ∈ Set.Ioo δ 1, ∀ y ∈ Metric.ball (0 : Space3) R,
        (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2 ≤
        12 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * ‖if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0‖ ^ 2 +
        12 * (CU / Real.sqrt δ) ^ 2 * ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
          (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2 +
        3 * (D_j_ext s y) ^ 2 := by
      intro s hs y hy
      let zj : Space3 := if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0
      let zl : Space3 := if s ∈ Set.Ioo σ s_star then z s y else 0
      let Vj : Space3 := r j • multiApproxProfile c θ cfg (b j) ((r j) ^ 2 * s) (cfg.centers i0 + r j • y)
      let U : Space3 := uStar c s y
      have hdecomp : G_j_ext j s y i k - G_lim_ext s y i k =
          (zj i * (Vj - U) k + (Vj - U) i * zj k) +
          ((zj - zl) i * U k + U i * (zj - zl) k) +
          D_j_ext s y := by
        dsimp [G_j_ext, G_lim_ext, D_j_ext, zj, zl, Vj, U, linearDriftTensor, outerProd]
        by_cases h1 : s ∈ Set.Ioo (σ_seq j) (s_seq j) <;> by_cases h2 : s ∈ Set.Ioo σ s_star <;>
          simp [h1, h2] <;> ring
      have hV_diff : ‖Vj - U‖ ≤ C_err * ((r j) ^ (2 * c.lam) + r j) :=
        hV_unif (b j) (r j) s y (hr_pos j) hrR hr1 hs.1.le hs.2.le hy
      have hU_b : ‖U‖ ≤ CU / Real.sqrt δ := hu_bd_δ s hs y
      have ht1 : (zj i * (Vj - U) k + (Vj - U) i * zj k) ^ 2 ≤ 4 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * ‖zj‖ ^ 2 := by
        have ha : |zj i * (Vj - U) k| ≤ C_err * ((r j) ^ (2 * c.lam) + r j) * ‖zj‖ := by
          rw [abs_mul, mul_comm]; exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Vj - U) k) hV_diff)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le zj i) (abs_nonneg _)
            (mul_nonneg hC_err.le (add_nonneg (Real.rpow_nonneg (hr_pos j).le _) (hr_pos j).le))
        have hb : |(Vj - U) i * zj k| ≤ C_err * ((r j) ^ (2 * c.lam) + r j) * ‖zj‖ := by
          rw [abs_mul]; exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Vj - U) i) hV_diff)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le zj k) (abs_nonneg _)
            (mul_nonneg hC_err.le (add_nonneg (Real.rpow_nonneg (hr_pos j).le _) (hr_pos j).le))
        have ha2 : (zj i * (Vj - U) k) ^ 2 ≤ (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * ‖zj‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have hb2 : ((Vj - U) i * zj k) ^ 2 ≤ (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * ‖zj‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        nlinarith [sq_nonneg (zj i * (Vj - U) k - (Vj - U) i * zj k)]
      have ht2 : ((zj - zl) i * U k + U i * (zj - zl) k) ^ 2 ≤ 4 * (CU / Real.sqrt δ) ^ 2 * ‖zj - zl‖ ^ 2 := by
        have ha : |(zj - zl) i * U k| ≤ (CU / Real.sqrt δ) * ‖zj - zl‖ := by
          rw [abs_mul, mul_comm]; exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U k) hU_b)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zj - zl) i) (abs_nonneg _) (by positivity)
        have hb : |U i * (zj - zl) k| ≤ (CU / Real.sqrt δ) * ‖zj - zl‖ := by
          rw [abs_mul]; exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U i) hU_b)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zj - zl) k) (abs_nonneg _) (by positivity)
        have ha2 : ((zj - zl) i * U k) ^ 2 ≤ (CU / Real.sqrt δ) ^ 2 * ‖zj - zl‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have hb2 : (U i * (zj - zl) k) ^ 2 ≤ (CU / Real.sqrt δ) ^ 2 * ‖zj - zl‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        nlinarith [sq_nonneg ((zj - zl) i * U k - U i * (zj - zl) k)]
      rw [hdecomp]
      nlinarith [sq_nonneg ((zj i * (Vj - U) k + (Vj - U) i * zj k) - ((zj - zl) i * U k + U i * (zj - zl) k)),
        sq_nonneg ((zj i * (Vj - U) k + (Vj - U) i * zj k) - D_j_ext s y),
        sq_nonneg (((zj - zl) i * U k + U i * (zj - zl) k) - D_j_ext s y)]
    have hzj_sq_bd : ∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R,
        ‖if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0‖ ^ 2 ≤ M ^ 2 * (max R 1) ^ (2 * d) := by
      have hsq := (memLp_two_iff_integrable_sq_norm hz_j_01.aestronglyMeasurable).mp hz_j_01
      have hsq_glob := (memLp_two_iff_integrable_sq_norm (hz_rep_mem j).aestronglyMeasurable).mp (hz_rep_mem j)
      have hae_sl_glob : ∀ᵐ s ∂(volume.restrict (Set.Ioo δ 1)),
          s ∈ Set.Ioo (σ_seq j) (s_seq j) → Integrable (fun y : Space3 => ‖z_rep j s y‖ ^ 2) volume := by
        have h1 := (integrable_prod_iff hsq_glob.aestronglyMeasurable).mp hsq_glob |>.1
        have h2 := (ae_restrict_iff' measurableSet_Ioo).mp h1
        filter_upwards [ae_restrict_of_ae h2] with s hs hs_mem
        exact hs ⟨hs_mem.1, lt_of_lt_of_le hs_mem.2 (hs_mem_j j).2⟩
      have hpt_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo δ 1)), ∫ y in Metric.ball (0 : Space3) R,
          ‖if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0‖ ^ 2 ≤ M ^ 2 * (max R 1) ^ (2 * d) := by
        filter_upwards [hae_sl_glob] with s hs_glob
        by_cases hs : s ∈ Set.Ioo (σ_seq j) (s_seq j)
        · simp only [hs, ↓reduceIte]
          have hsub : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (max R 1) := Metric.ball_subset_ball (le_max_left R 1)
          exact le_trans (setIntegral_mono_set (hs_glob hs).integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub))
            (hz_rep_ball j s ⟨hs.1.le, le_trans hs.2.le (hs_mem_j j).2⟩ (max R 1) hR1)
        · simp only [hs, ↓reduceIte, norm_zero, zero_pow two_ne_zero, integral_zero]
          exact mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (by positivity) _)
      have hconst_le : ∫ _ in Set.Ioo δ 1, (M ^ 2 * (max R 1) ^ (2 * d)) ≤ M ^ 2 * (max R 1) ^ (2 * d) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        nlinarith [mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (by positivity : 0 ≤ max R 1) (2 * d))]
      exact le_trans (integral_mono_ae (IntegrableOn.mono_set hsq.integral_prod_left (Set.Ioo_subset_Ioo_left hδ.le))
        (integrableOn_const_lt_top _ measure_Ioo_lt_top) hpt_s) hconst_le
    -- Integrate `hpt_Gdiff` over `μδR`!
    have hsq1 : Integrable (fun tx : ℝ × Space3 => ‖if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0‖ ^ 2) μδR :=
      ((memLp_two_iff_integrable_sq_norm hz_j_01.aestronglyMeasurable).mp hz_j_01).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hδ.le) le_rfl) le_rfl)
    have hsq2_01 : Integrable (fun tx : ℝ × Space3 =>
        ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) -
          (if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0)‖ ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
      (memLp_two_iff_integrable_sq_norm (hz_j_01.sub hz_lim_01).aestronglyMeasurable).mp (hz_j_01.sub hz_lim_01)
    have hsq2 : Integrable (fun tx : ℝ × Space3 =>
        ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) -
          (if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0)‖ ^ 2) μδR :=
      hsq2_01.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hδ.le) le_rfl) le_rfl)
    have h12_dom : Integrable (fun tx : ℝ × Space3 =>
        12 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * ‖if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0‖ ^ 2 +
        12 * (CU / Real.sqrt δ) ^ 2 * ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) -
          (if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0)‖ ^ 2) μδR :=
      (hsq1.const_mul _).add (hsq2.const_mul _)
    have hdom_δR : Integrable (fun tx : ℝ × Space3 =>
        12 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * ‖if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0‖ ^ 2 +
        12 * (CU / Real.sqrt δ) ^ 2 * ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) -
          (if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0)‖ ^ 2 +
        3 * (D_j_ext tx.1 tx.2) ^ 2) μδR :=
      h12_dom.add (hD_int_δR.const_mul 3)
    have hmono_δR : ∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2 ≤
        12 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 *
          (∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R, ‖if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0‖ ^ 2) +
        12 * (CU / Real.sqrt δ) ^ 2 *
          (∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R,
            ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) -
             (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2) +
        3 * (∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R, (D_j_ext s y) ^ 2) := by
      rw [← integral_prod _ hdiff_sq, ← integral_prod _ hsq1, ← integral_prod _ hsq2, ← integral_prod _ hD_int_δR]
      have hae_δR : ∀ᵐ tx ∂μδR, tx.1 ∈ Set.Ioo δ 1 ∧ tx.2 ∈ Metric.ball (0 : Space3) R :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball))
      calc ∫ tx : ℝ × Space3, (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k) ^ 2 ∂μδR
          ≤ ∫ tx : ℝ × Space3,
              (12 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2 * ‖if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0‖ ^ 2 +
              12 * (CU / Real.sqrt δ) ^ 2 * ‖(if tx.1 ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j tx.1 tx.2 else 0) -
                (if tx.1 ∈ Set.Ioo σ s_star then z tx.1 tx.2 else 0)‖ ^ 2 +
              3 * (D_j_ext tx.1 tx.2) ^ 2) ∂μδR :=
            integral_mono_ae hdiff_sq hdom_δR (hae_δR.mono fun tx htx => hpt_Gdiff tx.1 htx.1 tx.2 htx.2)
        _ = _ := by
            rw [integral_add h12_dom (hD_int_δR.const_mul 3),
              integral_add (hsq1.const_mul _) (hsq2.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul]
    have hsub_01_le : ∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R,
        ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) - (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2 ≤
        ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        ‖(if s ∈ Set.Ioo (σ_seq j) (s_seq j) then z_rep j s y else 0) - (if s ∈ Set.Ioo σ s_star then z s y else 0)‖ ^ 2 :=
      setIntegral_mono_set hsq2_01.integral_prod_left
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_left hδ.le))
    have ht1_le := mul_le_mul_of_nonneg_left hzj_sq_bd (by positivity : 0 ≤ 12 * (C_err * ((r j) ^ (2 * c.lam) + r j)) ^ 2)
    have ht2_le := mul_le_mul_of_nonneg_left hsub_01_le (by positivity : 0 ≤ 12 * (CU / Real.sqrt δ) ^ 2)
    have ht3_le := mul_le_mul_of_nonneg_left hD_bd_δR (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  -- Step B: Monotone convergence as `δ1 ↓ 0` gives `∫_0^{δ2} ∫_{B_R} (G_lim_ext s y i k)² ≤ C_G * M² * δ2^d` for EVERY `δ2 ∈ (0, 1]`!
  have hGlim_small_strip : ∀ (R δ2 : ℝ), 0 < R → 0 < δ2 → δ2 ≤ 1 → ∀ i k : Fin 3,
      MemLp (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo (0 : ℝ) δ2)).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
      ∫ s in Set.Ioo (0 : ℝ) δ2, ∫ y in Metric.ball (0 : Space3) R, (G_lim_ext s y i k) ^ 2 ≤
        C_G * M ^ 2 * δ2 ^ d := by
    intro R δ2 hR hδ2 hδ2_le1 i k
    -- For every `δ1 ∈ (0, δ2)`, strong `L²` convergence on `(δ1, 1) × B_R` restricts to `(δ1, δ2) × B_R`!
    have hstrip_bd : ∀ δ1 : ℝ, 0 < δ1 → δ1 < δ2 →
        ∫ s in Set.Ioo δ1 δ2, ∫ y in Metric.ball (0 : Space3) R, (G_lim_ext s y i k) ^ 2 ≤ C_G * M ^ 2 * δ2 ^ d := by
      intro δ1 hδ1 hδ12
      have hδ1_lt1 : δ1 < 1 := lt_of_lt_of_le hδ12 hδ2_le1
      have ⟨hGL_δ1, htend_δ1⟩ := hconv_pos_strip δ1 R hδ1 hδ1_lt1 hR i k
      let μ12 := (volume.restrict (Set.Ioo δ1 δ2)).prod (volume.restrict (Metric.ball (0 : Space3) R))
      have hsub12 : Set.Ioo δ1 δ2 ⊆ Set.Ioo δ1 1 := Set.Ioo_subset_Ioo_right hδ2_le1
      have hGL_12 := hGL_δ1.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub12 le_rfl) le_rfl)
      have hGj_12 : ∀ j, MemLp (fun tx : ℝ × Space3 => G_j_ext j tx.1 tx.2 i k) 2 μ12 := fun j =>
        (hGj_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hδ1.le hδ2_le1) le_rfl) Measure.restrict_le_self)
      let fL := hGL_12.toLp _
      let fJ : ℕ → MeasureTheory.Lp ℝ 2 μ12 := fun j => (hGj_12 j).toLp _
      have hdiff_tend : Filter.Tendsto (fun j => ‖fJ j - fL‖ ^ 2) Filter.atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_δ1
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun j => ?_)
        have hsq_12 : Integrable (fun tx : ℝ × Space3 => (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k) ^ 2)
            ((volume.restrict (Set.Ioo δ1 δ2)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
          (memLp_two_iff_integrable_sq ((hGj_12 j).sub hGL_12).aestronglyMeasurable).mp ((hGj_12 j).sub hGL_12)
        have hsq_δ1 : Integrable (fun tx : ℝ × Space3 => (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k) ^ 2)
            ((volume.restrict (Set.Ioo δ1 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
          (memLp_two_iff_integrable_sq (((hGj_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hδ1.le) le_rfl) Measure.restrict_le_self)).sub hGL_δ1).aestronglyMeasurable).mp
            (((hGj_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hδ1.le) le_rfl) Measure.restrict_le_self)).sub hGL_δ1)
        have heq1 : ‖fJ j - fL‖ ^ 2 = ∫ s in Set.Ioo δ1 δ2, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ hsq_12]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (fJ j) fL, (hGj_12 j).coeFn_toLp, hGL_12.coeFn_toLp] with tx h1 h2 h3
          dsimp only [fJ, fL] at h1 h2 h3 ⊢
          rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [heq1]
        exact setIntegral_mono_set hsq_δ1.integral_prod_left (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hsub12)
      have hnorm_lim : Filter.Tendsto (fun j => ‖fJ j‖ ^ 2) Filter.atTop (nhds (‖fL‖ ^ 2)) := by
        have hrt : Filter.Tendsto (fun j => ‖fJ j - fL‖) Filter.atTop (nhds 0) := by
          have h1 := (Real.continuous_sqrt.tendsto 0).comp hdiff_tend; rw [Real.sqrt_zero] at h1
          exact h1.congr fun j => Real.sqrt_sq (norm_nonneg _)
        exact ((tendsto_iff_norm_sub_tendsto_zero.mpr hrt).norm).pow 2
      have hfJ_le : ∀ j, ‖fJ j‖ ^ 2 ≤ C_G * (M ^ 2 * δ2 ^ d + (r j) ^ (2 - 2 * d)) := fun j => by
        have hsq_12 := (memLp_two_iff_integrable_sq (hGj_12 j).aestronglyMeasurable).mp (hGj_12 j)
        have hsq_01 : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_j_ext j tx.1 tx.2)) μ01 :=
          integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
            (memLp_two_iff_integrable_sq (hGj_mem j p q).aestronglyMeasurable).mp (hGj_mem j p q)
        have hsq_0δ2 := hsq_01.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hδ2_le1) le_rfl) le_rfl)
        have hsq_comp := ((memLp_two_iff_integrable_sq (hGj_mem j i k).aestronglyMeasurable).mp (hGj_mem j i k)).mono_measure
          (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hδ2_le1) le_rfl) le_rfl)
        have heq1 : ‖fJ j‖ ^ 2 = ∫ s in Set.Ioo δ1 δ2, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ hsq_12]
          exact integral_congr_ae ((hGj_12 j).coeFn_toLp.mono fun tx htx => by dsimp only [fJ] at htx ⊢; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
        rw [heq1]
        have hle1 : ∫ s in Set.Ioo δ1 δ2, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k) ^ 2 ≤
            ∫ s in Set.Ioo (0 : ℝ) δ2, ∫ y : Space3, tensorNormSq (G_j_ext j s y) := by
          have hstep1 : ∫ s in Set.Ioo δ1 δ2, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k) ^ 2 ≤
              ∫ s in Set.Ioo (0 : ℝ) δ2, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k) ^ 2 :=
            setIntegral_mono_set (hsq_comp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
              (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_left hδ1.le))
          have hstep2 : ∫ s in Set.Ioo (0 : ℝ) δ2, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k) ^ 2 ≤
              ∫ s in Set.Ioo (0 : ℝ) δ2, ∫ y : Space3, tensorNormSq (G_j_ext j s y) := by
            refine integral_mono_ae (hsq_comp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
              hsq_0δ2.integral_prod_left ?_
            filter_upwards [(integrable_prod_iff hsq_comp.aestronglyMeasurable).mp hsq_comp |>.1,
              (integrable_prod_iff hsq_0δ2.aestronglyMeasurable).mp hsq_0δ2 |>.1] with s hs1 hs2
            refine le_trans (setIntegral_le_integral hs1 (Filter.Eventually.of_forall fun _ => sq_nonneg _))
              (integral_mono hs1 hs2 fun y => ?_)
            unfold tensorNormSq
            exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
              (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          exact le_trans hstep1 hstep2
        exact le_trans hle1 (hGj_ts_bd j δ2 hδ2 hδ2_le1)
      have hrhs_lim : Filter.Tendsto (fun j => C_G * (M ^ 2 * δ2 ^ d + (r j) ^ (2 - 2 * d))) Filter.atTop (nhds (C_G * M ^ 2 * δ2 ^ d)) := by
        have hr0 := ((Real.continuous_rpow_const h2_2d_pos.le).tendsto 0).comp hr_tend
        rw [Real.zero_rpow h2_2d_pos.ne'] at hr0
        simpa [mul_assoc] using (tendsto_const_nhds.add hr0).const_mul C_G
      have hfL_eq : ‖fL‖ ^ 2 = ∫ s in Set.Ioo δ1 δ2, ∫ y in Metric.ball (0 : Space3) R, (G_lim_ext s y i k) ^ 2 := by
        have hsq_12 := (memLp_two_iff_integrable_sq hGL_12.aestronglyMeasurable).mp hGL_12
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ hsq_12]
        exact integral_congr_ae (hGL_12.coeFn_toLp.mono fun tx htx => by dsimp only [fL] at htx ⊢; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      rw [← hfL_eq]
      exact le_of_tendsto_of_tendsto hnorm_lim hrhs_lim (Filter.Eventually.of_forall hfJ_le)
    -- Monotone convergence over `δ1 = δ2 / (n + 2) ↓ 0`!
    let μδ2R := (volume.restrict (Set.Ioo (0 : ℝ) δ2)).prod (volume.restrict (Metric.ball (0 : Space3) R))
    have hm_G : AEStronglyMeasurable (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) μδ2R :=
      (hGlim_meas i k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hδ2_le1) le_rfl) Measure.restrict_le_self)
    have hlin_bd : ∫⁻ tx : ℝ × Space3, ENNReal.ofReal ((G_lim_ext tx.1 tx.2 i k) ^ 2) ∂μδ2R ≤ ENNReal.ofReal (C_G * M ^ 2 * δ2 ^ d) := by
      let g_seq : ℕ → ℝ × Space3 → ℝ≥0∞ := fun n tx =>
        Set.indicator (Set.Ioo (δ2 / ((n : ℝ) + 2)) δ2 ×ˢ Set.univ) (fun tx => ENNReal.ofReal ((G_lim_ext tx.1 tx.2 i k) ^ 2)) tx
      have hmono : Monotone g_seq := fun m n hmn tx => by
        dsimp [g_seq]
        by_cases hm : tx ∈ Set.Ioo (δ2 / ((m : ℝ) + 2)) δ2 ×ˢ Set.univ
        · have hn : tx ∈ Set.Ioo (δ2 / ((n : ℝ) + 2)) δ2 ×ˢ Set.univ := by
            have hle : δ2 / ((n : ℝ) + 2) ≤ δ2 / ((m : ℝ) + 2) :=
              div_le_div_of_nonneg_left hδ2.le (by positivity) (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith)
            exact ⟨⟨lt_of_le_of_lt hle hm.1.1, hm.1.2⟩, trivial⟩
          simp [Set.indicator, hm, hn]
        · simp [Set.indicator, hm]
      have hsup : ∀ᵐ tx ∂μδ2R, ENNReal.ofReal ((G_lim_ext tx.1 tx.2 i k) ^ 2) = ⨆ n : ℕ, g_seq n tx := by
        have hae_s : ∀ᵐ tx ∂μδ2R, tx.1 ∈ Set.Ioo (0 : ℝ) δ2 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hae_s] with tx htx
        refine le_antisymm ?_ (iSup_le fun n => by dsimp [g_seq]; by_cases h : tx ∈ Set.Ioo (δ2 / ((n : ℝ) + 2)) δ2 ×ˢ Set.univ <;> simp [Set.indicator, h])
        obtain ⟨n, hn⟩ := exists_nat_gt (δ2 / tx.1)
        have hlt : δ2 / ((n : ℝ) + 2) < tx.1 := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ htx.1] at hn; linarith [mul_pos (by linarith : (0 : ℝ) < 2) htx.1]
        have hmem : tx ∈ Set.Ioo (δ2 / ((n : ℝ) + 2)) δ2 ×ˢ Set.univ := ⟨⟨hlt, htx.2⟩, trivial⟩
        exact le_iSup_of_le n (by simp only [g_seq, Set.indicator, hmem, ↓reduceIte, le_rfl])
      have hm_g : ∀ n : ℕ, AEMeasurable (g_seq n) μδ2R := fun n =>
        (hm_G.pow 2).aemeasurable.ennreal_ofReal.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
      rw [lintegral_congr_ae hsup, lintegral_iSup' hm_g (Filter.Eventually.of_forall fun tx m n hmn => hmono hmn tx)]
      refine iSup_le fun n => ?_
      have hδn_pos : 0 < δ2 / ((n : ℝ) + 2) := by positivity
      have hδn_lt : δ2 / ((n : ℝ) + 2) < δ2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hrest : μδ2R.restrict (Set.Ioo (δ2 / ((n : ℝ) + 2)) δ2 ×ˢ Set.univ) =
          (volume.restrict (Set.Ioo (δ2 / ((n : ℝ) + 2)) δ2)).prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
        dsimp [μδ2R]
        rw [Measure.prod_restrict, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
          Set.prod_inter_prod, Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left hδn_pos.le), Set.univ_inter, ← Measure.prod_restrict]
      have hsq_n := (memLp_two_iff_integrable_sq ((hconv_pos_strip (δ2 / ((n : ℝ) + 2)) R hδn_pos (lt_of_lt_of_le hδn_lt hδ2_le1) hR i k).1.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hδ2_le1) le_rfl) le_rfl)).aestronglyMeasurable).mp
        ((hconv_pos_strip (δ2 / ((n : ℝ) + 2)) R hδn_pos (lt_of_lt_of_le hδn_lt hδ2_le1) hR i k).1.mono_measure
          (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hδ2_le1) le_rfl) le_rfl))
      calc ∫⁻ tx : ℝ × Space3, g_seq n tx ∂μδ2R
          = ∫⁻ tx in (Set.Ioo (δ2 / ((n : ℝ) + 2)) δ2 ×ˢ Set.univ), ENNReal.ofReal ((G_lim_ext tx.1 tx.2 i k) ^ 2) ∂μδ2R :=
            lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ) _
        _ = ENNReal.ofReal (∫ s in Set.Ioo (δ2 / ((n : ℝ) + 2)) δ2, ∫ y in Metric.ball (0 : Space3) R, (G_lim_ext s y i k) ^ 2) := by
            rw [hrest, ← ofReal_integral_eq_lintegral_ofReal hsq_n (Filter.Eventually.of_forall fun _ => sq_nonneg _), integral_prod _ hsq_n]
        _ ≤ ENNReal.ofReal (C_G * M ^ 2 * δ2 ^ d) := ENNReal.ofReal_le_ofReal (hstrip_bd _ hδn_pos hδn_lt)
    have hG_sq : Integrable (fun tx : ℝ × Space3 => (G_lim_ext tx.1 tx.2 i k) ^ 2) μδ2R := by
      refine ⟨hm_G.pow 2, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun tx : ℝ × Space3 => ‖(G_lim_ext tx.1 tx.2 i k) ^ 2‖ₑ) = fun tx => ENNReal.ofReal ((G_lim_ext tx.1 tx.2 i k) ^ 2) :=
        funext fun tx => Real.enorm_eq_ofReal (sq_nonneg _)
      rw [heq]; exact lt_of_le_of_lt hlin_bd ENNReal.ofReal_lt_top
    refine ⟨(memLp_two_iff_integrable_sq hm_G).mpr hG_sq, ?_⟩
    rw [← integral_prod _ hG_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal hG_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hlin_bd
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC_G.le (sq_nonneg M)) (Real.rpow_nonneg hδ2.le d))).mp hlin_bd
  -- Step C: Combine Step A (`(δ, 1) × B_R`) and Step B (`(0, δ) × B_R`) to get strong `L²((0, 1) × B_R)` convergence!
  have hlocal_all : ∀ (R : ℝ), 0 < R → ∀ i k : Fin 3,
      MemLp (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
      Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2) Filter.atTop (nhds 0) := by
    intro R hR i k
    have hGL_01 := (hGlim_small_strip R 1 hR zero_lt_one le_rfl i k).1
    refine ⟨hGL_01, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Pick `δ ∈ (0, 1)` with `4 * C_G * M² * δ^d < ε / 2`!
    have hδ_lim : Filter.Tendsto (fun n : ℕ => 4 * C_G * M ^ 2 * ((1 / 2 : ℝ) ^ (n + 1)) ^ d) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp (tendsto_add_atTop_nat 1)
      have h2 := ((Real.continuous_rpow_const hd_pos.le).tendsto 0).comp h1
      rw [Real.zero_rpow hd_pos.ne'] at h2
      simpa using h2.const_mul (4 * C_G * M ^ 2)
    rcases (hδ_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).exists with ⟨n0, hn0⟩
    let δ : ℝ := (1 / 2 : ℝ) ^ (n0 + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt1 : δ < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero n0)
    have hev_pos := (hconv_pos_strip δ R hδ_pos hδ_lt1 hR i k).2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
    have hev_r : ∀ᶠ j in Filter.atTop, 2 * C_G * (r j) ^ (2 - 2 * d) < ε / 4 := by
      have h1 := ((Real.continuous_rpow_const h2_2d_pos.le).tendsto 0).comp hr_tend
      rw [Real.zero_rpow h2_2d_pos.ne'] at h1
      have h2 : Filter.Tendsto (fun j => 2 * C_G * (r j) ^ (2 - 2 * d)) Filter.atTop (nhds 0) := by
        simpa using h1.const_mul (2 * C_G)
      exact h2.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev_pos, hev_r] with j hj_pos hj_r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)]
    have hsq_01 : Integrable (fun tx : ℝ × Space3 => (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k) ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
      (memLp_two_iff_integrable_sq (((hGj_mem j i k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).sub hGL_01).aestronglyMeasurable).mp
        (((hGj_mem j i k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).sub hGL_01)
    have hsplit_01 : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2 =
        (∫ s in Set.Ioo (0 : ℝ) δ, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2) +
        (∫ s in Set.Ioo δ 1, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2) := by
      have h1 := setIntegral_union (Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, hs2.1]) measurableSet_Ioo
        (IntegrableOn.mono_set hsq_01.integral_prod_left (Set.Ioo_subset_Ioo_right hδ_lt1.le))
        (IntegrableOn.mono_set hsq_01.integral_prod_left (Set.Ioo_subset_Ioo_left hδ_pos.le))
      rw [← h1]
      refine setIntegral_congr_set ?_
      have heq : Set.Ioo (0 : ℝ) 1 = (Set.Ioo (0 : ℝ) δ ∪ Set.Ioo δ 1) ∪ {δ} := by
        ext s; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩; rcases lt_trichotomy s δ with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨h1, hlt⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hgt, h2⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
          · exact ⟨h1, lt_trans h2 hδ_lt1⟩
          · exact ⟨lt_trans hδ_pos h1, h2⟩
          · exact ⟨hδ_pos, hδ_lt1⟩
      rw [heq, ae_eq_set]
      constructor
      · refine measure_mono_null (fun s hs => ?_) (measure_singleton δ)
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff] at hs
        rcases hs.1 with h | h
        · exact absurd h hs.2
        · exact h
      · exact measure_mono_null (fun s hs => by simp only [Set.mem_sdiff, Set.mem_union] at hs; exact absurd (Or.inl hs.1) hs.2) measure_empty
    have hsmall_bd : ∫ s in Set.Ioo (0 : ℝ) δ, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k - G_lim_ext s y i k) ^ 2 ≤
        4 * C_G * M ^ 2 * δ ^ d + 2 * C_G * (r j) ^ (2 - 2 * d) := by
      let μδR := (volume.restrict (Set.Ioo (0 : ℝ) δ)).prod (volume.restrict (Metric.ball (0 : Space3) R))
      have hGj_δR : MemLp (fun tx : ℝ × Space3 => G_j_ext j tx.1 tx.2 i k) 2 μδR :=
        (hGj_mem j i k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hδ_lt1.le) le_rfl) Measure.restrict_le_self)
      have hGL_δR := (hGlim_small_strip R δ hR hδ_pos hδ_lt1.le i k).1
      have hsq_j := (memLp_two_iff_integrable_sq hGj_δR.aestronglyMeasurable).mp hGj_δR
      have hsq_l := (memLp_two_iff_integrable_sq hGL_δR.aestronglyMeasurable).mp hGL_δR
      have hsq_d : Integrable (fun tx : ℝ × Space3 => (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k) ^ 2) μδR :=
        (memLp_two_iff_integrable_sq (hGj_δR.sub hGL_δR).aestronglyMeasurable).mp (hGj_δR.sub hGL_δR)
      have hGj_le : ∫ s in Set.Ioo (0 : ℝ) δ, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k) ^ 2 ≤
          C_G * (M ^ 2 * δ ^ d + (r j) ^ (2 - 2 * d)) := by
        have hsq_ts : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_j_ext j tx.1 tx.2))
            ((volume.restrict (Set.Ioo (0 : ℝ) δ)).prod (volume : Measure Space3)) :=
          (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
            (memLp_two_iff_integrable_sq (hGj_mem j p q).aestronglyMeasurable).mp (hGj_mem j p q)).mono_measure
            (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hδ_lt1.le) le_rfl) le_rfl)
        have hsq_c : Integrable (fun tx : ℝ × Space3 => (G_j_ext j tx.1 tx.2 i k) ^ 2)
            ((volume.restrict (Set.Ioo (0 : ℝ) δ)).prod (volume : Measure Space3)) :=
          ((memLp_two_iff_integrable_sq (hGj_mem j i k).aestronglyMeasurable).mp (hGj_mem j i k)).mono_measure
            (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hδ_lt1.le) le_rfl) le_rfl)
        refine le_trans (integral_mono_ae hsq_j.integral_prod_left hsq_ts.integral_prod_left ?_) (hGj_ts_bd j δ hδ_pos hδ_lt1.le)
        filter_upwards [(integrable_prod_iff hsq_c.aestronglyMeasurable).mp hsq_c |>.1,
          (integrable_prod_iff hsq_ts.aestronglyMeasurable).mp hsq_ts |>.1] with s hs1 hs2
        refine le_trans (setIntegral_le_integral hs1 (Filter.Eventually.of_forall fun _ => sq_nonneg _))
          (integral_mono hs1 hs2 fun y => ?_)
        unfold tensorNormSq
        exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
          (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      have hGL_le := (hGlim_small_strip R δ hR hδ_pos hδ_lt1.le i k).2
      rw [← integral_prod _ hsq_d]
      calc ∫ tx : ℝ × Space3, (G_j_ext j tx.1 tx.2 i k - G_lim_ext tx.1 tx.2 i k) ^ 2 ∂μδR
          ≤ ∫ tx : ℝ × Space3, (2 * (G_j_ext j tx.1 tx.2 i k) ^ 2 + 2 * (G_lim_ext tx.1 tx.2 i k) ^ 2) ∂μδR :=
            integral_mono hsq_d ((hsq_j.const_mul 2).add (hsq_l.const_mul 2)) fun tx => by
              nlinarith [sq_nonneg (G_j_ext j tx.1 tx.2 i k + G_lim_ext tx.1 tx.2 i k)]
        _ = 2 * (∫ s in Set.Ioo (0 : ℝ) δ, ∫ y in Metric.ball (0 : Space3) R, (G_j_ext j s y i k) ^ 2) +
            2 * (∫ s in Set.Ioo (0 : ℝ) δ, ∫ y in Metric.ball (0 : Space3) R, (G_lim_ext s y i k) ^ 2) := by
            rw [integral_add (hsq_j.const_mul 2) (hsq_l.const_mul 2), integral_const_mul, integral_const_mul,
              integral_prod _ hsq_j, integral_prod _ hsq_l]
        _ ≤ 2 * (C_G * (M ^ 2 * δ ^ d + (r j) ^ (2 - 2 * d))) + 2 * (C_G * M ^ 2 * δ ^ d) := by linarith
        _ = 4 * C_G * M ^ 2 * δ ^ d + 2 * C_G * (r j) ^ (2 - 2 * d) := by ring
    rw [hsplit_01]; linarith
  -- Step D: Apply `weak_L2_global_of_strong_local_and_unif_bound` to each `(i, k)` + `ns.rieszPressure_weak_L2`!
  let B_glob : ℝ := Real.sqrt (C_G * (M ^ 2 + 1))
  have hB_glob_nn : 0 ≤ B_glob := Real.sqrt_nonneg _
  have hGj_comp_bd : ∀ j, ∀ i k : Fin 3, ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3, (G_j_ext j s y i k) ^ 2 ≤ B_glob ^ 2 := by
    intro j i k
    rw [Real.sq_sqrt (by positivity)]
    have hsq_ts : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_j_ext j tx.1 tx.2)) μ01 :=
      integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
        (memLp_two_iff_integrable_sq (hGj_mem j p q).aestronglyMeasurable).mp (hGj_mem j p q)
    have hsq_c := (memLp_two_iff_integrable_sq (hGj_mem j i k).aestronglyMeasurable).mp (hGj_mem j i k)
    have h1 : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3, (G_j_ext j s y i k) ^ 2 ≤
        ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3, tensorNormSq (G_j_ext j s y) := by
      refine integral_mono_ae hsq_c.integral_prod_left hsq_ts.integral_prod_left ?_
      filter_upwards [(integrable_prod_iff hsq_c.aestronglyMeasurable).mp hsq_c |>.1,
        (integrable_prod_iff hsq_ts.aestronglyMeasurable).mp hsq_ts |>.1] with s hs1 hs2
      refine integral_mono hs1 hs2 fun y => ?_
      unfold tensorNormSq
      exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 := hGj_ts_bd j 1 zero_lt_one le_rfl
    rw [Real.one_rpow, mul_one] at h2
    have hr1 : (r j) ^ (2 - 2 * d) ≤ 1 := Real.rpow_le_one (hr_pos j).le (hr_le1 j) h2_2d_pos.le
    calc _ ≤ C_G * (M ^ 2 + (r j) ^ (2 - 2 * d)) := le_trans h1 h2
      _ ≤ C_G * (M ^ 2 + 1) := by gcongr
  have hweak_all : ∀ i k : Fin 3,
      MemLp (fun tx : ℝ × Space3 => G_lim_ext tx.1 tx.2 i k) 2 μ01 ∧
      (∀ φ : ℝ × Space3 → ℝ, MemLp φ 2 μ01 →
        Filter.Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3, G_j_ext j s y i k * φ (s, y))
          Filter.atTop (nhds (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : Space3, G_lim_ext s y i k * φ (s, y)))) := fun i k => by
    have h1 := weak_L2_global_of_strong_local_and_unif_bound (F_lim := fun s y => G_lim_ext s y i k)
      zero_lt_one hB_glob_nn (fun j => hGj_mem j i k) (fun j => hGj_comp_bd j i k) (hGlim_meas i k) (fun R hR => hlocal_all R hR i k)
    exact ⟨h1.1, h1.2.2⟩
  refine ⟨hGj_mem, fun i k => (hweak_all i k).1, fun R hR i k => (hlocal_all R hR i k).2, ?_⟩
  exact ns.rieszPressure_weak_L2 G_j_ext G_lim_ext 0 1 zero_lt_one hGj_mem (fun i k => (hweak_all i k).1)
    (fun i k φ hφ => (hweak_all i k).2 φ hφ)

end NavierStokesPrevalence
