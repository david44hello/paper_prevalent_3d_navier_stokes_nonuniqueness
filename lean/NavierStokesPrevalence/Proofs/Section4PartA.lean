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
public import NavierStokesPrevalence.Proofs.Section4Case3A
public import NavierStokesPrevalence.Proofs.Section4Case3BFinal

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Part (a): Strictness of `supCenteredEnergy < M²` (Lemma 4.1 part (a)) -/

/-- Trichotomy for any positive real sequence `r : ℕ → ℝ`: along a strictly increasing subsequence,
either `r → ∞`, or `r → r_lim ∈ (0, ∞)`, or `r → 0`. -/
lemma positive_seq_trichotomy {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (r ∘ φ) Filter.atTop Filter.atTop) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r_lim : ℝ, 0 < r_lim ∧ Filter.Tendsto (r ∘ φ) Filter.atTop (nhds r_lim)) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (r ∘ φ) Filter.atTop (nhds 0)) := by
  by_cases hbdd : ∃ B : ℝ, ∀ j, r j ≤ B
  · rcases hbdd with ⟨B, hB⟩
    have hmem : ∀ j, r j ∈ Set.Icc (0 : ℝ) B := fun j => ⟨(hr j).le, hB j⟩
    rcases isCompact_Icc.tendsto_subseq hmem with ⟨r_lim, hr_mem, φ, hφ_mono, hφ_tend⟩
    rcases eq_or_lt_of_le hr_mem.1 with h0 | hpos
    · exact Or.inr (Or.inr ⟨φ, hφ_mono, by rwa [← h0] at hφ_tend⟩)
    · exact Or.inr (Or.inl ⟨φ, hφ_mono, r_lim, hpos, hφ_tend⟩)
  · push Not at hbdd
    have hstep : ∀ (n : ℕ) (prev : ℕ), ∃ k : ℕ, prev < k ∧ (n : ℝ) ≤ r k := by
      intro n prev
      let M0 : ℝ := max (n : ℝ) (∑ i ∈ Finset.range (prev + 1), r i) + 1
      rcases hbdd M0 with ⟨k, hk⟩
      have hk_gt : prev < k := by
        by_contra hle; push Not at hle
        have hmem : k ∈ Finset.range (prev + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        have h1 : r k ≤ ∑ i ∈ Finset.range (prev + 1), r i :=
          Finset.single_le_sum (fun i _ => (hr i).le) hmem
        have h2 : ∑ i ∈ Finset.range (prev + 1), r i ≤ max (n : ℝ) (∑ i ∈ Finset.range (prev + 1), r i) :=
          le_max_right _ _
        dsimp [M0] at hk; linarith
      exact ⟨k, hk_gt, le_trans (le_max_left _ _) (by dsimp [M0] at hk; linarith)⟩
    classical
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun n prev => Classical.choose (hstep (n + 1) prev)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => (Classical.choose_spec (hstep (n + 1) (φ n))).1
    have hφ_ge : ∀ n : ℕ, (n : ℝ) ≤ r (φ n) := by
      intro n; cases n with
      | zero => exact (Classical.choose_spec (hstep 0 0)).2
      | succ m => exact (Classical.choose_spec (hstep (m + 1) (φ m))).2
    refine Or.inl ⟨φ, hφ_mono, Filter.tendsto_atTop_mono hφ_ge tendsto_natCast_atTop_atTop⟩

private lemma exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, φ j ∈ S := by
  classical
  have hstep : ∀ n : ℕ, ∃ k ∈ S, n < k := fun n => hS.exists_gt n
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) fun _ prev => Classical.choose (hstep prev)
  refine ⟨φ, strictMono_nat_of_lt_succ fun n => (Classical.choose_spec (hstep (φ n))).2, ?_⟩
  intro j; cases j with
  | zero => exact (Classical.choose_spec (hstep 0)).1
  | succ m => exact (Classical.choose_spec (hstep (φ m))).1

/-- Centered `L²` bound on `g` for ALL radii `ρ > 0`:
`∫_{B_ρ(x0)} |g|² ≤ max (max Cg 0) ‖g‖² * ρ^{2d}` whenever `CenteredBoundVal g x0 Cg` and `0 < 2d ≤ 3`. -/
lemma centered_g_all_radii_le
    {g : EnergySpace} {x0 : Space3} {Cg d : ℝ}
    (hg : CenteredBoundVal g x0 Cg) (hd_pos : 0 < d) (h2d_le3 : 2 * d ≤ 3)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ y in Metric.ball x0 ρ, ‖(g.1 : Space3 → Space3) y‖ ^ 2 ≤
      max (max Cg 0) (‖g‖ ^ 2) * ρ ^ (2 * d) := by
  by_cases hρ1 : ρ ≤ 1
  · have h1 := hg ρ hρ hρ1
    have hmul : ∫ y in Metric.ball x0 ρ, ‖(g.1 : Space3 → Space3) y‖ ^ 2 ≤ max Cg 0 * ρ ^ (3 : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ.le (3 : ℝ))
      rw [← mul_assoc, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, one_mul] at ha
      exact le_trans ha (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρ.le _))
    have hpow : ρ ^ (3 : ℝ) ≤ ρ ^ (2 * d) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 h2d_le3
    calc ∫ y in Metric.ball x0 ρ, ‖(g.1 : Space3 → Space3) y‖ ^ 2
        ≤ max Cg 0 * ρ ^ (3 : ℝ) := hmul
      _ ≤ max Cg 0 * ρ ^ (2 * d) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      _ ≤ max (max Cg 0) (‖g‖ ^ 2) * ρ ^ (2 * d) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρ.le _)
  · push Not at hρ1
    have hpow : (1 : ℝ) ≤ ρ ^ (2 * d) := Real.one_le_rpow hρ1.le (by linarith)
    have hsq : Integrable (fun y : Space3 => ‖(g.1 : Space3 → Space3) y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp g.1).aestronglyMeasurable).mp (Lp.memLp g.1)
    calc ∫ y in Metric.ball x0 ρ, ‖(g.1 : Space3 → Space3) y‖ ^ 2
        ≤ ∫ y : Space3, ‖(g.1 : Space3 → Space3) y‖ ^ 2 :=
          setIntegral_le_integral hsq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = ‖g‖ ^ 2 := (energySpace_norm_sq_eq' g).symm
      _ = ‖g‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖g‖ ^ 2 * ρ ^ (2 * d) := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ ≤ max (max Cg 0) (‖g‖ ^ 2) * ρ ^ (2 * d) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hρ.le _)

/-- Case 1 contradiction (`r_j → ∞`): by Eq. (9), `centeredEnergy → 0`, contradicting `→ M² > 0`. -/
lemma case1_r_tendsto_atTop_contradiction
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (g : EnergySpace) (i0 : Fin m)
    {M : ℝ} (hM : 0 < M)
    {b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1} {ε h t r : ℕ → ℝ} {f : ℕ → Fin m → sp.F}
    {w0 : ℕ → EnergySpace} {w : ℕ → ℝ → EnergySpace}
    {gradW : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ}
    (hparams : ∀ j, 0 < ε j ∧ ε j ≤ t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j))
    (ht_tend : Filter.Tendsto t Filter.atTop (nhds 0))
    (hr_ge : ∀ j, Real.sqrt (t j) ≤ r j)
    (hr_top : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))
    (hreg : ∀ j, IsRegularizedSolution ker (multiApproxProfile c θ cfg (b j))
      (multiDefectTensor c θ cfg (b j)) (w0 j) (ε j) (h j) (w j) (gradW j) (p j))
    (hboot : ∀ j, ∀ k : Fin m, ∀ q ∈ Set.Icc (ε j) (t j),
      supCenteredEnergy (w j) (gradW j) (cfg.centers k) a (ε j) q ≤ M ^ 2)
    (hE_lim : Filter.Tendsto (fun j => centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (t j))
      Filter.atTop (nhds (M ^ 2))) :
    False := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_tend
      (Filter.Eventually.of_forall fun j => (hparams j).1.le)
      (Filter.Eventually.of_forall fun j => (hparams j).2.1)
  have hw0_tend : Filter.Tendsto w0 Filter.atTop (nhds g) :=
    w0_tendsto_g_strong ha1 sp ker cfg g (fun j => (hparams j).1) hε_tend hf_bd hw0
  rcases global_energy_bound_eq9 c θ ker cfg ha1 ha2 with ⟨C_glob, hC_glob, hglob⟩
  have hB0 : ∃ B0 : ℝ, 0 < B0 ∧ ∀ j, ‖w0 j‖ ^ 2 ≤ B0 := by
    rcases (hw0_tend.norm.pow 2).isBoundedUnder_le with ⟨B, hB⟩
    rcases Filter.eventually_atTop.mp hB with ⟨N0, hN0⟩
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N0, ‖w0 j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (‖w0 j‖)
    refine ⟨max B (∑ j ∈ Finset.range N0, ‖w0 j‖ ^ 2) + 1, by positivity, fun j => ?_⟩
    by_cases hj : N0 ≤ j
    · exact le_trans (hN0 j hj) (le_trans (le_max_left _ _) (by linarith))
    · have h1 : ‖w0 j‖ ^ 2 ≤ ∑ i ∈ Finset.range N0, ‖w0 i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖w0 i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (not_le.mp hj))
      exact le_trans h1 (le_trans (le_max_right _ _) (by linarith))
  rcases hB0 with ⟨B0, hB0_pos, hB0_le⟩
  let Btot : ℝ := 2 * (B0 + C_glob * (M ^ 2 + 1))
  have hE_le : ∀ j, centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (t j) ≤
      (r j) ^ (-(2 * d)) * Btot := by
    intro j
    have hr_pos : 0 < r j := lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le (hparams j).1 (hparams j).2.1)) (hr_ge j)
    have hsup_le : sSup { val : ℝ | ∃ q ∈ Set.Icc (ε j) (t j), val = ∫ y in Metric.ball (cfg.centers i0) (r j), ‖(w j q).1 y‖ ^ 2 } ≤
        B0 + C_glob * (M ^ 2 + 1) := by
      refine csSup_le ⟨_, ε j, Set.left_mem_Icc.mpr (hparams j).2.1, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      have h1 := (hglob (b j) M (ε j) (h j) (t j) (w0 j) (w j) (gradW j) (p j) hM.le
        (hparams j).1 (hparams j).2.1 (hparams j).2.2.1 (hreg j) (hboot j) q hq).2.2
      have hgrad_nn : 0 ≤ ∫ s in Set.Ioo (ε j) q, ∫ x : Space3, gradNormSq (gradW j) s x :=
        integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hqd : q ^ d ≤ 1 := Real.rpow_le_one (lt_of_lt_of_le (hparams j).1 hq.1).le (le_trans hq.2 (hparams j).2.2.1) hd_pos.le
      have hq1 : q ≤ 1 := le_trans hq.2 (hparams j).2.2.1
      have hw_sq : Integrable (fun y : Space3 => ‖(w j q).1 y‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp (w j q).1).aestronglyMeasurable).mp (Lp.memLp (w j q).1)
      have hball_le : ∫ y in Metric.ball (cfg.centers i0) (r j), ‖(w j q).1 y‖ ^ 2 ≤ ‖w j q‖ ^ 2 := by
        rw [energySpace_norm_sq_eq' (w j q)]
        exact setIntegral_le_integral hw_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      have h3 : M ^ 2 * q ^ d + q ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M]
      nlinarith [hB0_le j]
    have hgrad_le : ∫ q in Set.Ioo (ε j) (t j), ∫ y in Metric.ball (cfg.centers i0) (r j), gradNormSq (gradW j) q y ≤
        B0 + C_glob * (M ^ 2 + 1) := by
      have hG_int := gradNormSq_integrable_of_reg (hreg j) (hparams j).2.2.1
      have hrest : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradW j) tx.1 tx.2)
          ((volume.restrict (Set.Ioo (ε j) (t j))).prod (volume.restrict (Metric.ball (cfg.centers i0) (r j)))) :=
        hG_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hle_glob : ∫ q in Set.Ioo (ε j) (t j), ∫ y in Metric.ball (cfg.centers i0) (r j), gradNormSq (gradW j) q y ≤
          ∫ q in Set.Ioo (ε j) (t j), ∫ y : Space3, gradNormSq (gradW j) q y := by
        refine integral_mono_ae hrest.integral_prod_left hG_int.integral_prod_left ?_
        filter_upwards [(integrable_prod_iff hG_int.aestronglyMeasurable).mp hG_int |>.1] with q hq_int
        exact setIntegral_le_integral hq_int (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1 := (hglob (b j) M (ε j) (h j) (t j) (w0 j) (w j) (gradW j) (p j) hM.le
        (hparams j).1 (hparams j).2.1 (hparams j).2.2.1 (hreg j) (hboot j) (t j) (Set.right_mem_Icc.mpr (hparams j).2.1)).2.2
      have htd : (t j) ^ d ≤ 1 := Real.rpow_le_one (lt_of_lt_of_le (hparams j).1 (hparams j).2.1).le (hparams j).2.2.1 hd_pos.le
      have h3 : M ^ 2 * (t j) ^ d + t j ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M, (hparams j).2.2.1]
      nlinarith [hB0_le j, sq_nonneg (‖w j (t j)‖)]
    unfold centeredEnergy
    exact mul_le_mul_of_nonneg_left (by dsimp [Btot]; linarith) (Real.rpow_nonneg hr_pos.le _)
  have hrhs_tend : Filter.Tendsto (fun j => (r j) ^ (-(2 * d)) * Btot) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun j => (r j) ^ (-(2 * d))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * d)).comp hr_top
    simpa using h0.mul_const Btot
  have hM2_le0 : M ^ 2 ≤ 0 := le_of_tendsto_of_tendsto hE_lim hrhs_tend (Filter.Eventually.of_forall hE_le)
  nlinarith

/-- Case 2 contradiction (`r_j → r_lim ∈ (0, ∞)`): by `uniform_strong_conv_and_dissip_zero`,
`M² = lim E_{r_j}(t_j) ≤ max (max Cg 0) ‖g‖² < M²`. -/
lemma case2_r_tendsto_pos_contradiction
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (g : EnergySpace) (i0 : Fin m)
    {Cg : ℝ} (hg0 : CenteredBoundVal g (cfg.centers i0) Cg)
    {M r_lim : ℝ} (hM : 0 < M) (hr_lim : 0 < r_lim) (hM_gt : max (max Cg 0) (‖g‖ ^ 2) < M ^ 2)
    {b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1} {ε h t r : ℕ → ℝ} {f : ℕ → Fin m → sp.F}
    {w0 : ℕ → EnergySpace} {w : ℕ → ℝ → EnergySpace}
    {gradW : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ}
    (hparams : ∀ j, 0 < ε j ∧ ε j ≤ t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j))
    (ht_tend : Filter.Tendsto t Filter.atTop (nhds 0))
    (hr_ge : ∀ j, Real.sqrt (t j) ≤ r j)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds r_lim))
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))
    (hreg : ∀ j, IsRegularizedSolution ker (multiApproxProfile c θ cfg (b j))
      (multiDefectTensor c θ cfg (b j)) (w0 j) (ε j) (h j) (w j) (gradW j) (p j))
    (hboot : ∀ j, ∀ k : Fin m, ∀ q ∈ Set.Icc (ε j) (t j),
      supCenteredEnergy (w j) (gradW j) (cfg.centers k) a (ε j) q ≤ M ^ 2)
    (hE_lim : Filter.Tendsto (fun j => centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (t j))
      Filter.atTop (nhds (M ^ 2))) :
    False := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have h2d_le3 : 2 * d ≤ 3 := by dsimp [d]; linarith
  have ⟨hstrong, hdissip⟩ := uniform_strong_conv_and_dissip_zero c hf ha1 ha2 sp θ ker cfg g hM
    hparams ht_tend hf_bd hw0 hreg hboot
  -- For each `j`, pick `q_j ∈ [ε_j, t_j]` within `1/(j+1)` of `sSup_{q ∈ [ε_j, t_j]} ∫_{B_{r_j}(x0)} |w_j(q)|²`.
  have hpick : ∀ j : ℕ, ∃ q ∈ Set.Icc (ε j) (t j),
      sSup { val : ℝ | ∃ q' ∈ Set.Icc (ε j) (t j), val = ∫ y in Metric.ball (cfg.centers i0) (r j), ‖(w j q').1 y‖ ^ 2 } -
        1 / ((j : ℝ) + 1) < ∫ y in Metric.ball (cfg.centers i0) (r j), ‖(w j q).1 y‖ ^ 2 := by
    intro j
    have hne : { val : ℝ | ∃ q' ∈ Set.Icc (ε j) (t j), val = ∫ y in Metric.ball (cfg.centers i0) (r j), ‖(w j q').1 y‖ ^ 2 }.Nonempty :=
      ⟨_, ε j, Set.left_mem_Icc.mpr (hparams j).2.1, rfl⟩
    rcases exists_lt_of_lt_csSup hne (sub_lt_self _ (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))) with ⟨val, ⟨q, hq, rfl⟩, hlt⟩
    exact ⟨q, hq, hlt⟩
  choose q_seq hq_mem hq_near using hpick
  have hq_strong : Filter.Tendsto (fun j => w j (q_seq j)) Filter.atTop (nhds g) := hstrong q_seq hq_mem
  let C_g0 : ℝ := max (max Cg 0) (‖g‖ ^ 2)
  have hCg0_nn : 0 ≤ C_g0 := le_trans (sq_nonneg _) (le_max_right _ _)
  have hE_le : ∀ j : ℕ, centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (t j) ≤
      C_g0 + (r j) ^ (-(2 * d)) *
        (2 * Real.sqrt C_g0 * (r j) ^ d * ‖w j (q_seq j) - g‖ + ‖w j (q_seq j) - g‖ ^ 2 +
         1 / ((j : ℝ) + 1) + ∫ q in Set.Ioo (ε j) (t j), ∫ y : Space3, gradNormSq (gradW j) q y) := by
    intro j
    have hrj : 0 < r j := lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le (hparams j).1 (hparams j).2.1)) (hr_ge j)
    have hball_diff : ∫ y in Metric.ball (cfg.centers i0) (r j), ‖(w j (q_seq j)).1 y‖ ^ 2 ≤
        C_g0 * (r j) ^ (2 * d) + 2 * Real.sqrt C_g0 * (r j) ^ d * ‖w j (q_seq j) - g‖ + ‖w j (q_seq j) - g‖ ^ 2 := by
      let B := Metric.ball (cfg.centers i0) (r j)
      let f1 := ((Lp.memLp (w j (q_seq j) - g).1).restrict (s := B)).norm.toLp _
      let f2 := ((Lp.memLp g.1).restrict (s := B)).norm.toLp _
      have hf1_le : ‖f1‖ ≤ ‖w j (q_seq j) - g‖ := by
        have hsq : ‖f1‖ ^ 2 ≤ ‖w j (q_seq j) - g‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, energySpace_norm_sq_eq' (w j (q_seq j) - g)]
          calc ∫ y in B, inner ℝ (f1 y) (f1 y) = ∫ y in B, ‖((w j (q_seq j) - g).1 : Space3 → Space3) y‖ ^ 2 := by
                refine integral_congr_ae ?_
                filter_upwards [((Lp.memLp (w j (q_seq j) - g).1).restrict (s := B)).norm.coeFn_toLp] with y hy
                rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            _ ≤ ∫ y : Space3, ‖((w j (q_seq j) - g).1 : Space3 → Space3) y‖ ^ 2 :=
                setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w j (q_seq j) - g).1).aestronglyMeasurable).mp
                  (Lp.memLp (w j (q_seq j) - g).1)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        nlinarith [norm_nonneg f1, norm_nonneg (w j (q_seq j) - g)]
      have hf2_le : ‖f2‖ ≤ Real.sqrt C_g0 * (r j) ^ d := by
        have hsq : ‖f2‖ ^ 2 ≤ (Real.sqrt C_g0 * (r j) ^ d) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt hCg0_nn,
            ← Real.rpow_natCast ((r j) ^ d) 2, ← Real.rpow_mul hrj.le, Nat.cast_ofNat, mul_comm d 2]
          calc ∫ y in B, inner ℝ (f2 y) (f2 y) = ∫ y in B, ‖g.1 y‖ ^ 2 := by
                refine integral_congr_ae ?_
                filter_upwards [((Lp.memLp g.1).restrict (s := B)).norm.coeFn_toLp] with y hy
                rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            _ ≤ C_g0 * (r j) ^ (2 * d) := centered_g_all_radii_le hg0 hd_pos h2d_le3 hrj
        nlinarith [norm_nonneg f2, mul_nonneg (Real.sqrt_nonneg C_g0) (Real.rpow_nonneg hrj.le d)]
      have htri_int : ∫ y in B, ‖(w j (q_seq j)).1 y‖ ^ 2 ≤ ‖f1 + f2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hlhs_i : IntegrableOn (fun y : Space3 => ‖(w j (q_seq j)).1 y‖ ^ 2) B :=
          ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w j (q_seq j)).1).aestronglyMeasurable).mp
            (Lp.memLp (w j (q_seq j)).1)).integrableOn
        refine integral_mono_ae hlhs_i (L2.integrable_inner (f1 + f2) (f1 + f2)) ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (w j (q_seq j)).1 g.1),
          Lp.coeFn_add f1 f2,
          ((Lp.memLp (w j (q_seq j) - g).1).restrict (s := B)).norm.coeFn_toLp,
          ((Lp.memLp g.1).restrict (s := B)).norm.coeFn_toLp] with y hy_sub hy_add hy1 hy2
        rw [hy_add, Pi.add_apply, hy1, hy2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        have htri : ‖(w j (q_seq j)).1 y‖ ≤ ‖((w j (q_seq j) - g).1 : Space3 → Space3) y‖ + ‖g.1 y‖ := by
          rw [show ((w j (q_seq j) - g).1 : Space3 → Space3) y = (w j (q_seq j)).1 y - g.1 y from hy_sub]
          calc ‖(w j (q_seq j)).1 y‖ = ‖((w j (q_seq j)).1 y - g.1 y) + g.1 y‖ := by abel_nf
            _ ≤ ‖(w j (q_seq j)).1 y - g.1 y‖ + ‖g.1 y‖ := norm_add_le _ _
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hnorm_add : ‖f1 + f2‖ ^ 2 ≤ (‖w j (q_seq j) - g‖ + Real.sqrt C_g0 * (r j) ^ d) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_add_le f1 f2) (add_le_add hf1_le hf2_le)) 2
      have hexp : (‖w j (q_seq j) - g‖ + Real.sqrt C_g0 * (r j) ^ d) ^ 2 =
          C_g0 * (r j) ^ (2 * d) + 2 * Real.sqrt C_g0 * (r j) ^ d * ‖w j (q_seq j) - g‖ + ‖w j (q_seq j) - g‖ ^ 2 := by
        have h1 : (Real.sqrt C_g0 * (r j) ^ d) ^ 2 = C_g0 * (r j) ^ (2 * d) := by
          rw [mul_pow, Real.sq_sqrt hCg0_nn, ← Real.rpow_natCast ((r j) ^ d) 2, ← Real.rpow_mul hrj.le, Nat.cast_ofNat, mul_comm d 2]
        nlinarith [h1]
      linarith
    have hgrad_le : ∫ q in Set.Ioo (ε j) (t j), ∫ y in Metric.ball (cfg.centers i0) (r j), gradNormSq (gradW j) q y ≤
        ∫ q in Set.Ioo (ε j) (t j), ∫ y : Space3, gradNormSq (gradW j) q y := by
      have hG_int := gradNormSq_integrable_of_reg (hreg j) (hparams j).2.2.1
      have hrest : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradW j) tx.1 tx.2)
          ((volume.restrict (Set.Ioo (ε j) (t j))).prod (volume.restrict (Metric.ball (cfg.centers i0) (r j)))) :=
        hG_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      refine integral_mono_ae hrest.integral_prod_left hG_int.integral_prod_left ?_
      filter_upwards [(integrable_prod_iff hG_int.aestronglyMeasurable).mp hG_int |>.1] with q hq_int
      exact setIntegral_le_integral hq_int (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hinv : (r j) ^ (-(2 * d)) * (C_g0 * (r j) ^ (2 * d)) = C_g0 := by
      rw [mul_comm C_g0, ← mul_assoc, ← Real.rpow_add hrj, neg_add_cancel, Real.rpow_zero, one_mul]
    unfold centeredEnergy
    calc (r j) ^ (-(2 * d)) * (sSup _ + ∫ q in Set.Ioo (ε j) (t j), ∫ y in Metric.ball (cfg.centers i0) (r j), gradNormSq (gradW j) q y)
        ≤ (r j) ^ (-(2 * d)) * (C_g0 * (r j) ^ (2 * d) +
            (2 * Real.sqrt C_g0 * (r j) ^ d * ‖w j (q_seq j) - g‖ + ‖w j (q_seq j) - g‖ ^ 2 +
             1 / ((j : ℝ) + 1) + ∫ q in Set.Ioo (ε j) (t j), ∫ y : Space3, gradNormSq (gradW j) q y)) :=
          mul_le_mul_of_nonneg_left (by linarith [hq_near j]) (Real.rpow_nonneg hrj.le _)
      _ = C_g0 + (r j) ^ (-(2 * d)) *
            (2 * Real.sqrt C_g0 * (r j) ^ d * ‖w j (q_seq j) - g‖ + ‖w j (q_seq j) - g‖ ^ 2 +
             1 / ((j : ℝ) + 1) + ∫ q in Set.Ioo (ε j) (t j), ∫ y : Space3, gradNormSq (gradW j) q y) := by
          rw [mul_add, hinv]
  have hrhs_tend : Filter.Tendsto (fun j : ℕ =>
      C_g0 + (r j) ^ (-(2 * d)) *
        (2 * Real.sqrt C_g0 * (r j) ^ d * ‖w j (q_seq j) - g‖ + ‖w j (q_seq j) - g‖ ^ 2 +
         1 / ((j : ℝ) + 1) + ∫ q in Set.Ioo (ε j) (t j), ∫ y : Space3, gradNormSq (gradW j) q y))
      Filter.atTop (nhds C_g0) := by
    have hdiff0 : Filter.Tendsto (fun j => ‖w j (q_seq j) - g‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hq_strong
    have h1 : Filter.Tendsto (fun j => (r j) ^ (-(2 * d))) Filter.atTop (nhds (r_lim ^ (-(2 * d)))) :=
      hr_tend.rpow_const (Or.inl hr_lim.ne')
    have h2 : Filter.Tendsto (fun j => (r j) ^ d) Filter.atTop (nhds (r_lim ^ d)) :=
      hr_tend.rpow_const (Or.inl hr_lim.ne')
    have h3 : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h4 : Filter.Tendsto (fun j => 2 * Real.sqrt C_g0 * (r j) ^ d * ‖w j (q_seq j) - g‖ + ‖w j (q_seq j) - g‖ ^ 2 +
        1 / ((j : ℝ) + 1) + ∫ q in Set.Ioo (ε j) (t j), ∫ y : Space3, gradNormSq (gradW j) q y) Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun j => 2 * Real.sqrt C_g0 * (r j) ^ d * ‖w j (q_seq j) - g‖) Filter.atTop (nhds 0) := by
        simpa using (h2.const_mul (2 * Real.sqrt C_g0)).mul hdiff0
      have hb : Filter.Tendsto (fun j => ‖w j (q_seq j) - g‖ ^ 2) Filter.atTop (nhds 0) := by
        simpa using hdiff0.pow 2
      simpa using ((ha.add hb).add h3).add hdissip
    simpa using tendsto_const_nhds.add (h1.mul h4)
  have hM2_le : M ^ 2 ≤ C_g0 := le_of_tendsto_of_tendsto hE_lim hrhs_tend (Filter.Eventually.of_forall hE_le)
  linarith

/-- Helper: Case 3 subcase where `ε_j = t_j` for all `j` and `r_j → 0`, giving
`M² = lim E_{r_j}(t_j) ≤ (2 / c1)² < M²`. -/
lemma case3_eps_eq_t_contradiction
    (c : CIJPProfileData) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (g : EnergySpace) (i0 : Fin m)
    (hg0 : CenteredBound g (cfg.centers i0))
    {c1 M σ : ℝ} (hc1 : 0 < c1) (hM : 0 < M)
    (hlyap_l : ∀ v : sp.F, c1 * ‖v‖ ≤ sp.lyapNorm v)
    (hM_gt : (2 / c1) ^ 2 < M ^ 2)
    {ε r : ℕ → ℝ} {f : ℕ → Fin m → sp.F} {f_lim : sp.F}
    {w0 : ℕ → EnergySpace} {w : ℕ → ℝ → EnergySpace}
    {gradW : ℕ → ℝ → Space3 → Fin 3 → Space3}
    (hε_pos : ∀ j, 0 < ε j) (hr_ge : ∀ j, Real.sqrt (ε j) ≤ r j)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds 0))
    (hσ_tend : Filter.Tendsto (fun j => ε j / (r j) ^ 2) Filter.atTop (nhds σ))
    (hf_bd : ∀ j, ∀ k : Fin m, sp.lyapNorm (f j k) ≤ 2)
    (hf_tend : Filter.Tendsto (fun j => f j i0) Filter.atTop (nhds f_lim))
    (hw0 : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k)))
    (hw_init : ∀ j, w j (ε j) = w0 j)
    (hE_lim : Filter.Tendsto (fun j => centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (ε j))
      Filter.atTop (nhds (M ^ 2))) :
    False := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  have hr_pos : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (Real.sqrt_pos.mpr (hε_pos j)) (hr_ge j)
  have hε_le_r2 : ∀ j, ε j ≤ (r j) ^ 2 := fun j => by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr_ge j) 2
    rwa [Real.sq_sqrt (hε_pos j).le] at this
  let z_σ : Space3 → Space3 := fun y =>
    if hσ : 0 < σ then σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) else 0
  have hinit_s := rescaled_initial_trace_strong ha1 ha2 sp ker cfg g i0 hg0
    hε_pos hr_pos hε_le_r2 hr_tend hσ_tend hf_bd hf_tend hw0 1 one_pos
  have hzσ_bd : ∫ y in Metric.ball (0 : Space3) 1, ‖z_σ y‖ ^ 2 ≤ (2 / c1) ^ 2 := by
    by_cases hσ : 0 < σ
    · have hσ_le1 : σ ≤ 1 := le_of_tendsto hσ_tend (Filter.Eventually.of_forall fun j =>
        (div_le_one (sq_pos_of_pos (hr_pos j))).mpr (hε_le_r2 j))
      have hfl_norm : ‖f_lim‖ ≤ 2 / c1 := by
        refine le_of_tendsto hf_tend.norm (Filter.Eventually.of_forall fun j => ?_)
        rw [le_div_iff₀ hc1, mul_comm]; exact le_trans (hlyap_l (f j i0)) (hf_bd j i0)
      have hpt : (fun y : Space3 => ‖z_σ y‖ ^ 2) =
          fun y => (σ ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖(sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)‖ ^ 2 := by
        ext y; simp only [z_σ, hσ, ↓reduceDIte, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hσ.le _), mul_pow]
      have hint : Integrable (fun y : Space3 => ‖z_σ y‖ ^ 2) volume := by
        rw [hpt]
        exact (((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable).mp
          (Lp.memLp (sp.embed f_lim).1)).comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hσ).ne')).const_mul _
      have hpow : (σ ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt σ) ^ (3 : ℝ) = σ ^ d := by
        rw [← Real.rpow_natCast (σ ^ _) 2, ← Real.rpow_mul hσ.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ]; congr 1; dsimp [d]; norm_num; ring
      calc ∫ y in Metric.ball (0 : Space3) 1, ‖z_σ y‖ ^ 2
          ≤ ∫ y : Space3, ‖z_σ y‖ ^ 2 := setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ = (σ ^ (a - (1 / 2 : ℝ))) ^ 2 * ((Real.sqrt σ) ^ (3 : ℝ) * ‖sp.embed f_lim‖ ^ 2) := by
            rw [hpt, integral_const_mul,
              space3_smul_integral (f := fun x => ‖(sp.embed f_lim).1 x‖ ^ 2) (Real.sqrt σ)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hσ)),
              smul_eq_mul, Real.inv_rpow (Real.sqrt_nonneg σ), Real.rpow_neg (Real.sqrt_nonneg σ), inv_inv,
              ← energySpace_norm_sq_eq' (sp.embed f_lim)]
        _ = σ ^ d * ‖f_lim‖ ^ 2 := by rw [← mul_assoc, hpow, sp.embed.norm_map]
        _ ≤ 1 * (2 / c1) ^ 2 := mul_le_mul (Real.rpow_le_one hσ.le hσ_le1 hd_pos.le)
            (pow_le_pow_left₀ (norm_nonneg _) hfl_norm 2) (sq_nonneg _) zero_le_one
        _ = (2 / c1) ^ 2 := one_mul _
    · have h0 : ∀ y : Space3, z_σ y = 0 := fun y => by simp [z_σ, hσ]
      simp [h0]; positivity
  -- Rewrite `centeredEnergy (w j) (gradW j) x0 a (ε j) (r j) (ε j)` as `∫_{B_1} ‖r_j^{1-2a} (w0 j)(x0 + r_j y)‖²`!
  have hE_eq : ∀ j, centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (ε j) =
      ∫ y in Metric.ball (0 : Space3) 1, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2 := fun j => by
    unfold centeredEnergy
    rw [Set.Ioo_self, Measure.restrict_empty, integral_zero_measure, add_zero]
    have hset : { val : ℝ | ∃ q ∈ Set.Icc (ε j) (ε j),
        val = ∫ y in Metric.ball (cfg.centers i0) (r j), ‖(w j q).1 y‖ ^ 2 } =
        { ∫ y in Metric.ball (cfg.centers i0) (r j), ‖(w0 j).1 y‖ ^ 2 } := by
      ext val; simp [Set.Icc_self, hw_init j]
    rw [hset, csSup_singleton]
    have hpt : (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2) =
        fun y => ((r j) ^ (1 - 2 * a)) ^ 2 * ‖(w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2 := by
      ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hr_pos j).le _), mul_pow]
    rw [hpt, integral_const_mul,
      integral_ball_rescale_eq (R := 1) (hr_pos j) (cfg.centers i0) (fun x => ‖(w0 j).1 x‖ ^ 2),
      mul_one, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast ((r j) ^ _) 2, ← Real.rpow_mul (hr_pos j).le, ← Real.rpow_add (hr_pos j)]
    congr 1; norm_num; ring
  -- By Minkowski on `B_1`, `‖u_j‖_{L²(B_1)} ≤ ‖u_j - z_σ‖_{L²(B_1)} + ‖z_σ‖_{L²(B_1)} → ‖z_σ‖_{L²(B_1)} ≤ 2/c1`!
  have hE_le : ∀ j, centeredEnergy (w j) (gradW j) (cfg.centers i0) a (ε j) (r j) (ε j) ≤
      (Real.sqrt (∫ y in Metric.ball (0 : Space3) 1, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) +
        2 / c1) ^ 2 := fun j => by
    rw [hE_eq j]
    let μ1 := volume.restrict (Metric.ball (0 : Space3) 1)
    have hqmp : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i0 + r j • y) volume volume := by
      have hm_aff : Measurable (fun y : Space3 => cfg.centers i0 + r j • y) :=
        (continuous_const.add (continuous_const_smul (r j))).measurable
      refine ⟨hm_aff, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.map_apply hm_aff hs]
      have hpre : (fun y : Space3 => cfg.centers i0 + r j • y) ⁻¹' s =
          (r j)⁻¹ • ((fun x : Space3 => cfg.centers i0 + x) ⁻¹' s) := by
        ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
        constructor
        · intro hy; exact ⟨r j • y, hy, by rw [smul_smul, inv_mul_cancel₀ (hr_pos j).ne', one_smul]⟩
        · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ (hr_pos j).ne', one_smul]
      rw [hpre, Measure.addHaar_smul volume, (measurePreserving_add_left volume (cfg.centers i0)).measure_preimage hs.nullMeasurableSet, h0, mul_zero]
    have hu_m : MemLp (fun y : Space3 => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)) 2 μ1 := by
      have hm : AEStronglyMeasurable (fun y : Space3 => (r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)) volume :=
        ((Lp.memLp (w0 j).1).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_smul ((r j) ^ (1 - 2 * a))
      have hsq : Integrable (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2) volume := by
        have hpt : (fun y : Space3 => ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2) =
            fun y => ((r j) ^ (1 - 2 * a)) ^ 2 * ‖(w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2 := by
          ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hr_pos j).le _), mul_pow]
        rw [hpt]
        exact ((((memLp_two_iff_integrable_sq_norm (Lp.memLp (w0 j).1).aestronglyMeasurable).mp
          (Lp.memLp (w0 j).1)).comp_add_left (cfg.centers i0)).comp_smul (hr_pos j).ne').const_mul _
      exact ((memLp_two_iff_integrable_sq_norm hm).mpr hsq).restrict (Metric.ball (0 : Space3) 1)
    have hz_m : MemLp z_σ 2 μ1 := by
      by_cases hσ : 0 < σ
      · have heq : z_σ = fun y => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y) := by ext y; simp [z_σ, hσ]
        rw [heq]
        have hm : AEStronglyMeasurable (fun y : Space3 => σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)) volume :=
          ((Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable.comp_quasiMeasurePreserving
            ⟨(continuous_const_smul (Real.sqrt σ)⁻¹).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
              rw [Measure.map_apply (continuous_const_smul (Real.sqrt σ)⁻¹).measurable hs]
              have hpre : (fun y : Space3 => (Real.sqrt σ)⁻¹ • y) ⁻¹' s = (Real.sqrt σ) • s := by
                ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
                constructor
                · intro hy; exact ⟨_, hy, by rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]⟩
                · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_smul]
              rw [hpre, Measure.addHaar_smul volume, h0, mul_zero]⟩).const_smul (σ ^ (a - (1 / 2 : ℝ)))
        have hsq : Integrable (fun y : Space3 => ‖σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)‖ ^ 2) volume := by
          have hpt : (fun y : Space3 => ‖σ ^ (a - (1 / 2 : ℝ)) • (sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)‖ ^ 2) =
              fun y => (σ ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖(sp.embed f_lim).1 ((Real.sqrt σ)⁻¹ • y)‖ ^ 2 := by
            ext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hσ.le _), mul_pow]
          rw [hpt]
          exact (((memLp_two_iff_integrable_sq_norm (Lp.memLp (sp.embed f_lim).1).aestronglyMeasurable).mp
            (Lp.memLp (sp.embed f_lim).1)).comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hσ).ne')).const_mul _
        exact ((memLp_two_iff_integrable_sq_norm hm).mpr hsq).restrict (Metric.ball (0 : Space3) 1)
      · have heq : z_σ = 0 := by ext y; simp [z_σ, hσ]
        rw [heq]; exact MemLp.zero
    let uLp := hu_m.toLp _
    let zLp := hz_m.toLp _
    have hu_sq : ‖uLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) 1, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hu_m.coeFn_toLp.mono fun y hy => by dsimp only [uLp]; rw [hy, real_inner_self_eq_norm_sq])
    have hd_sq : ‖uLp - zLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) 1, ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub uLp zLp, hu_m.coeFn_toLp, hz_m.coeFn_toLp] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]
    have hz_sq : ‖zLp‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) 1, ‖z_σ y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hz_m.coeFn_toLp.mono fun y hy => by dsimp only [zLp]; rw [hy, real_inner_self_eq_norm_sq])
    have htri : ‖uLp‖ ≤ ‖uLp - zLp‖ + ‖zLp‖ := by
      calc ‖uLp‖ = ‖(uLp - zLp) + zLp‖ := by abel_nf
        _ ≤ ‖uLp - zLp‖ + ‖zLp‖ := norm_add_le _ _
    have hz_le : ‖zLp‖ ≤ 2 / c1 := by nlinarith [norm_nonneg zLp, hz_sq, hzσ_bd, div_pos two_pos hc1]
    have hd_eq : ‖uLp - zLp‖ = Real.sqrt (∫ y in Metric.ball (0 : Space3) 1,
        ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) := by
      rw [← hd_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [← hu_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hrhs_tend : Filter.Tendsto (fun j =>
      (Real.sqrt (∫ y in Metric.ball (0 : Space3) 1,
        ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2) + 2 / c1) ^ 2)
      Filter.atTop (nhds ((2 / c1) ^ 2)) := by
    have hrt : Filter.Tendsto (fun j => Real.sqrt (∫ y in Metric.ball (0 : Space3) 1,
        ‖(r j) ^ (1 - 2 * a) • (w0 j).1 (cfg.centers i0 + r j • y) - z_σ y‖ ^ 2)) Filter.atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hinit_s; rwa [Real.sqrt_zero] at h1
    simpa using (hrt.add tendsto_const_nhds).pow 2
  have hM2_le : M ^ 2 ≤ (2 / c1) ^ 2 := le_of_tendsto_of_tendsto hE_lim hrhs_tend (Filter.Eventually.of_forall hE_le)
  linarith

/-- **Lemma 4.1 Part (a)**: For sufficiently large `M ≥ M_min` and sufficiently small `T_str ∈ (0, 1)`,
every regularized solution obeying the bootstrap bounds on `[ε, t]` with `t ≤ T_str` satisfies the
STRICT centered energy inequality `supCenteredEnergy w gradW (cfg.centers k) a ε t < M²` at every
center `k : Fin m`. -/
theorem lemma_4_1_partA
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    (ns : MollifiedNSFacts)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i)) :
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
            ∀ k : Fin m, supCenteredEnergy w gradW (cfg.centers k) a ε t < M ^ 2 := by
  rcases lemma_3_1_proof c hf a ha1 ha2 sp with ⟨C_F, hC_F_pos, hL31⟩
  rcases lyapNorm_equiv sp with ⟨c1, c2, hc1, _, hlyap_eq⟩
  have hg_copy := hg
  choose Cg hCg using hg_copy
  let Cg_max : ℝ := ∑ k : Fin m, max (Cg k) 0
  have hCg_max_ge : ∀ k : Fin m, max (Cg k) 0 ≤ Cg_max := fun k =>
    Finset.single_le_sum (f := fun j : Fin m => max (Cg j) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ k)
  let B_inner : ℝ := max ((9 / 2 : ℝ) * C_F) (max ((3 / 2 : ℝ) * (2 / c1) ^ 2) (max Cg_max (‖g‖ ^ 2)))
  let B_min : ℝ := B_inner + 1
  have hB_CF : (9 / 2 : ℝ) * C_F ≤ B_inner := le_max_left _ _
  have hB_c1 : (3 / 2 : ℝ) * (2 / c1) ^ 2 ≤ B_inner := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_Cg : ∀ k : Fin m, max (max (Cg k) 0) (‖g‖ ^ 2) ≤ B_inner := fun k =>
    le_trans (max_le_max_right _ (hCg_max_ge k)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB_min_pos : 0 < B_min := by
    have : 0 ≤ (9 / 2 : ℝ) * C_F := by positivity
    dsimp only [B_min]; linarith
  refine ⟨Real.sqrt B_min, Real.sqrt_pos.mpr hB_min_pos, ?_⟩
  intro M hM_ge
  have hM : 0 < M := lt_of_lt_of_le (Real.sqrt_pos.mpr hB_min_pos) hM_ge
  have hM2_ge : B_min ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_ge 2
    rwa [Real.sq_sqrt hB_min_pos.le] at this
  have hM_CF : (9 / 2 : ℝ) * C_F < M ^ 2 := by dsimp only [B_min] at hM2_ge; linarith
  have hM_c1 : (3 / 2 : ℝ) * (2 / c1) ^ 2 < M ^ 2 := by dsimp only [B_min] at hM2_ge; linarith
  have hM_c1' : (2 / c1) ^ 2 < M ^ 2 := by nlinarith [sq_nonneg (2 / c1)]
  have hM_Cg : ∀ k : Fin m, max (max (Cg k) 0) (‖g‖ ^ 2) < M ^ 2 := fun k => by
    have hk := hB_Cg k; dsimp only [B_min] at hM2_ge; linarith
  by_contra hno
  push Not at hno
  -- For each `j : ℕ`, take `T_str = 1 / (j + 2) ∈ (0, 1)` to extract a counterexample sequence!
  have hfail : ∀ j : ℕ, ∃ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℝ) (f : Fin m → sp.F)
      (w0 : EnergySpace) (w : ℝ → EnergySpace)
      (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) (k : Fin m),
      (0 < ε ∧ ε ≤ t ∧ t ≤ 1 / ((j : ℝ) + 2) ∧ 0 < h ∧ h ≤ Real.sqrt ε) ∧
      (∀ l : Fin m, sp.lyapNorm (f l) ≤ 2) ∧
      ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
        mollify ker ε g.1 x +
          ∑ l : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f l)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers l))) ∧
      IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b) w0 ε h w gradW p ∧
      (∀ l : Fin m, ∀ q ∈ Set.Icc ε t,
        supCenteredEnergy w gradW (cfg.centers l) a ε q ≤ M ^ 2 ∧
        sp.lyapNorm (rescaledProjCoord sp w (cfg.centers l) q) ≤ 1) ∧
      M ^ 2 ≤ supCenteredEnergy w gradW (cfg.centers k) a ε t := by
    intro j
    have hTpos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    have hTlt1 : (1 : ℝ) / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    rcases hno (1 / ((j : ℝ) + 2)) hTpos hTlt1 with ⟨b, ε, h, t, f, w0, w, gradW, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, k, hk⟩
    exact ⟨b, ε, h, t, f, w0, w, gradW, p, k, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, hk⟩
  choose b0 ε0 h0 t0 f0 w00 w_0 gradW0 p0 k0 hparams0 hf_bd0 hw00 hreg0 hboot0 hge0 using hfail
  -- Pigeonhole on `k0 : ℕ → Fin m` to fix a single center `i0 : Fin m`!
  rcases Finite.exists_infinite_fiber k0 with ⟨i0, hi0_inf⟩
  rcases exists_strictMono_of_infinite (Set.infinite_coe_iff.mp hi0_inf) with ⟨φ0, hφ0_mono, hφ0_mem⟩
  have hφ0_eq : ∀ j, k0 (φ0 j) = i0 := fun j => hφ0_mem j
  let b1 := fun j => b0 (φ0 j)
  let ε1 := fun j => ε0 (φ0 j)
  let h1 := fun j => h0 (φ0 j)
  let t1 := fun j => t0 (φ0 j)
  let f1 := fun j => f0 (φ0 j)
  let w01 := fun j => w00 (φ0 j)
  let w1 := fun j => w_0 (φ0 j)
  let gradW1 := fun j => gradW0 (φ0 j)
  let p1 := fun j => p0 (φ0 j)
  have hparams1 : ∀ j, 0 < ε1 j ∧ ε1 j ≤ t1 j ∧ t1 j ≤ 1 ∧ 0 < h1 j ∧ h1 j ≤ Real.sqrt (ε1 j) := fun j => by
    have hp := hparams0 (φ0 j)
    refine ⟨hp.1, hp.2.1, le_trans hp.2.2.1 ?_, hp.2.2.2.1, hp.2.2.2.2⟩
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (φ0 j)]
  have ht1_tend : Filter.Tendsto t1 Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((φ0 j : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have hu : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact hu.comp hφ0_mono.tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Filter.Eventually.of_forall fun j => lt_of_lt_of_le (hparams1 j).1 (hparams1 j).2.1 |>.le)
      (Filter.Eventually.of_forall fun j => (hparams0 (φ0 j)).2.2.1)
  have hf_bd1 : ∀ j, ∀ k : Fin m, sp.lyapNorm (f1 j k) ≤ 2 := fun j => hf_bd0 (φ0 j)
  have hw01 : ∀ j, ((w01 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε1 j) g.1 x +
        ∑ k : Fin m, (ε1 j) ^ (a - (1 / 2 : ℝ)) • (sp.embed (f1 j k)).1 ((Real.sqrt (ε1 j))⁻¹ • (x - cfg.centers k)) := fun j => hw00 (φ0 j)
  have hreg1 : ∀ j, IsRegularizedSolution ker (multiApproxProfile c θ cfg (b1 j)) (multiDefectTensor c θ cfg (b1 j))
      (w01 j) (ε1 j) (h1 j) (w1 j) (gradW1 j) (p1 j) := fun j => hreg0 (φ0 j)
  have hboot1 : ∀ j, ∀ k : Fin m, ∀ q ∈ Set.Icc (ε1 j) (t1 j),
      supCenteredEnergy (w1 j) (gradW1 j) (cfg.centers k) a (ε1 j) q ≤ M ^ 2 := fun j k q hq => (hboot0 (φ0 j) k q hq).1
  have hlyap1 : ∀ j, sp.lyapNorm (rescaledProjCoord sp (w1 j) (cfg.centers i0) (t1 j)) ≤ 1 := fun j =>
    (hboot0 (φ0 j) i0 (t1 j) (Set.right_mem_Icc.mpr (hparams1 j).2.1)).2
  -- Extract near-maximizing radius `r1 j ≥ √(t1 j)` with `centeredEnergy ... (r1 j) → M²`!
  have hr1_ex : ∀ j : ℕ, ∃ r : ℝ, Real.sqrt (t1 j) ≤ r ∧
      M ^ 2 - 1 / ((j : ℝ) + 1) < centeredEnergy (w1 j) (gradW1 j) (cfg.centers i0) a (ε1 j) r (t1 j) ∧
      centeredEnergy (w1 j) (gradW1 j) (cfg.centers i0) a (ε1 j) r (t1 j) ≤ M ^ 2 := by
    intro j
    have hsup_eq : supCenteredEnergy (w1 j) (gradW1 j) (cfg.centers i0) a (ε1 j) (t1 j) = M ^ 2 := by
      have hle := hboot1 j i0 (t1 j) (Set.right_mem_Icc.mpr (hparams1 j).2.1)
      have hge := hge0 (φ0 j); rw [hφ0_eq j] at hge
      linarith
    let Sset : Set ℝ := { val : ℝ | ∃ r : ℝ, Real.sqrt (t1 j) ≤ r ∧
      val = centeredEnergy (w1 j) (gradW1 j) (cfg.centers i0) a (ε1 j) r (t1 j) }
    have hSne : Sset.Nonempty := ⟨_, Real.sqrt (t1 j), le_rfl, rfl⟩
    have hSbd : BddAbove Sset := by
      -- Since `supCenteredEnergy = sSup Sset = M²`, `Sset` is bounded above by global energy bound or wait:
      -- use `global_energy_bound_eq9` to show `BddAbove Sset`!
      rcases global_energy_bound_eq9 c θ ker cfg ha1 ha2 with ⟨C_glob, hC_glob, hglob⟩
      let d : ℝ := (1 : ℝ) / 2 + 2 * a
      have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
      have ht_pos : 0 < t1 j := lt_of_lt_of_le (hparams1 j).1 (hparams1 j).2.1
      refine ⟨(Real.sqrt (t1 j)) ^ (-(2 * d)) * (2 * (‖w01 j‖ ^ 2 + C_glob * (M ^ 2 + 1))), ?_⟩
      rintro _ ⟨r, hr_ge, rfl⟩
      have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr ht_pos) hr_ge
      have hpow_le : r ^ (-(2 * d)) ≤ (Real.sqrt (t1 j)) ^ (-(2 * d)) :=
        Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr ht_pos) hr_ge (by linarith)
      have hsup_w : sSup { val : ℝ | ∃ q ∈ Set.Icc (ε1 j) (t1 j), val = ∫ y in Metric.ball (cfg.centers i0) r, ‖(w1 j q).1 y‖ ^ 2 } ≤
          ‖w01 j‖ ^ 2 + C_glob * (M ^ 2 + 1) := by
        refine csSup_le ⟨_, ε1 j, Set.left_mem_Icc.mpr (hparams1 j).2.1, rfl⟩ ?_
        rintro _ ⟨q, hq, rfl⟩
        have h1 := (hglob (b1 j) M (ε1 j) (h1 j) (t1 j) (w01 j) (w1 j) (gradW1 j) (p1 j) hM.le
          (hparams1 j).1 (hparams1 j).2.1 (hparams1 j).2.2.1 (hreg1 j) (hboot1 j) q hq).2.2
        have hgrad_nn : 0 ≤ ∫ s in Set.Ioo (ε1 j) q, ∫ x : Space3, gradNormSq (gradW1 j) s x :=
          integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hqd : q ^ d ≤ 1 := Real.rpow_le_one (lt_of_lt_of_le (hparams1 j).1 hq.1).le (le_trans hq.2 (hparams1 j).2.2.1) hd_pos.le
        have hball_le : ∫ y in Metric.ball (cfg.centers i0) r, ‖(w1 j q).1 y‖ ^ 2 ≤ ‖w1 j q‖ ^ 2 := by
          rw [energySpace_norm_sq_eq' (w1 j q)]
          exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w1 j q).1).aestronglyMeasurable).mp
            (Lp.memLp (w1 j q).1)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        have h3 : M ^ 2 * q ^ d + q ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M, le_trans hq.2 (hparams1 j).2.2.1]
        nlinarith
      have hgrad_w : ∫ q in Set.Ioo (ε1 j) (t1 j), ∫ y in Metric.ball (cfg.centers i0) r, gradNormSq (gradW1 j) q y ≤
          ‖w01 j‖ ^ 2 + C_glob * (M ^ 2 + 1) := by
        have hG_int := gradNormSq_integrable_of_reg (hreg1 j) (hparams1 j).2.2.1
        have hrest : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradW1 j) tx.1 tx.2)
            ((volume.restrict (Set.Ioo (ε1 j) (t1 j))).prod (volume.restrict (Metric.ball (cfg.centers i0) r))) :=
          hG_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
        have hle_glob : ∫ q in Set.Ioo (ε1 j) (t1 j), ∫ y in Metric.ball (cfg.centers i0) r, gradNormSq (gradW1 j) q y ≤
            ∫ q in Set.Ioo (ε1 j) (t1 j), ∫ y : Space3, gradNormSq (gradW1 j) q y := by
          refine integral_mono_ae hrest.integral_prod_left hG_int.integral_prod_left ?_
          filter_upwards [(integrable_prod_iff hG_int.aestronglyMeasurable).mp hG_int |>.1] with q hq_int
          exact setIntegral_le_integral hq_int (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have h1 := (hglob (b1 j) M (ε1 j) (h1 j) (t1 j) (w01 j) (w1 j) (gradW1 j) (p1 j) hM.le
          (hparams1 j).1 (hparams1 j).2.1 (hparams1 j).2.2.1 (hreg1 j) (hboot1 j) (t1 j) (Set.right_mem_Icc.mpr (hparams1 j).2.1)).2.2
        have htd : (t1 j) ^ d ≤ 1 := Real.rpow_le_one ht_pos.le (hparams1 j).2.2.1 hd_pos.le
        have h3 : M ^ 2 * (t1 j) ^ d + t1 j ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M, (hparams1 j).2.2.1]
        nlinarith [sq_nonneg ‖w1 j (t1 j)‖]
      unfold centeredEnergy
      have hnn : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc (ε1 j) (t1 j), val = ∫ y in Metric.ball (cfg.centers i0) r, ‖(w1 j q).1 y‖ ^ 2 } +
          ∫ q in Set.Ioo (ε1 j) (t1 j), ∫ y in Metric.ball (cfg.centers i0) r, gradNormSq (gradW1 j) q y := by
        have h1 : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc (ε1 j) (t1 j), val = ∫ y in Metric.ball (cfg.centers i0) r, ‖(w1 j q).1 y‖ ^ 2 } :=
          le_trans (integral_nonneg fun _ => sq_nonneg _) (le_csSup ⟨‖w01 j‖ ^ 2 + C_glob * (M ^ 2 + 1), by
            rintro _ ⟨q, hq, rfl⟩
            have h1 := (hglob (b1 j) M (ε1 j) (h1 j) (t1 j) (w01 j) (w1 j) (gradW1 j) (p1 j) hM.le
              (hparams1 j).1 (hparams1 j).2.1 (hparams1 j).2.2.1 (hreg1 j) (hboot1 j) q hq).2.2
            have hgrad_nn : 0 ≤ ∫ s in Set.Ioo (ε1 j) q, ∫ x : Space3, gradNormSq (gradW1 j) s x :=
              integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hqd : q ^ d ≤ 1 := Real.rpow_le_one (lt_of_lt_of_le (hparams1 j).1 hq.1).le (le_trans hq.2 (hparams1 j).2.2.1) hd_pos.le
            have hball_le : ∫ y in Metric.ball (cfg.centers i0) r, ‖(w1 j q).1 y‖ ^ 2 ≤ ‖w1 j q‖ ^ 2 := by
              rw [energySpace_norm_sq_eq' (w1 j q)]
              exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w1 j q).1).aestronglyMeasurable).mp
                (Lp.memLp (w1 j q).1)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            have h3 : M ^ 2 * q ^ d + q ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M, le_trans hq.2 (hparams1 j).2.2.1]
            nlinarith⟩ ⟨ε1 j, Set.left_mem_Icc.mpr (hparams1 j).2.1, rfl⟩)
        have h2 : 0 ≤ ∫ q in Set.Ioo (ε1 j) (t1 j), ∫ y in Metric.ball (cfg.centers i0) r, gradNormSq (gradW1 j) q y :=
          integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      exact mul_le_mul hpow_le (by linarith) hnn (Real.rpow_nonneg (Real.sqrt_pos.mpr ht_pos).le _)
    have hlt : M ^ 2 - 1 / ((j : ℝ) + 1) < sSup Sset := by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      change M ^ 2 - 1 / ((j : ℝ) + 1) < supCenteredEnergy (w1 j) (gradW1 j) (cfg.centers i0) a (ε1 j) (t1 j)
      linarith
    rcases exists_lt_of_lt_csSup hSne hlt with ⟨val, ⟨r, hr_ge, rfl⟩, hval⟩
    exact ⟨r, hr_ge, hval, hsup_eq ▸ le_csSup hSbd ⟨r, hr_ge, rfl⟩⟩
  choose r1 hr1_ge hr1_gt hr1_le using hr1_ex
  have hr1_pos : ∀ j, 0 < r1 j := fun j => lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le (hparams1 j).1 (hparams1 j).2.1)) (hr1_ge j)
  have hE1_lim : Filter.Tendsto (fun j => centeredEnergy (w1 j) (gradW1 j) (cfg.centers i0) a (ε1 j) (r1 j) (t1 j))
      Filter.atTop (nhds (M ^ 2)) := by
    have hlow : Filter.Tendsto (fun j : ℕ => M ^ 2 - 1 / ((j : ℝ) + 1)) Filter.atTop (nhds (M ^ 2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (Filter.Eventually.of_forall fun j => (hr1_gt j).le) (Filter.Eventually.of_forall hr1_le)
  -- Trichotomy on `r1`!
  rcases positive_seq_trichotomy hr1_pos with ⟨φ1, hφ1_mono, hr_top⟩ | ⟨φ1, hφ1_mono, r_lim, hr_lim_pos, hr_pos_tend⟩ | ⟨φ1, hφ1_mono, hr_zero⟩
  · -- Case 1: `r1 (φ1 j) → ∞`
    exact case1_r_tendsto_atTop_contradiction c θ ker cfg ha1 ha2 sp g i0 hM
      (fun j => hparams1 (φ1 j)) (ht1_tend.comp hφ1_mono.tendsto_atTop)
      (fun j => hr1_ge (φ1 j)) hr_top (fun j => hf_bd1 (φ1 j)) (fun j => hw01 (φ1 j))
      (fun j => hreg1 (φ1 j)) (fun j => hboot1 (φ1 j)) (hE1_lim.comp hφ1_mono.tendsto_atTop)
  · -- Case 2: `r1 (φ1 j) → r_lim ∈ (0, ∞)`
    exact case2_r_tendsto_pos_contradiction c hf θ ker cfg ha1 ha2 sp g i0 (hCg i0) hM hr_lim_pos (hM_Cg i0)
      (fun j => hparams1 (φ1 j)) (ht1_tend.comp hφ1_mono.tendsto_atTop)
      (fun j => hr1_ge (φ1 j)) hr_pos_tend (fun j => hf_bd1 (φ1 j)) (fun j => hw01 (φ1 j))
      (fun j => hreg1 (φ1 j)) (fun j => hboot1 (φ1 j)) (hE1_lim.comp hφ1_mono.tendsto_atTop)
  · -- Case 3: `r1 (φ1 j) → 0`
    -- Shift so `r ≤ 1` for all `j`!
    rcases Filter.eventually_atTop.mp (hr_zero.eventually (gt_mem_nhds one_pos)) with ⟨N1, hN1⟩
    let ψ1 : ℕ → ℕ := fun j => φ1 (j + N1)
    have hψ1_mono : StrictMono ψ1 := fun i j hij => hφ1_mono (Nat.add_lt_add_right hij N1)
    have hr_le1 : ∀ j, r1 (ψ1 j) ≤ 1 := fun j => (hN1 (j + N1) (Nat.le_add_left N1 j)).le
    have hr_z1 : Filter.Tendsto (fun j => r1 (ψ1 j)) Filter.atTop (nhds 0) :=
      hr_zero.comp (tendsto_add_atTop_nat N1)
    -- Extract convergent subsequences for `σ_j = ε_j / r_j² ∈ [0, 1]`, `S_j = t_j / r_j² ∈ [0, 1]`, and `f_j i0 ∈ closedBall 0 (2/c1)`!
    have hσ_01 : ∀ j, ε1 (ψ1 j) / (r1 (ψ1 j)) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun j =>
      ⟨div_nonneg (hparams1 (ψ1 j)).1.le (sq_nonneg _), (div_le_one (sq_pos_of_pos (hr1_pos (ψ1 j)))).mpr
        (le_trans (hparams1 (ψ1 j)).2.1 (by have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr1_ge (ψ1 j)) 2; rwa [Real.sq_sqrt (lt_of_lt_of_le (hparams1 (ψ1 j)).1 (hparams1 (ψ1 j)).2.1).le] at this))⟩
    rcases isCompact_Icc.tendsto_subseq hσ_01 with ⟨σ, hσ_01_mem, φ2, hφ2_mono, hσ_tend⟩
    have hS_01 : ∀ j, t1 (ψ1 (φ2 j)) / (r1 (ψ1 (φ2 j))) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun j =>
      ⟨div_nonneg (lt_of_lt_of_le (hparams1 (ψ1 (φ2 j))).1 (hparams1 (ψ1 (φ2 j))).2.1).le (sq_nonneg _),
        (div_le_one (sq_pos_of_pos (hr1_pos (ψ1 (φ2 j))))).mpr
          (by have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr1_ge (ψ1 (φ2 j))) 2; rwa [Real.sq_sqrt (lt_of_lt_of_le (hparams1 (ψ1 (φ2 j))).1 (hparams1 (ψ1 (φ2 j))).2.1).le] at this)⟩
    rcases isCompact_Icc.tendsto_subseq hS_01 with ⟨S, hS_01_mem, φ3, hφ3_mono, hS_tend⟩
    have hf_ball : ∀ j, f1 (ψ1 (φ2 (φ3 j))) i0 ∈ Metric.closedBall (0 : sp.F) (2 / c1) := fun j => by
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc1, mul_comm]
      exact le_trans (hlyap_eq (f1 (ψ1 (φ2 (φ3 j))) i0)).1 (hf_bd1 (ψ1 (φ2 (φ3 j))) i0)
    rcases (isCompact_closedBall (0 : sp.F) (2 / c1)).tendsto_subseq hf_ball with ⟨f_lim, _, φ4, hφ4_mono, hf_tend⟩
    let idx : ℕ → ℕ := fun j => ψ1 (φ2 (φ3 (φ4 j)))
    have hidx_mono : StrictMono idx := hψ1_mono.comp (hφ2_mono.comp (hφ3_mono.comp hφ4_mono))
    have hσ_t : Filter.Tendsto (fun j => ε1 (idx j) / (r1 (idx j)) ^ 2) Filter.atTop (nhds σ) :=
      (hσ_tend.comp hφ3_mono.tendsto_atTop).comp hφ4_mono.tendsto_atTop
    have hS_t : Filter.Tendsto (fun j => t1 (idx j) / (r1 (idx j)) ^ 2) Filter.atTop (nhds S) :=
      hS_tend.comp hφ4_mono.tendsto_atTop
    have hr_t : Filter.Tendsto (fun j => r1 (idx j)) Filter.atTop (nhds 0) :=
      hr_z1.comp (hφ2_mono.comp (hφ3_mono.comp hφ4_mono)).tendsto_atTop
    have hE_t : Filter.Tendsto (fun j => centeredEnergy (w1 (idx j)) (gradW1 (idx j)) (cfg.centers i0) a (ε1 (idx j)) (r1 (idx j)) (t1 (idx j)))
        Filter.atTop (nhds (M ^ 2)) := hE1_lim.comp hidx_mono.tendsto_atTop
    -- Split on whether `ε1 (idx j) = t1 (idx j)` occurs infinitely often!
    by_cases hinf_eq : Set.Infinite { j : ℕ | ε1 (idx j) = t1 (idx j) }
    · rcases exists_strictMono_of_infinite hinf_eq with ⟨φ5, hφ5_mono, hφ5_mem⟩
      have hφ5_eq : ∀ j, ε1 (idx (φ5 j)) = t1 (idx (φ5 j)) := fun j => hφ5_mem j
      exact case3_eps_eq_t_contradiction (gradW := fun j => gradW1 (idx (φ5 j))) c ker cfg ha1 ha2 sp g i0 (hg i0) hc1 hM
        (fun v => (hlyap_eq v).1) hM_c1'
        (fun j => (hparams1 (idx (φ5 j))).1)
        (fun j => by rw [hφ5_eq j]; exact hr1_ge (idx (φ5 j)))
        (hr_t.comp hφ5_mono.tendsto_atTop)
        (hσ_t.comp hφ5_mono.tendsto_atTop)
        (fun j => hf_bd1 (idx (φ5 j)))
        (hf_tend.comp hφ5_mono.tendsto_atTop)
        (fun j => hw01 (idx (φ5 j)))
        (fun j => (hreg1 (idx (φ5 j))).init_eq)
        ((hE_t.comp hφ5_mono.tendsto_atTop).congr fun j => by dsimp only [Function.comp_apply]; rw [hφ5_eq j])
    · -- Eventually `ε1 (idx j) < t1 (idx j)`: shift by `N2`!
      rw [Set.not_infinite] at hinf_eq
      have hev_lt : ∀ᶠ j in Filter.atTop, ε1 (idx j) < t1 (idx j) := by
        rcases hinf_eq.bddAbove with ⟨N2, hN2⟩
        rw [Filter.eventually_atTop]
        refine ⟨N2 + 1, fun j hj => lt_of_le_of_ne (hparams1 (idx j)).2.1 fun heq => ?_⟩
        have hle : j ≤ N2 := hN2 heq
        omega
      rcases Filter.eventually_atTop.mp hev_lt with ⟨N2, hN2⟩
      let idx' : ℕ → ℕ := fun j => idx (j + N2)
      have hlt_all : ∀ j, 0 < ε1 (idx' j) ∧ ε1 (idx' j) < t1 (idx' j) ∧ t1 (idx' j) ≤ 1 ∧ 0 < h1 (idx' j) ∧ h1 (idx' j) ≤ Real.sqrt (ε1 (idx' j)) := fun j =>
        ⟨(hparams1 (idx' j)).1, hN2 (j + N2) (Nat.le_add_left N2 j), (hparams1 (idx' j)).2.2.1,
         (hparams1 (idx' j)).2.2.2.1, (hparams1 (idx' j)).2.2.2.2⟩
      have hσ_le_S : σ ≤ S := le_of_tendsto_of_tendsto hσ_t hS_t
        (Filter.Eventually.of_forall fun j => div_le_div_of_nonneg_right (hparams1 (idx j)).2.1 (sq_nonneg _))
      rcases eq_or_lt_of_le hσ_le_S with rfl | hσS
      · -- Subcase 3a: `σ = S`
        exact case3a_sigma_eq_S_contradiction c ns θ ker cfg ha1 ha2 sp g i0 (hg i0) hc1
          (fun v => (hlyap_eq v).1) hM hM_c1 hlt_all
          (fun j => hr1_ge (idx' j)) (fun j => hr_le1 (φ2 (φ3 (φ4 (j + N2)))))
          (hr_t.comp (tendsto_add_atTop_nat N2))
          (hσ_t.comp (tendsto_add_atTop_nat N2))
          (hS_t.comp (tendsto_add_atTop_nat N2))
          (fun j => hf_bd1 (idx' j)) (hf_tend.comp (tendsto_add_atTop_nat N2))
          (fun j => hw01 (idx' j)) (fun j => hreg1 (idx' j)) (fun j => hboot1 (idx' j))
          (hE_t.comp (tendsto_add_atTop_nat N2))
      · -- Subcase 3b: `σ < S`
        exact case3b_sigma_lt_S_contradiction c hf ns θ ker cfg ha1 ha2 sp g i0 (hg i0)
          hC_F_pos hM hM_CF hσ_01_mem.1 hσS hS_01_mem.2 hL31 hlt_all
          (fun j => hr1_ge (idx' j)) (fun j => hr_le1 (φ2 (φ3 (φ4 (j + N2)))))
          (hr_t.comp (tendsto_add_atTop_nat N2))
          (hσ_t.comp (tendsto_add_atTop_nat N2))
          (hS_t.comp (tendsto_add_atTop_nat N2))
          (fun j => hf_bd1 (idx' j)) (hf_tend.comp (tendsto_add_atTop_nat N2))
          (fun j => hw01 (idx' j)) (fun j => hreg1 (idx' j)) (fun j => hboot1 (idx' j))
          (fun j => hlyap1 (idx' j)) (hE_t.comp (tendsto_add_atTop_nat N2))

end NavierStokesPrevalence
