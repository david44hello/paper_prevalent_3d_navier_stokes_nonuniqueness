-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Defs.NavierStokes
public import NavierStokesPrevalence.Defs.CitedCIJP
public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Proofs.EnergySpaceProps
public import NavierStokesPrevalence.Proofs.LebesgueDiff

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 6: Closed Good Sets, Borel Exceptional Sets, Haar Null, Density, and Separation -/

namespace LaneA

/-- Elementary quadratic triangle inequality on a normed space:
`‖v‖² ≤ (1 + δ⁻¹) ‖v - u‖² + (1 + δ) ‖u‖²` for every `δ > 0`. -/
lemma norm_sq_le_weighted_add {E : Type*} [SeminormedAddCommGroup E]
    (u v : E) {δ : ℝ} (hδ : 0 < δ) :
    ‖v‖ ^ 2 ≤ (1 + δ⁻¹) * ‖v - u‖ ^ 2 + (1 + δ) * ‖u‖ ^ 2 := by
  have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
    simpa [sub_add_cancel] using norm_add_le (v - u) u
  have hsq : ‖v‖ ^ 2 ≤ (‖v - u‖ + ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg v) htri 2
  have hcross : 2 * ‖v - u‖ * ‖u‖ ≤ δ⁻¹ * ‖v - u‖ ^ 2 + δ * ‖u‖ ^ 2 := by
    have h0 : 0 ≤ (Real.sqrt δ⁻¹ * ‖v - u‖ - Real.sqrt δ * ‖u‖) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt δ⁻¹ ^ 2 = δ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hδ.le)
    have h2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    have h3 : Real.sqrt δ⁻¹ * Real.sqrt δ = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hδ.le), inv_mul_cancel₀ hδ.ne', Real.sqrt_one]
    nlinarith [sq_nonneg (Real.sqrt δ⁻¹ * ‖v - u‖ - Real.sqrt δ * ‖u‖)]
  nlinarith

/-- Integral of `‖u‖²` over `ℝ³` equals `‖u‖²` for `u : L2Field`. -/
lemma integral_norm_sq_eq_norm_sq (u : L2Field) :
    ∫ y : Space3, ‖(u : Space3 → Space3) y‖ ^ 2 = ‖u‖ ^ 2 := by
  have h : inner ℝ u u = ∫ y : Space3, inner ℝ (u y) (u y) := L2.inner_def u u
  rw [real_inner_self_eq_norm_sq u] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact (real_inner_self_eq_norm_sq (u y)).symm

/-- Weighted `L²` triangle bound over any set `A` for `δ > 0`: `∫_A ‖v‖² ≤ (1 + δ⁻¹) ‖v - u‖² + (1 + δ) ∫_A ‖u‖²`. -/
lemma setIntegral_norm_sq_le_weighted (u v : EnergySpace) (A : Set Space3)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ y in A, ‖(v.1 : Space3 → Space3) y‖ ^ 2 ≤
      (1 + δ⁻¹) * ‖v - u‖ ^ 2 + (1 + δ) * ∫ y in A, ‖(u.1 : Space3 → Space3) y‖ ^ 2 := by
  have hv_int : IntegrableOn (fun y : Space3 => ‖(v.1 : Space3 → Space3) y‖ ^ 2) A :=
    (integrable_norm_sq_energySpace v).integrableOn
  have hu_int : IntegrableOn (fun y : Space3 => ‖(u.1 : Space3 → Space3) y‖ ^ 2) A :=
    (integrable_norm_sq_energySpace u).integrableOn
  have hdiff_int : IntegrableOn (fun y : Space3 => ‖((v - u).1 : Space3 → Space3) y‖ ^ 2) A :=
    (integrable_norm_sq_energySpace (v - u)).integrableOn
  have hpw : ∀ᵐ y ∂(volume.restrict A),
      ‖(v.1 : Space3 → Space3) y‖ ^ 2 ≤
        (1 + δ⁻¹) * ‖((v - u).1 : Space3 → Space3) y‖ ^ 2 +
        (1 + δ) * ‖(u.1 : Space3 → Space3) y‖ ^ 2 := by
    have hae := ae_restrict_of_ae (s := A) (Lp.coeFn_sub v.1 u.1)
    filter_upwards [hae] with y hy
    have hsub : ((v - u).1 : Space3 → Space3) y = (v.1 : Space3 → Space3) y - (u.1 : Space3 → Space3) y :=
      hy
    rw [hsub]
    exact norm_sq_le_weighted_add (u.1 y) (v.1 y) hδ
  have hmono : ∫ y in A, ‖(v.1 : Space3 → Space3) y‖ ^ 2 ≤
      ∫ y in A, ((1 + δ⁻¹) * ‖((v - u).1 : Space3 → Space3) y‖ ^ 2 +
        (1 + δ) * ‖(u.1 : Space3 → Space3) y‖ ^ 2) :=
    integral_mono_ae hv_int ((hdiff_int.const_mul _).add (hu_int.const_mul _)) hpw
  rw [integral_add (hdiff_int.const_mul _) (hu_int.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hle_full : ∫ y in A, ‖((v - u).1 : Space3 → Space3) y‖ ^ 2 ≤ ‖v - u‖ ^ 2 := by
    calc ∫ y in A, ‖((v - u).1 : Space3 → Space3) y‖ ^ 2
        ≤ ∫ y : Space3, ‖((v - u).1 : Space3 → Space3) y‖ ^ 2 :=
          setIntegral_le_integral (integrable_norm_sq_energySpace (v - u))
            (Eventually.of_forall fun _ => sq_nonneg _)
      _ = ‖(v - u).1‖ ^ 2 := integral_norm_sq_eq_norm_sq (v - u).1
      _ = ‖v - u‖ ^ 2 := rfl
  have h1 : 0 ≤ 1 + δ⁻¹ := by positivity
  nlinarith

/-- Monotone exhaustion of an open ball `B_r(x)` by concentric smaller balls `B_{r'}(x)`. -/
lemma setIntegral_ball_le_of_forall_lt (g : EnergySpace) (x : Space3) {r M : ℝ}
    (hr : 0 < r)
    (h : ∀ r' : ℝ, 0 < r' → r' < r →
      ∫ y in Metric.ball x r', ‖(g.1 : Space3 → Space3) y‖ ^ 2 ≤ M) :
    ∫ y in Metric.ball x r, ‖(g.1 : Space3 → Space3) y‖ ^ 2 ≤ M := by
  let f : Space3 → ℝ := fun y => ‖(g.1 : Space3 → Space3) y‖ ^ 2
  have hf_int : Integrable f := integrable_norm_sq_energySpace g
  have hf_nn : ∀ y, 0 ≤ f y := fun y => sq_nonneg _
  let rseq : ℕ → ℝ := fun n => r * (1 - 1 / ((n : ℝ) + 2))
  have hrseq_pos : ∀ n, 0 < rseq n := by
    intro n
    have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      linarith
    exact mul_pos hr h1
  have hrseq_lt : ∀ n, rseq n < r := by
    intro n
    have hdiv : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hrseq_mono : Monotone rseq := by
    intro a b hab
    dsimp [rseq]
    have h1 : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    nlinarith
  have hball_mono : Monotone (fun n => Metric.ball x (rseq n)) :=
    fun a b hab => Metric.ball_subset_ball (hrseq_mono hab)
  have hball_iUnion : (⋃ n : ℕ, Metric.ball x (rseq n)) = Metric.ball x r := by
    ext y
    simp only [Set.mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans (hrseq_lt n)
    · intro hy
      have hgap : 0 < r - dist y x := sub_pos.mpr hy
      obtain ⟨N, hN⟩ := exists_nat_gt (r / (r - dist y x))
      refine ⟨N, ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have h1 : r / ((N : ℝ) + 2) < r - dist y x := by
        rw [div_lt_iff₀ hNpos]
        have hlt : r / (r - dist y x) < (N : ℝ) + 2 := by linarith
        have := (div_lt_iff₀ hgap).mp hlt
        linarith
      dsimp [rseq]
      have h2 : r * (1 - 1 / ((N : ℝ) + 2)) = r - r / ((N : ℝ) + 2) := by ring
      linarith
  have hlim : Tendsto (fun n => ∫ y in Metric.ball x (rseq n), f y) atTop
      (𝓝 (∫ y in Metric.ball x r, f y)) := by
    rw [← hball_iUnion]
    have hmeas : ∀ n, MeasurableSet (Metric.ball x (rseq n)) := fun _ => measurableSet_ball
    -- Use dominated convergence on indicator functions
    have hdom : ∀ n, ∫ y in Metric.ball x (rseq n), f y =
        ∫ y : Space3, (Metric.ball x (rseq n)).indicator f y := fun n =>
      (integral_indicator (hmeas n)).symm
    have hdom_u : ∫ y in (⋃ n, Metric.ball x (rseq n)), f y =
        ∫ y : Space3, (⋃ n, Metric.ball x (rseq n)).indicator f y :=
      (integral_indicator (MeasurableSet.iUnion hmeas)).symm
    simp_rw [hdom, hdom_u]
    refine tendsto_integral_of_dominated_convergence f
      (fun n => hf_int.aestronglyMeasurable.indicator (hmeas n))
      hf_int
      (fun n => Eventually.of_forall fun y => by
        by_cases hy : y ∈ Metric.ball x (rseq n)
        · simp [Set.indicator_of_mem hy, abs_of_nonneg (hf_nn y)]
        · simp [Set.indicator_of_notMem hy, hf_nn y])
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ⋃ n, Metric.ball x (rseq n)
    · rw [Set.indicator_of_mem hy]
      rcases Set.mem_iUnion.mp hy with ⟨N, hN⟩
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      rw [Set.indicator_of_mem (hball_mono hn hN)]
    · rw [Set.indicator_of_notMem hy]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hnot : y ∉ Metric.ball x (rseq n) := fun hmem => hy (Set.mem_iUnion.mpr ⟨n, hmem⟩)
      rw [Set.indicator_of_notMem hnot]
  exact le_of_tendsto hlim (Eventually.of_forall fun n => h (rseq n) (hrseq_pos n) (hrseq_lt n))

/-- Stability of `CenteredBoundVal` under joint convergence `g_n → g` in `H` and `x_n → x` in `ℝ³`. -/
lemma centeredBoundVal_of_tendsto
    {g_n : ℕ → EnergySpace} {g : EnergySpace}
    {x_n : ℕ → Space3} {x : Space3} {C : ℝ}
    (hg : Tendsto g_n atTop (𝓝 g))
    (hx : Tendsto x_n atTop (𝓝 x))
    (hb : ∀ n, CenteredBoundVal (g_n n) (x_n n) C) :
    CenteredBoundVal g x C := by
  intro r hr_pos hr_le1
  have hr3_pos : (0 : ℝ) < r ^ (3 : ℝ) := Real.rpow_pos_of_pos hr_pos 3
  have hrneg : r ^ (-(3 : ℝ)) = (r ^ (3 : ℝ))⁻¹ := Real.rpow_neg hr_pos.le 3
  suffices hint : ∫ y in Metric.ball x r, ‖(g.1 : Space3 → Space3) y‖ ^ 2 ≤ C * r ^ (3 : ℝ) by
    rw [hrneg]
    calc (r ^ (3 : ℝ))⁻¹ * ∫ y in Metric.ball x r, ‖(g.1 : Space3 → Space3) y‖ ^ 2
        ≤ (r ^ (3 : ℝ))⁻¹ * (C * r ^ (3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hr3_pos.le)
      _ = C := by field_simp [hr3_pos.ne']
  refine setIntegral_ball_le_of_forall_lt g x hr_pos fun r' hr'_pos hr'_lt => ?_
  have hC_nonneg : 0 ≤ C := by
    have h0 := hb 0 r hr_pos hr_le1
    have hnn : 0 ≤ r ^ (-(3 : ℝ)) * ∫ y in Metric.ball (x_n 0) r, ‖((g_n 0).1 : Space3 → Space3) y‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hr_pos.le _) (integral_nonneg fun _ => sq_nonneg _)
    exact hnn.trans h0
  suffices hforall : ∀ δ : ℝ, 0 < δ →
      ∫ y in Metric.ball x r', ‖(g.1 : Space3 → Space3) y‖ ^ 2 ≤ (1 + δ) * (C * r ^ (3 : ℝ)) by
    by_contra hlt
    push Not at hlt
    have hgap : 0 < (∫ y in Metric.ball x r', ‖(g.1 : Space3 → Space3) y‖ ^ 2) - C * r ^ (3 : ℝ) :=
      sub_pos.mpr hlt
    by_cases hCr : C * r ^ (3 : ℝ) = 0
    · have h1 := hforall 1 one_pos
      rw [hCr, mul_zero] at h1
      linarith
    · have hCr_pos : 0 < C * r ^ (3 : ℝ) := lt_of_le_of_ne (mul_nonneg hC_nonneg hr3_pos.le) (Ne.symm hCr)
      let δ : ℝ := ((∫ y in Metric.ball x r', ‖(g.1 : Space3 → Space3) y‖ ^ 2) - C * r ^ (3 : ℝ)) /
          (2 * (C * r ^ (3 : ℝ)))
      have hδ_pos : 0 < δ := by positivity
      have h1 := hforall δ hδ_pos
      have hmul : δ * (C * r ^ (3 : ℝ)) =
          ((∫ y in Metric.ball x r', ‖(g.1 : Space3 → Space3) y‖ ^ 2) - C * r ^ (3 : ℝ)) / 2 := by
        dsimp [δ]
        have hC_ne : C ≠ 0 := left_ne_zero_of_mul hCr
        field_simp [hC_ne, hr3_pos.ne']
      linarith
  intro δ hδ_pos
  have hx_ev : ∀ᶠ n in atTop, dist (x_n n) x < r - r' :=
    (tendsto_iff_dist_tendsto_zero.mp hx).eventually (gt_mem_nhds (sub_pos.mpr hr'_lt))
  have hgn_dist : Tendsto (fun n => ‖g - g_n n‖) atTop (𝓝 0) := by
    have h := tendsto_iff_norm_sub_tendsto_zero.mp hg
    simpa [norm_sub_rev] using h
  have hgn_sq : Tendsto (fun n => (1 + δ⁻¹) * ‖g - g_n n‖ ^ 2 + (1 + δ) * (C * r ^ (3 : ℝ)))
      atTop (𝓝 ((1 + δ) * (C * r ^ (3 : ℝ)))) := by
    have h0 : Tendsto (fun n => (1 + δ⁻¹) * ‖g - g_n n‖ ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n => ‖g - g_n n‖ ^ 2) atTop (𝓝 0) := by
        simpa using hgn_dist.pow 2
      simpa using hsq.const_mul (1 + δ⁻¹)
    simpa using h0.add tendsto_const_nhds
  refine ge_of_tendsto hgn_sq ?_
  filter_upwards [hx_ev] with n hn
  have hsub_ball : Metric.ball x r' ⊆ Metric.ball (x_n n) r := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y (x_n n) ≤ dist y x + dist x (x_n n) := dist_triangle _ _ _
      _ = dist y x + dist (x_n n) x := by rw [dist_comm x (x_n n)]
      _ < r' + (r - r') := add_lt_add hy hn
      _ = r := by ring
  have hstep1 := setIntegral_norm_sq_le_weighted (g_n n) g (Metric.ball x r') hδ_pos
  have hstep2 : ∫ y in Metric.ball x r', ‖((g_n n).1 : Space3 → Space3) y‖ ^ 2 ≤
      ∫ y in Metric.ball (x_n n) r, ‖((g_n n).1 : Space3 → Space3) y‖ ^ 2 :=
    setIntegral_mono_set (integrable_norm_sq_energySpace (g_n n)).integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hsub_ball)
  have hstep3 : ∫ y in Metric.ball (x_n n) r, ‖((g_n n).1 : Space3 → Space3) y‖ ^ 2 ≤
      C * r ^ (3 : ℝ) := by
    have hbn := hb n r hr_pos hr_le1
    rw [hrneg] at hbn
    have hmul := mul_le_mul_of_nonneg_right hbn hr3_pos.le
    calc ∫ y in Metric.ball (x_n n) r, ‖((g_n n).1 : Space3 → Space3) y‖ ^ 2
        = (r ^ (3 : ℝ))⁻¹ * (∫ y in Metric.ball (x_n n) r, ‖((g_n n).1 : Space3 → Space3) y‖ ^ 2) *
            r ^ (3 : ℝ) := by field_simp [hr3_pos.ne']
      _ ≤ C * r ^ (3 : ℝ) := hmul
  have h1d : 0 ≤ 1 + δ := by linarith
  linarith [mul_le_mul_of_nonneg_left (hstep2.trans hstep3) h1d]

/-- Closed set `C_{m, k}` of velocities `v ∈ H` for which some `x ∈ [0, 1]³` satisfies
`CenteredBoundVal (v - τ_x Ψ) (x + offsets i) k` simultaneously at all `i : Fin m`. -/
def multiGoodSet {m : ℕ} (offsets : Fin m → Space3) (Ψ : EnergySpace) (k : ℕ) :
    Set EnergySpace :=
  { v : EnergySpace |
      ∃ x ∈ unitCube3, ∀ i : Fin m, CenteredBoundVal (v - tauH x Ψ) (x + offsets i) (k : ℝ) }

/-- Each `multiGoodSet offsets Ψ k` is closed in `H = L²_σ(ℝ³)`. -/
lemma isClosed_multiGoodSet {m : ℕ} (offsets : Fin m → Space3) (Ψ : EnergySpace) (k : ℕ) :
    IsClosed (multiGoodSet offsets Ψ k) := by
  rw [← isSeqClosed_iff_isClosed]
  intro v_n v hv_mem hv_lim
  choose x_n hx_cube hx_bd using hv_mem
  obtain ⟨x, hx_in, φ, hφ_mono, hx_lim⟩ := isCompact_unitCube3.tendsto_subseq hx_cube
  refine ⟨x, hx_in, fun i => ?_⟩
  have hgn_lim : Tendsto (fun n => v_n (φ n) - tauH (x_n (φ n)) Ψ) atTop (𝓝 (v - tauH x Ψ)) :=
    (hv_lim.comp hφ_mono.tendsto_atTop).sub ((continuous_tauH Ψ).continuousAt.tendsto.comp hx_lim)
  have hxn_lim : Tendsto (fun n => x_n (φ n) + offsets i) atTop (𝓝 (x + offsets i)) :=
    hx_lim.add tendsto_const_nhds
  exact centeredBoundVal_of_tendsto hgn_lim hxn_lim (fun n => hx_bd (φ n) i)

/-- Borel good set `G_1(ψ) = ⋃_{k : ℕ} C_{1, k}(0, ψ)` for Theorem 1.1(c). -/
def goodSet1 (ψ : EnergySpace) : Set EnergySpace :=
  ⋃ k : ℕ, multiGoodSet (fun _ : Fin 1 => (0 : Space3)) ψ k

lemma measurableSet_goodSet1 (ψ : EnergySpace) : MeasurableSet (goodSet1 ψ) :=
  MeasurableSet.iUnion fun k => (isClosed_multiGoodSet _ ψ k).measurableSet

/-- Borel good set `G_∞(offsets, Ψ) = ⋂_{m : ℕ} ⋃_{k : ℕ} C_{m, k}` for Corollary 7.1. -/
def goodSetInf (offsets : ℕ → Space3) (Ψ : EnergySpace) : Set EnergySpace :=
  ⋂ m : ℕ, ⋃ k : ℕ, multiGoodSet (fun i : Fin m => offsets i.1) Ψ k

lemma measurableSet_goodSetInf (offsets : ℕ → Space3) (Ψ : EnergySpace) :
    MeasurableSet (goodSetInf offsets Ψ) :=
  MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun k => (isClosed_multiGoodSet _ Ψ k).measurableSet

/-- For any `g ∈ H` and any `offset : Space3`, `CenteredBound g (x + offset)` holds for a.e. `x`. -/
lemma ae_centeredBound_add (g : EnergySpace) (offset : Space3) :
    ∀ᵐ x : Space3, CenteredBound g (x + offset) := by
  have hmp : MeasurePreserving (fun x : Space3 => x + offset) volume volume :=
    measurePreserving_add_right volume offset
  exact hmp.quasiMeasurePreserving.ae (sec6_ae_centered_bound_proof g)

/-- The complement of `goodSetInf offsets Ψ` is Haar null, explicitly witnessed by
`translationCubeMeasure Ψ`. -/
lemma isHaarNullWitnessed_compl_goodSetInf (offsets : ℕ → Space3) (Ψ : EnergySpace) :
    IsHaarNullWitnessed (goodSetInf offsets Ψ)ᶜ (translationCubeMeasure Ψ) := by
  refine ⟨isCompactlySupportedProb_translationCubeMeasure Ψ,
    (goodSetInf offsets Ψ)ᶜ, Set.Subset.rfl, (measurableSet_goodSetInf offsets Ψ).compl, ?_⟩
  intro h
  have hcont : Continuous (fun x : Space3 => tauH x Ψ) := continuous_tauH Ψ
  have hmeas_map : AEMeasurable (fun x : Space3 => tauH x Ψ) (volume.restrict unitCube3) :=
    hcont.measurable.aemeasurable
  have hshift_meas : MeasurableSet ((fun u : EnergySpace => u + h) '' (goodSetInf offsets Ψ)ᶜ) := by
    have heq : (fun u : EnergySpace => u + h) '' (goodSetInf offsets Ψ)ᶜ =
        (fun u : EnergySpace => u - h) ⁻¹' (goodSetInf offsets Ψ)ᶜ := by
      ext u
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
      · intro hu
        exact ⟨u - h, hu, sub_add_cancel u h⟩
    rw [heq]
    exact (measurableSet_goodSetInf offsets Ψ).compl.preimage
      (continuous_id.sub continuous_const).measurable
  rw [translationCubeMeasure, Measure.map_apply_of_aemeasurable hmeas_map hshift_meas]
  have hae_all : ∀ᵐ x : Space3, ∀ j : ℕ, CenteredBound (-h) (x + offsets j) :=
    ae_all_iff.mpr fun j => ae_centeredBound_add (-h) (offsets j)
  have hae_restrict : ∀ᵐ x ∂(volume.restrict unitCube3),
      x ∉ (fun x : Space3 => tauH x Ψ) ⁻¹'
        ((fun u : EnergySpace => u + h) '' (goodSetInf offsets Ψ)ᶜ) := by
    filter_upwards [ae_restrict_mem measurableSet_unitCube3, ae_restrict_of_ae hae_all]
      with x hx_cube hx_bd
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_compl_iff, not_exists, not_and]
    intro u hu_not hu_eq
    apply hu_not
    have hu_val : u = tauH x Ψ - h := by
      calc u = (u + h) - h := (add_sub_cancel_right u h).symm
        _ = tauH x Ψ - h := by rw [hu_eq]
    have hu_sub : u - tauH x Ψ = -h := by
      rw [hu_val]
      abel
    rw [goodSetInf, Set.mem_iInter]
    intro m
    rw [Set.mem_iUnion]
    choose C hC using fun i : Fin m => hx_bd i.1
    let k : ℕ := Finset.univ.sup fun i : Fin m => Nat.ceil (max (C i) 0)
    refine ⟨k, x, hx_cube, fun i r hr_pos hr_le1 => ?_⟩
    rw [hu_sub]
    have hCi := hC i r hr_pos hr_le1
    have hle_ceil : C i ≤ (Nat.ceil (max (C i) 0) : ℝ) :=
      (le_max_left (C i) 0).trans (Nat.le_ceil _)
    have hle_k : (Nat.ceil (max (C i) 0) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun j : Fin m => Nat.ceil (max (C j) 0)) (Finset.mem_univ i))
    exact hCi.trans (hle_ceil.trans hle_k)
  have hzero := ae_iff.mp hae_restrict
  simpa only [not_not, Set.ofPred_mem_eq] using hzero

/-- One-center Haar-null witness: `(goodSet1 ψ)ᶜ` is Haar null, witnessed by
`translationCubeMeasure ψ`. -/
lemma isHaarNullWitnessed_compl_goodSet1 (ψ : EnergySpace) :
    IsHaarNullWitnessed (goodSet1 ψ)ᶜ (translationCubeMeasure ψ) := by
  have hinf := isHaarNullWitnessed_compl_goodSetInf (fun _ : ℕ => (0 : Space3)) ψ
  rcases hinf with ⟨hprob, E, hsub, hmeas, hnull⟩
  refine ⟨hprob, E, ?_, hmeas, hnull⟩
  intro v hv
  apply hsub
  intro hmem
  apply hv
  rw [goodSetInf, Set.mem_iInter] at hmem
  exact hmem 1

/-- Every datum with continuum solutions does NOT have a unique global suitable solution. -/
lemma hasUniqueSolution_subset_not_continuum :
    { v : EnergySpace | HasUniqueSolution v } ⊆ { v : EnergySpace | ¬ HasContinuumSolutions v } := by
  intro v huniq hcont
  rcases hcont with ⟨u, gradU, p, hsol, hsep⟩
  let b0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let b1 : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have hne : b0 ≠ b1 := by
    intro heq
    have := congrArg Subtype.val heq
    norm_num [b0, b1] at this
  rcases hsep 1 one_pos b0 b1 hne with ⟨t, ht, hneq⟩
  exact hneq (huniq (u b0) (gradU b0) (p b0) (u b1) (gradU b1) (p b1) (hsol b0) (hsol b1) t ht.1)

/-- Monotonicity of `IsHaarNull`: any subset of a Haar-null set is Haar null. -/
lemma isHaarNull_mono {S T : Set EnergySpace} (hST : S ⊆ T) (hT : IsHaarNull T) :
    IsHaarNull S := by
  rcases hT with ⟨E, hTE, hmeas, μ, hprob, hnull⟩
  exact ⟨E, hST.trans hTE, hmeas, μ, hprob, hnull⟩

/-- `IsHaarNullWitnessed` implies `IsHaarNull`. -/
lemma isHaarNull_of_witnessed {S : Set EnergySpace} {μ : Measure EnergySpace}
    (h : IsHaarNullWitnessed S μ) : IsHaarNull S := by
  rcases h with ⟨hprob, E, hsub, hmeas, hnull⟩
  exact ⟨E, hsub, hmeas, μ, hprob, hnull⟩

/-- Density of immediate-branching data from small-norm a.e. branching fields (`theorem_1_1d`). -/
lemma dense_continuum_of_ae
    (h1b : ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace, ‖ψ‖ < η ∧
        ∀ g : EnergySpace, ∀ᵐ x : Space3, HasContinuumSolutions (g + tauH x ψ)) :
    Dense { v : EnergySpace | HasContinuumSolutions v } := by
  rw [Metric.dense_iff]
  intro g ε hε
  obtain ⟨ψ, hψ_norm, hae⟩ := h1b ε hε
  have hne : (volume : Measure Space3) Set.univ ≠ 0 := by
    intro h0
    have hcube := volume_unitCube3
    have hle : volume unitCube3 ≤ volume (Set.univ : Set Space3) := measure_mono (Set.subset_univ _)
    rw [hcube, h0] at hle
    exact one_ne_zero (le_antisymm hle bot_le)
  have : NeZero (volume : Measure Space3) := ⟨by
    intro h0
    apply hne
    simp [h0]⟩
  obtain ⟨x, hx⟩ := (hae g).exists
  refine ⟨g + tauH x ψ, ?_, hx⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_tauH]
  exact hψ_norm

/-- Change of variables for the `L²` norm squared of `Phi((y - x) / √t)` on `B_{R√t}(x)`:
`∫_{B_{R√t}(x)} ‖Phi((y - x) / √t)‖² dy = t^{3/2} ∫_{B_R(0)} ‖Phi(z)‖² dz`. -/
lemma setIntegral_ball_rescale_phi (Phi : Space3 → Space3) (x : Space3) {R t : ℝ}
    (ht : 0 < t) :
    ∫ y in Metric.ball x (R * Real.sqrt t), ‖Phi ((Real.sqrt t)⁻¹ • (y - x))‖ ^ 2 =
      (Real.sqrt t) ^ 3 * ∫ z in Metric.ball (0 : Space3) R, ‖Phi z‖ ^ 2 := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  -- First shift `y ↦ y + x`
  have hball_shift : Metric.ball x (R * Real.sqrt t) =
      (fun y : Space3 => y - x) ⁻¹' Metric.ball (0 : Space3) (R * Real.sqrt t) := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm]
  have h1 : ∫ y in Metric.ball x (R * Real.sqrt t), ‖Phi ((Real.sqrt t)⁻¹ • (y - x))‖ ^ 2 =
      ∫ w in Metric.ball (0 : Space3) (R * Real.sqrt t), ‖Phi ((Real.sqrt t)⁻¹ • w)‖ ^ 2 := by
    have hmp := measurePreserving_sub_right (volume : Measure Space3) x
    rw [hball_shift]
    exact hmp.setIntegral_preimage_emb (MeasurableEquiv.subRight x).measurableEmbedding
      (fun w => ‖Phi ((Real.sqrt t)⁻¹ • w)‖ ^ 2) _
  rw [h1]
  have hball_inv_smul : (Real.sqrt t)⁻¹ • Metric.ball (0 : Space3) (R * Real.sqrt t) =
      Metric.ball (0 : Space3) R := by
    ext z
    simp only [Set.mem_smul_set, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      exact (inv_mul_lt_iff₀ hs_pos).mpr (by linarith)
    · intro hz
      refine ⟨Real.sqrt t • z, ?_, inv_smul_smul₀ hs_pos.ne' z⟩
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      nlinarith
  have h2 := Measure.setIntegral_comp_smul_of_pos (volume : Measure Space3)
    (fun z : Space3 => ‖Phi z‖ ^ 2) (Metric.ball (0 : Space3) (R * Real.sqrt t))
    (inv_pos.mpr hs_pos)
  rw [h2, hball_inv_smul, smul_eq_mul]
  have hfin : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  rw [hfin, inv_pow, inv_inv]

/-- `cross3` is smooth on `Space3 × Space3`. -/
lemma contDiff_cross3 : ContDiff ℝ ∞ (fun p : Space3 × Space3 => cross3 p.1 p.2) := by
  let hcoord : Fin 3 → Space3 →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Space3 × Space3 => cross3 p.1 p.2 i) := by
    intro i
    fin_cases i
    · have h0 : (fun p : Space3 × Space3 => (cross3 p.1 p.2).ofLp ⟨0, by decide⟩) =
          fun p => hcoord 1 p.1 * hcoord 2 p.2 - hcoord 2 p.1 * hcoord 1 p.2 := by
        funext p; simp [cross3, hcoord]
      dsimp only
      rw [h0]
      exact ((hcoord 1).contDiff.comp contDiff_fst |>.mul ((hcoord 2).contDiff.comp contDiff_snd)).sub
        ((hcoord 2).contDiff.comp contDiff_fst |>.mul ((hcoord 1).contDiff.comp contDiff_snd))
    · have h1 : (fun p : Space3 × Space3 => (cross3 p.1 p.2).ofLp ⟨1, by decide⟩) =
          fun p => hcoord 2 p.1 * hcoord 0 p.2 - hcoord 0 p.1 * hcoord 2 p.2 := by
        funext p; simp [cross3, hcoord]
      dsimp only
      rw [h1]
      exact ((hcoord 2).contDiff.comp contDiff_fst |>.mul ((hcoord 0).contDiff.comp contDiff_snd)).sub
        ((hcoord 0).contDiff.comp contDiff_fst |>.mul ((hcoord 2).contDiff.comp contDiff_snd))
    · have h2 : (fun p : Space3 × Space3 => (cross3 p.1 p.2).ofLp ⟨2, by decide⟩) =
          fun p => hcoord 0 p.1 * hcoord 1 p.2 - hcoord 1 p.1 * hcoord 0 p.2 := by
        funext p; simp [cross3, hcoord]
      dsimp only
      rw [h2]
      exact ((hcoord 0).contDiff.comp contDiff_fst |>.mul ((hcoord 1).contDiff.comp contDiff_snd)).sub
        ((hcoord 1).contDiff.comp contDiff_fst |>.mul ((hcoord 0).contDiff.comp contDiff_snd))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr hcomp)

/-- `y ↦ θ_ρ(y) • (U_0(y) × y)` is smooth on all of `ℝ³`. -/
lemma contDiff_cutoff_potential (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hball : Metric.ball (0 : Space3) (ρ / 2) ∈ 𝓝 (0 : Space3) :=
      Metric.ball_mem_nhds 0 (half_pos hρ)
    have hzero : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 (0 : Space3)]
        (fun _ => (0 : Space3)) := by
      filter_upwards [hball] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hnorm : ‖ρ⁻¹ • y‖ ≤ (1 / 2 : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
        have := (inv_mul_le_iff₀ hρ).mpr (by linarith : ‖y‖ ≤ ρ * (1 / 2))
        exact this
      simp [SmoothRadialCutoff.dilate, θ.zero_inner (ρ⁻¹ • y) hnorm]
    exact (contDiffAt_const (c := (0 : Space3))).congr_of_eventuallyEq hzero
  · have hopen : IsOpen ({(0 : Space3)}ᶜ) := isClosed_singleton.isOpen_compl
    have hU0_at : ContDiffAt ℝ ∞ c.U0 x :=
      c.U0_smooth_off_zero.contDiffAt (hopen.mem_nhds hx)
    have hθ_at : ContDiffAt ℝ ∞ (θ.dilate ρ) x := by
      have hcd : ContDiff ℝ ∞ (fun y : Space3 => θ.theta (ρ⁻¹ • y)) :=
        θ.smooth.comp (contDiff_const_smul ρ⁻¹)
      exact hcd.contDiffAt
    have hcross_at : ContDiffAt ℝ ∞ (fun y : Space3 => cross3 (c.U0 y) y) x :=
      contDiff_cross3.contDiffAt.comp x (hU0_at.prodMk contDiffAt_id)
    exact hθ_at.smul hcross_at

/-- The cutoff tail `W_ρ = ∇ × (θ_ρ (U_0 × x))` is continuous on all of `ℝ³`. -/
lemma continuous_cutoffTail (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (cutoffTail c.U0 (θ.dilate ρ)) := by
  let F : Space3 → Space3 := fun y => θ.dilate ρ y • cross3 (c.U0 y) y
  have hF : ContDiff ℝ ∞ F := contDiff_cutoff_potential c θ hρ
  have hcoord_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y : Space3 => F y j) := fun j =>
    ((ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff.comp hF
  have hpart : ∀ i j : Fin 3, Continuous (fun x : Space3 => partialDerivScalar i (fun y => F y j) x) :=
    fun i j =>
      (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).continuous.comp
        ((hcoord_cd j).continuous_fderiv (by simp))
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (hpart 1 2).sub (hpart 2 1)
  · exact (hpart 2 0).sub (hpart 0 2)
  · exact (hpart 0 1).sub (hpart 1 0)

/-- The approximate profile `V_b(t, ·)` is continuous on all of `ℝ³` for every `t > 0`. -/
lemma continuous_approxProfile (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) (b t : ℝ) :
    Continuous (approxProfile c (θ.dilate ρ) b t) := by
  have hu : Continuous (uStar c t) := by
    unfold uStar
    exact (continuous_const_smul (Real.sqrt t)⁻¹).comp
      (c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹))
  have hX : Continuous (XMode c b t) := by
    unfold XMode
    exact (continuous_const_smul (b * t ^ (c.lam - (1 / 2 : ℝ)))).comp
      (c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹))
  exact (hu.add hX).sub (continuous_cutoffTail c θ hρ)

/-- `‖u(y) - V(y)‖²` is integrable on any ball `B_r(x)` for `u ∈ H` and continuous `V`. -/
lemma integrableOn_norm_sq_sub_continuous (u : EnergySpace) {V : Space3 → Space3}
    (hV : Continuous V) (x : Space3) (r : ℝ) :
    IntegrableOn (fun y : Space3 => ‖(u.1 : Space3 → Space3) y - V y‖ ^ 2)
      (Metric.ball x r) volume := by
  have hV_memLp : MemLp V 2 (volume.restrict (Metric.ball x r)) := by
    have hcomp : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
    have hfin : (volume.restrict (Metric.ball x r)) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) := ⟨hfin⟩
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hV.continuousOn
    refine MemLp.of_bound hV.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hC y (Metric.ball_subset_closedBall hy)
  have hu_memLp : MemLp (u.1 : Space3 → Space3) 2 (volume.restrict (Metric.ball x r)) :=
    (Lp.memLp u.1).restrict _
  exact (hu_memLp.sub hV_memLp).norm.integrable_sq

/-- Quantitative separation for `b ≠ b'` on every `(0, T)` from the centered remainder bound
(Section 6, Theorem 1.1(a)): yields `HasContinuumSolutions v`. -/
lemma hasContinuumSolutions_of_remainder_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ a M T0 : ℝ} (hρ : 0 < ρ) (ha : c.lam < a) (hM : 0 < M) (hT0 : 0 < T0)
    (x : Space3) (v : EnergySpace)
    (hsols : ∀ b : Set.Icc (-1 : ℝ) 1,
      ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        IsGlobalSuitableLerayHopfSolution u gradU p v ∧
        (∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ T0 →
          ∫ y in Metric.ball x (R * Real.sqrt t),
            ‖(u t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x)‖ ^ 2 ≤
              (M * R ^ ((1 : ℝ) / 2 + 2 * a) * t ^ (a + (1 : ℝ) / 4)) ^ 2)) :
    HasContinuumSolutions v := by
  choose u gradU p hLH hrem using hsols
  refine ⟨u, gradU, p, hLH, ?_⟩
  intro T hT b b' hne
  obtain ⟨R, hR1, hPhi_pos⟩ := c.Phi_nontrivial
  let IPhi : ℝ := ∫ z in Metric.ball (0 : Space3) R, ‖c.Phi z‖ ^ 2
  have hIPhi_pos : 0 < IPhi := hPhi_pos
  have hΔ_pos : 0 < |b.1 - b'.1| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h)))
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  let C_rem : ℝ := 4 * (M * R ^ d) ^ 2
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  -- Choose `t ∈ (0, min T T0)` small enough that `C_rem * t^{2(a - λ)} < |b - b'|² * IPhi`
  have hgap_pos : 0 < 2 * (a - c.lam) := by linarith
  have hlhs_pos : 0 < |b.1 - b'.1| ^ 2 * IPhi := by positivity
  have ht_exists : ∃ t : ℝ, 0 < t ∧ t < T ∧ t ≤ T0 ∧
      C_rem * t ^ (2 * (a - c.lam)) < |b.1 - b'.1| ^ 2 * IPhi := by
    have htend : Tendsto (fun t : ℝ => C_rem * t ^ (2 * (a - c.lam))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t ^ (2 * (a - c.lam))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow hgap_pos.ne'] using
          (Real.continuousAt_rpow_const (0 : ℝ) (2 * (a - c.lam)) (Or.inr hgap_pos.le)).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa using h0.const_mul C_rem
    have hev := htend.eventually (gt_mem_nhds hlhs_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    let t : ℝ := min (min (T / 2) T0) (δ / 2)
    have ht_pos : 0 < t := lt_min (lt_min (half_pos hT) hT0) (half_pos hδ_pos)
    have ht_lt_T : t < T := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hT))
    have ht_le_T0 : t ≤ T0 := (min_le_left _ _).trans (min_le_right _ _)
    have ht_lt_δ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    exact ⟨t, ht_pos, ht_lt_T, ht_le_T0, hδ ht_lt_δ ht_pos⟩
  rcases ht_exists with ⟨t, ht_pos, ht_lt_T, ht_le_T0, hstrict⟩
  refine ⟨t, ⟨ht_pos, ht_lt_T⟩, ?_⟩
  intro heq
  -- Derive contradiction from `u b t = u b' t` on `B_{R√t}(x)`
  have hrem_b := hrem b R hR1 t ht_pos ht_le_T0
  have hrem_b' := hrem b' R hR1 t ht_pos ht_le_T0
  have hdiff_profile : ∀ y : Space3,
      approxProfile c (θ.dilate ρ) b.1 t (y - x) - approxProfile c (θ.dilate ρ) b'.1 t (y - x) =
        ((b.1 - b'.1) * t ^ (c.lam - (1 / 2 : ℝ))) • c.Phi ((Real.sqrt t)⁻¹ • (y - x)) := by
    intro y
    simp only [approxProfile, XMode]
    module
  have hpw_le : ∀ y : Space3,
      ‖approxProfile c (θ.dilate ρ) b.1 t (y - x) - approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2 ≤
        2 * ‖(u b t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x)‖ ^ 2 +
        2 * ‖(u b' t).1 y - approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2 := by
    intro y
    rw [heq]
    have hsub : approxProfile c (θ.dilate ρ) b.1 t (y - x) -
        approxProfile c (θ.dilate ρ) b'.1 t (y - x) =
        ((u b' t).1 y - approxProfile c (θ.dilate ρ) b'.1 t (y - x)) -
        ((u b' t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x)) := by abel
    rw [hsub]
    have htri := norm_sub_le ((u b' t).1 y - approxProfile c (θ.dilate ρ) b'.1 t (y - x))
      ((u b' t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(u b' t).1 y - approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ -
      ‖(u b' t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x)‖)]
  -- Integrate `hpw_le` over `B_{R√t}(x)`
  have hLHS_eq : ∫ y in Metric.ball x (R * Real.sqrt t),
      ‖approxProfile c (θ.dilate ρ) b.1 t (y - x) -
        approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2 =
      |b.1 - b'.1| ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ)) * IPhi := by
    have hcongr : ∀ y : Space3,
        ‖approxProfile c (θ.dilate ρ) b.1 t (y - x) -
          approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2 =
        (|b.1 - b'.1| ^ 2 * (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2) *
          ‖c.Phi ((Real.sqrt t)⁻¹ • (y - x))‖ ^ 2 := by
      intro y
      rw [hdiff_profile y, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
      ring
    simp_rw [hcongr, integral_const_mul, setIntegral_ball_rescale_phi c.Phi x ht_pos]
    have hpow : (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt t) ^ 3 =
        t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (t ^ (c.lam - (1 / 2 : ℝ))) 2,
        ← Real.rpow_mul ht_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) 3,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1
      ring
    have hcalc : |b.1 - b'.1| ^ 2 * (t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 *
        ((Real.sqrt t) ^ 3 * IPhi) =
        |b.1 - b'.1| ^ 2 * ((t ^ (c.lam - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt t) ^ 3) * IPhi := by ring
    rw [hcalc, hpow]
  -- Integrability of the three terms on `B_{R√t}(x)`
  have hV_cont : ∀ b0 : Set.Icc (-1 : ℝ) 1,
      Continuous (fun y : Space3 => approxProfile c (θ.dilate ρ) b0.1 t (y - x)) := fun b0 =>
    (continuous_approxProfile c θ hρ b0.1 t).comp (continuous_id.sub continuous_const)
  have hint_lhs : IntegrableOn
      (fun y : Space3 =>
        ‖approxProfile c (θ.dilate ρ) b.1 t (y - x) -
          approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2)
      (Metric.ball x (R * Real.sqrt t)) volume := by
    have hcont : Continuous (fun y : Space3 =>
        ‖approxProfile c (θ.dilate ρ) b.1 t (y - x) -
          approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2) :=
      (((hV_cont b).sub (hV_cont b')).norm).pow 2
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x (R * Real.sqrt t))).mono_set
      Metric.ball_subset_closedBall
  have hint_b : IntegrableOn
      (fun y : Space3 => ‖(u b t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x)‖ ^ 2)
      (Metric.ball x (R * Real.sqrt t)) volume :=
    integrableOn_norm_sq_sub_continuous (u b t) (hV_cont b) x (R * Real.sqrt t)
  have hint_b' : IntegrableOn
      (fun y : Space3 => ‖(u b' t).1 y - approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2)
      (Metric.ball x (R * Real.sqrt t)) volume :=
    integrableOn_norm_sq_sub_continuous (u b' t) (hV_cont b') x (R * Real.sqrt t)
  have hmono : ∫ y in Metric.ball x (R * Real.sqrt t),
      ‖approxProfile c (θ.dilate ρ) b.1 t (y - x) -
        approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2 ≤
      2 * (∫ y in Metric.ball x (R * Real.sqrt t),
            ‖(u b t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x)‖ ^ 2) +
      2 * (∫ y in Metric.ball x (R * Real.sqrt t),
            ‖(u b' t).1 y - approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2) := by
    have h := integral_mono hint_lhs ((hint_b.const_mul 2).add (hint_b'.const_mul 2)) hpw_le
    dsimp only [Pi.add_apply] at h
    rwa [integral_add (hint_b.const_mul 2) (hint_b'.const_mul 2),
      integral_const_mul, integral_const_mul] at h
  rw [hLHS_eq] at hmono
  have hrhs_bound :
      2 * (∫ y in Metric.ball x (R * Real.sqrt t),
            ‖(u b t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x)‖ ^ 2) +
      2 * (∫ y in Metric.ball x (R * Real.sqrt t),
            ‖(u b' t).1 y - approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2) ≤
      C_rem * t ^ (2 * (a - c.lam)) * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
    have hsq_t : (t ^ (a + (1 : ℝ) / 4)) ^ 2 =
        t ^ (2 * (a - c.lam)) * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (t ^ (a + (1 : ℝ) / 4)) 2,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1
      ring
    have hcomb : 2 * (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 +
        2 * (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 =
        C_rem * (t ^ (a + (1 : ℝ) / 4)) ^ 2 := by
      dsimp [C_rem, d]
      ring
    calc 2 * (∫ y in Metric.ball x (R * Real.sqrt t),
              ‖(u b t).1 y - approxProfile c (θ.dilate ρ) b.1 t (y - x)‖ ^ 2) +
        2 * (∫ y in Metric.ball x (R * Real.sqrt t),
              ‖(u b' t).1 y - approxProfile c (θ.dilate ρ) b'.1 t (y - x)‖ ^ 2)
        ≤ 2 * (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 +
          2 * (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 := by linarith
      _ = C_rem * (t ^ (a + (1 : ℝ) / 4)) ^ 2 := hcomb
      _ = C_rem * t ^ (2 * (a - c.lam)) * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by rw [hsq_t]; ring
  have hfinal := hmono.trans hrhs_bound
  have htp : 0 < t ^ (2 * c.lam + (1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  have hrew : |b.1 - b'.1| ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ)) * IPhi =
      (|b.1 - b'.1| ^ 2 * IPhi) * t ^ (2 * c.lam + (1 / 2 : ℝ)) := by ring
  rw [hrew] at hfinal
  have hcancel : |b.1 - b'.1| ^ 2 * IPhi ≤ C_rem * t ^ (2 * (a - c.lam)) :=
    le_of_mul_le_mul_right hfinal htp
  linarith

/-- One-center `SeparatedCenters 1` configuration at center `x` with radius `ρ > 0`. -/
def singleCenter (x : Space3) {ρ : ℝ} (hρ : 0 < ρ) : SeparatedCenters 1 where
  centers := fun _ => x
  radii := fun _ => ρ
  radii_pos := fun _ => hρ
  disjoint_balls := fun i j hij => absurd (Subsingleton.elim i j) hij

/-- Full assembly of `Theorem 1.1(a)` from Section 2 localization, Section 3 spectral gap `a`,
and the Section 6 switched-limit application theorem. -/
theorem theorem_1_1a_of_bridges
    (c : CIJPProfileData)
    (hsec2 : ∀ η : ℝ, 0 < η →
      ∃ (θ : SmoothRadialCutoff) (ρ : ℝ) (ψ : EnergySpace),
        0 < ρ ∧
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ((ψ.1 : Space3 → Space3) =ᵐ[volume] localizedField c.U0 (θ.dilate ρ)) ∧
        ‖ψ‖ < η)
    (hgap : ∃ a : ℝ, c.lam < a ∧ a < (1 : ℝ) / 4 ∧ Nonempty (SpectralSplitAt c a))
    (hsec6 : ∀ (a : ℝ) (_ha1 : c.lam < a) (_ha2 : a < (1 : ℝ) / 4) (_sp : SpectralSplitAt c a)
      (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
      (psiAt : Fin m → EnergySpace),
      (∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
        fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i)) →
      ∀ (g : EnergySpace), (∀ i : Fin m, CenteredBound g (cfg.centers i)) →
      ∃ (M T0 : ℝ), 0 < M ∧ 0 < T0 ∧ T0 < 1 ∧
        ∀ b : Fin m → Set.Icc (-1 : ℝ) 1,
          ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
            IsGlobalSuitableLerayHopfSolution u gradU p (g + ∑ i : Fin m, psiAt i) ∧
            (∀ i : Fin m, ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ T0 →
              ∫ y in Metric.ball (cfg.centers i) (R * Real.sqrt t),
                ‖(u t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 ≤
                  (M * R ^ ((1 : ℝ) / 2 + 2 * a) * t ^ (a + (1 : ℝ) / 4)) ^ 2)) :
    ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        ∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ) := by
  intro η hη
  obtain ⟨θ, ρ, ψ, hρ, hsupp, hψ_ae, hψ_norm⟩ := hsec2 η hη
  obtain ⟨a, ha1, ha2, ⟨sp⟩⟩ := hgap
  refine ⟨ψ, hsupp, hψ_norm, fun g x hgx => ?_⟩
  let cfg : SeparatedCenters 1 := singleCenter x hρ
  let psiAt : Fin 1 → EnergySpace := fun _ => tauH x ψ
  have hpsiAt_ae : ∀ i : Fin 1, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
      fun y => localizedField c.U0 (θ.dilate (cfg.radii i)) (y - cfg.centers i) := by
    intro i
    have hmp := measurePreserving_sub_right (volume : Measure Space3) x
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hψ_ae
    filter_upwards [tauL2_ae x ψ.1, hcomp] with y hy1 hy2
    exact hy1.trans hy2
  obtain ⟨M, T0, hM, hT0, _, hsols⟩ := hsec6 a ha1 ha2 sp θ cfg psiAt hpsiAt_ae g (fun _ => hgx)
  have hsum_eq : g + ∑ i : Fin 1, psiAt i = g + tauH x ψ := by
    simp [psiAt]
  refine hasContinuumSolutions_of_remainder_bound c θ hρ ha1 hM hT0 x (g + tauH x ψ) fun b => ?_
  obtain ⟨u, gradU, p, hLH, hrem⟩ := hsols (fun _ => b)
  rw [hsum_eq] at hLH
  refine ⟨u, gradU, p, hLH, fun R hR t ht htT0 => ?_⟩
  simpa [multiApproxProfile, cfg, singleCenter] using hrem 0 R hR t ht htT0

/-- Full assembly of `Theorem 1.1(b)` from `Theorem 1.1(a)` and Lebesgue differentiation. -/
theorem theorem_1_1b_of_1a (c : CIJPProfileData)
    (h1a : ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        ∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) :
    ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        (∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) ∧
        (∀ g : EnergySpace, ∀ᵐ x : Space3, HasContinuumSolutions (g + tauH x ψ)) := by
  intro η hη
  obtain ⟨ψ, hsupp, hnorm, hpoint⟩ := h1a η hη
  refine ⟨ψ, hsupp, hnorm, hpoint, fun g => ?_⟩
  filter_upwards [sec6_ae_centered_bound_proof g] with x hx
  exact hpoint g x hx

/-- Full assembly of `Theorem 1.1(c)` from `Theorem 1.1(a)` and the Haar-null witness
(exposing `(a)`, `(b)`, Haar null of failure, and Haar null of uniqueness for the same `ψ`). -/
theorem theorem_1_1c_of_1a (c : CIJPProfileData)
    (h1a : ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        ∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) :
    ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        (∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) ∧
        (∀ g : EnergySpace, ∀ᵐ x : Space3, HasContinuumSolutions (g + tauH x ψ)) ∧
        IsHaarNullWitnessed { v : EnergySpace | ¬ HasContinuumSolutions v }
          (translationCubeMeasure ψ) ∧
        IsHaarNull { v : EnergySpace | HasUniqueSolution v } := by
  intro η hη
  obtain ⟨ψ, hsupp, hnorm, hpoint⟩ := h1a η hη
  have hsub : { v : EnergySpace | ¬ HasContinuumSolutions v } ⊆ (goodSet1 ψ)ᶜ := by
    intro v hv hmem
    apply hv
    rw [goodSet1, Set.mem_iUnion] at hmem
    rcases hmem with ⟨k, x, _, hbd⟩
    have hcb : CenteredBound (v - tauH x ψ) x := ⟨(k : ℝ), by simpa using hbd 0⟩
    have hcont := hpoint (v - tauH x ψ) x hcb
    simpa [sub_add_cancel] using hcont
  obtain ⟨hprob, E, hEsub, hEmeas, hEnull⟩ := isHaarNullWitnessed_compl_goodSet1 ψ
  have hwit : IsHaarNullWitnessed { v : EnergySpace | ¬ HasContinuumSolutions v }
      (translationCubeMeasure ψ) :=
    ⟨hprob, E, hsub.trans hEsub, hEmeas, hEnull⟩
  refine ⟨ψ, hsupp, hnorm, hpoint, ?_, hwit,
    isHaarNull_mono hasUniqueSolution_subset_not_continuum (isHaarNull_of_witnessed hwit)⟩
  intro g
  filter_upwards [sec6_ae_centered_bound_proof g] with x hx
  exact hpoint g x hx

/-- Full assembly of `Theorem 1.1(d)` from `Theorem 1.1(b)`. -/
theorem theorem_1_1d_of_1b (c : CIJPProfileData)
    (h1b : ∀ η : ℝ, 0 < η →
      ∃ ψ : EnergySpace,
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ‖ψ‖ < η ∧
        (∀ (g : EnergySpace) (x : Space3),
          CenteredBound g x → HasContinuumSolutions (g + tauH x ψ)) ∧
        (∀ g : EnergySpace, ∀ᵐ x : Space3, HasContinuumSolutions (g + tauH x ψ))) :
    Dense { v : EnergySpace | HasContinuumSolutions v } :=
  dense_continuum_of_ae fun η hη => by
    obtain ⟨ψ, _, hnorm, _, hae⟩ := h1b η hη
    exact ⟨ψ, hnorm, hae⟩

end LaneA

end NavierStokesPrevalence
