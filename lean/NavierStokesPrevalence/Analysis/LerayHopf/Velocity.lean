-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.LerayHopf.Strip
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Extraction of the velocity at every positive time -/

/-- The assumptions on the sequence, in a form that is stable under passage to subsequences. -/
structure ApproxSeq (u : ℕ → ℝ → EnergySpace) (g : ℕ → ℝ → Space3 → Fin 3 → Space3) (p : ℕ → ℝ → Space3 → ℝ) : Prop where
  cont : ∀ δ T : ℝ, 0 < δ → δ < T → ∀ᶠ k in atTop, ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u k t) φ) (Set.Icc δ T)
  wgrad : ∀ δ T : ℝ, 0 < δ → δ < T → ∀ᶠ k in atTop, ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ i : Fin 3, ∀ η : Space3 → Space3,
    IsSmoothCompactVec η → ∫ x : Space3, inner ℝ (g k t x i) (η x) = -(∫ x : Space3, inner ℝ ((u k t).1 x) (partialDerivVec i η x))
  bdd : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → δ < T → ∀ᶠ k in atTop, ∀ t ∈ Set.Icc δ T, ‖u k t‖ ≤ M
  grad : ∀ i : Fin 3, ∀ T : ℝ, 0 < T → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ < T → ∀ᶠ k in atTop,
    MemLp (fun tx : ℝ × Space3 => g k tx.1 tx.2 i) 2 (strip δ T) ∧
      ∫⁻ tx, ‖g k tx.1 tx.2 i‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip δ T) ≤ C
  pres : ∀ T : ℝ, 0 < T → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ < T → ∀ᶠ k in atTop,
    MemLp (fun tx : ℝ × Space3 => p k tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (strip δ T) ∧
      ∫⁻ tx, ‖p k tx.1 tx.2‖ₑ ^ ((5 : ℝ≥0∞) / 3).toReal ∂(strip δ T) ≤ C
  equi : ∀ δ T : ℝ, 0 < δ → δ < T → ∃ K0 : ℕ, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ k ≥ K0, ∀ s ∈ Set.Icc δ T, ∀ t ∈ Set.Icc δ T, |s - t| < ρ →
      |(∫ x : Space3, inner ℝ ((u k s).1 x) (η x)) - (∫ x : Space3, inner ℝ ((u k t).1 x) (η x))| < ε

namespace ApproxSeq

variable {u : ℕ → ℝ → EnergySpace} {g : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ}

lemma comp (h : ApproxSeq u g p) {sub : ℕ → ℕ} (hs : StrictMono sub) :
    ApproxSeq (fun k => u (sub k)) (fun k => g (sub k)) (fun k => p (sub k)) where
  cont δ T h1 h2 := hs.tendsto_atTop.eventually (h.cont δ T h1 h2)
  wgrad δ T h1 h2 := hs.tendsto_atTop.eventually (h.wgrad δ T h1 h2)
  bdd T hT := (h.bdd T hT).imp fun _ hM δ h1 h2 => hs.tendsto_atTop.eventually (hM δ h1 h2)
  grad i T hT := (h.grad i T hT).imp fun _ hM => ⟨hM.1, fun δ h1 h2 => hs.tendsto_atTop.eventually (hM.2 δ h1 h2)⟩
  pres T hT := (h.pres T hT).imp fun _ hM => ⟨hM.1, fun δ h1 h2 => hs.tendsto_atTop.eventually (hM.2 δ h1 h2)⟩
  equi δ T h1 h2 := (h.equi δ T h1 h2).imp fun _ hK η hη ε hε => (hK η hη ε hε).imp fun _ hρ =>
    ⟨hρ.1, fun k hk => hρ.2 (sub k) (hk.trans (hs.id_le k))⟩

end ApproxSeq

/-- Countably many bounded real sequences converge along one subsequence. -/
theorem exists_subseq_countable {ι : Type*} [Countable ι] (a : ℕ → ι → ℝ) (h : ∀ i, ∃ C, ∀ᶠ k in atTop, |a k i| ≤ C) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ i, ∃ l, Tendsto (fun k => a (sub k) i) atTop (𝓝 l) := by
  have h1 : ∀ i, ∃ R, ∀ k, |a k i| ≤ R := by
    intro i
    obtain ⟨C, hC⟩ := h i
    have hb : IsBoundedUnder (· ≤ ·) atTop fun k => |a k i| := ⟨C, hC⟩
    obtain ⟨R, hR⟩ := hb.bddAbove_range
    exact ⟨R, fun k => hR ⟨k, rfl⟩⟩
  choose R hR using h1
  have hK : IsCompact (Set.pi Set.univ fun i => Set.Icc (-R i) (R i)) := isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨l, -, sub, hsub, hl⟩ := hK.tendsto_subseq (x := a) fun k i _ => abs_le.1 (hR i k)
  exact ⟨sub, hsub, fun i => ⟨l i, (tendsto_pi_nhds.1 hl) i⟩⟩

/-- A bounded sequence in a Hilbert space whose pairings with a dense set converge is weakly convergent. -/
theorem exists_weak_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} (hD : Dense D)
    {x : ℕ → H} {M : ℝ} (hM : ∀ᶠ k in atTop, ‖x k‖ ≤ M) (h : ∀ d ∈ D, ∃ l, Tendsto (fun k => inner ℝ (x k) d) atTop (𝓝 l)) :
    ∃ y : H, ∀ φ : H, Tendsto (fun k => inner ℝ (x k) φ) atTop (𝓝 (inner ℝ y φ)) := by
  have hM0 : 0 ≤ M := by
    obtain ⟨k, hk⟩ := hM.exists
    exact (norm_nonneg _).trans hk
  have hc : ∀ φ : H, ∃ l, Tendsto (fun k => inner ℝ (x k) φ) atTop (𝓝 l) := by
    intro φ
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨d, hd, hdist⟩ := Metric.dense_iff.1 hD φ (ε / (4 * (M + 1))) (by positivity)
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
    have h2 : ∀ᶠ k in atTop, |inner ℝ (x k) φ - inner ℝ (x k) d| ≤ ε / 4 := by
      filter_upwards [hM] with k hk
      rw [← inner_sub_right]
      calc |inner ℝ (x k) (φ - d)| ≤ ‖x k‖ * ‖φ - d‖ := abs_real_inner_le_norm _ _
        _ ≤ (M + 1) * (ε / (4 * (M + 1))) := by gcongr; linarith
        _ = ε / 4 := by field_simp
    obtain ⟨l, hl⟩ := h d hdist
    have h3 := Metric.tendsto_nhds.1 hl (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.and h3)
    refine ⟨N, fun m hm n hn => ?_⟩
    have a1 := hN m hm
    have a2 := hN n hn
    rw [Real.dist_eq] at a1 a2 ⊢
    have b1 := abs_le.1 a1.1
    have b2 := abs_lt.1 a1.2
    have b3 := abs_le.1 a2.1
    have b4 := abs_lt.1 a2.2
    rw [abs_lt]
    constructor <;> linarith
  choose f hf using hc
  have hadd : ∀ φ ψ, f (φ + ψ) = f φ + f ψ := fun φ ψ =>
    tendsto_nhds_unique (hf (φ + ψ)) (((hf φ).add (hf ψ)).congr fun k => (inner_add_right _ _ _).symm)
  have hsmul : ∀ (c : ℝ) φ, f (c • φ) = c * f φ := fun c φ =>
    tendsto_nhds_unique (hf (c • φ)) (((hf φ).const_mul c).congr fun k => (real_inner_smul_right _ _ _).symm)
  have hb : ∀ φ, ‖f φ‖ ≤ M * ‖φ‖ := fun φ =>
    le_of_tendsto (hf φ).norm (hM.mono fun k hk => (norm_inner_le_norm _ _).trans (by gcongr))
  let F : StrongDual ℝ H := LinearMap.mkContinuous { toFun := f, map_add' := hadd, map_smul' := hsmul } M hb
  refine ⟨(InnerProductSpace.toDual ℝ H).symm F, fun φ => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hf φ

/-- A countable dense set of smooth compactly supported fields. -/
theorem exists_countable_tests : ∃ D : Set L2Field, D.Countable ∧ Dense D ∧ ∀ d ∈ D, ∃ η : Space3 → Space3, IsSmoothCompactVec η ∧ d =ᵐ[volume] η := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have h := Lp.dense_hasCompactSupport_contDiff (E := Space3) (F := Space3) (μ := (volume : Measure Space3)) (p := 2) (by simp)
  obtain ⟨D, hD, hc, hd⟩ := h.exists_countable_dense_subset
  refine ⟨D, hc, hd, fun d hdD => ?_⟩
  obtain ⟨η, h1, h2, h3⟩ := hD hdD
  exact ⟨η, ⟨h3, h2⟩, h1⟩

lemma inner_eq_integral (v d : L2Field) {η : Space3 → Space3} (h : d =ᵐ[volume] η) : inner ℝ v d = ∫ x : Space3, inner ℝ (v x) (η x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

lemma memLp_test {η : Space3 → Space3} (hη : IsSmoothCompactVec η) : MemLp η 2 (volume : Measure Space3) :=
  hη.1.continuous.memLp_of_hasCompactSupport hη.2

/-- The time interval used around `t`. -/
lemma mem_window {t : ℝ} (ht : 0 < t) : 0 < t / 2 ∧ t / 2 < t + 1 ∧ t ∈ Set.Icc (t / 2) (t + 1) ∧ Set.Ioo (t / 2) (t + 1) ∈ 𝓝 t :=
  ⟨by positivity, by linarith, ⟨by linarith, by linarith⟩, Ioo_mem_nhds (by linarith) (by linarith)⟩

theorem exists_velocity_limit {u : ℕ → ℝ → EnergySpace} {g : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ}
    (h : ApproxSeq u g p) : ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ u₀ : ℝ → EnergySpace, ∀ t : ℝ, 0 < t → ∀ φ : L2Field,
      Tendsto (fun k => inner ℝ (u (sub k) t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)) := by
  obtain ⟨D, hDc, hDd, hDη⟩ := exists_countable_tests
  have := hDc.to_subtype
  have hbd : ∀ t : ℝ, 0 < t → ∃ M : ℝ, ∀ᶠ k in atTop, ‖(u k t).1‖ ≤ M := by
    intro t ht
    obtain ⟨h1, h2, h3, -⟩ := mem_window ht
    obtain ⟨M, hM⟩ := h.bdd (t + 1) (by linarith)
    exact ⟨M, (hM _ h1 h2).mono fun k hk => hk t h3⟩
  obtain ⟨sub, hsub, hlim⟩ := exists_subseq_countable (ι := {q : ℚ // (0 : ℝ) < q} × D)
    (fun k i => inner ℝ (u k (i.1.1 : ℝ)).1 (i.2 : L2Field)) (by
      rintro ⟨⟨q, hq⟩, d⟩
      obtain ⟨M, hM⟩ := hbd q hq
      refine ⟨M * ‖(d : L2Field)‖, hM.mono fun k hk => ?_⟩
      exact (abs_real_inner_le_norm _ _).trans (by gcongr))
  have hc : ∀ t : ℝ, 0 < t → ∀ d ∈ D, ∃ l, Tendsto (fun k => inner ℝ (u (sub k) t).1 d) atTop (𝓝 l) := by
    intro t ht d hd
    obtain ⟨η, hη, hdη⟩ := hDη d hd
    obtain ⟨h1, h2, h3, h4⟩ := mem_window ht
    obtain ⟨K0, hK0⟩ := h.equi _ _ h1 h2
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨ρ, hρ, hρe⟩ := hK0 η hη (ε / 4) (by positivity)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (t / 2) (t - ρ) < t by rw [max_lt_iff]; constructor <;> linarith)
    rw [max_lt_iff] at hq1
    have hq0 : (0 : ℝ) < q := h1.trans hq1.1
    obtain ⟨l, hl⟩ := hlim (⟨q, hq0⟩, ⟨d, hd⟩)
    have e1 := Metric.tendsto_nhds.1 hl (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and (eventually_ge_atTop K0))
    have e2 : ∀ k ≥ N, |inner ℝ (u (sub k) t).1 d - l| < ε / 2 := by
      intro k hk
      have a1 := (hN k hk).1
      have a2 := hρe (sub k) ((hN k hk).2.trans (hsub.id_le k)) t h3 q ⟨hq1.1.le, by linarith⟩ (by
        rw [abs_of_pos (by linarith)]; linarith)
      rw [← inner_eq_integral _ d hdη, ← inner_eq_integral _ d hdη] at a2
      rw [Real.dist_eq] at a1
      have b1 := abs_lt.1 a1
      have b2 := abs_lt.1 a2
      rw [abs_lt]
      constructor <;> linarith
    refine ⟨N, fun m hm n hn => ?_⟩
    have b1 := abs_lt.1 (e2 m hm)
    have b2 := abs_lt.1 (e2 n hn)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hw : ∀ t : ℝ, ∃ v : EnergySpace, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u (sub k) t).1 φ) atTop (𝓝 (inner ℝ v.1 φ)) := by
    intro t
    by_cases ht : 0 < t
    · obtain ⟨M, hM⟩ := hbd t ht
      obtain ⟨y, hy⟩ := exists_weak_limit hDd (x := fun k => (u (sub k) t).1) (hsub.tendsto_atTop.eventually hM) (hc t ht)
      refine ⟨⟨y, ?_⟩, fun _ => hy⟩
      intro φ hφ
      have hg : MemLp (gradScalar φ) 2 volume := (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
      have h1 := hy (hg.toLp _)
      rw [inner_eq_integral _ _ hg.coeFn_toLp] at h1
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
      rw [inner_eq_integral _ _ hg.coeFn_toLp]
      exact ((u (sub k) t).2 φ hφ).symm
    · exact ⟨0, fun h => absurd h ht⟩
  choose u₀ hu₀ using hw
  exact ⟨sub, hsub, u₀, fun t ht => hu₀ t ht⟩

section Limit

variable {u : ℕ → ℝ → EnergySpace} {g : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ} {u₀ : ℝ → EnergySpace}

/-- The pairings with test fields converge at every positive time. -/
lemma tendsto_test (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    {t : ℝ} (ht : 0 < t) {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    Tendsto (fun k => ∫ x : Space3, inner ℝ ((u k t).1 x) (η x)) atTop (𝓝 (∫ x : Space3, inner ℝ ((u₀ t).1 x) (η x))) := by
  have h1 := hlim t ht ((memLp_test hη).toLp η)
  rw [inner_eq_integral _ _ (memLp_test hη).coeFn_toLp] at h1
  exact h1.congr fun k => inner_eq_integral _ _ (memLp_test hη).coeFn_toLp

theorem velocity_bdd (h : ApproxSeq u g p) (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    (T : ℝ) (hT : 0 < T) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ‖u₀ t‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.bdd (T + 1) (by linarith)
  refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
  have h1 := hM t ht.1 (by linarith [ht.2])
  have h2 : ‖(u₀ t).1‖ ^ 2 ≤ max M 0 * ‖(u₀ t).1‖ := by
    rw [← real_inner_self_eq_norm_sq]
    refine le_of_tendsto (hlim t ht.1 (u₀ t).1) (h1.mono fun k hk => ?_)
    refine (real_inner_le_norm _ _).trans ?_
    gcongr
    exact (hk t ⟨le_rfl, by linarith [ht.2]⟩).trans (le_max_left _ _)
  change ‖(u₀ t).1‖ ≤ _
  rcases (norm_nonneg (u₀ t).1).eq_or_lt with h0 | h0
  · rw [← h0]; exact le_max_right _ _
  · rw [sq] at h2
    exact le_of_mul_le_mul_right h2 h0

theorem velocity_cont (h : ApproxSeq u g p) (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    (φ : EnergySpace) : ContinuousOn (fun t : ℝ => inner ℝ (u₀ t) φ) (Set.Ioi 0) := by
  intro t ht
  have ht : 0 < t := ht
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := mem_window ht
  obtain ⟨M, hM0, hM⟩ := velocity_bdd h hlim (t + 1) (by linarith)
  obtain ⟨D, hDc, hDd, hDη⟩ := exists_countable_tests
  obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.1 hDd φ.1 (ε / (4 * (M + 1))) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
  obtain ⟨η, hη, hdη⟩ := hDη d hdD
  obtain ⟨K0, hK0⟩ := h.equi _ _ h1 h2
  obtain ⟨ρ, hρ, hρe⟩ := hK0 η hη (ε / 4) (by positivity)
  have e1 : ∀ s ∈ Set.Icc (t / 2) (t + 1), |inner ℝ (u₀ s) φ - inner ℝ (u₀ s).1 d| ≤ ε / 4 := by
    intro s hs
    change |inner ℝ (u₀ s).1 φ.1 - inner ℝ (u₀ s).1 d| ≤ ε / 4
    rw [← inner_sub_right]
    calc |inner ℝ (u₀ s).1 (φ.1 - d)| ≤ ‖(u₀ s).1‖ * ‖φ.1 - d‖ := abs_real_inner_le_norm _ _
      _ ≤ (M + 1) * (ε / (4 * (M + 1))) := by
          gcongr
          exact (hM s ⟨h1.trans_le hs.1, hs.2⟩).trans (by linarith)
      _ = ε / 4 := by field_simp
  filter_upwards [h4, Metric.ball_mem_nhds t hρ] with s hs hsρ
  have hs' := Set.Ioo_subset_Icc_self hs
  have e2 : |inner ℝ (u₀ s).1 d - inner ℝ (u₀ t).1 d| ≤ ε / 4 := by
    refine le_of_tendsto (((hlim s (h1.trans hs.1) d).sub (hlim t ht d)).abs) ?_
    filter_upwards [eventually_ge_atTop K0] with k hk
    have := hρe k hk s hs' t h3 (by rwa [Metric.mem_ball, Real.dist_eq] at hsρ)
    rw [← inner_eq_integral _ d hdη, ← inner_eq_integral _ d hdη] at this
    exact this.le
  have b1 := abs_le.1 (e1 s hs')
  have b2 := abs_le.1 (e1 t h3)
  have b3 := abs_le.1 e2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Limit

end NavierStokesPrevalence.LerayHopf
