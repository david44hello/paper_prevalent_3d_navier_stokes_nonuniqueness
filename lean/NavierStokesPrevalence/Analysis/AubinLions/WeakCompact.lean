-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Weak sequential compactness in a real Hilbert space -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vectors along which the pairings with a sequence converge. -/
def convSubmodule (u : ℕ → E) : Submodule ℝ E where
  carrier := {e | ∃ l : ℝ, Tendsto (fun j => (inner ℝ (u j) e : ℝ)) atTop (𝓝 l)}
  zero_mem' := ⟨0, by simp only [inner_zero_right]; exact tendsto_const_nhds⟩
  add_mem' := by
    rintro e e' ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l + l', by simpa only [inner_add_right] using hl.add hl'⟩
  smul_mem' := by
    rintro c e ⟨l, hl⟩
    exact ⟨c * l, by simpa only [inner_smul_right] using hl.const_mul c⟩

theorem mem_convSubmodule {u : ℕ → E} {e : E} :
    e ∈ convSubmodule u ↔ ∃ l : ℝ, Tendsto (fun j => (inner ℝ (u j) e : ℝ)) atTop (𝓝 l) := Iff.rfl

theorem isClosed_convSubmodule {u : ℕ → E} {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C) :
    IsClosed (convSubmodule u : Set E) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0)
  refine isClosed_of_closure_subset fun e he => ?_
  refine mem_convSubmodule.2 (cauchySeq_tendsto_of_complete ?_)
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨e', he', hee'⟩ := Metric.mem_closure_iff.1 he (ε / (4 * (C + 1))) (by positivity)
  obtain ⟨l, hl⟩ := mem_convSubmodule.1 he'
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hl.cauchySeq (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hsmall : ∀ j, |(inner ℝ (u j) (e - e') : ℝ)| ≤ ε / 4 := by
    intro j
    rw [dist_eq_norm] at hee'
    calc |(inner ℝ (u j) (e - e') : ℝ)| ≤ ‖u j‖ * ‖e - e'‖ := abs_real_inner_le_norm _ _
      _ ≤ (C + 1) * (ε / (4 * (C + 1))) :=
          mul_le_mul ((hu j).trans (by linarith)) hee'.le (norm_nonneg _) (by linarith)
      _ = ε / 4 := by field_simp
  have h1 := hN n hn
  have h2 := hsmall n
  have h3 := hsmall N
  rw [Real.dist_eq] at h1 ⊢
  rw [inner_sub_right] at h2 h3
  rw [abs_le] at h2 h3
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- A bounded sequence whose pairings converge on a total set converges weakly. -/
theorem exists_weak_limit [CompleteSpace E] {u : ℕ → E} {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C) {T : Set E}
    (hT : ∀ v : E, (∀ e ∈ T, (inner ℝ v e : ℝ) = 0) → v = 0)
    (h : ∀ e ∈ T, ∃ l : ℝ, Tendsto (fun j => (inner ℝ (u j) e : ℝ)) atTop (𝓝 l)) :
    ∃ v : E, ‖v‖ ≤ C ∧ ∀ e : E, Tendsto (fun j => (inner ℝ (u j) e : ℝ)) atTop (𝓝 (inner ℝ v e)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0)
  have htop : convSubmodule u = ⊤ := by
    have hcl := isClosed_convSubmodule hu
    have : CompleteSpace (convSubmodule u) := hcl.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    refine hT v fun e he => ?_
    exact Submodule.inner_left_of_mem_orthogonal (mem_convSubmodule.2 (h e he)) hv
  have hall : ∀ e : E, ∃ l : ℝ, Tendsto (fun j => (inner ℝ (u j) e : ℝ)) atTop (𝓝 l) := by
    intro e
    exact mem_convSubmodule.1 (htop ▸ Submodule.mem_top)
  choose ℓ hℓ using hall
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := ℓ
      map_add' := fun e e' => tendsto_nhds_unique (hℓ (e + e'))
        (by simpa only [inner_add_right] using (hℓ e).add (hℓ e'))
      map_smul' := fun c e => tendsto_nhds_unique (hℓ (c • e))
        (by
          have h1 := (hℓ e).const_mul c
          simp only [inner_smul_right]
          exact h1) }
  have hL : ∀ e, ‖L e‖ ≤ C * ‖e‖ := by
    intro e
    refine le_of_tendsto (hℓ e).norm (Eventually.of_forall fun j => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (L.mkContinuous C hL), ?_, fun e => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · rw [InnerProductSpace.toDual_symm_apply]
    exact hℓ e

/-- Diagonal extraction for countably many bounded real sequences. -/
theorem exists_subseq_pairings {ι : Type*} [Countable ι] (a : ℕ → ι → ℝ) (C : ι → ℝ)
    (h : ∀ j i, |a j i| ≤ C i) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ i, ∃ l : ℝ, Tendsto (fun j => a (sub j) i) atTop (𝓝 l) := by
  have hK : IsCompact (Set.univ.pi fun i => Set.Icc (-C i) (C i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨l, -, sub, hsub, hl⟩ := hK.tendsto_subseq (x := a)
    (fun j i _ => abs_le.1 (h j i))
  exact ⟨sub, hsub, fun i => ⟨l i, (tendsto_pi_nhds.1 hl) i⟩⟩

theorem denseRange_total {f : ℕ → E} (hf : DenseRange f) (v : E)
    (h : ∀ e ∈ Set.range f, (inner ℝ v e : ℝ) = 0) : v = 0 := by
  have h1 : ∀ e : E, (inner ℝ v e : ℝ) = 0 := by
    intro e
    refine hf.induction_on (p := fun e => (inner ℝ v e : ℝ) = 0) e
      (isClosed_eq (by fun_prop) continuous_const) fun n => h _ ⟨n, rfl⟩
  exact inner_self_eq_zero.1 (h1 v)

/-- One subsequence for countably many bounded sequences in a separable Hilbert space. -/
theorem exists_subseq_weak [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {ι : Type*} [Countable ι]
    (u : ℕ → ι → E) {C : ℝ} (hu : ∀ j i, ‖u j i‖ ≤ C) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ v : ι → E, (∀ i, ‖v i‖ ≤ C) ∧
      ∀ i e, Tendsto (fun j => (inner ℝ (u (sub j) i) e : ℝ)) atTop (𝓝 (inner ℝ (v i) e)) := by
  obtain ⟨sub, hsub, hl⟩ := exists_subseq_pairings
    (fun j (p : ι × ℕ) => (inner ℝ (u j p.1) (TopologicalSpace.denseSeq E p.2) : ℝ))
    (fun p => C * ‖TopologicalSpace.denseSeq E p.2‖)
    (fun j p => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu _ _) (norm_nonneg _)))
  have key : ∀ i, ∃ v : E, ‖v‖ ≤ C ∧
      ∀ e : E, Tendsto (fun j => (inner ℝ (u (sub j) i) e : ℝ)) atTop (𝓝 (inner ℝ v e)) := by
    intro i
    refine exists_weak_limit (fun j => hu _ i) (T := Set.range (TopologicalSpace.denseSeq E))
      (denseRange_total (TopologicalSpace.denseRange_denseSeq E)) ?_
    rintro _ ⟨n, rfl⟩
    exact hl (i, n)
  choose v hv1 hv2 using key
  exact ⟨sub, hsub, v, hv1, hv2⟩

/-- Curves that are bounded and weakly equicontinuous along a total set have a subsequence that converges
weakly at every time. -/
theorem exists_subseq_weak_time [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → ℝ → E) {C : ℝ} (hu : ∀ j s, ‖u j s‖ ≤ C) {T : Set E}
    (hT : ∀ v : E, (∀ e ∈ T, (inner ℝ v e : ℝ) = 0) → v = 0)
    (heq : ∀ e ∈ T, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ j s t, |s - t| < ρ →
      |(inner ℝ (u j s) e : ℝ) - inner ℝ (u j t) e| < ε) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ v : ℝ → E, (∀ s, ‖v s‖ ≤ C) ∧
      ∀ s e, Tendsto (fun j => (inner ℝ (u (sub j) s) e : ℝ)) atTop (𝓝 (inner ℝ (v s) e)) := by
  obtain ⟨sub, hsub, w, -, hw⟩ := exists_subseq_weak (fun j (q : ℚ) => u j (q : ℝ)) (fun j q => hu j q)
  have key : ∀ s : ℝ, ∃ v : E, ‖v‖ ≤ C ∧
      ∀ e : E, Tendsto (fun j => (inner ℝ (u (sub j) s) e : ℝ)) atTop (𝓝 (inner ℝ v e)) := by
    intro s
    refine exists_weak_limit (fun j => hu _ s) hT fun e he => ?_
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨ρ, hρ, hρe⟩ := heq e he (ε / 4) (by positivity)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt s hρ
    rw [Real.dist_eq] at hq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hw q e).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hρe (sub n) s q hq
    have h3 := hρe (sub N) s q hq
    rw [Real.dist_eq] at h1 ⊢
    rw [abs_lt] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  choose v hv1 hv2 using key
  exact ⟨sub, hsub, v, hv1, hv2⟩

/-- Equicontinuity passes to the weak limit. -/
theorem equicont_limit {u : ℕ → ℝ → E} {v : ℝ → E} {e : E}
    (hv : ∀ s, Tendsto (fun j => (inner ℝ (u j s) e : ℝ)) atTop (𝓝 (inner ℝ (v s) e)))
    (heq : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ j s t, |s - t| < ρ →
      |(inner ℝ (u j s) e : ℝ) - inner ℝ (u j t) e| < ε) :
    Continuous fun s => (inner ℝ (v s) e : ℝ) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨ρ, hρ, h⟩ := heq (ε / 2) (by positivity)
  refine ⟨ρ, hρ, fun t ht => ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have : |(inner ℝ (v t) e : ℝ) - inner ℝ (v s) e| ≤ ε / 2 :=
    le_of_tendsto ((hv t).sub (hv s)).abs (Eventually.of_forall fun j => (h j t s ht).le)
  linarith

/-- Convergence along moving times. -/
theorem tendsto_moving {u : ℕ → ℝ → E} {v : ℝ → E} {e : E}
    (hv : ∀ s, Tendsto (fun j => (inner ℝ (u j s) e : ℝ)) atTop (𝓝 (inner ℝ (v s) e)))
    (heq : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ j s t, |s - t| < ρ →
      |(inner ℝ (u j s) e : ℝ) - inner ℝ (u j t) e| < ε)
    {s_seq : ℕ → ℝ} {s : ℝ} (hs : Tendsto s_seq atTop (𝓝 s)) :
    Tendsto (fun j => (inner ℝ (u j (s_seq j)) e : ℝ)) atTop (𝓝 (inner ℝ (v s) e)) := by
  have h0 : Tendsto (fun j => (inner ℝ (u j (s_seq j)) e : ℝ) - inner ℝ (u j s) e) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ρ, hρ, h⟩ := heq ε hε
    filter_upwards [Metric.tendsto_nhds.1 hs ρ hρ] with j hj
    rw [Real.dist_eq] at hj ⊢
    rw [sub_zero]
    exact h j _ _ hj
  simpa using h0.add (hv s)

end Hilbert

end NavierStokesPrevalence.AubinLions
