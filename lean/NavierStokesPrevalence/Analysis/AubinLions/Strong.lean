-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions.Limit
public import NavierStokesPrevalence.Analysis.AubinLions.LocalCompact
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal symmDiff
open MeasureTheory Filter Topology

/-! # Strong local convergence -/

/-- The local energy of a weighted space-time field, slice by slice. -/
theorem energy_slices {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (W : L2ST) (R : ℝ) :
    Integrable (fun s => ∫ y in Metric.ball (0 : Space3) R, ‖(wt a ‖y‖)⁻¹ • W (s, y)‖ ^ 2) tm ∧
      ∫ s, (∫ y in Metric.ball (0 : Space3) R, ‖(wt a ‖y‖)⁻¹ • W (s, y)‖ ^ 2) ∂tm ≤ bd a R ^ 2 * ‖W‖ ^ 2 := by
  have hB : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R) :=
    MeasurableSet.univ.prod measurableSet_ball
  have e : stm.restrict (Set.univ ×ˢ Metric.ball (0 : Space3) R) =
      tm.prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
    rw [stm, ← Measure.prod_restrict, Measure.restrict_univ]
  have hW : MemLp (W : ℝ × Space3 → Space3) 2 (tm.prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
    rw [← e]
    exact (Lp.memLp W).restrict _
  have hR : ∀ᵐ p ∂(tm.prod (volume.restrict (Metric.ball (0 : Space3) R))), ‖p.2‖ < R := by
    rw [← e]
    filter_upwards [ae_restrict_mem hB] with p hp
    simpa using hp.2
  have hm := memLp_inv_wt ha (r := fun p : ℝ × Space3 => ‖p.2‖) (by fun_prop) hW hR
  have hi := hm.norm.integrable_sq
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod _ hi]
  refine (integral_inv_wt_le ha (r := fun p : ℝ × Space3 => ‖p.2‖) hW hR).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← e, norm_sq_Lp]
  exact setIntegral_le_integral (Lp.memLp W).norm.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)

namespace Lim

variable {a M σs Ss : ℕ → ℝ} {σ S : ℝ} {z : ℕ → ℝ → Space3 → Space3} {g : ℕ → ℝ → Space3 → Fin 3 → Space3}
  {H : Hyp a M σs Ss σ S z g} {P0 : ℝ → L2Field} {Z : L2ST} {G : Fin 3 → L2ST} (L : Lim H P0 Z G)
include L

theorem norm_diff_le (j : ℕ) (s : ℝ) : ‖H.P j s - P0 s‖ ≤ 4 :=
  (norm_sub_le _ _).trans (by linarith [H.norm_P j s, L.nP s])

omit L in
theorem diff_ae (H : Hyp a M σs Ss σ S z g) (P0 : ℝ → L2Field) (Z : L2ST) (j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (σs j) (Ss j)) :
    ∀ᵐ x : Space3, z j s x - zL a P0 Z s x = (wt a ‖x‖)⁻¹ • (H.P j s - P0 s) x := by
  filter_upwards [H.z_ae j hs, zL_ae a P0 Z s, Lp.coeFn_sub (H.P j s) (P0 s)] with x h1 h2 h3
  rw [h1, h2, h3, Pi.sub_apply, smul_sub]

/-- The compactness inequality on common times. -/
theorem slice_both {R ε C : ℝ} {ι : Type} [Fintype ι] {η : ι → Space3 → Space3} (hη : ∀ n, IsSmoothCompactVec (η n))
    (hε : 0 < ε)
    (hE : ∀ (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3),
        MemLp u 2 (volume.restrict (Metric.ball (0 : Space3) (R + 2))) →
        (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (Metric.ball (0 : Space3) (R + 2)))) → WeakGrad u g →
        ∫ y in Metric.ball (0 : Space3) R, ‖u y‖ ^ 2 ≤
          ε * ((∫ y in Metric.ball (0 : Space3) (R + 2), ‖u y‖ ^ 2) +
            ∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2), ‖g y i‖ ^ 2) +
          C * ∑ n, (∫ y, (inner ℝ (u y) (η n y) : ℝ)) ^ 2) (j : ℕ) :
    ∀ᵐ s ∂tm, s ∈ Set.Ioo (σs j) (Ss j) → s ∈ Set.Ioo σ S →
      ∫ y in Metric.ball (0 : Space3) R, ‖z j s y - zL a P0 Z s y‖ ^ 2 ≤
        ε * (16 * bd a (R + 2) ^ 2 +
          ∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2), ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) +
        C * ∑ n, (inner ℝ (H.P j s - P0 s) (twLp H.ha (hη n)) : ℝ) ^ 2 := by
  have hsub : ∀ i, ∀ᵐ s ∂tm, ∀ᵐ x : Space3, (H.V j i - G i) (s, x) = H.V j i (s, x) - G i (s, x) := fun i =>
    Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (H.V j i) (G i))
  filter_upwards [H.slice_V j, L.slice_G, ae_all_iff.2 fun i => ae_memLp_slice (Lp.memLp (H.V j i)),
    ae_all_iff.2 hsub] with s h1 h2 h3 h4 hs hs0
  set e : L2Field := H.P j s - P0 s with he
  set γ : Fin 3 → L2Field := fun i => (h3 i).toLp _ - (h2 i).1.toLp _ with hγ
  have hγae : ∀ i, ∀ᵐ x : Space3, γ i x = (H.V j i - G i) (s, x) := by
    intro i
    filter_upwards [Lp.coeFn_sub ((h3 i).toLp _) ((h2 i).1.toLp _), (h3 i).coeFn_toLp, (h2 i).1.coeFn_toLp, h4 i]
      with x k1 k2 k3 k4
    rw [hγ, k1, Pi.sub_apply, k2, k3, k4]
  have hWG : WeakGrad (fun x => (wt a ‖x‖)⁻¹ • e x) (fun x i => (wt a ‖x‖)⁻¹ • γ i x) := by
    intro i θ hθ
    rw [← inner_twLp H.ha hθ (γ i), ← inner_twLp H.ha (isSmoothCompactVec_partialDerivVec hθ i) e]
    have k1 := h1 i θ hθ
    have k2 := (h2 i).2 θ hθ
    rw [Set.indicator_of_mem hs] at k1
    rw [Set.indicator_of_mem hs0] at k2
    have k3 : (inner ℝ ((h3 i).toLp _) (twLp H.ha hθ) : ℝ) = _ := (inner_toLp (h3 i) (memLp_tw H.ha hθ)).trans k1
    have k4 : (inner ℝ ((h2 i).1.toLp _) (twLp H.ha hθ) : ℝ) = _ :=
      (inner_toLp (h2 i).1 (memLp_tw H.ha hθ)).trans k2
    rw [hγ, he, inner_sub_left, inner_sub_left, k3, k4]
    ring
  have main := hE _ _ (inv_wt_ball H.ha e (R + 2)).1 (fun i => (inv_wt_ball H.ha (γ i) (R + 2)).1) hWG
  have a1 : ∫ y in Metric.ball (0 : Space3) R, ‖z j s y - zL a P0 Z s y‖ ^ 2 =
      ∫ y in Metric.ball (0 : Space3) R, ‖(wt a ‖y‖)⁻¹ • e y‖ ^ 2 := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [diff_ae H P0 Z j (Set.Ioo_subset_Icc_self hs)] with x hx
    rw [hx]
  have a2 : ∀ i, ∫ y in Metric.ball (0 : Space3) (R + 2), ‖(wt a ‖y‖)⁻¹ • γ i y‖ ^ 2 =
      ∫ y in Metric.ball (0 : Space3) (R + 2), ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2 := by
    intro i
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hγae i] with x hx
    rw [hx]
  have a3 : ∫ y in Metric.ball (0 : Space3) (R + 2), ‖(wt a ‖y‖)⁻¹ • e y‖ ^ 2 ≤ 16 * bd a (R + 2) ^ 2 := by
    refine (inv_wt_ball H.ha e (R + 2)).2.trans ?_
    have h16 : ‖e‖ ^ 2 ≤ 16 := by
      have := L.norm_diff_le j s
      have h0 := norm_nonneg e
      nlinarith
    nlinarith [sq_nonneg (bd a (R + 2))]
  simp only [a2, ← inner_twLp H.ha (hη _) e] at main
  rw [a1]
  refine main.trans ?_
  gcongr

/-- The remainder that tends to zero. -/
noncomputable def rem (H : Hyp a M σs Ss σ S z g) (P0 : ℝ → L2Field) (C K : ℝ) {ι : Type} [Fintype ι]
    {η : ι → Space3 → Space3} (hη : ∀ n, IsSmoothCompactVec (η n)) (j : ℕ) (s : ℝ) : ℝ :=
  C * ∑ n, ((Set.Ioo (σs j) (Ss j) ∩ Set.Ioo σ S).indicator
    (fun s => (inner ℝ (H.P j s - P0 s) (twLp H.ha (hη n)) : ℝ)) s) ^ 2 +
  K * (Set.Ioo (σs j) (Ss j) ∆ Set.Ioo σ S).indicator (fun _ => (1 : ℝ)) s

theorem rem_props {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {ι : Type} [Fintype ι]
    {η : ι → Space3 → Space3} (hη : ∀ n, IsSmoothCompactVec (η n)) :
    (∀ j, Integrable (rem H P0 C K hη j) tm) ∧ Tendsto (fun j => ∫ s, rem H P0 C K hη j s ∂tm) atTop (𝓝 0) := by
  have hmeas : ∀ j, AEStronglyMeasurable (rem H P0 C K hη j) tm := by
    intro j
    refine Measurable.aestronglyMeasurable ?_
    unfold rem
    refine ((Finset.measurable_sum _ fun n _ => ?_).const_mul _).add (Measurable.const_mul ?_ _)
    · refine (Measurable.indicator ?_ (measurableSet_Ioo.inter measurableSet_Ioo)).pow_const 2
      simp only [inner_sub_left]
      exact ((equicont_limit (u := fun _ => H.P j) (v := H.P j) (fun s => tendsto_const_nhds) fun ε hε => by
        obtain ⟨ρ, hρ, h⟩ := H.P_equi (hη n) ε hε
        exact ⟨ρ, hρ, fun _ => h j⟩).sub (L.cont_P0 (hη n))).measurable
    · exact measurable_const.indicator (measurableSet_Ioo.symmDiff measurableSet_Ioo)
  set B : ℝ := C * ∑ n, (4 * ‖twLp H.ha (hη n)‖) ^ 2 + K with hB
  have hbd : ∀ j, ∀ᵐ s ∂tm, ‖rem H P0 C K hη j s‖ ≤ B := by
    intro j
    refine Eventually.of_forall fun s => ?_
    have n1 : ∀ n, ((Set.Ioo (σs j) (Ss j) ∩ Set.Ioo σ S).indicator
        (fun s => (inner ℝ (H.P j s - P0 s) (twLp H.ha (hη n)) : ℝ)) s) ^ 2 ≤ (4 * ‖twLp H.ha (hη n)‖) ^ 2 := by
      intro n
      have k0 : |(inner ℝ (H.P j s - P0 s) (twLp H.ha (hη n)) : ℝ)| ≤ 4 * ‖twLp H.ha (hη n)‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (L.norm_diff_le j s) (norm_nonneg _))
      have k1 := abs_le.1 (abs_indicator_le (A := Set.Ioo (σs j) (Ss j) ∩ Set.Ioo σ S)
        (f := fun s => (inner ℝ (H.P j s - P0 s) (twLp H.ha (hη n)) : ℝ)) (s := s) (by positivity) k0)
      exact sq_le_sq' k1.1 k1.2
    have n2 : (Set.Ioo (σs j) (Ss j) ∆ Set.Ioo σ S).indicator (fun _ => (1 : ℝ)) s ≤ 1 :=
      Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one
    have n3 : 0 ≤ (Set.Ioo (σs j) (Ss j) ∆ Set.Ioo σ S).indicator (fun _ => (1 : ℝ)) s :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) s
    have n4 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => n1 n
    have n5 : 0 ≤ rem H P0 C K hη j s :=
      add_nonneg (mul_nonneg hC (Finset.sum_nonneg fun n _ => sq_nonneg _)) (mul_nonneg hK n3)
    rw [Real.norm_eq_abs, abs_of_nonneg n5, rem, hB]
    exact add_le_add (mul_le_mul_of_nonneg_left n4 hC) (by nlinarith)
  refine ⟨fun j => Integrable.of_bound (hmeas j) B (hbd j), ?_⟩
  have hlim : ∀ᵐ s ∂tm, Tendsto (fun j => rem H P0 C K hη j s) atTop (𝓝 0) := by
    filter_upwards [ae_ne_tm σ, ae_ne_tm S] with s h1 h2
    have hev := tendsto_indicator_Ioo H.hσ H.hS h1 h2
    have t1 : ∀ n, Tendsto (fun j => (Set.Ioo (σs j) (Ss j) ∩ Set.Ioo σ S).indicator
        (fun s => (inner ℝ (H.P j s - P0 s) (twLp H.ha (hη n)) : ℝ)) s) atTop (𝓝 0) := by
      intro n
      have t0 : Tendsto (fun j => (inner ℝ (H.P j s - P0 s) (twLp H.ha (hη n)) : ℝ)) atTop (𝓝 0) := by
        simp only [inner_sub_left]
        simpa using (L.hP s (twLp H.ha (hη n))).sub_const (inner ℝ (P0 s) (twLp H.ha (hη n)))
      refine squeeze_zero_norm (fun j => ?_) (by simpa using t0.norm)
      exact norm_indicator_le_norm_self _ _
    have t2 : Tendsto (fun j => (Set.Ioo (σs j) (Ss j) ∆ Set.Ioo σ S).indicator (fun _ => (1 : ℝ)) s) atTop
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with j hj
      rw [Set.indicator_of_notMem]
      rw [Set.mem_symmDiff]
      tauto
    have t3 := ((tendsto_finsetSum Finset.univ fun n _ => (t1 n).pow 2).const_mul C).add (t2.const_mul K)
    simpa [rem] using t3
  have h := tendsto_integral_of_dominated_convergence (fun _ => B) hmeas (integrable_const _) hbd hlim
  simpa using h

/-- Strong convergence on balls. -/
theorem strong {R : ℝ} (hR : 0 < R) : Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
    ‖(if s ∈ Set.Icc (σs j) (Ss j) then z j s y else 0) - (if s ∈ Set.Icc σ S then zL a P0 Z s y else 0)‖ ^ 2)
      atTop (𝓝 0) := by
  set b := bd a (R + 2) with hb
  set K := 4 * bd a R ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε : ℝ := δ / (2 * (64 * b ^ 2 + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεb : ε * (64 * b ^ 2) ≤ δ / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg b]
  obtain ⟨ι, _, η, C, hC, hη, hE⟩ := ehrling hR hε
  obtain ⟨hri, hr0⟩ := L.rem_props hC hK0 hη
  filter_upwards [Metric.tendsto_nhds.1 hr0 (δ / 2) (by positivity)] with j hj
  rw [Real.dist_eq, sub_zero] at hj ⊢
  rw [abs_of_nonneg (integral_nonneg fun s => integral_nonneg fun y => sq_nonneg _)]
  have hQ := fun i => energy_slices H.ha (H.V j i - G i) (R + 2)
  have hQs : Integrable (fun s => ∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
      ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) tm := integrable_finsetSum _ fun i _ => (hQ i).1
  have hdom : Integrable (fun s => ε * (16 * b ^ 2 + ∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
      ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2)) tm := ((integrable_const _).add hQs).const_mul _
  have hpt : ∀ᵐ s ∂tm, ∫ y in Metric.ball (0 : Space3) R,
      ‖(if s ∈ Set.Icc (σs j) (Ss j) then z j s y else 0) - (if s ∈ Set.Icc σ S then zL a P0 Z s y else 0)‖ ^ 2 ≤
      ε * (16 * b ^ 2 + ∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
        ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) + rem H P0 C K hη j s := by
    filter_upwards [L.slice_both hη hε hE j, ae_ne_tm σ, ae_ne_tm S, ae_ne_tm (σs j), ae_ne_tm (Ss j)]
      with s h1 n1 n2 n3 n4
    have i1 : s ∈ Set.Icc (σs j) (Ss j) ↔ s ∈ Set.Ioo (σs j) (Ss j) :=
      ⟨fun h => ⟨lt_of_le_of_ne h.1 n3.symm, lt_of_le_of_ne h.2 n4⟩, fun h => Set.Ioo_subset_Icc_self h⟩
    have i2 : s ∈ Set.Icc σ S ↔ s ∈ Set.Ioo σ S :=
      ⟨fun h => ⟨lt_of_le_of_ne h.1 n1.symm, lt_of_le_of_ne h.2 n2⟩, fun h => Set.Ioo_subset_Icc_self h⟩
    have hQ0 : 0 ≤ ε * (16 * b ^ 2 + ∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
        ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) :=
      mul_nonneg hε.le (add_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _))
    have hball : ∀ e : L2Field, ‖e‖ ≤ 2 →
        ∫ y in Metric.ball (0 : Space3) R, ‖(wt a ‖y‖)⁻¹ • e y‖ ^ 2 ≤ K := by
      intro e he
      refine (inv_wt_ball H.ha e R).2.trans ?_
      have h4 : ‖e‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg e]
      rw [hK]
      nlinarith [sq_nonneg (bd a R)]
    by_cases m1 : s ∈ Set.Ioo (σs j) (Ss j) <;> by_cases m2 : s ∈ Set.Ioo σ S
    · have m3 : s ∈ Set.Ioo (σs j) (Ss j) ∩ Set.Ioo σ S := ⟨m1, m2⟩
      have m4 : s ∉ Set.Ioo (σs j) (Ss j) ∆ Set.Ioo σ S := by rw [Set.mem_symmDiff]; tauto
      have hr : rem H P0 C K hη j s = C * ∑ n, (inner ℝ (H.P j s - P0 s) (twLp H.ha (hη n)) : ℝ) ^ 2 := by
        simp only [rem, Set.indicator_of_mem m3, Set.indicator_of_notMem m4, mul_zero, add_zero]
      rw [hr]
      simp only [i1.2 m1, i2.2 m2, ite_true]
      exact h1 m1 m2
    · have m3 : s ∉ Set.Ioo (σs j) (Ss j) ∩ Set.Ioo σ S := fun h => m2 h.2
      have m4 : s ∈ Set.Ioo (σs j) (Ss j) ∆ Set.Ioo σ S := Or.inl ⟨m1, m2⟩
      have hr : rem H P0 C K hη j s = K := by
        simp [rem, Set.indicator_of_notMem m3, Set.indicator_of_mem m4]
      have m5 : s ∉ Set.Icc σ S := fun h => m2 (i2.1 h)
      rw [hr]
      simp only [i1.2 m1, m5, ite_true, ite_false, sub_zero]
      have : ∫ y in Metric.ball (0 : Space3) R, ‖z j s y‖ ^ 2 =
          ∫ y in Metric.ball (0 : Space3) R, ‖(wt a ‖y‖)⁻¹ • H.P j s y‖ ^ 2 := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [H.z_ae j (i1.2 m1)] with x hx
        rw [hx]
      rw [this]
      linarith [hball _ (H.norm_P j s)]
    · have m3 : s ∉ Set.Ioo (σs j) (Ss j) ∩ Set.Ioo σ S := fun h => m1 h.1
      have m4 : s ∈ Set.Ioo (σs j) (Ss j) ∆ Set.Ioo σ S := Or.inr ⟨m2, m1⟩
      have hr : rem H P0 C K hη j s = K := by
        simp [rem, Set.indicator_of_notMem m3, Set.indicator_of_mem m4]
      have m5 : s ∉ Set.Icc (σs j) (Ss j) := fun h => m1 (i1.1 h)
      rw [hr]
      simp only [i2.2 m2, m5, ite_true, ite_false, zero_sub, norm_neg]
      have : ∫ y in Metric.ball (0 : Space3) R, ‖zL a P0 Z s y‖ ^ 2 =
          ∫ y in Metric.ball (0 : Space3) R, ‖(wt a ‖y‖)⁻¹ • P0 s y‖ ^ 2 := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [zL_ae a P0 Z s] with x hx
        rw [hx]
      rw [this]
      linarith [hball _ (L.nP s)]
    · have m3 : s ∉ Set.Ioo (σs j) (Ss j) ∩ Set.Ioo σ S := fun h => m1 h.1
      have m4 : s ∉ Set.Ioo (σs j) (Ss j) ∆ Set.Ioo σ S := by rw [Set.mem_symmDiff]; tauto
      have hr : rem H P0 C K hη j s = 0 := by
        simp [rem, Set.indicator_of_notMem m3, Set.indicator_of_notMem m4]
      have m5 : s ∉ Set.Icc (σs j) (Ss j) := fun h => m1 (i1.1 h)
      have m6 : s ∉ Set.Icc σ S := fun h => m2 (i2.1 h)
      rw [hr]
      simp only [m5, m6, ite_false, sub_zero, norm_zero]
      simpa using hQ0
  have hle := integral_mono_of_nonneg
    (Eventually.of_forall fun s => integral_nonneg fun y => sq_nonneg _) (hdom.add (hri j)) hpt
  refine lt_of_le_of_lt hle ?_
  have hsum : ∫ s, (∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
      ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) ∂tm ≤ 48 * b ^ 2 := by
    rw [integral_finsetSum _ fun i _ => (hQ i).1]
    have h16 : ∀ i, ‖H.V j i - G i‖ ^ 2 ≤ 16 := by
      intro i
      have h4 : ‖H.V j i - G i‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith [H.norm_V j i, L.nG i])
      nlinarith [norm_nonneg (H.V j i - G i)]
    calc _ ≤ ∑ _i : Fin 3, 16 * b ^ 2 := Finset.sum_le_sum fun i _ => (hQ i).2.trans (by
          nlinarith [h16 i, sq_nonneg b])
      _ = 48 * b ^ 2 := by simp; ring
  have hsplit : ∫ s, (ε * (16 * b ^ 2 + ∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
      ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) + rem H P0 C K hη j s) ∂tm =
      ε * (16 * b ^ 2 + ∫ s, (∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
        ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) ∂tm) + ∫ s, rem H P0 C K hη j s ∂tm := by
    rw [integral_add hdom (hri j), integral_const_mul, integral_add (integrable_const _) hQs, integral_const]
    simp
  have hj' := (abs_lt.1 hj).2
  calc _ = ε * (16 * b ^ 2 + ∫ s, (∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
        ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) ∂tm) + ∫ s, rem H P0 C K hη j s ∂tm := hsplit
    _ ≤ ε * (64 * b ^ 2) + ∫ s, rem H P0 C K hη j s ∂tm := by
        have : ε * (16 * b ^ 2 + ∫ s, (∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2),
          ‖(wt a ‖y‖)⁻¹ • (H.V j i - G i) (s, y)‖ ^ 2) ∂tm) ≤ ε * (64 * b ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hε.le
        linarith
    _ < δ := by linarith

end Lim

end NavierStokesPrevalence.AubinLions
