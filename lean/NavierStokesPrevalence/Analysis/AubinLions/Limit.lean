-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions.Setup
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The limit field and its gradient -/

theorem inv_wt_ball {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (e : L2Field) (R : ℝ) :
    MemLp (fun x => (wt a ‖x‖)⁻¹ • e x) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧
      ∫ x in Metric.ball (0 : Space3) R, ‖(wt a ‖x‖)⁻¹ • e x‖ ^ 2 ≤ bd a R ^ 2 * ‖e‖ ^ 2 := by
  have hR : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)), ‖x‖ < R :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx => by simpa using hx
  have h1 : MemLp (e : Space3 → Space3) 2 (volume.restrict (Metric.ball (0 : Space3) R)) := (Lp.memLp e).restrict _
  refine ⟨memLp_inv_wt ha measurable_norm h1 hR, (integral_inv_wt_le ha h1 hR).trans ?_⟩
  rw [norm_sq_Lp]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (Lp.memLp e).norm.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _)) (sq_nonneg _)

theorem tendsto_ind {σs Ss : ℕ → ℝ} {σ S : ℝ} (hσ : Tendsto σs atTop (𝓝 σ)) (hS : Tendsto Ss atTop (𝓝 S))
    {s : ℝ} (h1 : s ≠ σ) (h2 : s ≠ S) {f : ℕ → ℝ → ℝ} {f0 : ℝ → ℝ}
    (hf : Tendsto (fun j => f j s) atTop (𝓝 (f0 s))) :
    Tendsto (fun j => (Set.Ioo (σs j) (Ss j)).indicator (f j) s) atTop (𝓝 ((Set.Ioo σ S).indicator f0 s)) := by
  have hev := tendsto_indicator_Ioo hσ hS h1 h2
  by_cases hs : s ∈ Set.Ioo σ S
  · rw [Set.indicator_of_mem hs]
    refine hf.congr' ?_
    filter_upwards [hev] with j hj
    rw [Set.indicator_of_mem (hj.2 hs)]
  · rw [Set.indicator_of_notMem hs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with j hj
    rw [Set.indicator_of_notMem fun h => hs (hj.1 h)]

theorem abs_indicator_le {A : Set ℝ} {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {s : ℝ} (h : |f s| ≤ K) :
    |A.indicator f s| ≤ K := by
  by_cases hs : s ∈ A
  · rwa [Set.indicator_of_mem hs]
  · rwa [Set.indicator_of_notMem hs, abs_zero]

open Classical in
/-- The limit field: the space-time weak limit where it agrees with the limit curve, the limit curve elsewhere. -/
noncomputable def zL (a : ℕ → ℝ) (P0 : ℝ → L2Field) (Z : L2ST) (s : ℝ) (x : Space3) : Space3 :=
  (wt a ‖x‖)⁻¹ • (if ∀ᵐ y : Space3, Z (s, y) = P0 s y then Z (s, x) else P0 s x)

/-- The limit gradient. -/
noncomputable def gL (a : ℕ → ℝ) (G : Fin 3 → L2ST) (s : ℝ) (x : Space3) (i : Fin 3) : Space3 :=
  (wt a ‖x‖)⁻¹ • G i (s, x)

theorem zL_ae (a : ℕ → ℝ) (P0 : ℝ → L2Field) (Z : L2ST) (s : ℝ) :
    zL a P0 Z s =ᵐ[volume] fun x => (wt a ‖x‖)⁻¹ • P0 s x := by
  by_cases h : ∀ᵐ y : Space3, Z (s, y) = P0 s y
  · filter_upwards [h] with x hx
    rw [zL, ite_eq_left h, hx]
  · exact Eventually.of_forall fun x => by rw [zL, ite_eq_right h]

theorem inner_zL {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (P0 : ℝ → L2Field) (Z : L2ST) (s : ℝ) {η : Space3 → Space3}
    (hη : IsSmoothCompactVec η) :
    ∫ y, (inner ℝ (zL a P0 Z s y) (η y) : ℝ) = inner ℝ (P0 s) (twLp ha hη) := by
  rw [inner_twLp]
  refine integral_congr_ae ?_
  filter_upwards [zL_ae a P0 Z s] with x hx
  rw [hx]

theorem zL_memLp {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (P0 : ℝ → L2Field) (Z : L2ST) (s R : ℝ) :
    MemLp (zL a P0 Z s) 2 (volume.restrict (Metric.ball (0 : Space3) R)) :=
  (memLp_congr_ae (ae_restrict_of_ae (zL_ae a P0 Z s))).2 (inv_wt_ball ha (P0 s) R).1

/-! ## Test functions with a cutoff in space -/

theorem memLp_psi {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {R : ℝ} {φ : ℝ × Space3 → Space3}
    (hφ : MemLp φ 2 (tm.prod (volume.restrict (Metric.ball (0 : Space3) R)))) :
    MemLp ((Set.univ ×ˢ Metric.ball (0 : Space3) R).indicator fun p => (wt a ‖p.2‖)⁻¹ • φ p) 2 stm := by
  have hB : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R) :=
    MeasurableSet.univ.prod measurableSet_ball
  rw [memLp_indicator_iff_restrict hB.nullMeasurableSet]
  have e : stm.restrict (Set.univ ×ˢ Metric.ball (0 : Space3) R) =
      tm.prod (volume.restrict (Metric.ball (0 : Space3) R)) := by
    rw [stm, ← Measure.prod_restrict, Measure.restrict_univ]
  refine memLp_inv_wt ha (r := fun p : ℝ × Space3 => ‖p.2‖) (by fun_prop) (by rw [e]; exact hφ) (R := R) ?_
  filter_upwards [ae_restrict_mem hB] with p hp
  simpa using hp.2

theorem inner_psi {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {R : ℝ} {φ : ℝ × Space3 → Space3}
    (hφ : MemLp φ 2 (tm.prod (volume.restrict (Metric.ball (0 : Space3) R)))) (W : L2ST) :
    (inner ℝ W ((memLp_psi ha hφ).toLp _) : ℝ) =
      ∫ s, (∫ y in Metric.ball (0 : Space3) R, (inner ℝ (W (s, y)) ((wt a ‖y‖)⁻¹ • φ (s, y)) : ℝ)) ∂tm := by
  have hB : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R) :=
    MeasurableSet.univ.prod measurableSet_ball
  have hi := integrable_inner (Lp.memLp W) (memLp_psi ha hφ)
  have e : (fun p : ℝ × Space3 => (inner ℝ (W p)
      ((Set.univ ×ˢ Metric.ball (0 : Space3) R).indicator (fun p => (wt a ‖p.2‖)⁻¹ • φ p) p) : ℝ)) =
      (Set.univ ×ˢ Metric.ball (0 : Space3) R).indicator
        fun p => (inner ℝ (W p) ((wt a ‖p.2‖)⁻¹ • φ p) : ℝ) := by
    ext p
    by_cases hp : p ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, inner_zero_right]
  rw [e, integrable_indicator_iff hB] at hi
  rw [inner_toLp_right, e, integral_indicator hB, setIntegral_prod _ hi, Measure.restrict_univ]

namespace Hyp

variable {a M σs Ss : ℕ → ℝ} {σ S : ℝ} {z : ℕ → ℝ → Space3 → Space3} {g : ℕ → ℝ → Space3 → Fin 3 → Space3}
  (H : Hyp a M σs Ss σ S z g)
include H

theorem σ_nonneg : 0 ≤ σ := ge_of_tendsto' H.hσ fun j => (H.hI j).1

theorem S_le : S ≤ 1 := le_of_tendsto' H.hS fun j => (H.hI j).2.2

theorem weighted_memLp (W : L2ST) (R : ℝ) :
    MemLp (fun p : ℝ × Space3 => (wt a ‖p.2‖)⁻¹ • W p) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
  rw [← stm_restrict H.σ_nonneg H.S_le]
  refine memLp_inv_wt H.ha (r := fun p : ℝ × Space3 => ‖p.2‖) (by fun_prop) ((Lp.memLp W).restrict _) (R := R) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with p hp
  simpa using hp.2

theorem ae_Ioo {p : ℝ → Prop} (h : ∀ᵐ s ∂tm, s ∈ Set.Ioo σ S → p s) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), p s := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo H.σ_nonneg H.S_le) h,
    ae_restrict_mem measurableSet_Ioo] with s h1 h2
  exact h1 h2

theorem gL_joint (G : Fin 3 → L2ST) (R : ℝ) (i : Fin 3) :
    MemLp (fun p : ℝ × Space3 => gL a G p.1 p.2 i) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
  H.weighted_memLp (G i) R

end Hyp

namespace Lim

variable {a M σs Ss : ℕ → ℝ} {σ S : ℝ} {z : ℕ → ℝ → Space3 → Space3} {g : ℕ → ℝ → Space3 → Fin 3 → Space3}
  {H : Hyp a M σs Ss σ S z g} {P0 : ℝ → L2Field} {Z : L2ST} {G : Fin 3 → L2ST} (L : Lim H P0 Z G)
include L

theorem cont_P0 {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    Continuous fun s => (inner ℝ (P0 s) (twLp H.ha hη) : ℝ) :=
  equicont_limit (fun s => L.hP s _) (H.P_equi hη)

theorem slice_Z_test {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    ∀ᵐ s ∂tm, ∫ x, (inner ℝ (Z (s, x)) (tw a η x) : ℝ) =
      (Set.Ioo σ S).indicator (fun s => (inner ℝ (P0 s) (twLp H.ha hη) : ℝ)) s := by
  refine slice_limit L.hZ (memLp_tw H.ha hη) (K := 2 * ‖twLp H.ha hη‖) (fun j => H.slice_U j hη)
    (fun j => Eventually.of_forall fun s => abs_indicator_le (by positivity) ?_) ?_
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (H.norm_P j s) (norm_nonneg _))
  · filter_upwards [ae_ne_tm σ, ae_ne_tm S] with s h1 h2
    exact tendsto_ind H.hσ H.hS h1 h2 (f := fun j s => (inner ℝ (H.P j s) (twLp H.ha hη) : ℝ))
      (f0 := fun s => (inner ℝ (P0 s) (twLp H.ha hη) : ℝ)) (L.hP s _)

theorem slice_G_test (i : Fin 3) {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    ∀ᵐ s ∂tm, ∫ x, (inner ℝ (G i (s, x)) (tw a η x) : ℝ) = (Set.Ioo σ S).indicator
      (fun s => -(inner ℝ (P0 s) (twLp H.ha (isSmoothCompactVec_partialDerivVec hη i)) : ℝ)) s := by
  refine slice_limit (L.hG i) (memLp_tw H.ha hη)
    (K := 2 * ‖twLp H.ha (isSmoothCompactVec_partialDerivVec hη i)‖)
    (fun j => (H.slice_V j).mono fun s hs => hs i η hη)
    (fun j => Eventually.of_forall fun s => abs_indicator_le (by positivity) ?_) ?_
  · rw [abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (H.norm_P j s) (norm_nonneg _))
  · filter_upwards [ae_ne_tm σ, ae_ne_tm S] with s h1 h2
    exact tendsto_ind H.hσ H.hS h1 h2
      (f := fun j s => -(inner ℝ (H.P j s) (twLp H.ha (isSmoothCompactVec_partialDerivVec hη i)) : ℝ))
      (f0 := fun s => -(inner ℝ (P0 s) (twLp H.ha (isSmoothCompactVec_partialDerivVec hη i)) : ℝ))
      (L.hP s _).neg

/-- The space-time limit agrees with the limit curve at almost every time. -/
theorem slice_Z : ∀ᵐ s ∂tm, s ∈ Set.Ioo σ S → ∀ᵐ x : Space3, Z (s, x) = P0 s x := by
  obtain ⟨D, hD, hall⟩ := exists_countable_tests H.ha
  filter_upwards [ae_memLp_slice (Lp.memLp Z), ae_all_iff.2 fun n => L.slice_Z_test (hD n)] with s h1 h2 hs
  have key : h1.toLp _ - P0 s = 0 := by
    refine tw_total H.ha _ fun η hη => ?_
    refine (hall 0 (h1.toLp _ - P0 s) 0 (fun n => ?_) η hη).trans (inner_zero_left _)
    rw [inner_zero_left, inner_sub_left, sub_eq_zero]
    have := h2 n
    rw [Set.indicator_of_mem hs] at this
    rw [← this]
    exact inner_toLp h1 (memLp_tw H.ha (hD n))
  have hc := h1.coeFn_toLp
  rw [sub_eq_zero.1 key] at hc
  exact hc.mono fun x hx => hx.symm

/-- The weak gradient relation of the limit in weighted form. -/
theorem slice_G : ∀ᵐ s ∂tm, ∀ i, MemLp (fun x => G i (s, x)) 2 (volume : Measure Space3) ∧
    ∀ (η : Space3 → Space3) (hη : IsSmoothCompactVec η), ∫ x, (inner ℝ (G i (s, x)) (tw a η x) : ℝ) =
      (Set.Ioo σ S).indicator
        (fun s => -(inner ℝ (P0 s) (twLp H.ha (isSmoothCompactVec_partialDerivVec hη i)) : ℝ)) s := by
  obtain ⟨D, hD, hall⟩ := exists_countable_tests H.ha
  filter_upwards [ae_all_iff.2 fun i => ae_memLp_slice (Lp.memLp (G i)),
    ae_all_iff.2 fun i => ae_all_iff.2 fun n => L.slice_G_test i (hD n)] with s h1 h2 i
  refine ⟨h1 i, fun η hη => ?_⟩
  by_cases hs : s ∈ Set.Ioo σ S
  · rw [Set.indicator_of_mem hs, ← inner_neg_left, ← inner_toLp (h1 i) (memLp_tw H.ha hη)]
    refine hall i ((h1 i).toLp _) (-P0 s) (fun n => ?_) η hη
    have := h2 i n
    rw [Set.indicator_of_mem hs] at this
    rw [inner_neg_left, ← this]
    exact inner_toLp (h1 i) (memLp_tw H.ha (hD n))
  · rw [Set.indicator_of_notMem hs, ← inner_toLp (h1 i) (memLp_tw H.ha hη)]
    refine (hall i ((h1 i).toLp _) 0 (fun n => ?_) η hη).trans (inner_zero_left _)
    have := h2 i n
    rw [Set.indicator_of_notMem hs] at this
    rw [inner_zero_left, ← this]
    exact inner_toLp (h1 i) (memLp_tw H.ha (hD n))

/-- The limit gradient vanishes outside the limit interval. -/
theorem slice_G_zero : ∀ᵐ s ∂tm, s ∉ Set.Ioo σ S → ∀ i, ∀ᵐ x : Space3, G i (s, x) = 0 := by
  filter_upwards [L.slice_G] with s h hs i
  have key : (h i).1.toLp _ = 0 := by
    refine tw_total H.ha _ fun η hη => ?_
    refine (inner_toLp (h i).1 (memLp_tw H.ha hη)).trans ?_
    rw [(h i).2 η hη, Set.indicator_of_notMem hs]
  have hc := (h i).1.coeFn_toLp
  rw [key] at hc
  filter_upwards [hc, Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x h1 h2
  rw [← h1, h2]
  rfl

theorem zL_joint (R : ℝ) : MemLp (fun p : ℝ × Space3 => zL a P0 Z p.1 p.2) 2
    ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R))) := by
  refine (memLp_congr_ae ?_).2 (H.weighted_memLp Z R)
  have h := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioo σ S))
    (ν := volume.restrict (Metric.ball (0 : Space3) R))).ae (H.ae_Ioo L.slice_Z)
  filter_upwards [h] with p hp
  rw [zL, ite_eq_left hp]

theorem weakGrad_limit : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), WeakGrad (zL a P0 Z s) (gL a G s) := by
  refine H.ae_Ioo ?_
  filter_upwards [L.slice_G] with s h hs i η hη
  rw [inner_zL H.ha P0 Z s (isSmoothCompactVec_partialDerivVec hη i)]
  have := (h i).2 η hη
  rw [Set.indicator_of_mem hs] at this
  rw [← this]
  exact integral_congr_ae (Eventually.of_forall fun x => (inner_tw _ _ _).symm)

theorem pairing_limit {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    ContinuousOn (fun s : ℝ => ∫ y : Space3, (inner ℝ (zL a P0 Z s y) (η y) : ℝ)) (Set.Icc σ S) ∧
      ∀ (s_seq : ℕ → ℝ) (s : ℝ), (∀ j, s_seq j ∈ Set.Icc (σs j) (Ss j)) → Tendsto s_seq atTop (𝓝 s) →
        Tendsto (fun j => ∫ y : Space3, (inner ℝ (z j (s_seq j) y) (η y) : ℝ)) atTop
          (𝓝 (∫ y : Space3, (inner ℝ (zL a P0 Z s y) (η y) : ℝ))) := by
  simp only [inner_zL H.ha P0 Z _ hη]
  refine ⟨(L.cont_P0 hη).continuousOn, fun s_seq s hmem hs => ?_⟩
  refine (tendsto_moving (fun s => L.hP s _) (H.P_equi hη) hs).congr fun j => ?_
  rw [H.inner_P, prj_of_mem (hmem j)]

/-- Weak convergence of the gradients. -/
theorem grad_weak {R : ℝ} (i : Fin 3) {φ : ℝ × Space3 → Space3}
    (hφ : MemLp φ 2 (tm.prod (volume.restrict (Metric.ball (0 : Space3) R)))) :
    Tendsto (fun j => ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        (inner ℝ (if s ∈ Set.Ioo (σs j) (Ss j) then g j s y i else 0) (φ (s, y)) : ℝ)) atTop
      (𝓝 (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        (inner ℝ (if s ∈ Set.Ioo σ S then gL a G s y i else 0) (φ (s, y)) : ℝ))) := by
  have h := L.hG i ((memLp_psi H.ha hφ).toLp _)
  simp only [inner_psi H.ha hφ] at h
  have e0 : ∫ s, (∫ y in Metric.ball (0 : Space3) R, (inner ℝ (G i (s, y)) ((wt a ‖y‖)⁻¹ • φ (s, y)) : ℝ)) ∂tm =
      ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
        (inner ℝ (if s ∈ Set.Ioo σ S then gL a G s y i else 0) (φ (s, y)) : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [L.slice_G_zero] with s hs
    by_cases hmem : s ∈ Set.Ioo σ S
    · simp only [ite_eq_left hmem, gL, inner_smul_right, real_inner_smul_left]
    · refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hs hmem i] with y hy
      rw [hy, ite_eq_right hmem, inner_zero_left, inner_zero_left]
  rw [e0] at h
  refine h.congr fun j => integral_congr_ae ?_
  filter_upwards [H.V_ae j i] with s hs
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hs] with y hy
  rw [hy]
  by_cases hmem : s ∈ Set.Ioo (σs j) (Ss j)
  · rw [stf_of_mem _ hmem, ite_eq_left hmem,inner_smul_right, real_inner_smul_left, ← mul_assoc,
      inv_mul_cancel₀ (wt_pos H.ha _).ne', one_mul]
  · rw [stf_of_notMem _ hmem, ite_eq_right hmem,inner_zero_left, inner_zero_left]

end Lim

end NavierStokesPrevalence.AubinLions
