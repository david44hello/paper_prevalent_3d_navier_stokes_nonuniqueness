-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.LocalEnergy.Slab
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The energy increment of a curve in `L²` whose time derivative is a divergence -/

section Test

variable {φ : ℝ × Space3 → ℝ}

/-- `∂_k φ` in the space variable, as a function on space-time. -/
noncomputable def dx (k : Fin 3) (φ : ℝ × Space3 → ℝ) (p : ℝ × Space3) : ℝ :=
  partialDerivScalar k (fun y => φ (p.1, y)) p.2

/-- `∂_t φ` as a function on space-time. -/
noncomputable def dt (φ : ℝ × Space3 → ℝ) (p : ℝ × Space3) : ℝ := timeDerivScalar φ p.1 p.2

theorem dx_eq (hφ : ContDiff ℝ ∞ φ) (k : Fin 3) (p : ℝ × Space3) : dx k φ p = fderiv ℝ φ p (0, basis3 k) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ p) (p.1, p.2) := (hφ.differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Space3 => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ Space3) p.2 :=
    hasFDerivAt_prodMk_right p.1 p.2
  have h3 : fderiv ℝ (fun y => φ (p.1, y)) p.2 = _ := (h1.comp p.2 h2).fderiv
  rw [dx, partialDerivScalar, h3]
  simp

theorem hasDerivAt_time (hφ : ContDiff ℝ ∞ φ) (p : ℝ × Space3) :
    HasDerivAt (fun t => φ (t, p.2)) (fderiv ℝ φ p (1, 0)) p.1 := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ p) (p.1, p.2) := (hφ.differentiable (by simp) p).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : Space3)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact h1.comp_hasDerivAt p.1 h2

theorem dt_eq (hφ : ContDiff ℝ ∞ φ) (p : ℝ × Space3) : dt φ p = fderiv ℝ φ p (1, 0) :=
  (hasDerivAt_time hφ p).deriv

theorem exists_bound_fderiv_apply (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : ℝ × Space3) :
    Continuous (fun p => fderiv ℝ φ p v) ∧ ∃ C, ∀ p, |fderiv ℝ φ p v| ≤ C := by
  have h1 : Continuous (fun p => fderiv ℝ φ p v) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : HasCompactSupport (fun p => fderiv ℝ φ p v) :=
    (hφc.fderiv ℝ).comp_left (g := fun L : (ℝ × Space3) →L[ℝ] ℝ => L v) rfl
  exact ⟨h1, by simpa using h2.exists_bound_of_continuous h1⟩

theorem dx_props (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (k : Fin 3) :
    Continuous (dx k φ) ∧ ∃ C, ∀ p, |dx k φ p| ≤ C := by
  have h : dx k φ = fun p => fderiv ℝ φ p (0, basis3 k) := funext (dx_eq hφ k)
  rw [h]
  exact exists_bound_fderiv_apply hφ hφc _

theorem dt_props (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Continuous (dt φ) ∧ ∃ C, ∀ p, |dt φ p| ≤ C := by
  have h : dt φ = fun p => fderiv ℝ φ p (1, 0) := funext (dt_eq hφ)
  rw [h]
  exact exists_bound_fderiv_apply hφ hφc _

theorem isSmoothCompactScalar_slice (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    IsSmoothCompactScalar (fun y => φ (t, y)) := by
  refine ⟨hφ.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  refine HasCompactSupport.intro (hφc.isCompact.image continuous_snd) fun x hx => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨(t, x), h, rfl⟩

/-- Time difference quotients of a test are bounded. -/
theorem exists_bound_time_quotient (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ C, 0 ≤ C ∧ (∀ (h : ℝ) (p : ℝ × Space3), |h⁻¹ * (φ (p.1 + h, p.2) - φ p)| ≤ C) ∧ ∀ p, |dt φ p| ≤ C := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  obtain ⟨-, C, hC⟩ := dt_props hφ hφc
  refine ⟨max L C, le_max_of_le_left L.2, fun h p => ?_, fun p => (hC p).trans (le_max_right _ _)⟩
  refine le_trans ?_ (le_max_left _ _)
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have h1 := hL.dist_le_mul (p.1 + h, p.2) p
  have h2 : dist (p.1 + h, p.2) p = |h| := by
    rw [Prod.dist_eq]; simp
  rw [h2, Real.dist_eq] at h1
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hh), mul_comm]
  exact h1

end Test

theorem tendstoL2_of_continuousOn {u : ℝ → L2Field} {S : Set ℝ} (hu : ContinuousOn u S) {t : ℝ} (ht : t ∈ S) :
    TendstoL2 volume (𝓝[S] t) (fun r => (u r : Space3 → Space3)) (u t) :=
  ⟨fun r => Lp.memLp (u r), Lp.memLp (u t), (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hu t ht)⟩

/-- The localized energy is continuous in time. -/
theorem continuousOn_energy {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {u : ℝ → L2Field} {S : Set ℝ} (hu : ContinuousOn u S) :
    ContinuousOn (fun t => ∫ x, φ (t, x) * ‖u t x‖ ^ 2) S := by
  intro t ht
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have h1 := tendstoL2_of_continuousOn hu ht
  have h2 := h1.inner (h1.bdd_smul (c := fun r x => φ (r, x)) (c₀ := fun x => φ (t, x)) (C := M)
    (fun r => (hφ.continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable)
    (hφ.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable (fun r x => hM (r, x)) (fun x => hM (t, x))
    (Eventually.of_forall fun x _ =>
      ((hφ.continuous.comp (Continuous.prodMk_left x)).tendsto t).mono_left nhdsWithin_le_nhds))
  have e : ∀ r x, inner ℝ (u r x) (φ (r, x) • u r x) = φ (r, x) * ‖u r x‖ ^ 2 := fun r x => by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp_rw [e] at h2
  exact h2

/-- The energy increment between two times at which the equation can be tested with the solution itself. -/
theorem energy_step {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {t t' : ℝ}
    {N : Fin 3 → ℝ × Space3 → Space3} (hN : ∀ k, MemLp (N k) 2 (slab t t')) {U U' : Space3 → Space3}
    (hU : MemLp U 2 volume) (hU' : MemLp U' 2 volume) {G G' : Fin 3 → Space3 → Space3}
    (hG : ∀ k, MemLp (G k) 2 volume) (hG' : ∀ k, MemLp (G' k) 2 volume)
    (h : ∫ x, inner ℝ (U' x - U x) (φ (t, x) • U x) =
      -∑ k, ∫ q in Set.Ioo t t', ∫ x, inner ℝ (N k (q, x)) (dx k φ (t, x) • U x + φ (t, x) • G k x))
    (h' : ∫ x, inner ℝ (U' x - U x) (φ (t, x) • U' x) =
      -∑ k, ∫ q in Set.Ioo t t', ∫ x, inner ℝ (N k (q, x)) (dx k φ (t, x) • U' x + φ (t, x) • G' k x)) :
    (∫ x, φ (t', x) * ‖U' x‖ ^ 2) - ∫ x, φ (t, x) * ‖U x‖ ^ 2 =
      (∫ x, inner ℝ ((φ (t', x) - φ (t, x)) • U' x) (U' x)) -
        ∑ k, ∫ q in Set.Ioo t t', ∫ x, inner ℝ (N k (q, x))
          (dx k φ (t, x) • (U x + U' x) + φ (t, x) • (G k x + G' k x)) := by
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hc : ∀ r, AEStronglyMeasurable (fun x => φ (r, x)) (volume : Measure Space3) := fun r =>
    (hφ.continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable
  have hdc : ∀ k, AEStronglyMeasurable (fun x => dx k φ (t, x)) (volume : Measure Space3) := fun k =>
    ((dx_props hφ hφc k).1.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  have m : ∀ r {V : Space3 → Space3}, MemLp V 2 volume → MemLp (fun x => φ (r, x) • V x) 2 volume :=
    fun r V hV => memLp_bdd_smul hV (hc r) fun x => hM (r, x)
  have md : ∀ k {V : Space3 → Space3}, MemLp V 2 volume → MemLp (fun x => dx k φ (t, x) • V x) 2 volume := by
    intro k V hV
    obtain ⟨-, C, hC⟩ := dx_props hφ hφc k
    exact memLp_bdd_smul hV (hdc k) fun x => hC (t, x)
  have hz : ∀ k, MemLp (fun x => dx k φ (t, x) • U x + φ (t, x) • G k x) 2 volume := fun k =>
    (md k hU).add (m t (hG k))
  have hz' : ∀ k, MemLp (fun x => dx k φ (t, x) • U' x + φ (t, x) • G' k x) 2 volume := fun k =>
    (md k hU').add (m t (hG' k))
  have hsum : ∑ k, ∫ q in Set.Ioo t t', ∫ x, inner ℝ (N k (q, x))
        (dx k φ (t, x) • (U x + U' x) + φ (t, x) • (G k x + G' k x)) =
      (∑ k, ∫ q in Set.Ioo t t', ∫ x, inner ℝ (N k (q, x)) (dx k φ (t, x) • U x + φ (t, x) • G k x)) +
      ∑ k, ∫ q in Set.Ioo t t', ∫ x, inner ℝ (N k (q, x)) (dx k φ (t, x) • U' x + φ (t, x) • G' k x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [slab_pair (hN k) (hz k), slab_pair (hN k) (hz' k),
      ← integral_add (integrable_inner_L2 (hN k) (memLp_comp_snd (hz k)))
        (integrable_inner_L2 (hN k) (memLp_comp_snd (hz' k)))]
    have hz'' : MemLp (fun x => dx k φ (t, x) • (U x + U' x) + φ (t, x) • (G k x + G' k x)) 2 volume :=
      (md k (hU.add hU')).add (m t ((hG k).add (hG' k)))
    rw [slab_pair (hN k) hz'']
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [← inner_add_right]
    congr 1
    simp only [smul_add]
    abel
  rw [hsum, sub_add_eq_sub_sub, ← sub_eq_zero]
  have e1 : ∀ r {V : Space3 → Space3}, MemLp V 2 volume → Integrable (fun x => φ (r, x) * ‖V x‖ ^ 2) volume := by
    intro r V hV
    refine (integrable_inner_L2 (m r hV) hV).congr (Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have i1 : Integrable (fun x => inner ℝ (U' x - U x) (φ (t, x) • U x)) volume := integrable_inner_L2 (hU'.sub hU) (m t hU)
  have i2 : Integrable (fun x => inner ℝ (U' x - U x) (φ (t, x) • U' x)) volume := integrable_inner_L2 (hU'.sub hU) (m t hU')
  have i3 : Integrable (fun x => inner ℝ ((φ (t', x) - φ (t, x)) • U' x) (U' x)) volume := by
    refine ((e1 t' hU').sub (e1 t hU')).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_mul]
  have hkey : (∫ x, φ (t', x) * ‖U' x‖ ^ 2) - ∫ x, φ (t, x) * ‖U x‖ ^ 2 =
      (∫ x, inner ℝ ((φ (t', x) - φ (t, x)) • U' x) (U' x)) +
        (∫ x, inner ℝ (U' x - U x) (φ (t, x) • U x)) + ∫ x, inner ℝ (U' x - U x) (φ (t, x) • U' x) := by
    have i4 : Integrable (fun x => inner ℝ ((φ (t', x) - φ (t, x)) • U' x) (U' x) +
        inner ℝ (U' x - U x) (φ (t, x) • U x)) volume := i3.add i1
    rw [← integral_sub (e1 t' hU') (e1 t hU), ← integral_add i3 i1, ← integral_add i4 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (U x) (U' x)]
    ring
  rw [hkey, h, h']
  ring

end NavierStokesPrevalence.LocalEnergy
