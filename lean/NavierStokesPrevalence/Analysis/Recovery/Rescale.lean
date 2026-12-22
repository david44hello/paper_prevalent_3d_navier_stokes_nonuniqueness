-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Recovery.Linear
public import NavierStokesPrevalence.Analysis.Recovery.Scaling
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Recovery

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Parabolic scaling of the forced heat equation -/

lemma setIntegral_Ioo_comp_mul {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ s in Set.Ioo a b, f (r * s) = r⁻¹ * ∫ s in Set.Ioo (r * a) (r * b), f s := by
  have hab' : r * a ≤ r * b := mul_le_mul_of_nonneg_left hab hr.le
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab', intervalIntegral.integral_comp_mul_left f hr.ne', smul_eq_mul]

lemma hasCompactSupport_paraScale {η : ℝ × Space3 → Space3} (hs : HasCompactSupport η) {r c : ℝ} (hr : r ≠ 0)
    (hc : c ≠ 0) : HasCompactSupport fun q => η (paraScale r c q) := by
  refine HasCompactSupport.intro (hs.isCompact.image (paraScale r⁻¹ c⁻¹).continuous) fun q hq => ?_
  refine image_eq_zero_of_notMem_tsupport fun h => hq ⟨_, h, ?_⟩
  simp [paraScale_apply, smul_smul, hr, hc]

lemma divVec_paraScale {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (r c s : ℝ) (y : Space3) :
    divVec (fun x => η (paraScale r c (s, x))) y = c * divVec (fun x => η (r * s, x)) (c • y) := by
  unfold divVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := contDiff_comp_apply hη i
  rw [partialDerivScalar_slice (f := fun q => η (paraScale r c q) i) (contDiff_paraScale hi r c),
    jointDeriv_paraScale hi, partialDerivScalar_slice hi, paraScale_mk]

lemma heatIntegrand_paraScale (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (z : ℝ → Space3 → Space3)
    {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) {r c : ℝ} (hc : 0 < c) (hrc : c * c = r) (s : ℝ) (y : Space3) :
    heatIntegrand G z (fun q => η (paraScale r c q)) (s, y) = r * c *
      heatIntegrand (fun s y i k => r⁻¹ * G (r⁻¹ * s) (c⁻¹ • y) i k) (fun s y => c⁻¹ • z (r⁻¹ * s) (c⁻¹ • y)) η
        (r * s, c • y) := by
  have hr : r ≠ 0 := by rw [← hrc]; positivity
  have hs : r⁻¹ * (r * s) = s := inv_mul_cancel_left₀ hr s
  have hy : c⁻¹ • c • y = y := inv_smul_smul₀ hc.ne' y
  simp only [heatIntegrand, heatAdj_paraScale hη hrc, jointDeriv_paraScale (contDiff_comp_apply hη _), paraScale_mk,
    hs, hy, real_inner_smul_right, real_inner_smul_left, mul_sub, Finset.mul_sum]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    field_simp

/-- Parabolic scaling of solutions. -/
lemma _root_.NavierStokesPrevalence.SatisfiesForcedHeatEq.paraRescale {a b r c : ℝ} (hab : a ≤ b) (hc : 0 < c) (hrc : c * c = r)
    {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {z : ℝ → Space3 → Space3} (h : SatisfiesForcedHeatEq a b G z)
    (hz : ∀ s ∈ Set.Icc a b, MemLp (z s) 2 (volume : Measure Space3)) :
    SatisfiesForcedHeatEq (r * a) (r * b) (fun s y i k => r⁻¹ * G (r⁻¹ * s) (c⁻¹ • y) i k)
      (fun s y => c⁻¹ • z (r⁻¹ * s) (c⁻¹ • y)) := by
  have hr : 0 < r := by rw [← hrc]; positivity
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have hIcc : ∀ s ∈ Set.Icc (r * a) (r * b), r⁻¹ * s ∈ Set.Icc a b := by
    intro s hs
    constructor
    · rw [← inv_mul_cancel_left₀ hr.ne' a]; exact mul_le_mul_of_nonneg_left hs.1 (inv_pos.2 hr).le
    · rw [← inv_mul_cancel_left₀ hr.ne' b]; exact mul_le_mul_of_nonneg_left hs.2 (inv_pos.2 hr).le
  refine .ofWeakJoint ?_ ?_ ?_
  · intro s hs R _
    exact ((memLp_dilate (hz _ (hIcc s hs)) hci).const_smul c⁻¹).restrict _
  · intro s hs φ hφ
    exact integral_inner_gradScalar_dilate (h.2.1 _ (hIcc s hs)) hci hφ
  · intro η hη hs hsub hdiv
    have hsub' : tsupport (fun q => η (paraScale r c q)) ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) := by
      intro q hq
      have h1 : paraScale r c q ∈ tsupport η :=
        tsupport_comp_subset_preimage η (paraScale r c).continuous hq
      have h2 : r * q.1 ∈ Set.Ioo (r * a) (r * b) := (hsub h1).1
      exact ⟨⟨lt_of_mul_lt_mul_left h2.1 hr.le, lt_of_mul_lt_mul_left h2.2 hr.le⟩, trivial⟩
    have key := h.weakJoint (contDiff_paraScale hη r c) (hasCompactSupport_paraScale hs hr.ne' hc.ne') hsub'
      (fun s y => by rw [divVec_paraScale hη, hdiv, mul_zero])
    simp_rw [heatIntegrand_paraScale G z hη hc hrc] at key
    set H := heatIntegrand (fun s y i k => r⁻¹ * G (r⁻¹ * s) (c⁻¹ • y) i k)
      (fun s y => c⁻¹ • z (r⁻¹ * s) (c⁻¹ • y)) η with hH
    have hin : ∀ s : ℝ, ∫ y : Space3, r * c * H (r * s, c • y) =
        (fun q => r * c * (c ^ 3)⁻¹ * ∫ y : Space3, H (q, y)) (r * s) := by
      intro s
      rw [integral_const_mul, integral_dilate (fun y => H (r * s, y)) hc, smul_eq_mul]
      exact (mul_assoc _ _ _).symm
    simp_rw [hin] at key
    rw [setIntegral_Ioo_comp_mul hab hr (fun q => r * c * (c ^ 3)⁻¹ * ∫ y : Space3, H (q, y)), integral_const_mul] at key
    have hne : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
    have hne' : r * c * (c ^ 3)⁻¹ ≠ 0 := by positivity
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)).resolve_left hne'

end NavierStokesPrevalence.Recovery
