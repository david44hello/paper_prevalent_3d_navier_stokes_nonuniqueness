-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.AubinLions
public import NavierStokesPrevalence.Analysis.Interpolation
import NavierStokesPrevalence.Analysis.LerayHopf.Weak
import NavierStokesPrevalence.Analysis.LerayHopf.Strip
import NavierStokesPrevalence.Analysis.LerayHopf.Limits
import NavierStokesPrevalence.Analysis.LerayHopf.Velocity
import NavierStokesPrevalence.Analysis.LerayHopf.Tests
import NavierStokesPrevalence.Analysis.LerayHopf.Slices
import NavierStokesPrevalence.Analysis.LerayHopf.Strong
import NavierStokesPrevalence.Analysis.LerayHopf.WeakGrad
import NavierStokesPrevalence.Analysis.LerayHopf.Cylinder
import NavierStokesPrevalence.Analysis.LerayHopf.Passage
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Compactness of approximate solutions -/

/-- Compactness on `(0, ∞) × ℝ³` yielding positive-time distributional NS and local energy inequality before initial trace/extension. -/
theorem leray_hopf_compactness_proved : ∀ (u_seq : ℕ → ℝ → EnergySpace) (grad_seq : ℕ → ℝ → Space3 → Fin 3 → Space3) (p_seq : ℕ → ℝ → Space3 → ℝ),
      (∀ (δ T : ℝ), 0 < δ → δ < T → ∃ K0 : ℕ, (∀ k ≥ K0, ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u_seq k t) φ) (Set.Icc δ T)) ∧
          (∀ k ≥ K0, ∀ᵐ t ∂(volume.restrict (Set.Ioo δ T)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ x : Space3, inner ℝ (grad_seq k t x i) (η x) = -(∫ x : Space3, inner ℝ ((u_seq k t).1 x) (partialDerivVec i η x))) ∧
          (∃ M_T : ℝ, ∀ k ≥ K0, ∀ t ∈ Set.Icc δ T, ‖u_seq k t‖ ≤ M_T) ∧ (∃ G_T : ℝ, ∀ k ≥ K0, ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ∧
            ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)), ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ≤ G_T) ∧
          (∃ P_T : ℝ, ∀ k ≥ K0, MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3)
              ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ∧
            ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ≤ P_T) ∧
          (∀ η : Space3 → Space3, IsSmoothCompactVec η → ∀ ε_eq : ℝ, 0 < ε_eq → ∃ ρ_eq : ℝ, 0 < ρ_eq ∧
              ∀ k ≥ K0, ∀ s ∈ Set.Icc δ T, ∀ t ∈ Set.Icc δ T, |s - t| < ρ_eq →
                |(∫ x : Space3, inner ℝ ((u_seq k s).1 x) (η x)) - (∫ x : Space3, inner ℝ ((u_seq k t).1 x) (η x))| < ε_eq)) →
      (∀ T : ℝ, 0 < T → ∃ (M0 G0 P0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < T → ∃ K0 : ℕ, ∀ k ≥ K0, (∀ t ∈ Set.Icc δ T, ‖u_seq k t‖ ≤ M0) ∧ (∀ i : Fin 3,
              ∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)), ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ≤ G0) ∧
            (∫ tx in (Set.Ioo δ T ×ˢ (Set.univ : Set Space3)),
              |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ≤ P0)) →
      (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
        Filter.Tendsto (fun k =>
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, (-inner ℝ ((u_seq k t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
              - ∑ i : Fin 3, ∑ m : Fin 3, outerProd ((u_seq k t).1 x) ((u_seq k t).1 x) i m * partialDerivScalar m (fun y => η (t, y) i) x
              - p_seq k t x * divVec (fun y => η (t, y)) x))
          Filter.atTop (nhds 0)) →
      (∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) →
        (∀ t : ℝ, 0 < t → ∀ x : Space3, 0 ≤ φ (t, x)) → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ k ≥ N, ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
            (-(1 / 2 : ℝ) * ‖(u_seq k t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
              + gradNormSq (grad_seq k) t x * φ (t, x) - ((1 / 2 : ℝ) * ‖(u_seq k t).1 x‖ ^ 2 + p_seq k t x) *
                  inner ℝ ((u_seq k t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤ δ) →
      ∃ (sub : ℕ → ℕ), StrictMono sub ∧ ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          (∀ t : ℝ, 0 < t → ∀ φ : EnergySpace, Filter.Tendsto (fun k => inner ℝ (u_seq (sub k) t) φ) Filter.atTop (nhds (inner ℝ (u t) φ))) ∧
          (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)) ∧
          (∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T) ∧ (∀ T : ℝ, 0 < T → ∀ i : Fin 3,
            MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)) ∧
          IsWeakSpatialGrad u gradU ∧ (∀ T : ℝ, 0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) ∧
          SatisfiesDistributionalNS u p ∧ SatisfiesLocalEnergyInequalityPos u gradU p := by
  intro u_seq grad_seq p_seq h1 h2 h3 h4
  have h0 := LerayHopf.approxSeq_of_bounds h1 h2
  obtain ⟨s1, hs1, u, hu⟩ := LerayHopf.exists_velocity_limit h0
  obtain ⟨s2, hs2, G, hG, hGw⟩ := LerayHopf.exists_gradient_limit (h0.comp hs1)
  obtain ⟨s3, hs3, P, hP, hPw⟩ := LerayHopf.exists_pressure_limit ((h0.comp hs1).comp hs2)
  have hs : StrictMono fun k => s1 (s2 (s3 k)) := hs1.comp (hs2.comp hs3)
  have h := h0.comp hs
  have hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field,
      Tendsto (fun k => inner ℝ (u_seq (s1 (s2 (s3 k))) t).1 φ) atTop (𝓝 (inner ℝ (u t).1 φ)) := fun t ht φ =>
    (hu t ht φ).comp (hs2.comp hs3).tendsto_atTop
  have hGw' : ∀ i, ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (LerayHopf.strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (grad_seq (s1 (s2 (s3 k))) x.1 x.2 i) (φ x) ∂(LerayHopf.strip δ T)) atTop
        (𝓝 (∫ x, inner ℝ (G i x) (φ x) ∂(LerayHopf.strip δ T))) := fun i δ T hδ hT φ hφ => (hGw i δ T hδ hT φ hφ).comp hs3.tendsto_atTop
  refine ⟨_, hs, u, fun t x i => G i (t, x), fun t x => P (t, x), fun t ht φ => hlim t ht φ.1, LerayHopf.velocity_cont h hlim, fun T hT => ?_,
    fun T hT i => hG i T hT, ?_, fun T hT => hP T hT, ?_, ?_⟩
  · obtain ⟨M, -, hM⟩ := LerayHopf.velocity_bdd h hlim T hT
    exact ⟨M, fun t ht => hM t (Set.Ioo_subset_Ioc_self ht)⟩
  · exact LerayHopf.weak_grad_limit_Ioi fun δ T hδ hT => LerayHopf.weak_grad_limit h hlim hG hGw' hδ hT
  · exact LerayHopf.distributionalNS_limit h hlim hG hGw' hP hPw fun η e1 e2 e3 => (h3 η e1 e2 e3).comp hs.tendsto_atTop
  · refine LerayHopf.localEnergy_limit h hlim hG hGw' hP hPw fun φ e1 e2 e3 e4 δ hδ => ?_
    obtain ⟨N, hN⟩ := h4 φ e1 e2 e3 e4 δ hδ
    filter_upwards [eventually_ge_atTop N] with k hk using hN _ (hk.trans (hs.id_le k))

end NavierStokesPrevalence
