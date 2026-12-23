-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions.Strong
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Local compactness on moving intervals -/

/-- Local Aubin--Lions / Rellich--Kondrachov compactness on varying intervals `[σ_j, S_j] ⊆ [0, 1]`.
In this statement every spatial test field `η`, in the hypotheses and in the conclusion, ranges over all smooth compactly supported vector
fields (`IsSmoothCompactVec`). Its divergence is unrestricted, unlike in the smaller class `IsSmoothCompactSolenoidal`. The last hypothesis
includes equicontinuity in time of the pairings with `η`. The step `ρ_eq` may depend on `η` and `ε_eq` but not on `j`, so one `ρ_eq` serves
every `z_j` on its own interval `[σ_j, S_j]`. -/
theorem local_aubin_lions_compactness_proved : ∀ (σ_seq S_seq : ℕ → ℝ) (σ S : ℝ) (z_seq : ℕ → ℝ → Space3 → Space3) (g_seq : ℕ → ℝ → Space3 → Fin 3 → Space3),
      (∀ j, 0 ≤ σ_seq j ∧ σ_seq j ≤ S_seq j ∧ S_seq j ≤ 1) → Filter.Tendsto σ_seq Filter.atTop (nhds σ) → Filter.Tendsto S_seq Filter.atTop (nhds S) →
      (∀ j R, 0 < R → AEStronglyMeasurable (fun tx : ℝ × Space3 => z_seq j tx.1 tx.2)
          ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
        (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g_seq j tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo (σ_seq j) (S_seq j))).prod (volume.restrict (Metric.ball (0 : Space3) R))))) →
      (∀ j, ∀ᵐ s ∂(volume.restrict (Set.Ioo (σ_seq j) (S_seq j))), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ y : Space3, inner ℝ (g_seq j s y i) (η y) = -(∫ y : Space3, inner ℝ (z_seq j s y) (partialDerivVec i η y))) →
      (∀ R : ℝ, 0 < R → ∃ M_R : ℝ, ∀ j, (∀ s ∈ Set.Icc (σ_seq j) (S_seq j), MemLp (z_seq j s) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧
          ∫ y in Metric.ball (0 : Space3) R, ‖z_seq j s y‖ ^ 2 ≤ M_R) ∧
        ∫ s in Set.Ioo (σ_seq j) (S_seq j), ∫ y in Metric.ball (0 : Space3) R, gradNormSq (g_seq j) s y ≤ M_R) →
      (∀ η : Space3 → Space3, IsSmoothCompactVec η → (∀ j, ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z_seq j s y) (η y))
          (Set.Icc (σ_seq j) (S_seq j))) ∧
        ∀ ε_eq : ℝ, 0 < ε_eq → ∃ ρ_eq : ℝ, 0 < ρ_eq ∧ ∀ j, ∀ s ∈ Set.Icc (σ_seq j) (S_seq j), ∀ t ∈ Set.Icc (σ_seq j) (S_seq j),
            |s - t| < ρ_eq →
              |(∫ y : Space3, inner ℝ (z_seq j s y) (η y)) - (∫ y : Space3, inner ℝ (z_seq j t y) (η y))| < ε_eq) →
      ∃ (sub : ℕ → ℕ), StrictMono sub ∧ ∃ (z : ℝ → Space3 → Space3) (gradZ : ℝ → Space3 → Fin 3 → Space3), (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
            MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) ∧
          (∀ R : ℝ, 0 < R → MemLp (fun tx : ℝ × Space3 => z tx.1 tx.2) 2
              ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) ∧
          (∀ R : ℝ, 0 < R → ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
              ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) ∧
          (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
                -(∫ y : Space3, inner ℝ (z s y) (partialDerivVec i η y))) ∧
          (∀ η : Space3 → Space3, IsSmoothCompactVec η → ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
            ∀ (s_seq : ℕ → ℝ) (s : ℝ), (∀ j, s_seq j ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j))) → Filter.Tendsto s_seq Filter.atTop (nhds s) →
              Filter.Tendsto (fun j => ∫ y : Space3, inner ℝ (z_seq (sub j) (s_seq j) y) (η y))
                Filter.atTop (nhds (∫ y : Space3, inner ℝ (z s y) (η y)))) ∧
          (∀ R : ℝ, 0 < R → Filter.Tendsto (fun j =>
              ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
                ‖(if s ∈ Set.Icc (σ_seq (sub j)) (S_seq (sub j)) then z_seq (sub j) s y else 0) - (if s ∈ Set.Icc σ S then z s y else 0)‖ ^ 2)
              Filter.atTop (nhds 0)) ∧
          (∀ (R : ℝ), 0 < R → ∀ (i : Fin 3) (φ : ℝ × Space3 → Space3), MemLp φ 2 ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
              (volume.restrict (Metric.ball (0 : Space3) R))) →
            Filter.Tendsto (fun j =>
              ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R, inner ℝ
                  (if s ∈ Set.Ioo (σ_seq (sub j)) (S_seq (sub j)) then g_seq (sub j) s y i else 0) (φ (s, y)))
              Filter.atTop (nhds (∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
                inner ℝ (if s ∈ Set.Ioo σ S then gradZ s y i else 0) (φ (s, y))))) := by
  intro σ_seq S_seq σ S z_seq g_seq hI hσ hS hmeas hweak hbound hequi
  choose M hM using hbound
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  obtain ⟨a, ha, haM⟩ := AubinLions.exists_weight fun n => M ((n : ℝ) + 1) (hpos n)
  have H : AubinLions.Hyp a (fun n => M ((n : ℝ) + 1) (hpos n)) σ_seq S_seq σ S z_seq g_seq :=
    { ha := ha
      haM := haM
      hI := hI
      hσ := hσ
      hS := hS
      hz := fun j n => (hmeas j _ (hpos n)).1
      hg := fun j n i => (hmeas j _ (hpos n)).2 i
      hw := hweak
      hb := fun j s hs n => (hM _ (hpos n) j).1 s hs
      hgb := fun j n => (hM _ (hpos n) j).2
      heq := fun η hη => (hequi η hη).2 }
  obtain ⟨sub, hsub, P0, Z, G, L⟩ := AubinLions.exists_lim H
  have H' := H.comp hsub
  exact ⟨sub, hsub, AubinLions.zL a P0 Z, AubinLions.gL a G, fun s _ R _ => AubinLions.zL_memLp ha P0 Z s R,
    fun R _ => L.zL_joint R, fun R _ i => H'.gL_joint G R i, L.weakGrad_limit, fun η hη => L.pairing_limit hη,
    fun R hR => L.strong hR, fun R _ i φ hφ => L.grad_weak i hφ⟩

end NavierStokesPrevalence
