-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Interpolation
import NavierStokesPrevalence.Analysis.EnergyExtension.GlobalEnergy
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Energy inequalities from time zero -/

/-- The local energy inequality at positive times and the strong initial value give the global energy inequality and the local one down to `t = 0`. -/
theorem energy_extension_to_zero_proved : ∀ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ) (u_in : EnergySpace),
      (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)) → Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in) →
      (∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T) → (∀ T : ℝ, 0 < T → ∀ i : Fin 3,
        MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)) →
      IsWeakSpatialGrad u gradU → (∀ T : ℝ, 0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) →
      SatisfiesDistributionalNS u p → SatisfiesLocalEnergyInequalityPos u gradU p → SatisfiesGlobalEnergyInequality u gradU u_in ∧
      SatisfiesLocalEnergyInequality u gradU p u_in := by
  intro u gradU p u_in hw htr hb hgrad hwg hp _hns hlei_pos
  have hE : EnergyClass u gradU p :=
    energy_class_of_hypotheses u gradU p u_in hw htr hb hgrad hwg hp
  have hp_meas : ∀ T : ℝ, 0 < T →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => p tx.1 tx.2) (SpaceTimeMeasure T) :=
    fun T hT => (hp T hT).aestronglyMeasurable
  have hlei : SatisfiesLocalEnergyInequality u gradU p u_in :=
    lei_to_zero hE hp_meas htr hlei_pos
  have hstar : StarIneq (fun t : ℝ => ‖u t‖ ^ 2)
      (fun t : ℝ => ∫ x : Space3, gradNormSq gradU t x) (‖u_in‖ ^ 2) :=
    scalar_energy_ineq hE hp_meas hlei
  have heb : ∀ T : ℝ, 0 < T → ∃ K : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ^ 2 ≤ K := by
    intro T hT
    rcases hb T hT with ⟨M, hM⟩
    exact ⟨(max M 0) ^ 2, fun t ht =>
      pow_le_pow_left₀ (norm_nonneg (u t)) ((hM t ht).trans (le_max_left M 0)) 2⟩
  have hlsc : ∀ t : ℝ, 0 < t → ∀ κ : ℝ, 0 < κ → ∀ᶠ q in 𝓝 t, ‖u t‖ ^ 2 - κ < ‖u q‖ ^ 2 := by
    intro t ht κ hκ
    have hca : ContinuousAt (fun q : ℝ => 2 * inner ℝ (u q) (u t) - ‖u t‖ ^ 2) t :=
      (((hw (u t) t ht).continuousAt (Ioi_mem_nhds ht)).const_mul 2).sub continuousAt_const
    have hval : 2 * inner ℝ (u t) (u t) - ‖u t‖ ^ 2 = ‖u t‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    have hev : ∀ᶠ q in 𝓝 t, ‖u t‖ ^ 2 - κ < 2 * inner ℝ (u q) (u t) - ‖u t‖ ^ 2 := by
      refine hca.tendsto.eventually (lt_mem_nhds ?_)
      linarith
    filter_upwards [hev] with q hq
    have hsq : 0 ≤ ‖u q - u t‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    linarith
  have hgei : SatisfiesGlobalEnergyInequality u gradU u_in :=
    integrated_from_star
      (fun t => sq_nonneg ‖u t‖)
      heb
      (aestronglyMeasurable_norm_sq_Ioi hE)
      hlsc
      (fun t => integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (fun T hT => integrableOn_gradNormSq_Ioo hE hT)
      hstar
  exact ⟨hgei, hlei⟩

end NavierStokesPrevalence
