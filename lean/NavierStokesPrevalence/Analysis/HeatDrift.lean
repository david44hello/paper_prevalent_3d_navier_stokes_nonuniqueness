-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.HeatDrift.Weak
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The free semigroup and the drift kernel -/

/-- Decomposition `(T_0, K)` for smooth decaying `U` obeying decay, compactness, compatibility, and physical-time linearized equation laws. -/
theorem heat_drift_kernel_proved : ∀ (U : Space3 → Space3), ContDiff ℝ ∞ U → (∃ C_U : ℝ, 0 < C_U ∧ ∀ y : Space3, ‖U y‖ ≤ C_U / (1 + ‖y‖)) →
      ∃ (T0 : ℝ → EnergySpace →L[ℝ] EnergySpace) (K : ℝ → EnergySpace →L[ℝ] EnergySpace) (C_K : ℝ), 0 < C_K ∧
        T0 0 = ContinuousLinearMap.id ℝ EnergySpace ∧ (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T0 (τ₁ + τ₂) = (T0 τ₁).comp (T0 τ₂)) ∧
        (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0)) ∧ (∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4)) ∧
        (∀ h : ℝ, 0 < h → IsCompactOperator (K h)) ∧ ContinuousOn K (Set.Ioi 0) ∧ (∀ s t : ℝ, 0 ≤ s → 0 < t → K (s + t) = (T0 s).comp (K t)) ∧
        (∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2)) ∧ (∀ (T : ℝ → EnergySpace →L[ℝ] EnergySpace),
          (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) → (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
            T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u)) →
          ∀ (u : EnergySpace) (S : ℝ), 1 < S → SatisfiesForcedHeatEq 1 S (fun s y i k =>
                outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) i k +
                outerProd ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
              (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x))) := by
  rintro U hU ⟨C, hC, hUC⟩
  exact ⟨HeatDrift.freeT, HeatDrift.driftK U, 108 * C, by positivity, HeatDrift.freeT_zero,
    fun _ _ => HeatDrift.freeT_add, HeatDrift.continuousOn_freeT, fun _ => HeatDrift.norm_freeT_le,
    fun _ => HeatDrift.isCompactOperator_driftK hU hC hUC, HeatDrift.continuousOn_driftK hU hC hUC,
    fun _ _ => HeatDrift.driftK_add U, fun _ => HeatDrift.norm_driftK_le hU hC hUC,
    fun _ hT hV => HeatDrift.satisfiesForcedHeatEq_volterra hU hC hUC hT hV⟩

end NavierStokesPrevalence
