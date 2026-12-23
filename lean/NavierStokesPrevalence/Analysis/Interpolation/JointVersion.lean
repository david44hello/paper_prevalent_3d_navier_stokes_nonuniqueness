-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Interpolation.Averages
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Interp

open scoped BigOperators ContDiff ENNReal Convolution
open MeasureTheory Filter Topology

/-! # Jointly measurable versions of weakly continuous curves

For a weakly continuous curve `u` in `H` the averages `avg n (u t) x` are continuous in `t` and in `x` separately, hence
jointly measurable. For every `t` they converge to `u t` almost everywhere, so their pointwise limit is a jointly
measurable version of `u` that agrees with `u t` for every `t`. -/

/-- The gradient of a test function as an element of `L²`. -/
noncomputable def gradLp (φ : {φ : Space3 → ℝ // IsSmoothCompactScalar φ}) : L2Field :=
  ((continuous_gradScalar_of_smooth φ.2.1).memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure Space3))
    (hasCompactSupport_gradScalar φ.2)).toLp (gradScalar φ.1)

lemma inner_gradLp (φ : {φ : Space3 → ℝ // IsSmoothCompactScalar φ}) (u : L2Field) :
    inner ℝ u (gradLp φ) = ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp ((continuous_gradScalar_of_smooth φ.2.1).memLp_of_hasCompactSupport (p := 2)
    (μ := (volume : Measure Space3)) (hasCompactSupport_gradScalar φ.2))] with x hx
  exact congrArg (inner ℝ (u x)) hx

lemma isClosed_solenoidal : IsClosed (SolenoidalSubmodule : Set L2Field) := by
  have h : (SolenoidalSubmodule : Set L2Field) = ⋂ φ : {φ : Space3 → ℝ // IsSmoothCompactScalar φ},
      {u : L2Field | inner ℝ u (gradLp φ) = 0} := by
    ext u
    rw [Set.mem_iInter]
    constructor
    · intro hu φ
      exact (inner_gradLp φ u).trans (hu φ.1 φ.2)
    · intro hu φ hφ
      exact (inner_gradLp ⟨φ, hφ⟩ u).symm.trans (hu ⟨φ, hφ⟩)
  rw [h]
  exact isClosed_iInter fun φ => isClosed_eq (continuous_id.inner continuous_const) continuous_const

lemma completeSpace_energy : CompleteSpace EnergySpace := isClosed_solenoidal.completeSpace_coe

/-- Weak continuity in `H` gives continuity of the pairings with every square-integrable field. -/
lemma continuous_inner_L2 {u : ℝ → EnergySpace} (hu : ∀ φ : EnergySpace, Continuous fun t : ℝ => inner ℝ (u t) φ)
    (ψ : L2Field) : Continuous fun t : ℝ => inner ℝ ((u t).1 : L2Field) ψ := by
  have : CompleteSpace EnergySpace := completeSpace_energy
  have : SolenoidalSubmodule.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  refine (hu (SolenoidalSubmodule.orthogonalProjectionOnto ψ)).congr fun t => ?_
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u t) ψ

lemma continuous_avg_time {u : ℝ → EnergySpace} (hu : ∀ φ : EnergySpace, Continuous fun t : ℝ => inner ℝ (u t) φ)
    (n : ℕ) (x : Space3) : Continuous fun t : ℝ => avg n ((u t).1 : Space3 → Space3) x := by
  have hcoord : ∀ v : Space3, Continuous fun t : ℝ => inner ℝ v (avg n ((u t).1 : Space3 → Space3) x) := by
    intro v
    have hη := isSmoothCompactVec_ker_smul n x v
    have hmem : MemLp (fun y => ker n (x - y) • v) 2 (volume : Measure Space3) :=
      hη.1.continuous.memLp_of_hasCompactSupport hη.2
    refine (continuous_inner_L2 hu (hmem.toLp _)).congr fun t => ?_
    have hc : Continuous fun y => ker n (x - y) := (ker_continuous n).comp (continuous_const.sub continuous_id)
    have hs : HasCompactSupport fun y => ker n (x - y) := (ker_hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x)
    have hint : Integrable fun y => ker n (x - y) • ((u t).1 : Space3 → Space3) y :=
      (locallyIntegrable_of_memLp_two (Lp.memLp (u t).1)).integrable_smul_left_of_hasCompactSupport hc hs
    rw [avg_eq_swap, ← integral_inner hint, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with y hy
    rw [hy, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  have hpi : Continuous fun t : ℝ => (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i =>
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (avg n ((u t).1 : Space3 → Space3) x) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => hcoord _)
  refine hpi.congr fun t => ?_
  ext i
  simp [EuclideanSpace.inner_single_left]

lemma stronglyMeasurable_avg {u : ℝ → EnergySpace} (hu : ∀ φ : EnergySpace, Continuous fun t : ℝ => inner ℝ (u t) φ)
    (n : ℕ) : StronglyMeasurable fun tx : ℝ × Space3 => avg n ((u tx.1).1 : Space3 → Space3) tx.2 :=
  stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t x => avg n ((u t).1 : Space3 → Space3) x)
    (continuous_avg_time hu n) fun t => (avg_contDiff n (Lp.memLp (u t).1)).continuous.stronglyMeasurable

/-- A weakly continuous curve defined for all times has a jointly measurable version. -/
lemma exists_joint_version_of_continuous {u : ℝ → EnergySpace}
    (hu : ∀ φ : EnergySpace, Continuous fun t : ℝ => inner ℝ (u t) φ) :
    ∃ v : ℝ → Space3 → Space3, StronglyMeasurable (fun tx : ℝ × Space3 => v tx.1 tx.2) ∧
      ∀ t, v t =ᵐ[volume] ((u t).1 : Space3 → Space3) := by
  refine ⟨fun t x => limUnder atTop fun n => avg n ((u t).1 : Space3 → Space3) x,
    StronglyMeasurable.limUnder fun n => stronglyMeasurable_avg hu n, fun t => ?_⟩
  filter_upwards [avg_tendsto_ae (Lp.memLp (u t).1)] with x hx
  exact hx.limUnder_eq

end NavierStokesPrevalence.Interp
