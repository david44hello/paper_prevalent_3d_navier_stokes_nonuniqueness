-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import NavierStokesPrevalence.Defs.NavierStokes
public import NavierStokesPrevalence.Defs.CitedCIJP
public import NavierStokesPrevalence.Defs.TextbookInputs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! ## Non-Degenerate Consistency & Non-Vacuity Witnesses -/

/-- Witness 1: `IsSmoothCompactScalar` (`ContDiff ℝ ∞` + `HasCompactSupport`) is non-empty
and contains a strictly positive bump function `φ` with `φ 0 = 1`. -/
theorem nonvac_smooth_compact_scalar :
    ∃ φ : Space3 → ℝ, IsSmoothCompactScalar φ ∧ φ 0 = 1 ∧ ∀ x, 0 ≤ φ x := by
  let b : ContDiffBump (0 : Space3) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, ?_, b.nonneg'⟩
  exact b.one_of_mem_closedBall (by simp [b])

/-- Witness 2: `SmoothRadialCutoff` is non-vacuous and explicitly constructible in Mathlib
from `ContDiffBump` (`θ(x) = 1 - b(x)` with `rIn = 1/2`, `rOut = 1`). -/
noncomputable def nonvac_smooth_radial_cutoff : SmoothRadialCutoff := by
  let b : ContDiffBump (0 : Space3) :=
    { rIn := 1 / 2
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine
    { theta := fun x => 1 - b x
      smooth := contDiff_const.sub b.contDiff
      zero_inner := fun x hx => by
        have h1 : b x = 1 := b.one_of_mem_closedBall (by simpa [b, Metric.mem_closedBall, dist_zero_right] using hx)
        linarith
      one_outer := fun x hx => by
        have h0 : b x = 0 := b.zero_of_le_dist (by simpa [b, dist_zero_right] using hx)
        linarith }

/-- Witness 3: The parameter constraints of Sections 2, 3, and 7 are simultaneously satisfied
by explicit rational values (`λ = 23/100`, `a = 49/200`, `d = 99/100`, `α = 3/199 > 0`). -/
theorem nonvac_parameters :
    ∃ lam a : ℝ,
      (23 / 100 : ℝ) ≤ lam ∧ lam ≤ (24 / 100 : ℝ) ∧
      lam < a ∧ a < (1 : ℝ) / 4 ∧
      0 < 2 * lam - (1 : ℝ) / 4 ∧
      let d := (1 : ℝ) / 2 + 2 * a
      (1 : ℝ) / 2 < d ∧ d < 1 ∧ 0 < 1 - 4 * a ∧ (1 : ℝ) / 2 < (3 : ℝ) / 2 - d ∧
      2 * d - 3 < -1 ∧ 0 < (a - lam) / (a + (3 : ℝ) / 4) := by
  refine ⟨23 / 100, 49 / 200, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Witness 4: `CenteredBound g x` is non-vacuous (satisfied by `g = 0` at every `x ∈ ℝ³`). -/
theorem nonvac_centered_bound_zero (x : Space3) : CenteredBound (0 : EnergySpace) x := by
  refine ⟨0, fun r hr _ => ?_⟩
  have h0 : (fun y : Space3 => ‖((0 : EnergySpace).1 : Space3 → Space3) y‖ ^ 2) =ᵐ[volume]
      (fun _ : Space3 => (0 : ℝ)) := by
    filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with y hy
    change ‖((0 : L2Field) : Space3 → Space3) y‖ ^ 2 = 0
    rw [hy, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
  have h0r :
      (fun y : Space3 => ‖((0 : EnergySpace).1 : Space3 → Space3) y‖ ^ 2) =ᵐ[volume.restrict (Metric.ball x r)]
        (fun _ : Space3 => (0 : ℝ)) := ae_restrict_of_ae h0
  rw [integral_congr_ae h0r, integral_zero, mul_zero]

/-- Witness 5: `IsGlobalSuitableLerayHopfSolution` is non-vacuous: the zero velocity and pressure
form a global suitable Leray--Hopf solution from `u_in = 0` (including space-time `MemLp 2`
gradient and `MemLp (5/3)` pressure). -/
theorem nonvac_zero_leray_hopf_solution :
    IsGlobalSuitableLerayHopfSolution
      (fun _ => (0 : EnergySpace))
      (fun _ _ _ => (0 : Space3))
      (fun _ _ => (0 : ℝ))
      (0 : EnergySpace) := by
  have hzero_ae :
      ((0 : EnergySpace).1 : Space3 → Space3) =ᵐ[volume] (fun _ : Space3 => (0 : Space3)) := by
    filter_upwards [Lp.coeFn_zero Space3 2 (volume : Measure Space3)] with x hx
    exact hx
  refine
    { weakContinuous := fun _ => by
        simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0))
      strongInitialTrace := tendsto_const_nhds
      locallyBoundedEnergy := fun _ _ => ⟨0, fun _ _ => by simp⟩
      gradMemLp2 := fun T _ _ => MemLp.zero
      weakGrad := by
        filter_upwards with t
        intro i η _
        have h1 : (fun x : Space3 => inner ℝ ((0 : EnergySpace).1 x) (partialDerivVec i η x)) =ᵐ[volume]
            (fun _ : Space3 => (0 : ℝ)) := by
          filter_upwards [hzero_ae] with x hx
          rw [hx, inner_zero_left]
        rw [integral_congr_ae h1, integral_zero]
        simp
      pressureMemLp53 := fun T _ => MemLp.zero
      distributionalNS := fun η _ _ _ => by
        have hinner : ∀ t : ℝ,
            (fun x : Space3 =>
              -inner ℝ (((0 : EnergySpace).1 : Space3 → Space3) x)
                  (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
                - ∑ i : Fin 3, ∑ k : Fin 3,
                    outerProd (((0 : EnergySpace).1 : Space3 → Space3) x)
                      (((0 : EnergySpace).1 : Space3 → Space3) x) i k *
                      partialDerivScalar k (fun y => η (t, y) i) x
                - (0 : ℝ) * divVec (fun y => η (t, y)) x) =ᵐ[volume]
              (fun _ : Space3 => (0 : ℝ)) := by
          intro t
          filter_upwards [hzero_ae] with x _
          simp [outerProd]
        simp_rw [fun t => integral_congr_ae (hinner t), integral_zero]
      globalEnergy := by
        refine ⟨fun t _ => ?_, ?_⟩
        · simp [gradNormSq]
        · filter_upwards with s
          intro t _
          simp [gradNormSq]
      localEnergy := fun φ _ _ _ => by
        have hinner : ∀ t : ℝ,
            (fun x : Space3 =>
              -(1 / 2 : ℝ) * ‖((0 : EnergySpace).1 : Space3 → Space3) x‖ ^ 2 *
                  (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
                + gradNormSq (fun _ _ _ => (0 : Space3)) t x * φ (t, x)
                - ((1 / 2 : ℝ) * ‖((0 : EnergySpace).1 : Space3 → Space3) x‖ ^ 2 + 0) *
                    inner ℝ (((0 : EnergySpace).1 : Space3 → Space3) x)
                      (gradScalar (fun y => φ (t, y)) x)) =ᵐ[volume]
              (fun _ : Space3 => (0 : ℝ)) := by
          intro t
          filter_upwards [hzero_ae] with x _
          simp [gradNormSq]
        have h0 : (fun x : Space3 => ‖((0 : EnergySpace).1 : Space3 → Space3) x‖ ^ 2 * φ (0, x)) =ᵐ[volume]
            (fun _ : Space3 => (0 : ℝ)) := by
          filter_upwards [hzero_ae] with x _
          simp
        simp_rw [fun t => integral_congr_ae (hinner t), integral_zero]
        rw [integral_congr_ae h0, integral_zero, mul_zero] }

/-- Witness 6: `IsHaarNull` is non-trivial: `∅` is Haar null, while `Set.univ` is NOT Haar null. -/
theorem nonvac_haar_null_nontrivial :
    IsHaarNull (∅ : Set EnergySpace) ∧ ¬ IsHaarNull (Set.univ : Set EnergySpace) := by
  constructor
  · refine ⟨∅, Set.Subset.rfl, MeasurableSet.empty, Measure.dirac 0, ?_, ?_⟩
    · refine ⟨inferInstance, {0}, isCompact_singleton, ?_⟩
      simp
    · intro h
      simp
  · rintro ⟨E, hsub, _, μ, ⟨hprob, _, _, _⟩, hzero⟩
    have hE : E = Set.univ := Set.univ_subset_iff.mp hsub
    have h1 := hzero 0
    rw [hE] at h1
    have himg : (fun u : EnergySpace => u + 0) '' (Set.univ : Set EnergySpace) = Set.univ := by
      ext u; simp
    rw [himg, measure_univ] at h1
    exact one_ne_zero h1

/-- Witness 7: The explicit degree `-1` homogeneous field `U_0(x) = (-x_1, x_0, 0) / ‖x‖²`
is nonzero at `e_0 = (1, 0, 0)` and strictly homogeneous of degree `-1` off the origin. -/
noncomputable def witnessU0 (x : Space3) : Space3 :=
  (‖x‖ ^ 2)⁻¹ • (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    match i with
    | ⟨0, _⟩ => -x 1
    | ⟨1, _⟩ => x 0
    | ⟨2, _⟩ => 0

theorem nonvac_witnessU0_homog_and_nonzero :
    witnessU0 (basis3 0) ≠ 0 ∧
    ∀ (t : ℝ), 0 < t → ∀ x : Space3, x ≠ 0 → witnessU0 (t • x) = t⁻¹ • witnessU0 x := by
  constructor
  · intro h
    have h1 := congrArg (fun v : Space3 => v 1) h
    simp [witnessU0, basis3] at h1
  · intro t ht x hx
    ext i
    have ht0 : t ≠ 0 := ht.ne'
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnorm : ‖t • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    fin_cases i
    · change (‖t • x‖ ^ 2)⁻¹ * _ = t⁻¹ * ((‖x‖ ^ 2)⁻¹ * _)
      rw [hnorm]; simp only [Equiv.toFun_as_coe, Equiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ht0, hnx]
    · change (‖t • x‖ ^ 2)⁻¹ * _ = t⁻¹ * ((‖x‖ ^ 2)⁻¹ * _)
      rw [hnorm]; simp only [Equiv.toFun_as_coe, Equiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ht0, hnx]
    · change (‖t • x‖ ^ 2)⁻¹ * _ = t⁻¹ * ((‖x‖ ^ 2)⁻¹ * _)
      rw [hnorm]; simp only [Equiv.toFun_as_coe, Equiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul]
      ring

end NavierStokesPrevalence
