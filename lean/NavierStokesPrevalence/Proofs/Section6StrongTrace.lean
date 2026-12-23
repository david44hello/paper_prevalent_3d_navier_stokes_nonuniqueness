-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace NavierStokesPrevalence

open MeasureTheory Filter Topology

/-! ## Section 6: Strong Initial Attainment via Hilbert Kadec--Klee -/

/-- Pure Hilbert-space strong attainment: weak convergence `u(q) - V(q) ⇀ g` in `H`,
sharp upper norm bound `‖u(q) - V(q)‖² ≤ ‖g‖² + C (M² q^d + q)` (`d > 0`), and
`V(q) → ψ` in `H` imply strong convergence `u(q) → g + ψ` in `H` as `q ↓ 0`. -/
theorem sec6_strong_initial_trace_proof
    (u V : ℝ → EnergySpace) (g ψ : EnergySpace) (C M d T0 : ℝ)
    (hd : 0 < d) (hT0 : 0 < T0)
    (hWeak : ∀ φ : EnergySpace,
      Filter.Tendsto (fun q : ℝ => inner ℝ (u q - V q) φ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g φ)))
    (hSharp : ∀ q : ℝ, 0 < q → q ≤ T0 →
      ‖u q - V q‖ ^ 2 ≤ ‖g‖ ^ 2 + C * (M ^ 2 * q ^ d + q))
    (hV : Filter.Tendsto V (nhdsWithin 0 (Set.Ioi 0)) (nhds ψ)) :
    Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (g + ψ)) := by
  have hsq_tendsto :
      Filter.Tendsto (fun q : ℝ => ‖(u q - V q) - g‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun q : ℝ => 2 * (‖g‖ ^ 2 - inner ℝ (u q - V q) g) + C * (M ^ 2 * q ^ d + q))
      ?_ ?_ ?_
    · have h1 : Filter.Tendsto (fun q : ℝ => inner ℝ (u q - V q) g)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖g‖ ^ 2)) := by
        simpa [real_inner_self_eq_norm_sq] using hWeak g
      have h2 : Filter.Tendsto (fun q : ℝ => 2 * (‖g‖ ^ 2 - inner ℝ (u q - V q) g))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hsub := ((tendsto_const_nhds (x := ‖g‖ ^ 2)).sub h1).const_mul (2 : ℝ)
        rwa [sub_self, mul_zero] at hsub
      have hpow : Filter.Tendsto (fun q : ℝ => q ^ d)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont : ContinuousAt (fun q : ℝ => q ^ d) 0 :=
          Real.continuousAt_rpow_const 0 d (Or.inr hd.le)
        have h0 : (0 : ℝ) ^ d = 0 := Real.zero_rpow hd.ne'
        simpa [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hid : Filter.Tendsto (fun q : ℝ => q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h3 : Filter.Tendsto (fun q : ℝ => C * (M ^ 2 * q ^ d + q))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((hpow.const_mul (M ^ 2)).add hid).const_mul C
      simpa using h2.add h3
    · exact Filter.Eventually.of_forall (fun q => sq_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT hT0] with q hq
      have hle := hSharp q hq.1 hq.2.le
      rw [norm_sub_sq_real]
      linarith
  have hnorm_tendsto :
      Filter.Tendsto (fun q : ℝ => ‖(u q - V q) - g‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hrem_tendsto :
      Filter.Tendsto (fun q : ℝ => u q - V q)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds g) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
  have hsum := hrem_tendsto.add hV
  simpa [sub_add_cancel] using hsum

end NavierStokesPrevalence
