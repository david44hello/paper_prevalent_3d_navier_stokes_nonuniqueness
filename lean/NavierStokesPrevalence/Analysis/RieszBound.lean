-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.RieszPressure
public import NavierStokesPrevalence.Analysis.RieszBound.Operator
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The Riesz transforms on L^{5/3}

The proof uses the method of rotations. The symbol `-i ξ_j / |ξ|` is an average over directions `θ` of the symbols
`-i θ_j sgn ⟨θ, ξ⟩`, so `R_j` is an average of Hilbert transforms along lines. On the line, the bound in `L^{5/3}` follows from
Cauchy's theorem for the power `5/3` of the Cauchy transform. The parts are

* `RieszBound/Line.lean`: the elementary inequality, the Cauchy transform and the integral of its power;
* `RieszBound/Conj.lean`: the bound for the truncated Hilbert transforms on the line;
* `RieszBound/Kernel.lean`: their symbols;
* `RieszBound/Sphere.lean`: the average of signs over directions;
* `RieszBound/Transfer.lean`: from the line to space;
* `RieszBound/Hat.lean`: averages of translations as multipliers;
* `RieszBound/Limit.lean`: limits in `L²` and truncation;
* `RieszBound/Operator.lean`: the bound for bounded functions of bounded support. -/

theorem rieszTransformBound_proved : RieszTransformBound := by
  intro j
  have hK : RieszBound.opConst ^ (3 / 5 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) RieszBound.opConst_ne_top
  refine ⟨(RieszBound.opConst ^ (3 / 5 : ℝ)).toReal + 1, by positivity, fun f g hg _ => ?_⟩
  have hsym := RieszBound.isSymbol_rieszOneSym j
  have hgeq : g = mult (rieszOneSym j) f := by
    apply hatL2_injective
    apply Lp.ext
    filter_upwards [hg, hatL2_mult hsym f] with ξ h1 h2
    rw [h1, h2]
  have hfm : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hf2 := Lp.memLp f
  have hlim := RieszBound.tendsto_trunc hfm hf2
  rw [Lp.toLp_coeFn] at hlim
  have hlim2 := ((mult (rieszOneSym j)).continuous.tendsto f).comp hlim
  have hmain : eLpNorm (mult (rieszOneSym j) f) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)
      ≤ RieszBound.opConst ^ (3 / 5 : ℝ) * eLpNorm f ((5 : ℝ≥0∞) / 3) volume := by
    refine RieszBound.eLpNorm_le_of_tendsto hlim2 fun n => ?_
    refine (RieszBound.eLpNorm_mult_riesz_le (RieszBound.isBdd3_trunc hfm n) j _ (MemLp.coeFn_toLp _)).trans ?_
    exact mul_le_mul_right (RieszBound.eLpNorm_trunc_le hfm n _) _
  rw [hgeq]
  refine hmain.trans (mul_le_mul_left ?_ _)
  calc RieszBound.opConst ^ (3 / 5 : ℝ) = ENNReal.ofReal (RieszBound.opConst ^ (3 / 5 : ℝ)).toReal :=
        (ENNReal.ofReal_toReal hK).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end NavierStokesPrevalence
