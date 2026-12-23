-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.HeatFacts
public import NavierStokesPrevalence.Analysis.Mollified
public import NavierStokesPrevalence.Analysis.LerayHopf
public import NavierStokesPrevalence.Analysis.EnergyExtension
public import NavierStokesPrevalence.Analysis.LocalEnergy
public import NavierStokesPrevalence.Analysis.AubinLions
public import NavierStokesPrevalence.Analysis.RieszPressure
public import NavierStokesPrevalence.Analysis.Interpolation
public import NavierStokesPrevalence.Analysis.BallInterpolation
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Analysis.Brouwer
public import NavierStokesPrevalence.Analysis.RieszBound
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

/-! # All facts on the mollified equations are theorems -/

/-- The facts on the mollified equations, the pressure, interpolation and compactness follow from the bound for the Riesz transforms. -/
theorem exists_mollifiedFacts (hR : RieszTransformBound) : Nonempty MollifiedNSFacts := by
  obtain ⟨P, C2, C53, Cf, h2, h53, hf, p1, p2, p3, p4, p5, p6, p7⟩ := exists_rieszPressure hR
  obtain ⟨Cb, hCb, hb⟩ := exists_gagliardo_nirenberg_3d_ball
  obtain ⟨Cg, hCg, hg⟩ := exists_gagliardo_nirenberg_3d_global
  exact ⟨{
    mollified_NS_wellposed := mollified_NS_wellposed_proved
    pure_mollified_NS_global := pure_mollified_NS_global_proved
    leray_hopf_compactness := leray_hopf_compactness_proved
    energy_extension_to_zero := energy_extension_to_zero_proved
    mollified_NS_unique_and_cont_dep := mollified_NS_unique_and_cont_dep_proved
    parabolic_local_energy_identity := parabolic_local_energy_identity_proved
    local_aubin_lions_compactness := local_aubin_lions_compactness_proved
    rieszPressure := P
    C_CZ2 := C2, C_CZ2_pos := h2, C_CZ53 := C53, C_CZ53_pos := h53, C_CZ_far := Cf, C_CZ_far_pos := hf
    rieszPressure_L2 := p1, rieszPressure_L53 := p2, rieszPressure_far := p3, rieszPressure_add := p4
    rieszPressure_smul := p5, rieszPressure_weak_L2 := p6, pressure_eq_riesz := p7
    C_GN := max Cb Cg
    C_GN_pos := lt_max_of_lt_left hCb
    gagliardo_nirenberg_3d_ball := by
      intro a b R E0 G0 u gradU hab hR hE hG h1 h2' h3 h4 h5
      obtain ⟨m, hm⟩ := hb a b R E0 G0 u gradU hab hR hE hG h1 h2' h3 h4 h5
      refine ⟨m, hm.trans ?_⟩
      have : 0 ≤ G0 + R ^ (-(2 : ℝ)) * (b - a) * E0 := by have := sub_pos.2 hab; positivity
      gcongr
      exact le_max_left _ _
    gagliardo_nirenberg_3d_global := by
      intro a b E0 G0 u r gradU hab hE hG h1 h2' h3 h4 h5 h6 h7
      obtain ⟨m, hm⟩ := hg a b E0 G0 u r gradU hab hE hG h1 h2' h3 h4 h5 h6 h7
      refine ⟨m, hm.trans ?_⟩
      gcongr
      exact le_max_right _ _ }⟩

/-- The structure `MollifiedNSFacts` with every field proved. -/
noncomputable def mollifiedFacts : MollifiedNSFacts := (exists_mollifiedFacts rieszTransformBound_proved).some

end NavierStokesPrevalence
