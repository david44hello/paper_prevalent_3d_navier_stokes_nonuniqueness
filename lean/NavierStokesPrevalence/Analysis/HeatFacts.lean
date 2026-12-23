-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Volterra
public import NavierStokesPrevalence.Analysis.FredholmRiesz
public import NavierStokesPrevalence.Analysis.HeatDrift
public import NavierStokesPrevalence.Analysis.Separation
public import NavierStokesPrevalence.Analysis.Recovery

@[expose] public section

namespace NavierStokesPrevalence

/-! # All facts on the heat equation, the drift semigroup and its spectrum are theorems -/

/-- The structure `HeatAndFredholmFacts` with every field proved. -/
noncomputable def heatFacts : HeatAndFredholmFacts where
  analytic_fredholm_riesz := analytic_fredholm_riesz_proved
  heat_drift_kernel := heat_drift_kernel_proved
  volterra_compact_semigroup := volterra_compact_semigroup_proved
  linearized_mild_uniqueness := linearized_mild_uniqueness_proved
  C_heat := exists_forced_heat_liouville.choose
  C_heat_pos := exists_forced_heat_liouville.choose_spec.1
  forced_heat_liouville := exists_forced_heat_liouville.choose_spec.2
  solenoidal_tests_separate := solenoidal_tests_separate_proved
  weyl_liouville_joint_measurable := weyl_liouville_joint_measurable_proved

end NavierStokesPrevalence
