-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap
open MeasureTheory Filter Topology

/-! # Plancherel's identity for integrable, square-integrable functions -/

theorem continuous_fourier {f : Space3 → ℂ} (h1 : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) h1

/-- The transform on `L²` agrees with the Fourier integral on `L¹ ∩ L²`. -/
theorem fourier_toLp_ae {f : Space3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 (volume : Measure Space3)) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure Space3)) : Space3 → ℂ) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (continuous_fourier h1).locallyIntegrable ?_
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set φ : 𝓢(Space3, ℂ) := hg₁.toSchwartzMap hg₂ with hφ
  have e1 : ∫ x, g x • ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure Space3)) : Space3 → ℂ) x
      = Lp.toTemperedDistribution (𝓕 (h2.toLp f)) φ := by
    rw [Lp.toTemperedDistribution_apply]
    simp [hφ]
  have e2 : Lp.toTemperedDistribution (𝓕 (h2.toLp f)) φ = Lp.toTemperedDistribution (h2.toLp f) (𝓕 φ) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
  have e3 : Lp.toTemperedDistribution (h2.toLp f) (𝓕 φ) = ∫ x, (𝓕 (φ : Space3 → ℂ)) x • f x := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have e4 : ∫ x, (𝓕 (φ : Space3 → ℂ)) x • f x = ∫ x, φ x • 𝓕 f x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure Space3))
      (ν := (volume : Measure Space3)) (L := (innerₗ Space3)) Real.continuous_fourierChar
      (by exact continuous_inner) (φ.integrable) h1
    have hflip : (innerₗ Space3).flip = innerₗ Space3 := by
      ext x y
      simp
    rw [hflip] at this
    exact this
  rw [e1, e2, e3, e4]
  simp [hφ]

theorem memLp_fourier {f : Space3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 (volume : Measure Space3)) :
    MemLp (𝓕 f) 2 (volume : Measure Space3) :=
  (memLp_congr_ae (fourier_toLp_ae h1 h2)).1 (Lp.memLp _)

/-- Plancherel's identity on `L¹ ∩ L²`. -/
theorem integral_norm_sq_fourier {f : Space3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 (volume : Measure Space3)) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have key : ∀ F : Lp ℂ 2 (volume : Measure Space3), ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
    intro F
    have h := L2.inner_def (𝕜 := ℂ) F F
    rw [inner_self_eq_norm_sq_to_K] at h
    have h' : ((‖F‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      push_cast
      refine h.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      simp only [inner_self_eq_norm_sq_to_K]
      rfl
    exact_mod_cast h'
  have a1 := key (𝓕 (h2.toLp f))
  have a2 := key (h2.toLp f)
  rw [Lp.norm_fourier_eq, a2] at a1
  have b1 : ∫ x, ‖(h2.toLp f) x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [hx])
  have b2 : ∫ x, ‖((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure Space3)) : Space3 → ℂ) x‖ ^ 2 = ∫ x, ‖𝓕 f x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [fourier_toLp_ae h1 h2] with x hx; rw [hx])
  rw [← b1, ← b2, a1]

end NavierStokesPrevalence.AubinLions
