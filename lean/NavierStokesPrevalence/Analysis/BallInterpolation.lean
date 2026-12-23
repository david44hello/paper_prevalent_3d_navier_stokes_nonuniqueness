-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Interpolation
import NavierStokesPrevalence.Analysis.BallInterpolation.Slice
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal NNReal
open MeasureTheory Filter Topology

/-! # The interpolation inequality on balls -/

namespace BallInterpolation

section SpaceTime

variable {μ : Measure ℝ} {ν : Measure Space3} [SFinite ν]

lemma ae_memLp_slice [SFinite μ] {f : ℝ → Space3 → Space3} (hf : MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) 2 (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (f t) 2 ν := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).prod_right_ae] with t h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1).2 h2

lemma lintegral_slice_sq {f : ℝ → Space3 → Space3}
    (hf : MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) 2 (μ.prod ν)) :
    ∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂ν ∂μ = ENNReal.ofReal (∫ tx : ℝ × Space3, ‖f tx.1 tx.2‖ ^ 2 ∂(μ.prod ν)) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (Eventually.of_forall fun x => sq_nonneg _)]
  rw [lintegral_prod _ (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal]
  simp_rw [enorm_rpow_two]

lemma lintegral_sum_slice_sq [SFinite μ] {g : ℝ → Space3 → Fin 3 → Space3}
    (hg : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g tx.1 tx.2 i) 2 (μ.prod ν)) :
    ∑ i : Fin 3, ∫⁻ t, ∫⁻ x, ‖g t x i‖ₑ ^ (2 : ℝ) ∂ν ∂μ = ENNReal.ofReal (∫ t, ∫ x, gradNormSq g t x ∂ν ∂μ) := by
  have hi : ∀ i : Fin 3, Integrable (fun tx : ℝ × Space3 => ‖g tx.1 tx.2 i‖ ^ 2) (μ.prod ν) := fun i =>
    (memLp_two_iff_integrable_sq_norm (hg i).aestronglyMeasurable).1 (hg i)
  have h1 : Integrable (fun tx : ℝ × Space3 => gradNormSq g tx.1 tx.2) (μ.prod ν) :=
    integrable_finsetSum _ fun i _ => hi i
  have h2 : ∫ t, ∫ x, gradNormSq g t x ∂ν ∂μ = ∑ i : Fin 3, ∫ tx : ℝ × Space3, ‖g tx.1 tx.2 i‖ ^ 2 ∂(μ.prod ν) := by
    rw [← integral_finsetSum _ fun i _ => hi i]
    exact (integral_prod (fun tx : ℝ × Space3 => gradNormSq g tx.1 tx.2) h1).symm
  rw [h2, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => lintegral_slice_sq (f := fun t x => g t x i) (hg i)

/-- From a bound for the iterated lower integral to membership in `L^{10/3}` and a bound for the iterated integral. -/
lemma memLp_and_integral_le [SFinite μ] {f : ℝ → Space3 → Space3} {M : ℝ} (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable (fun tx : ℝ × Space3 => f tx.1 tx.2) (μ.prod ν))
    (h : ∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ ((10 : ℝ) / 3) ∂ν ∂μ ≤ ENNReal.ofReal M) :
    MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) ((10 : ℝ≥0∞) / 3) (μ.prod ν) ∧
      ∫ t, ∫ x, ‖f t x‖ ^ ((10 : ℝ) / 3) ∂ν ∂μ ≤ M := by
  have hp0 : (10 : ℝ≥0∞) / 3 ≠ 0 := by simp
  have hpt : (10 : ℝ≥0∞) / 3 ≠ (⊤ : ℝ≥0∞) := by finiteness
  have hpr : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by simp
  have hprod : ∫⁻ tx : ℝ × Space3, ‖f tx.1 tx.2‖ₑ ^ ((10 : ℝ) / 3) ∂(μ.prod ν) ≤ ENNReal.ofReal M := by
    rw [lintegral_prod _ (hf.enorm.pow_const _)]
    exact h
  have hmem : MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) ((10 : ℝ≥0∞) / 3) (μ.prod ν) := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hpt hf).2 ?_
    rw [hpr]
    exact hprod.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  have hint := hmem.integrable_norm_rpow hp0 hpt
  rw [hpr] at hint
  rw [← integral_prod (fun tx : ℝ × Space3 => ‖f tx.1 tx.2‖ ^ ((10 : ℝ) / 3)) hint]
  refine (ENNReal.ofReal_le_ofReal_iff hM).1 (le_trans (le_of_eq ?_) hprod)
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm]

end SpaceTime

lemma ball_constant_le (K : ℝ≥0) {R E0 G0 ℓ : ℝ} (hR : 0 < R) (hE : 0 ≤ E0) (hG : 0 ≤ G0) (hℓ : 0 ≤ ℓ) :
    (K : ℝ≥0∞) * ENNReal.ofReal E0 ^ ((2 : ℝ) / 3) *
      (ENNReal.ofReal G0 + ENNReal.ofReal (4 * R⁻¹ ^ 2) * ENNReal.ofReal E0 * ENNReal.ofReal ℓ) ≤
    ENNReal.ofReal ((4 * K + 1) * E0 ^ ((2 : ℝ) / 3) * (G0 + R ^ (-(2 : ℝ)) * ℓ * E0)) := by
  have hR2 : R ^ (-(2 : ℝ)) = R⁻¹ ^ 2 := by
    rw [Real.rpow_neg hR.le, Real.rpow_two, inv_pow]
  have hE' : 0 ≤ E0 ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hE _
  rw [ENNReal.ofReal_rpow_of_nonneg hE (by norm_num), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hG (by positivity), ← ENNReal.ofReal_mul (by positivity), hR2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hQ : 0 ≤ R⁻¹ ^ 2 * ℓ * E0 := by positivity
  have hK : (0 : ℝ) ≤ K := K.2
  calc (K : ℝ) * E0 ^ ((2 : ℝ) / 3) * (G0 + 4 * R⁻¹ ^ 2 * E0 * ℓ)
      ≤ K * E0 ^ ((2 : ℝ) / 3) * (4 * (G0 + R⁻¹ ^ 2 * ℓ * E0)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * K * E0 ^ ((2 : ℝ) / 3) * (G0 + R⁻¹ ^ 2 * ℓ * E0) := by ring
    _ ≤ _ := by gcongr; linarith

end BallInterpolation

open BallInterpolation

theorem exists_gagliardo_nirenberg_3d_ball : ∃ C_GN : ℝ, 0 < C_GN ∧ (∀ (a b R E0 G0 : ℝ) (u : ℝ → Space3 → Space3) (gradU : ℝ → Space3 → Fin 3 → Space3), a < b → 0 < R → 0 ≤ E0 → 0 ≤ G0 →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => u tx.1 tx.2) ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))) →
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R)))) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η → tsupport η ⊆ Metric.ball (0 : Space3) R →
          ∫ x : Space3, inner ℝ (gradU t x i) (η x) = -(∫ x : Space3, inner ℝ (u t x) (partialDerivVec i η x))) →
      (∀ t ∈ Set.Ioo a b, MemLp (u t) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧ ∫ x in Metric.ball (0 : Space3) R, ‖u t x‖ ^ 2 ≤ E0) →
      (∫ t in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, gradNormSq gradU t x ≤ G0) → MemLp (fun tx : ℝ × Space3 => u tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))) ∧
      ∫ t in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, ‖u t x‖ ^ ((10 : ℝ) / 3) ≤ C_GN * E0 ^ ((2 : ℝ) / 3) * (G0 + R ^ (-(2 : ℝ)) * (b - a) * E0)) := by
  obtain ⟨K, hK⟩ := exists_ball_ineq
  refine ⟨4 * K + 1, by positivity, ?_⟩
  intro a b R E0 G0 u gradU hab hR hE hG hum hgm hw hu hgrad
  have hℓ : 0 ≤ b - a := by linarith
  have hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      ∫⁻ x in Metric.ball (0 : Space3) R, ‖u t x‖ₑ ^ ((10 : ℝ) / 3) ≤
        K * ENNReal.ofReal E0 ^ ((2 : ℝ) / 3) *
          ((∑ i : Fin 3, ∫⁻ x in Metric.ball (0 : Space3) R, ‖gradU t x i‖ₑ ^ (2 : ℝ)) +
            ENNReal.ofReal (4 * R⁻¹ ^ 2) * ENNReal.ofReal E0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw,
      ae_all_iff.2 fun i => ae_memLp_slice (f := fun t x => gradU t x i) (hgm i)] with t ht hwt hgt
    have h1 : ∫⁻ x in Metric.ball (0 : Space3) R, ‖u t x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal E0 := by
      rw [← ofReal_integral_norm_sq (hu t ht).1]
      exact ENNReal.ofReal_le_ofReal (hu t ht).2
    refine (hK R (u t) (gradU t) hR (hu t ht).1 hgt hwt).trans ?_
    gcongr
  have hmg : ∀ i : Fin 3, AEMeasurable (fun t => ∫⁻ x in Metric.ball (0 : Space3) R, ‖gradU t x i‖ₑ ^ (2 : ℝ))
      (volume.restrict (Set.Ioo a b)) := fun i =>
    AEMeasurable.lintegral_prod_right' (f := fun tx : ℝ × Space3 => ‖gradU tx.1 tx.2 i‖ₑ ^ (2 : ℝ))
      ((hgm i).aestronglyMeasurable.enorm.pow_const _)
  refine memLp_and_integral_le (by positivity) hum ?_
  refine le_trans ?_ (ball_constant_le K hR hE hG hℓ)
  refine (lintegral_mono_ae hslice).trans ?_
  have hcfin : (K : ℝ≥0∞) * ENNReal.ofReal E0 ^ ((2 : ℝ) / 3) ≠ (⊤ : ℝ≥0∞) := by finiteness
  rw [lintegral_const_mul' _ _ hcfin, lintegral_add_right _ measurable_const,
    lintegral_finsetSum' _ fun i _ => hmg i, lintegral_sum_slice_sq hgm, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  gcongr

end NavierStokesPrevalence
