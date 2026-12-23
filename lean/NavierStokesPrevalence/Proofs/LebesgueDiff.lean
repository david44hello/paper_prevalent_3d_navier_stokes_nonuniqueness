-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! ## Section 6: Lebesgue Differentiation (`sec6_ae_centered_bound`) -/

/-- Helper: for any `g ∈ L²(ℝ³; ℝ³)`, `y ↦ ‖g y‖²` is integrable on `ℝ³`. -/
lemma integrable_norm_sq_energySpace (g : EnergySpace) :
    Integrable (fun y : Space3 => ‖(g.1 : Space3 → Space3) y‖ ^ 2) (volume : Measure Space3) :=
  (Lp.memLp g.1).norm.integrable_sq

/-- Explicit positive volume constant `c₃ = (√π)³ / Γ(5/2)` for balls in `ℝ³`. -/
private noncomputable def ballVolConst3 : ℝ :=
  Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)

private lemma ballVolConst3_pos : 0 < ballVolConst3 := by
  unfold ballVolConst3
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam : 0 < Real.Gamma ((3 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

private lemma volume_closedBall_space3 (x : Space3) {r : ℝ} (hr : 0 < r) :
    (volume : Measure Space3) (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ 3 * ballVolConst3) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hr.le]
  rfl

private lemma volume_closedBall_toReal_space3 (x : Space3) {r : ℝ} (hr : 0 < r) :
    ((volume : Measure Space3) (Metric.closedBall x r)).toReal = r ^ 3 * ballVolConst3 := by
  rw [volume_closedBall_space3 x hr, ENNReal.toReal_ofReal]
  have hc := ballVolConst3_pos
  positivity

/-- Section 6 Lebesgue differentiation step (`sec6_ae_centered_bound`):
every finite-energy divergence-free field `g ∈ H` obeys the centered bound (Eq. (2))
at Lebesgue-almost every `x ∈ ℝ³`. -/
theorem sec6_ae_centered_bound_proof (g : EnergySpace) :
    ∀ᵐ x : Space3, CenteredBound g x := by
  let f : Space3 → ℝ := fun y => ‖(g.1 : Space3 → Space3) y‖ ^ 2
  have hf_int : Integrable f (volume : Measure Space3) := integrable_norm_sq_energySpace g
  have hf_loc : LocallyIntegrable f (volume : Measure Space3) := hf_int.locallyIntegrable
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure Space3)) hf_loc 1
  filter_upwards [hae] with x hx
  have htend : Tendsto (fun r : ℝ => ⨍ y in Metric.closedBall x r, f y ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    refine hx (fun _ => x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Metric.mem_closedBall, dist_self]
    simp [hr.le]
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ⨍ y in Metric.closedBall x r, f y ∂volume < f x + 1 :=
    htend.eventually (gt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r0, hr0_pos, hr0⟩
  let C1 : ℝ := ballVolConst3 * (f x + 1)
  let C2 : ℝ := (r0 / 2) ^ (-(3 : ℝ)) * ∫ y : Space3, f y
  refine ⟨max C1 C2, fun r hr_pos hr_le1 => ?_⟩
  have hf_nonneg : ∀ y : Space3, 0 ≤ f y := fun y => sq_nonneg _
  by_cases hsmall : r < r0
  · have hmem : dist r (0 : ℝ) < r0 ∧ r ∈ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, hr_pos⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact hsmall
    have havg : ⨍ y in Metric.closedBall x r, f y ∂volume < f x + 1 := hr0 hmem.1 hmem.2
    rw [setAverage_eq, smul_eq_mul] at havg
    have hvol_pos : 0 < ((volume : Measure Space3) (Metric.closedBall x r)).toReal := by
      rw [volume_closedBall_toReal_space3 x hr_pos]
      have hc := ballVolConst3_pos
      positivity
    have hvol_eq : ((volume : Measure Space3) (Metric.closedBall x r)).toReal =
        r ^ 3 * ballVolConst3 := volume_closedBall_toReal_space3 x hr_pos
    have hint_cb : ∫ y in Metric.closedBall x r, f y ≤ (r ^ 3 * ballVolConst3) * (f x + 1) := by
      have hmul := (inv_mul_lt_iff₀ hvol_pos).mp havg
      rw [hvol_eq] at hmul
      linarith
    have hint_mono : ∫ y in Metric.ball x r, f y ≤ ∫ y in Metric.closedBall x r, f y :=
      setIntegral_mono_set hf_int.integrableOn (Eventually.of_forall hf_nonneg)
        (Eventually.of_forall Metric.ball_subset_closedBall)
    have hr3_eq : r ^ (-(3 : ℝ)) * (r ^ 3 * ballVolConst3) = ballVolConst3 := by
      have h1 : r ^ (-(3 : ℝ)) = (r ^ (3 : ℝ))⁻¹ := Real.rpow_neg hr_pos.le 3
      have h2 : r ^ (3 : ℝ) = r ^ (3 : ℕ) := Real.rpow_natCast r 3
      rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hr_pos.ne'), one_mul]
    have hstep : r ^ (-(3 : ℝ)) * ∫ y in Metric.ball x r, f y ≤ C1 := by
      calc r ^ (-(3 : ℝ)) * ∫ y in Metric.ball x r, f y
          ≤ r ^ (-(3 : ℝ)) * ∫ y in Metric.closedBall x r, f y :=
            mul_le_mul_of_nonneg_left hint_mono (Real.rpow_nonneg hr_pos.le _)
        _ ≤ r ^ (-(3 : ℝ)) * ((r ^ 3 * ballVolConst3) * (f x + 1)) :=
            mul_le_mul_of_nonneg_left hint_cb (Real.rpow_nonneg hr_pos.le _)
        _ = (r ^ (-(3 : ℝ)) * (r ^ 3 * ballVolConst3)) * (f x + 1) := by ring
        _ = C1 := by rw [hr3_eq]
    exact hstep.trans (le_max_left _ _)
  · push Not at hsmall
    have hr_ge : r0 / 2 ≤ r := by linarith
    have hrpow_le : r ^ (-(3 : ℝ)) ≤ (r0 / 2) ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_neg (by linarith)]
      have hpow : (r0 / 2) ^ (3 : ℝ) ≤ r ^ (3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hr_ge (by norm_num)
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) hpow
    have hint_le : ∫ y in Metric.ball x r, f y ≤ ∫ y : Space3, f y :=
      setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
    have hint_nonneg : 0 ≤ ∫ y : Space3, f y := integral_nonneg hf_nonneg
    have hstep : r ^ (-(3 : ℝ)) * ∫ y in Metric.ball x r, f y ≤ C2 := by
      calc r ^ (-(3 : ℝ)) * ∫ y in Metric.ball x r, f y
          ≤ r ^ (-(3 : ℝ)) * ∫ y : Space3, f y :=
            mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hr_pos.le _)
        _ ≤ (r0 / 2) ^ (-(3 : ℝ)) * ∫ y : Space3, f y :=
            mul_le_mul_of_nonneg_right hrpow_le hint_nonneg
    exact hstep.trans (le_max_right _ _)

end NavierStokesPrevalence
