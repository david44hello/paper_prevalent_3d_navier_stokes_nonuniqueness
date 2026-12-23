-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! ## Dyadic Shell Integrability in `ℝ³`

Elementary dyadic shell proofs for radial power laws in `Space3 = EuclideanSpace ℝ (Fin 3)`:
- `‖x‖⁻²` is integrable on `Metric.ball 0 r` (`r > 0`) since `2 < 3`,
- `‖x‖⁻⁴` is integrable on `(Metric.ball 0 r)ᶜ` (`r > 0`) since `4 > 3`,
- volume scaling `volume (Metric.ball (0 : Space3) R) = ENNReal.ofReal R ^ 3 * volume (Metric.ball 0 1)`. -/

lemma volume_ball_space3_eq (R : ℝ) (hR : 0 ≤ R) :
    volume (Metric.ball (0 : Space3) R) =
      ENNReal.ofReal (R ^ 3) * volume (Metric.ball (0 : Space3) 1) := by
  by_cases h0 : R = 0
  · subst h0; simp
  · have hpos : 0 < R := lt_of_le_of_ne hR (Ne.symm h0)
    rw [Measure.addHaar_ball_of_pos (μ := (volume : Measure Space3)) (x := (0 : Space3))
      (r := R) hpos, finrank_euclideanSpace_fin, ENNReal.ofReal_pow hR]

lemma volume_ball_space3_lt_top (R : ℝ) : volume (Metric.ball (0 : Space3) R) < ⊤ :=
  measure_ball_lt_top

/-- `‖x‖⁻²` is integrable on `Metric.ball 0 r` in `ℝ³` (`2 < 3`). -/
theorem integrableOn_inv_norm_sq_ball {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : Space3 => (‖x‖ ^ 2)⁻¹) (Metric.ball (0 : Space3) r) := by
  have hmeas : AEStronglyMeasurable (fun x : Space3 => (‖x‖ ^ 2)⁻¹)
      (volume.restrict (Metric.ball (0 : Space3) r)) :=
    ((continuous_norm.pow 2).measurable.inv).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  -- Partition `ball 0 r \ {0}` into dyadic shells `A_k = {x | r * 2^{-(k+1)} ≤ ‖x‖ < r * 2^{-k}}`.
  let A : ℕ → Set Space3 := fun k =>
    { x : Space3 | r * ((2 : ℝ)⁻¹) ^ (k + 1) ≤ ‖x‖ ∧ ‖x‖ < r * ((2 : ℝ)⁻¹) ^ k }
  have hcov : Metric.ball (0 : Space3) r \ {(0 : Space3)} ⊆ ⋃ k : ℕ, A k := by
    intro x hx
    have hx_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hlim : Filter.Tendsto (fun k : ℕ => r * ((2 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul r
    have hex : ∃ k : ℕ, r * ((2 : ℝ)⁻¹) ^ k ≤ ‖x‖ := by
      have hev := hlim.eventually (Iio_mem_nhds hx_pos)
      rcases hev.exists with ⟨k, hk⟩
      exact ⟨k, hk.le⟩
    classical
    let n := Nat.find hex
    have hn_le : r * ((2 : ℝ)⁻¹) ^ n ≤ ‖x‖ := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, pow_zero, mul_one] at hn_le
      linarith
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hn_le' : r * ((2 : ℝ)⁻¹) ^ (k + 1) ≤ ‖x‖ := by simpa [hk_eq] using hn_le
    have hk_gt : ‖x‖ < r * ((2 : ℝ)⁻¹) ^ k :=
      not_le.mp (Nat.find_min hex (show k < Nat.find hex by rw [show Nat.find hex = k.succ from hk_eq]; exact Nat.lt_succ_self k))
    exact Set.mem_iUnion.mpr ⟨k, hn_le', hk_gt⟩
  have hzero_vol : volume ({(0 : Space3)} : Set Space3) = 0 := measure_singleton 0
  have hae_set : (Metric.ball (0 : Space3) r \ {(0 : Space3)} : Set Space3) =ᵐ[volume]
      Metric.ball (0 : Space3) r :=
    sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hzero_vol)
  have h_ae_sub :
      ∫⁻ x in Metric.ball (0 : Space3) r, ‖(‖x‖ ^ 2)⁻¹‖ₑ ≤
        ∑' k : ℕ, ∫⁻ x in A k, ‖(‖x‖ ^ 2)⁻¹‖ₑ := by
    calc ∫⁻ x in Metric.ball (0 : Space3) r, ‖(‖x‖ ^ 2)⁻¹‖ₑ
        = ∫⁻ x in Metric.ball (0 : Space3) r \ {(0 : Space3)}, ‖(‖x‖ ^ 2)⁻¹‖ₑ := by
          rw [Measure.restrict_congr_set hae_set]
      _ ≤ ∫⁻ x in ⋃ k : ℕ, A k, ‖(‖x‖ ^ 2)⁻¹‖ₑ := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ‖(‖x‖ ^ 2)⁻¹‖ₑ := lintegral_iUnion_le _ _
  refine lt_of_le_of_lt h_ae_sub ?_
  have hterm : ∀ k : ℕ,
      ∫⁻ x in A k, ‖(‖x‖ ^ 2)⁻¹‖ₑ ≤
        ENNReal.ofReal (4 * r) * volume (Metric.ball (0 : Space3) 1) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
    intro k
    have hsub : A k ⊆ Metric.ball (0 : Space3) (r * ((2 : ℝ)⁻¹) ^ k) := by
      intro x hx; simpa [Metric.mem_ball, dist_zero_right] using hx.2
    have hbound : ∀ x ∈ A k, ‖(‖x‖ ^ 2)⁻¹‖ₑ ≤ ENNReal.ofReal ((r * ((2 : ℝ)⁻¹) ^ (k + 1)) ^ 2)⁻¹ := by
      intro x hx
      rw [Real.enorm_eq_ofReal (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos_lo : 0 < (r * ((2 : ℝ)⁻¹) ^ (k + 1)) ^ 2 := by positivity
      exact inv_anti₀ hpos_lo (pow_le_pow_left₀ (by positivity) hx.1 2)
    calc ∫⁻ x in A k, ‖(‖x‖ ^ 2)⁻¹‖ₑ
        ≤ ∫⁻ _ in A k, ENNReal.ofReal ((r * ((2 : ℝ)⁻¹) ^ (k + 1)) ^ 2)⁻¹ :=
          setLIntegral_mono_ae' (by
            have hA : MeasurableSet (A k) :=
              (measurableSet_le measurable_const continuous_norm.measurable).inter
                (measurableSet_lt continuous_norm.measurable measurable_const)
            exact hA) (Filter.Eventually.of_forall hbound)
      _ = ENNReal.ofReal ((r * ((2 : ℝ)⁻¹) ^ (k + 1)) ^ 2)⁻¹ * volume (A k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((r * ((2 : ℝ)⁻¹) ^ (k + 1)) ^ 2)⁻¹ *
            volume (Metric.ball (0 : Space3) (r * ((2 : ℝ)⁻¹) ^ k)) := by
          gcongr
      _ = ENNReal.ofReal ((r * ((2 : ℝ)⁻¹) ^ (k + 1)) ^ 2)⁻¹ *
            (ENNReal.ofReal ((r * ((2 : ℝ)⁻¹) ^ k) ^ 3) * volume (Metric.ball (0 : Space3) 1)) := by
          rw [volume_ball_space3_eq _ (by positivity)]
      _ = ENNReal.ofReal (((r * ((2 : ℝ)⁻¹) ^ (k + 1)) ^ 2)⁻¹ * (r * ((2 : ℝ)⁻¹) ^ k) ^ 3) *
            volume (Metric.ball (0 : Space3) 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (4 * r) * volume (Metric.ball (0 : Space3) 1) *
            (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
          have halg : ((r * ((2 : ℝ)⁻¹) ^ (k + 1)) ^ 2)⁻¹ * (r * ((2 : ℝ)⁻¹) ^ k) ^ 3 =
              (4 * r) * ((2 : ℝ)⁻¹) ^ k := by
            have hr0 : r ≠ 0 := hr.ne'
            have h2k : ((2 : ℝ)⁻¹) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
            rw [pow_succ]
            field_simp [hr0, h2k]
            ring
          rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
          ring
  calc ∑' k : ℕ, ∫⁻ x in A k, ‖(‖x‖ ^ 2)⁻¹‖ₑ
      ≤ ∑' k : ℕ, ENNReal.ofReal (4 * r) * volume (Metric.ball (0 : Space3) 1) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (4 * r) * volume (Metric.ball (0 : Space3) 1) *
          ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (4 * r) * volume (Metric.ball (0 : Space3) 1) *
          (1 - ENNReal.ofReal ((2 : ℝ)⁻¹))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ < ⊤ := by
        have hvol : volume (Metric.ball (0 : Space3) 1) ≠ ⊤ := (volume_ball_space3_lt_top 1).ne
        have h1 : ENNReal.ofReal ((2 : ℝ)⁻¹) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
        have hsub : 1 - ENNReal.ofReal ((2 : ℝ)⁻¹) ≠ 0 := by
          intro h0
          exact not_le_of_gt h1 (tsub_eq_zero_iff_le.mp h0)
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_ball_space3_lt_top 1))
          (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hsub))

/-- `‖x‖⁻⁴` is integrable on `(Metric.ball 0 r)ᶜ` in `ℝ³` (`4 > 3`). -/
theorem integrableOn_inv_norm_pow4_compl_ball {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : Space3 => (‖x‖ ^ 4)⁻¹) (Metric.ball (0 : Space3) r)ᶜ := by
  have hmeas : AEStronglyMeasurable (fun x : Space3 => (‖x‖ ^ 4)⁻¹)
      (volume.restrict (Metric.ball (0 : Space3) r)ᶜ) :=
    ((continuous_norm.pow 4).measurable.inv).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  let B : ℕ → Set Space3 := fun k =>
    { x : Space3 | r * (2 : ℝ) ^ k ≤ ‖x‖ ∧ ‖x‖ < r * (2 : ℝ) ^ (k + 1) }
  have hcov : (Metric.ball (0 : Space3) r)ᶜ ⊆ ⋃ k : ℕ, B k := by
    intro x hx
    have hx_ge : r ≤ ‖x‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hex : ∃ k : ℕ, ‖x‖ < r * (2 : ℝ) ^ (k + 1) := by
      have hlim : Filter.Tendsto (fun k : ℕ => r * (2 : ℝ) ^ (k + 1)) Filter.atTop Filter.atTop := by
        have hpow : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) Filter.atTop Filter.atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
        exact Filter.Tendsto.const_mul_atTop hr hpow
      exact (hlim.eventually (Filter.eventually_gt_atTop ‖x‖)).exists
    classical
    cases hk : Nat.find hex with
    | zero =>
      have hk_lt : ‖x‖ < r * (2 : ℝ) ^ (0 + 1) := by simpa [hk] using Nat.find_spec hex
      exact Set.mem_iUnion.mpr ⟨0, by simpa using hx_ge, hk_lt⟩
    | succ m =>
      have hk_lt : ‖x‖ < r * (2 : ℝ) ^ (m + 1 + 1) := by simpa [hk] using Nat.find_spec hex
      have hk_ge : r * (2 : ℝ) ^ (m + 1) ≤ ‖x‖ :=
        not_lt.mp (Nat.find_min hex (show m < Nat.find hex by rw [hk]; exact Nat.lt_succ_self m))
      exact Set.mem_iUnion.mpr ⟨m + 1, hk_ge, hk_lt⟩
  have hsub_int :
      ∫⁻ x in (Metric.ball (0 : Space3) r)ᶜ, ‖(‖x‖ ^ 4)⁻¹‖ₑ ≤
        ∑' k : ℕ, ∫⁻ x in B k, ‖(‖x‖ ^ 4)⁻¹‖ₑ :=
    le_trans (lintegral_mono_set hcov) (lintegral_iUnion_le _ _)
  refine lt_of_le_of_lt hsub_int ?_
  have hterm : ∀ k : ℕ,
      ∫⁻ x in B k, ‖(‖x‖ ^ 4)⁻¹‖ₑ ≤
        ENNReal.ofReal (8 * r⁻¹) * volume (Metric.ball (0 : Space3) 1) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
    intro k
    have hsub : B k ⊆ Metric.ball (0 : Space3) (r * (2 : ℝ) ^ (k + 1)) := by
      intro x hx; simpa [Metric.mem_ball, dist_zero_right] using hx.2
    have hbound : ∀ x ∈ B k, ‖(‖x‖ ^ 4)⁻¹‖ₑ ≤ ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ 4)⁻¹ := by
      intro x hx
      rw [Real.enorm_eq_ofReal (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos_lo : 0 < (r * (2 : ℝ) ^ k) ^ 4 := by positivity
      exact inv_anti₀ hpos_lo (pow_le_pow_left₀ (by positivity) hx.1 4)
    calc ∫⁻ x in B k, ‖(‖x‖ ^ 4)⁻¹‖ₑ
        ≤ ∫⁻ _ in B k, ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ 4)⁻¹ :=
          setLIntegral_mono_ae' (by
            exact (measurableSet_le measurable_const continuous_norm.measurable).inter
              (measurableSet_lt continuous_norm.measurable measurable_const))
            (Filter.Eventually.of_forall hbound)
      _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ 4)⁻¹ * volume (B k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ 4)⁻¹ *
            volume (Metric.ball (0 : Space3) (r * (2 : ℝ) ^ (k + 1))) := by
          gcongr
      _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ 4)⁻¹ *
            (ENNReal.ofReal ((r * (2 : ℝ) ^ (k + 1)) ^ 3) * volume (Metric.ball (0 : Space3) 1)) := by
          rw [volume_ball_space3_eq _ (by positivity)]
      _ = ENNReal.ofReal (((r * (2 : ℝ) ^ k) ^ 4)⁻¹ * (r * (2 : ℝ) ^ (k + 1)) ^ 3) *
            volume (Metric.ball (0 : Space3) 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (8 * r⁻¹) * volume (Metric.ball (0 : Space3) 1) *
            (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
          have halg : ((r * (2 : ℝ) ^ k) ^ 4)⁻¹ * (r * (2 : ℝ) ^ (k + 1)) ^ 3 =
              (8 * r⁻¹) * ((2 : ℝ)⁻¹) ^ k := by
            have hr0 : r ≠ 0 := hr.ne'
            have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
            rw [pow_succ, inv_pow]
            field_simp [hr0, h2k]
            ring
          rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
          ring
  calc ∑' k : ℕ, ∫⁻ x in B k, ‖(‖x‖ ^ 4)⁻¹‖ₑ
      ≤ ∑' k : ℕ, ENNReal.ofReal (8 * r⁻¹) * volume (Metric.ball (0 : Space3) 1) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (8 * r⁻¹) * volume (Metric.ball (0 : Space3) 1) *
          (1 - ENNReal.ofReal ((2 : ℝ)⁻¹))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := by
        have h1 : ENNReal.ofReal ((2 : ℝ)⁻¹) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
        have hsub : 1 - ENNReal.ofReal ((2 : ℝ)⁻¹) ≠ 0 := by
          intro h0
          exact not_le_of_gt h1 (tsub_eq_zero_iff_le.mp h0)
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_ball_space3_lt_top 1))
          (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hsub))

end NavierStokesPrevalence
