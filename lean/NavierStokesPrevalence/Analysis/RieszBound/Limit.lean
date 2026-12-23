-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.RieszBound.Transfer
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszBound

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! # Limits in `L²` with a bound in `L^{5/3}` and truncation -/

/-- A bound in `L^p` passes to limits in `L²`. -/
theorem eLpNorm_le_of_tendsto {g : ℕ → L2Scalar} {g₀ : L2Scalar} (h : Tendsto g atTop (𝓝 g₀)) {p C : ℝ≥0∞}
    (hC : ∀ n, eLpNorm (g n) p (volume : Measure Space3) ≤ C) : eLpNorm g₀ p (volume : Measure Space3) ≤ C := by
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => Lp.aestronglyMeasurable (g (ns n))) g₀
    (Lp.aestronglyMeasurable g₀) hns).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hC _)

/-- The set where a function is truncated. -/
def truncSet (f : Space3 → ℝ) (n : ℕ) : Set Space3 := {x | ‖x‖ ≤ n + 1 ∧ |f x| ≤ n + 1}

theorem measurableSet_truncSet {f : Space3 → ℝ} (hf : Measurable f) (n : ℕ) : MeasurableSet (truncSet f n) :=
  (measurableSet_le measurable_norm measurable_const).inter (measurableSet_le hf.abs measurable_const)

theorem isBdd3_trunc {f : Space3 → ℝ} (hf : Measurable f) (n : ℕ) :
    IsBdd3 ((truncSet f n).indicator f) ((n : ℝ) + 1) ((n : ℝ) + 1) where
  meas := hf.indicator (measurableSet_truncSet hf n)
  le x := by
    by_cases hx : x ∈ truncSet f n
    · rw [Set.indicator_of_mem hx]; exact hx.2
    · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
  supp x hx := Set.indicator_of_notMem (fun h => (not_le.2 hx) h.1) _
  posR := by positivity

theorem tendsto_trunc {f : Space3 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (volume : Measure Space3)) :
    Tendsto (fun n => (hf.indicator (measurableSet_truncSet hfm n).nullMeasurableSet).toLp ((truncSet f n).indicator f)) atTop (𝓝 (hf.toLp f)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have := hf.eLpNorm_lt_top
    have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num) this
    simpa using h2.ne
  have h1 : Tendsto (fun n : ℕ => ∫⁻ x, ‖((truncSet f n).indicator f - f) x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    have h0 : ∫⁻ _ : Space3, (0 : ℝ≥0∞) = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence (fun x => ‖f x‖ₑ ^ (2 : ℝ)) (fun n => ?_) (fun n => ?_) hint ?_
    · exact ((hfm.indicator (measurableSet_truncSet hfm n)).sub hfm).enorm.pow_const _
    · refine Eventually.of_forall fun x => ?_
      simp only [Pi.sub_apply]
      by_cases hx : x ∈ truncSet f n
      · rw [Set.indicator_of_mem hx, sub_self]; simp
      · rw [Set.indicator_of_notMem hx, zero_sub, enorm_neg]
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ |f x|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hx : x ∈ truncSet f n :=
        ⟨by linarith [le_max_left ‖x‖ |f x|], by linarith [le_max_right ‖x‖ |f x|]⟩
      rw [Pi.sub_apply, Set.indicator_of_mem hx, sub_self]
      simp
  have h2 := h1.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    ((hfm.indicator (measurableSet_truncSet hfm n)).sub hfm).aestronglyMeasurable]
  simp

theorem eLpNorm_trunc_le {f : Space3 → ℝ} (hfm : Measurable f) (n : ℕ) (p : ℝ≥0∞) :
    eLpNorm ((truncSet f n).indicator f) p (volume : Measure Space3) ≤ eLpNorm f p volume :=
  eLpNorm_indicator_le f (measurableSet_truncSet hfm n).nullMeasurableSet

end NavierStokesPrevalence.RieszBound
