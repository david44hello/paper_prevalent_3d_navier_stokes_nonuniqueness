-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.RieszBound.Conj
public import NavierStokesPrevalence.Analysis.RieszBound.Sphere
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszBound

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! # From the line to space -/

/-- Bounded measurable functions of bounded support in space. -/
structure IsBdd3 (f : Space3 → ℝ) (M R : ℝ) : Prop where
  meas : Measurable f
  le : ∀ x, |f x| ≤ M
  supp : ∀ x, R < ‖x‖ → f x = 0
  posR : 0 < R

theorem IsBdd3.integrable {f : Space3 → ℝ} {M R : ℝ} (hf : IsBdd3 f M R) : Integrable f := by
  have h1 : IntegrableOn f (Metric.closedBall 0 R) :=
    Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne hf.meas.aestronglyMeasurable
      (Eventually.of_forall hf.le)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro x hx
  by_contra hns
  refine hx (hf.supp x ?_)
  rw [mem_closedBall_zero_iff] at hns
  exact not_le.1 hns

theorem IsBdd3.line {f : Space3 → ℝ} {M R : ℝ} (hf : IsBdd3 f M R) {θ : Space3} (hθ : θ ≠ 0) (x : Space3) :
    IsBdd (fun a : ℝ => f (x + a • θ)) M ((R + ‖x‖) / ‖θ‖) := by
  have hn : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have hR := hf.posR
  refine ⟨hf.meas.comp (by fun_prop), fun a => hf.le _, fun a ha => hf.supp _ ?_, by positivity⟩
  rw [div_lt_iff₀ hn] at ha
  have h1 : ‖a • θ‖ ≤ ‖x + a • θ‖ + ‖x‖ := by
    calc ‖a • θ‖ = ‖(x + a • θ) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs] at h1
  linarith

/-- The slab between two planes orthogonal to `θ`. -/
def slab (θ : Space3) : Set Space3 := {x | inner ℝ x θ ∈ Set.Icc (0 : ℝ) 1}

theorem measurableSet_slab (θ : Space3) : MeasurableSet (slab θ) :=
  measurableSet_Icc.preimage (f := fun x : Space3 => inner ℝ x θ) (by fun_prop)

/-- Every line in the direction `θ` spends the same time in the slab. -/
theorem lintegral_slab {θ : Space3} (hθ : θ ≠ 0) (x : Space3) :
    ∫⁻ a : ℝ, (slab θ).indicator 1 (x - a • θ) = ENNReal.ofReal (1 / ‖θ‖ ^ 2) := by
  have hn : 0 < ‖θ‖ ^ 2 := by have := norm_pos_iff.2 hθ; positivity
  have h1 : ∀ a : ℝ, (slab θ).indicator (1 : Space3 → ℝ≥0∞) (x - a • θ)
      = (Set.Icc ((inner ℝ x θ - 1) / ‖θ‖ ^ 2) (inner ℝ x θ / ‖θ‖ ^ 2)).indicator 1 a := by
    intro a
    have hiff : x - a • θ ∈ slab θ ↔ a ∈ Set.Icc ((inner ℝ x θ - 1) / ‖θ‖ ^ 2) (inner ℝ x θ / ‖θ‖ ^ 2) := by
      simp only [slab, Set.mem_ofPred_eq, Set.mem_Icc, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [div_le_iff₀ hn, le_div_iff₀ hn]
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
    by_cases h : x - a • θ ∈ slab θ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.2 h'))]
  simp_rw [h1]
  rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  congr 1
  field_simp
  ring

/-- Integration over space by integration over lines. -/
theorem lintegral_lines {θ : Space3} (hθ : θ ≠ 0) {g : Space3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Space3, (slab θ).indicator 1 x * ∫⁻ a : ℝ, g (x + a • θ) = ENNReal.ofReal (1 / ‖θ‖ ^ 2) * ∫⁻ x, g x := by
  have hi : Measurable ((slab θ).indicator (1 : Space3 → ℝ≥0∞)) := measurable_one.indicator (measurableSet_slab θ)
  have hadd : Measurable fun p : Space3 × ℝ => p.1 + p.2 • θ := by fun_prop
  have hsub : Measurable fun p : ℝ × Space3 => p.2 - p.1 • θ := by fun_prop
  calc ∫⁻ x : Space3, (slab θ).indicator 1 x * ∫⁻ a : ℝ, g (x + a • θ)
      = ∫⁻ x : Space3, ∫⁻ a : ℝ, (slab θ).indicator 1 x * g (x + a • θ) := by
        refine lintegral_congr fun x => ?_
        have hm : Measurable fun a : ℝ => g (x + a • θ) := hg.comp (by fun_prop)
        rw [lintegral_const_mul _ hm]
    _ = ∫⁻ a : ℝ, ∫⁻ x : Space3, (slab θ).indicator 1 x * g (x + a • θ) :=
        lintegral_lintegral_swap ((hi.comp measurable_fst).mul (hg.comp hadd)).aemeasurable
    _ = ∫⁻ a : ℝ, ∫⁻ x : Space3, (slab θ).indicator 1 (x - a • θ) * g x := by
        refine lintegral_congr fun a => ?_
        rw [← lintegral_sub_right_eq_self _ (a • θ)]
        simp only [sub_add_cancel]
    _ = ∫⁻ x : Space3, ∫⁻ a : ℝ, (slab θ).indicator 1 (x - a • θ) * g x :=
        lintegral_lintegral_swap ((hi.comp hsub).mul (hg.comp measurable_snd)).aemeasurable
    _ = ∫⁻ x : Space3, ENNReal.ofReal (1 / ‖θ‖ ^ 2) * g x := by
        refine lintegral_congr fun x => ?_
        have hm : Measurable fun a : ℝ => (slab θ).indicator (1 : Space3 → ℝ≥0∞) (x - a • θ) := hi.comp (by fun_prop)
        rw [lintegral_mul_const _ hm, lintegral_slab hθ]
    _ = _ := lintegral_const_mul _ hg

/-- The truncated Hilbert transform in the direction `θ`. -/
noncomputable def dirH (a b : ℝ) (f : Space3 → ℝ) (θ x : Space3) : ℝ := ∫ s : ℝ, f (x - s • θ) * dker a b s

theorem measurable_dirH (a b : ℝ) {f : Space3 → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry fun (x θ : Space3) => dirH a b f θ x) := by
  have h1 : StronglyMeasurable (Function.uncurry fun (p : Space3 × Space3) (s : ℝ) => f (p.1 - s • p.2) * dker a b s) := by
    refine Measurable.stronglyMeasurable (Measurable.mul (hf.comp ?_) ((measurable_dker a b).comp measurable_snd))
    fun_prop
  exact h1.integral_prod_right.measurable

/-- The directional transforms are bounded in `L^{5/3}(ℝ³)`, uniformly in the direction and the truncation. -/
theorem lintegral_dirH_le {f : Space3 → ℝ} {M R : ℝ} (hf : IsBdd3 f M R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {θ : Space3} (hθ : θ ≠ 0) :
    ∫⁻ x, ‖dirH a b f θ x‖ₑ ^ (5 / 3 : ℝ) ≤ 4800 * ∫⁻ x, ‖f x‖ₑ ^ (5 / 3 : ℝ) := by
  have hn : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  set L : ℝ≥0∞ := ENNReal.ofReal (1 / ‖θ‖ ^ 2) with hL
  have hL0 : L ≠ 0 := by rw [hL, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hLt : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hHm : Measurable fun x => ‖dirH a b f θ x‖ₑ ^ (5 / 3 : ℝ) :=
    ((measurable_dirH a b hf.meas).comp measurable_prodMk_right).enorm.pow_const _
  have hfm : Measurable fun x => ‖f x‖ₑ ^ (5 / 3 : ℝ) := hf.meas.enorm.pow_const _
  have hline : ∀ x : Space3, ∫⁻ t : ℝ, ‖dirH a b f θ (x + t • θ)‖ₑ ^ (5 / 3 : ℝ)
      ≤ 4800 * ∫⁻ t : ℝ, ‖f (x + t • θ)‖ₑ ^ (5 / 3 : ℝ) := by
    intro x
    refine le_trans (le_of_eq ?_) (lintegral_conv_dker_le (hf.line hθ x) ha hb)
    refine lintegral_congr fun t => ?_
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only []
    congr 2
    rw [sub_smul]; abel
  have hmain : L * ∫⁻ x, ‖dirH a b f θ x‖ₑ ^ (5 / 3 : ℝ) ≤ L * (4800 * ∫⁻ x, ‖f x‖ₑ ^ (5 / 3 : ℝ)) := by
    rw [← lintegral_lines hθ hHm]
    calc ∫⁻ x : Space3, (slab θ).indicator 1 x * ∫⁻ t : ℝ, ‖dirH a b f θ (x + t • θ)‖ₑ ^ (5 / 3 : ℝ)
        ≤ ∫⁻ x : Space3, 4800 * ((slab θ).indicator 1 x * ∫⁻ t : ℝ, ‖f (x + t • θ)‖ₑ ^ (5 / 3 : ℝ)) := by
          refine lintegral_mono fun x => ?_
          rw [mul_left_comm]
          exact mul_le_mul_right (hline x) _
      _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num), lintegral_lines hθ hfm, mul_left_comm]
  exact (ENNReal.mul_le_mul_iff_right hL0 hLt).1 hmain

end NavierStokesPrevalence.RieszBound
