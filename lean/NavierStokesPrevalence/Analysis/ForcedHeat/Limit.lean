-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.ForcedHeat.Abstract
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ForcedHeat

open scoped Topology ENNReal
open MeasureTheory Filter Set ContinuousLinearMap

/-! # Limits of the truncated problems -/

section Lemmas
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

omit [InnerProductSpace ℝ K] in
/-- Continuous functions are square-integrable on bounded intervals. -/
theorem memLp_two_Ioo_of_continuous {f : ℝ → K} (hf : Continuous f) (σ S : ℝ) :
    MemLp f 2 (volume.restrict (Ioo σ S)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc σ S) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → K} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

theorem integrable_inner_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → K} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun t => inner ℝ (f t) (g t)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2]

/-- Integrals of inner products over a subset are continuous in `L²`. -/
theorem tendsto_setIntegral_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : ℕ → Lp K 2 μ}
    {a₀ b₀ : Lp K 2 μ} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) (s : Set α) :
    Tendsto (fun n => ∫ t in s, inner ℝ (a n t) (b n t) ∂μ) atTop (𝓝 (∫ t in s, inner ℝ (a₀ t) (b₀ t) ∂μ)) := by
  have key : ∀ f g : Lp K 2 μ, ∫ t in s, inner ℝ (f t) (g t) ∂μ =
      inner ℝ (LpToLpRestrictCLM α K ℝ μ 2 s f) (LpToLpRestrictCLM α K ℝ μ 2 s g) := by
    intro f g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ s f, LpToLpRestrictCLM_coeFn ℝ s g] with t h1 h2
    rw [h1, h2]
  simp_rw [key]
  exact (((LpToLpRestrictCLM α K ℝ μ 2 s).continuous.tendsto _).comp ha).inner
    (((LpToLpRestrictCLM α K ℝ μ 2 s).continuous.tendsto _).comp hb)

/-- A sequence controlled by two Cauchy sequences is Cauchy. -/
theorem cauchySeq_of_dist_le_add {A B C : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace C]
    {a : ℕ → A} {b : ℕ → B} {c : ℕ → C} (hb : CauchySeq b) (hc : CauchySeq c)
    (h : ∀ n m, n ≤ m → dist (a m) (a n) ≤ dist (b m) (b n) + dist (c m) (c n)) : CauchySeq a := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N₁, h₁⟩ := Metric.cauchySeq_iff.1 hb (ε / 2) (half_pos hε)
  obtain ⟨N₂, h₂⟩ := Metric.cauchySeq_iff.1 hc (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  have h3 := h₁ m (le_trans (le_max_left _ _) hm) _ (le_max_left N₁ N₂)
  have h4 := h₂ m (le_trans (le_max_right _ _) hm) _ (le_max_right N₁ N₂)
  have := h _ m hm
  linarith

theorem le_add_of_sq_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 ≤ b ^ 2 + c ^ 2) : a ≤ b + c := by
  refine le_of_sq_le_sq ?_ (add_nonneg hb hc)
  nlinarith [mul_nonneg hb hc]

theorem intervalIntegral_eq_Ioo {f : ℝ → ℝ} {σ t : ℝ} (h : σ ≤ t) :
    ∫ s in σ..t, f s = ∫ s in Ioo σ t, f s := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]

/-- Truncated continuous approximations of a square-integrable forcing. -/
theorem exists_approx_forcing [CompleteSpace K] {Q : ℕ → K →L[ℝ] K} (hQn : ∀ (n : ℕ) (y : K), ‖Q n y‖ ≤ ‖y‖)
    (hQt : ∀ y : K, Tendsto (fun n => Q n y) atTop (𝓝 y)) {μ : Measure ℝ} [μ.Regular] {g : ℝ → K} (hg : MemLp g 2 μ) :
    ∃ gn : ℕ → ℝ → K, (∀ n, Continuous (gn n)) ∧
      Tendsto (fun n => eLpNorm ((fun t => Q n (gn n t)) - g) 2 μ) atTop (𝓝 0) := by
  have hε : ∀ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 := fun n => by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  choose gn _ hgn2 hgn3 hgn4 using fun n : ℕ =>
    hg.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top (hε n)
  refine ⟨gn, hgn3, ?_⟩
  -- strong convergence of the truncations of `g`
  have hdom : Tendsto (fun n => eLpNorm ((fun t => Q n (g t)) - g) 2 μ) atTop (𝓝 0) := by
    have hint : Tendsto (fun n => ∫⁻ t, ‖Q n (g t) - g t‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 (∫⁻ _t, 0 ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun t => (2 * ‖g t‖ₑ) ^ (2 : ℝ)) (fun n => ?_)
        (fun n => ae_of_all _ fun t => ?_) ?_ (ae_of_all _ fun t => ?_)
      · exact (((Q n).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable).sub hg.aestronglyMeasurable).enorm.pow_const _
      · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ‖Q n (g t) - g t‖ₑ ≤ ‖Q n (g t)‖ₑ + ‖g t‖ₑ := enorm_sub_le
          _ ≤ ‖g t‖ₑ + ‖g t‖ₑ := by
            gcongr
            exact enorm_le_iff_norm_le.2 (hQn n (g t))
          _ = 2 * ‖g t‖ₑ := (two_mul _).symm
      · have h1 : ∀ t, (2 * ‖g t‖ₑ) ^ (2 : ℝ) = 2 ^ (2 : ℝ) * ‖g t‖ₑ ^ (2 : ℝ) := fun t =>
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        simp_rw [h1]
        rw [lintegral_const_mul' _ _ (by simp)]
        have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hg
        exact ENNReal.mul_ne_top (by simp) (by simpa using h2.ne)
      · have h1 : Tendsto (fun n => ‖Q n (g t) - g t‖ₑ) atTop (𝓝 0) := by
          have := ((hQt (g t)).sub_const (g t)).enorm
          simpa using this
        have h2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto (0 : ℝ≥0∞) |>.comp h1
        simpa [Function.comp_def] using h2
    have h3 : ∀ n, eLpNorm ((fun t => Q n (g t)) - g) 2 μ = (∫⁻ t, ‖Q n (g t) - g t‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      intro n
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (((Q n).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable).sub hg.aestronglyMeasurable)]
      simp
    simp_rw [h3]
    have h4 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _ |>.comp hint
    simpa [Function.comp_def] using h4
  have hsmall : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  have hsum := hsmall.add hdom
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  have hQg := (Q n).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hQgn := (Q n).continuous.comp_aestronglyMeasurable (hgn4 n).aestronglyMeasurable
  have hsplit : (fun t => Q n (gn n t)) - g = (fun t => Q n (gn n t - g t)) + ((fun t => Q n (g t)) - g) := by
    ext t
    simp
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ le_rfl)
  calc eLpNorm (fun t => Q n (gn n t - g t)) 2 μ ≤ eLpNorm (g - gn n) 2 μ := by
        refine eLpNorm_mono ((Q n).continuous.comp_aestronglyMeasurable ((hgn4 n).aestronglyMeasurable.sub hg.aestronglyMeasurable)) fun t => ?_
        refine (hQn n _).trans ?_
        rw [Pi.sub_apply, norm_sub_rev]
    _ ≤ _ := hgn2 n

end Lemmas

end NavierStokesPrevalence.ForcedHeat
