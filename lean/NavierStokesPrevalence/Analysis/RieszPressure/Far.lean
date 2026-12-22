-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.RieszPressure.Extension
public import NavierStokesPrevalence.Analysis.RieszPressure.Kernel
public import NavierStokesPrevalence.Analysis.RieszPressure.Dyadic
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszPressure

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The far estimate in `L² ∩ L¹` and in `L^{5/3}` -/

/-- `m` is homogeneous of degree zero and smooth away from the origin. -/
structure IsHomogeneousSymbol (m : Space3 → ℂ) (B : ℝ) : Prop where
  symbol : IsSymbol m B
  homog : ∀ (c : ℝ) (ξ : Space3), 0 < c → m (c • ξ) = m ξ
  smooth : ∀ ξ : Space3, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ

theorem exists_abs_inner_mult_le {m : Space3 → ℂ} {B : ℝ} (hm : IsHomogeneousSymbol m B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : ℝ) (f g : L2Scalar), 0 < R → Integrable f (volume : Measure Space3) → Integrable g (volume : Measure Space3) →
      (∀ᵐ y : Space3, y ∈ Metric.ball (0 : Space3) (2 * R) → f y = 0) → (∀ᵐ x : Space3, x ∉ Metric.ball (0 : Space3) R → g x = 0) →
      Integrable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |f y|) →
      |inner ℝ g (mult m f)| ≤ D * (∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f y|) * ∫ x : Space3, |g x| := by
  obtain ⟨D, hD, hK⟩ := exists_truncSym_kernel_bound hm.smooth
  refine ⟨8 * D, by positivity, fun R f g hR hf hg hf0 hg0 hint => ?_⟩
  have hlim : Tendsto (fun N => mult (truncSym m N) f) atTop (𝓝 (mult m f)) := by
    refine tendsto_mult (B := B) (Eventually.of_forall fun N => isSymbol_truncSym hm.symbol hm.homog N) hm.symbol ?_ f
    have h0 : ∀ᵐ ξ : Space3, ξ ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with ξ hξ using tendsto_truncSym hm.homog hξ
  have hlim2 : Tendsto (fun N => |inner ℝ g (mult (truncSym m N) f)|) atTop (𝓝 |inner ℝ g (mult m f)|) :=
    (tendsto_const_nhds.inner hlim).abs
  exact le_of_tendsto hlim2 (Eventually.of_forall fun N =>
    abs_inner_mult_le (isSymbol_truncSym hm.symbol hm.homog N) (integrable_truncSym hm.smooth N) (hK N) hR f g hf hg hf0 hg0 hint)

/-- The far estimate for square-integrable and integrable functions. -/
theorem exists_far_L2 {m : Space3 → ℂ} {B : ℝ} (hm : IsHomogeneousSymbol m B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : ℝ) (f : L2Scalar), 0 < R → Integrable f (volume : Measure Space3) →
      (∀ᵐ y : Space3, y ∈ Metric.ball (0 : Space3) (2 * R) → f y = 0) → Integrable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |f y|) →
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)), |mult m f x| ≤ D * ∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f y| := by
  obtain ⟨D, hD, hK⟩ := exists_abs_inner_mult_le hm
  refine ⟨D, hD, fun R f hR hf hf0 hint => ?_⟩
  set M := D * ∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f y| with hM
  set h := mult m f with hh
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) R)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hhint : Integrable h (volume.restrict (Metric.ball (0 : Space3) R)) :=
    ((Lp.memLp h).restrict _).integrable (by norm_num)
  have key : ∀ s, MeasurableSet s → |∫ x in s, h x ∂(volume.restrict (Metric.ball (0 : Space3) R))| ≤
      ∫ _ in s, M ∂(volume.restrict (Metric.ball (0 : Space3) R)) := by
    intro s hs
    have hsB : MeasurableSet (s ∩ Metric.ball (0 : Space3) R) := hs.inter measurableSet_ball
    have hsfin : volume (s ∩ Metric.ball (0 : Space3) R) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    rw [Measure.restrict_restrict hs]
    set g : L2Scalar := indicatorConstLp 2 hsB hsfin (1 : ℝ) with hg
    have hgae : g =ᵐ[volume] (s ∩ Metric.ball (0 : Space3) R).indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hg1 : ∫ x in s ∩ Metric.ball (0 : Space3) R, h x = inner ℝ g h := (L2.inner_indicatorConstLp_one hsB hsfin h).symm
    have hgint : Integrable g (volume : Measure Space3) :=
      ((integrable_indicator_iff hsB).2 (integrableOn_const hsfin)).congr hgae.symm
    have hg0 : ∀ᵐ x : Space3, x ∉ Metric.ball (0 : Space3) R → g x = 0 := by
      filter_upwards [hgae] with x hx hxR
      rw [hx, Set.indicator_of_notMem fun hmem => hxR hmem.2]
    have hg2 : ∫ x : Space3, |g x| = (volume (s ∩ Metric.ball (0 : Space3) R)).toReal := by
      have : (fun x : Space3 => |g x|) =ᵐ[volume] (s ∩ Metric.ball (0 : Space3) R).indicator fun _ => (1 : ℝ) := by
        filter_upwards [hgae] with x hx
        rw [hx]
        by_cases hxs : x ∈ s ∩ Metric.ball (0 : Space3) R
        · simp [Set.indicator_of_mem hxs]
        · simp [Set.indicator_of_notMem hxs]
      rw [integral_congr_ae this, integral_indicator hsB, setIntegral_const]
      simp [Measure.real]
    rw [hg1, setIntegral_const, Measure.real, ← hg2, smul_eq_mul, mul_comm]
    exact hK R f g hR hf hgint hf0 hg0 hint
  have h1 : (fun x => h x) ≤ᵐ[volume.restrict (Metric.ball (0 : Space3) R)] fun _ => M :=
    ae_le_of_forall_setIntegral_le hhint (integrable_const M) fun s hs _ => (le_abs_self _).trans (key s hs)
  have h2 : (fun x => -h x) ≤ᵐ[volume.restrict (Metric.ball (0 : Space3) R)] fun _ => M :=
    ae_le_of_forall_setIntegral_le hhint.neg (integrable_const M) fun s hs _ => by
      rw [integral_neg]
      exact (neg_le_abs _).trans (key s hs)
  filter_upwards [h1, h2] with x h3 h4
  exact abs_le.2 ⟨by linarith, h3⟩

/-- The far estimate for the extension to `L^{5/3}`. -/
theorem exists_far_L53 {m : Space3 → ℂ} {B : ℝ} (hm : IsHomogeneousSymbol m B)
    (S : L53Scalar →L[ℝ] L53Scalar) (hS : ∀ (f : L2Scalar) (h : L53Scalar), h =ᵐ[volume] f → S h =ᵐ[volume] mult m f) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : ℝ) (f : L53Scalar), 0 < R →
      (∀ᵐ y : Space3, y ∈ Metric.ball (0 : Space3) (2 * R) → f y = 0) → Integrable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |f y|) →
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)), |S f x| ≤ D * ∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f y| := by
  obtain ⟨D, hD, hK⟩ := exists_far_L2 hm
  refine ⟨2 * D, by positivity, fun R f hR hf0 hint => ?_⟩
  obtain ⟨s, hs, hsf, hlim⟩ := exists_simple_approx (Lp.memLp f)
  set f₂ : ℕ → L2Scalar := fun n => (hs n 2).toLp with hf₂
  set f₃ : ℕ → L53Scalar := fun n => (hs n _).toLp with hf₃
  have hf₂s : ∀ n, f₂ n =ᵐ[volume] s n := fun n => (hs n 2).coeFn_toLp
  have hf₃s : ∀ n, f₃ n =ᵐ[volume] s n := fun n => (hs n _).coeFn_toLp
  have hSeq : ∀ n, S (f₃ n) =ᵐ[volume] mult m (f₂ n) := fun n => hS _ _ ((hf₃s n).trans (hf₂s n).symm)
  have hdom : ∀ n, ∀ᵐ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f₂ n y| ≤ 2 * (‖y‖ ^ (-(3 : ℝ)) * |f y|) := by
    intro n
    filter_upwards [hf₂s n, hsf] with y h1 h2
    have h3 : (0 : ℝ) ≤ ‖y‖ ^ (-(3 : ℝ)) := by positivity
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left (h2 n) h3]
  have hint₂ : ∀ n, Integrable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |f₂ n y|) := by
    intro n
    refine (hint.const_mul 2).mono' ?_ ?_
    · have h1 : Measurable fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) := by fun_prop
      exact h1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (f₂ n)).norm
    · filter_upwards [hdom n] with y h1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact h1
  have hbd : ∀ n, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)), |S (f₃ n) x| ≤ 2 * D * ∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f y| := by
    intro n
    have h1 := hK R (f₂ n) hR (((memLp_one_iff_integrable.1 (hs n 1))).congr (hf₂s n).symm) (by
      filter_upwards [hf₂s n, hsf, hf0] with y h1 h2 h3 h4
      have h5 := h2 n
      rw [h3 h4, abs_zero, mul_zero] at h5
      rw [h1]
      exact abs_nonpos_iff.1 h5) (hint₂ n)
    filter_upwards [h1, ae_restrict_of_ae (hSeq n)] with x h2 h3
    rw [h3]
    refine h2.trans ?_
    have h4 : ∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f₂ n y| ≤ 2 * ∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f y| := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hint₂ n) (hint.const_mul 2) (hdom n)
    nlinarith
  have hf₃lim : Tendsto f₃ atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hlim.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hf₃s n] with x hx
    simp only [Pi.sub_apply, hx]
  have hSlim : Tendsto (fun n => S (f₃ n)) atTop (𝓝 (S f)) := (S.continuous.tendsto f).comp hf₃lim
  have hmeas : TendstoInMeasure volume (fun n => (S (f₃ n) : Space3 → ℝ)) atTop (S f) := tendstoInMeasure_of_tendsto_Lp hSlim
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae hns, ae_all_iff.2 hbd] with x h1 h2
  exact le_of_tendsto h1.abs (Eventually.of_forall fun k => h2 (ns k))

end NavierStokesPrevalence.RieszPressure
