-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib.Basic.Real.Sign
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszBound

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! # The average of signs over directions -/

/-- The directions: the unit ball with Lebesgue measure. -/
noncomputable def dirMeas : Measure Space3 := volume.restrict (Metric.ball (0 : Space3) 1)

instance : IsFiniteMeasure dirMeas := by
  unfold dirMeas
  exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

theorem ae_norm_le_one : ∀ᵐ θ ∂dirMeas, ‖θ‖ ≤ 1 := by
  refine (ae_restrict_mem measurableSet_ball).mono fun θ hθ => ?_
  exact (mem_ball_zero_iff.1 hθ).le

theorem ae_ne_zero : ∀ᵐ θ ∂dirMeas, θ ≠ 0 := by
  refine ae_restrict_of_ae ?_
  exact Measure.ae_ne volume 0

theorem measurePreserving_isometry (U : Space3 ≃ₗᵢ[ℝ] Space3) : MeasurePreserving U dirMeas dirMeas := by
  have h1 := U.measurePreserving.restrict_preimage (s := Metric.ball (0 : Space3) 1) measurableSet_ball
  have h2 : U ⁻¹' Metric.ball (0 : Space3) 1 = Metric.ball (0 : Space3) 1 := by
    ext x; simp
  rwa [h2] at h1

theorem integral_isometry (U : Space3 ≃ₗᵢ[ℝ] Space3) (g : Space3 → ℝ) : ∫ θ, g (U θ) ∂dirMeas = ∫ θ, g θ ∂dirMeas :=
  (measurePreserving_isometry U).integral_comp U.toHomeomorph.measurableEmbedding g

theorem sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- The sign average `∫ ⟨θ, a⟩ sgn ⟨θ, e⟩ dθ`. -/
noncomputable def signAvg (a e : Space3) : ℝ := ∫ θ, inner ℝ θ a * Real.sign (inner ℝ θ e) ∂dirMeas

theorem measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem abs_sign_le (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

theorem integrable_signAvg (a e : Space3) : Integrable (fun θ : Space3 => inner ℝ θ a * Real.sign (inner ℝ θ e)) dirMeas := by
  refine Integrable.of_bound (C := ‖a‖) ?_ ?_
  · refine Measurable.aestronglyMeasurable (Measurable.mul (by fun_prop) (measurable_sign.comp (by fun_prop)))
  · refine ae_norm_le_one.mono fun θ hθ => ?_
    rw [norm_mul]
    calc ‖inner ℝ θ a‖ * ‖Real.sign (inner ℝ θ e)‖ ≤ (‖θ‖ * ‖a‖) * 1 := by
          gcongr
          · exact norm_inner_le_norm θ a
          · exact abs_sign_le _
      _ ≤ (1 * ‖a‖) * 1 := by gcongr
      _ = ‖a‖ := by ring

theorem signAvg_isometry (U : Space3 ≃ₗᵢ[ℝ] Space3) (a e : Space3) : signAvg (U a) (U e) = signAvg a e := by
  unfold signAvg
  rw [← integral_isometry U]
  simp only [LinearIsometryEquiv.inner_map_map]

theorem signAvg_orthogonal {a e : Space3} (h : inner ℝ a e = 0) : signAvg a e = 0 := by
  have h1 := signAvg_isometry (Submodule.reflection (ℝ ∙ a)ᗮ) a e
  have ha : Submodule.reflection (ℝ ∙ a)ᗮ a = -a := Submodule.reflection_orthogonalComplement_singleton_eq_neg a
  have he : Submodule.reflection (ℝ ∙ a)ᗮ e = e :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)
  rw [ha, he] at h1
  have h2 : signAvg (-a) e = - signAvg a e := by
    unfold signAvg
    rw [← integral_neg]
    simp only [inner_neg_right, neg_mul]
  linarith

theorem signAvg_add (a b e : Space3) : signAvg (a + b) e = signAvg a e + signAvg b e := by
  unfold signAvg
  rw [← integral_add (integrable_signAvg a e) (integrable_signAvg b e)]
  simp only [inner_add_right, add_mul]

theorem signAvg_smul (c : ℝ) (a e : Space3) : signAvg (c • a) e = c * signAvg a e := by
  unfold signAvg
  rw [← integral_const_mul]
  simp only [real_inner_smul_right, mul_assoc]

theorem signAvg_unit {e e' : Space3} (h : ‖e‖ = 1) (h' : ‖e'‖ = 1) : signAvg e e = signAvg e' e' := by
  have h1 := signAvg_isometry (Submodule.reflection (ℝ ∙ (e - e'))ᗮ) e e
  rw [Submodule.reflection_sub (h.trans h'.symm)] at h1
  exact h1.symm

theorem signAvg_smul_right {c : ℝ} (hc : 0 < c) (a e : Space3) : signAvg a (c • e) = signAvg a e := by
  unfold signAvg
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [real_inner_smul_right]
  congr 1
  rcases lt_trichotomy (inner ℝ θ e) 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hc h)]
  · rw [h, mul_zero]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hc h)]

/-- The normalizing constant. -/
noncomputable def signConst : ℝ := signAvg (basis3 0) (basis3 0)

theorem norm_basis3 (i : Fin 3) : ‖basis3 i‖ = 1 := by simp [basis3]

theorem inner_basis3 (x : Space3) (i : Fin 3) : inner ℝ x (basis3 i) = x i := by
  simp [basis3, EuclideanSpace.inner_single_right]

theorem signConst_pos : 0 < signConst := by
  unfold signConst signAvg
  have h0 : ∀ θ : Space3, inner ℝ θ (basis3 0) * Real.sign (inner ℝ θ (basis3 0)) = |θ 0| := by
    intro θ
    rw [inner_basis3, mul_comm, sign_mul_self_eq_abs]
  have hi := integrable_signAvg (basis3 0) (basis3 0)
  simp only [h0] at hi ⊢
  rw [integral_pos_iff_support_of_nonneg (fun θ => abs_nonneg _) hi]
  have hopen : IsOpen ({θ : Space3 | θ 0 ≠ 0} ∩ Metric.ball 0 1) :=
    (isOpen_ne_fun (by fun_prop) continuous_const).inter Metric.isOpen_ball
  have hne : ({θ : Space3 | θ 0 ≠ 0} ∩ Metric.ball 0 1).Nonempty := by
    refine ⟨(1 / 2 : ℝ) • basis3 0, ?_, ?_⟩
    · simp [basis3]
    · rw [mem_ball_zero_iff, norm_smul, norm_basis3]; norm_num
  have hpos := hopen.measure_pos (volume : Measure Space3) hne
  rw [dirMeas, Measure.restrict_apply' measurableSet_ball]
  refine hpos.trans_le (measure_mono fun θ hθ => ⟨?_, hθ.2⟩)
  exact abs_ne_zero.2 hθ.1

/-- The averaged signs give the symbol `ξ_j / |ξ|`. -/
theorem signAvg_basis (j : Fin 3) {ξ : Space3} (hξ : ξ ≠ 0) : signAvg (basis3 j) ξ = signConst * (ξ j / ‖ξ‖) := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set e : Space3 := ‖ξ‖⁻¹ • ξ with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 : signAvg (basis3 j) ξ = signAvg (basis3 j) e := (signAvg_smul_right (inv_pos.2 hn) _ _).symm
  set c : ℝ := inner ℝ (basis3 j) e with hc
  have hc2 : c = ξ j / ‖ξ‖ := by
    rw [hc, real_inner_comm, inner_basis3, he, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have h2 : basis3 j = c • e + (basis3 j - c • e) := by abel
  have h3 : inner ℝ (basis3 j - c • e) e = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he1, ← hc]; ring
  rw [h1, h2, signAvg_add, signAvg_orthogonal h3, signAvg_smul, signAvg_unit he1 (norm_basis3 0), hc2, signConst]
  ring

end NavierStokesPrevalence.RieszBound
