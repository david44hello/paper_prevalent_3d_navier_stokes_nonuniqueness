-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.RieszPressure.Extension
public import NavierStokesPrevalence.Analysis.RieszPressure.Slices
public import NavierStokesPrevalence.Analysis.RieszPressure.Equation
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszPressure

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The laws of the double Riesz transform of a tensor -/

/-- `P` acts on `L² + L^{5/3}` as the operator `A` on `L²` and as a bounded operator on `L^{5/3}`. -/
structure IsRieszComponent (A : L2Scalar →L[ℝ] L2Scalar) (B D : ℝ) (P : (Space3 → ℝ) → Space3 → ℝ) : Prop where
  posB : 0 < B
  posD : 0 < D
  bound2 : ∀ f : L2Scalar, ‖A f‖ ≤ ‖f‖
  onL2 : ∀ (f : Space3 → ℝ) (g : L2Scalar), f =ᵐ[volume] g → P f =ᵐ[volume] A g
  onL53 : ∀ f : Space3 → ℝ, MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) →
    MemLp (P f) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) ∧
      eLpNorm (P f) ((5 : ℝ≥0∞) / 3) volume ≤ ENNReal.ofReal B * eLpNorm f ((5 : ℝ≥0∞) / 3) volume
  far : ∀ (R : ℝ) (f : Space3 → ℝ), 0 < R → MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) →
    (∀ y ∈ Metric.ball (0 : Space3) (2 * R), f y = 0) → Integrable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |f y|) →
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)), |P f x| ≤ D * ∫ y : Space3, ‖y‖ ^ (-(3 : ℝ)) * |f y|
  add : ∀ f g : Space3 → ℝ, (MemLp f 2 (volume : Measure Space3) ∨ MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
    (MemLp g 2 (volume : Measure Space3) ∨ MemLp g ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
    P (fun x => f x + g x) =ᵐ[volume] fun x => P f x + P g x
  smul : ∀ (c : ℝ) (f : Space3 → ℝ), (MemLp f 2 (volume : Measure Space3) ∨ MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
    P (fun x => c * f x) =ᵐ[volume] fun x => c * P f x

/-- The family of components of the double Riesz transform. -/
def IsRieszFamily (B D : Fin 3 → Fin 3 → ℝ) (P : Fin 3 → Fin 3 → (Space3 → ℝ) → Space3 → ℝ) : Prop :=
  ∀ i k, IsRieszComponent (mult (rieszSym i k)) (B i k) (D i k) (P i k)

/-- The double Riesz transform of a tensor. -/
noncomputable def rieszSum (P : Fin 3 → Fin 3 → (Space3 → ℝ) → Space3 → ℝ) (F : Space3 → Fin 3 → Fin 3 → ℝ) (x : Space3) : ℝ :=
  ∑ i, ∑ k, P i k (fun y => F y i k) x

theorem tensorNormSq_nonneg (M : Fin 3 → Fin 3 → ℝ) : 0 ≤ tensorNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_tensorNormSq (M : Fin 3 → Fin 3 → ℝ) (i k : Fin 3) : M i k ^ 2 ≤ tensorNormSq M :=
  (Finset.single_le_sum (f := fun k => M i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun i => ∑ k, M i k ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem abs_le_sqrt_tensorNormSq (M : Fin 3 → Fin 3 → ℝ) (i k : Fin 3) : |M i k| ≤ Real.sqrt (tensorNormSq M) :=
  Real.abs_le_sqrt (sq_le_tensorNormSq M i k)

theorem integral_abs_rpow_eq {f : Space3 → ℝ} (hf : MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) :
    ∫ x : Space3, |f x| ^ ((5 : ℝ) / 3) = (eLpNorm f ((5 : ℝ≥0∞) / 3) volume).toReal ^ ((5 : ℝ) / 3) := by
  have h1 := hf.eLpNorm_eq_integral_rpow_norm five_thirds_ne_zero five_thirds_ne_top
  rw [five_thirds_toReal] at h1
  have h2 : 0 ≤ ∫ x : Space3, ‖f x‖ ^ ((5 : ℝ) / 3) := integral_nonneg fun x => by positivity
  rw [h1, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul h2, inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  simp only [Real.norm_eq_abs]

theorem memLp_sqrt_tensorNormSq {F : Space3 → Fin 3 → Fin 3 → ℝ} {q : ℝ≥0∞}
    (hF : ∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) q (volume : Measure Space3)) :
    MemLp (fun x => Real.sqrt (tensorNormSq (F x))) q (volume : Measure Space3) := by
  have h1 : MemLp (fun x => ∑ i, ∑ k, |F x i k|) q (volume : Measure Space3) :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ => (hF i k).abs
  refine h1.mono ?_ (Eventually.of_forall fun x => ?_)
  · refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (hF i k).aestronglyMeasurable.pow 2
  · have h2 : 0 ≤ ∑ i, ∑ k, |F x i k| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h2, Real.sqrt_le_left h2]
    have h3 : ∀ i, ∑ k, F x i k ^ 2 ≤ (∑ k, |F x i k|) ^ 2 := by
      intro i
      calc ∑ k, F x i k ^ 2 = ∑ k, |F x i k| ^ 2 := Finset.sum_congr rfl fun k _ => (sq_abs _).symm
        _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => abs_nonneg _
    exact (Finset.sum_le_sum fun i _ => h3 i).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _)

section Family

variable {B D : Fin 3 → Fin 3 → ℝ} {P : Fin 3 → Fin 3 → (Space3 → ℝ) → Space3 → ℝ}

theorem IsRieszFamily.sum_onL2 (hP : IsRieszFamily B D P) {F : Space3 → Fin 3 → Fin 3 → ℝ} {f : Fin 3 → Fin 3 → L2Scalar}
    (hf : ∀ i k, (fun x => F x i k) =ᵐ[volume] f i k) :
    rieszSum P F =ᵐ[volume] fun x => ∑ i, ∑ k, mult (rieszSym i k) (f i k) x := by
  have h1 : ∀ᵐ x : Space3, ∀ i k, P i k (fun y => F y i k) x = mult (rieszSym i k) (f i k) x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => (hP i k).onL2 _ _ (hf i k)
  filter_upwards [h1] with x hx
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hx i k

/-- The bound in `L²`. -/
theorem IsRieszFamily.memLp_two (hP : IsRieszFamily B D P) {F : Space3 → Fin 3 → Fin 3 → ℝ}
    (hF : ∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) 2 (volume : Measure Space3)) :
    MemLp (rieszSum P F) 2 (volume : Measure Space3) ∧ ∫ x : Space3, (rieszSum P F x) ^ 2 ≤ 9 * ∫ x : Space3, tensorNormSq (F x) := by
  set f : Fin 3 → Fin 3 → L2Scalar := fun i k => (hF i k).toLp with hf
  have hfae : ∀ i k, f i k =ᵐ[volume] fun x => F x i k := fun i k => (hF i k).coeFn_toLp
  have h1 := hP.sum_onL2 (f := f) fun i k => (hfae i k).symm
  have hm : ∀ i k, MemLp (mult (rieszSym i k) (f i k)) 2 (volume : Measure Space3) := fun i k => Lp.memLp _
  have h2 : MemLp (fun x => ∑ i, ∑ k, mult (rieszSym i k) (f i k) x) 2 (volume : Measure Space3) :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ => hm i k
  have h3 : MemLp (rieszSum P F) 2 (volume : Measure Space3) := h2.ae_eq h1.symm
  have hsq : ∀ v : L2Scalar, ∫ x : Space3, v x ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [RCLike.inner_apply, conj_trivial, sq]
  have h4 : ∀ i k, ∫ x : Space3, mult (rieszSym i k) (f i k) x ^ 2 ≤ ∫ x : Space3, F x i k ^ 2 := by
    intro i k
    have h5 : ∫ x : Space3, F x i k ^ 2 = ∫ x : Space3, f i k x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hfae i k] with x hx
      rw [hx]
    rw [h5, hsq, hsq]
    have := (hP i k).bound2 (f i k)
    gcongr
  refine ⟨h3, ?_⟩
  have h6 : ∫ x : Space3, tensorNormSq (F x) = ∑ i, ∑ k, ∫ x : Space3, F x i k ^ 2 := by
    unfold tensorNormSq
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hF i k).integrable_sq]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => (hF i k).integrable_sq
  have hint : Integrable (fun x : Space3 => ∑ i, ∑ k, mult (rieszSym i k) (f i k) x ^ 2) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hm i k).integrable_sq
  calc ∫ x : Space3, (rieszSum P F x) ^ 2 ≤ ∫ x : Space3, 9 * ∑ i, ∑ k, mult (rieszSym i k) (f i k) x ^ 2 := by
        refine integral_mono_ae h3.integrable_sq (hint.const_mul 9) ?_
        filter_upwards [h1] with x hx
        rw [hx]
        have e1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun i => ∑ k, mult (rieszSym i k) (f i k) x)
        have e2 := fun i => sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun k => mult (rieszSym i k) (f i k) x)
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at e1 e2
        refine e1.trans ?_
        calc _ ≤ 3 * ∑ i, 3 * ∑ k, mult (rieszSym i k) (f i k) x ^ 2 := by gcongr with i _; exact e2 i
          _ = _ := by rw [← Finset.mul_sum]; ring
    _ = 9 * ∑ i, ∑ k, ∫ x : Space3, mult (rieszSym i k) (f i k) x ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hm i k).integrable_sq]
        congr 1
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => (hm i k).integrable_sq
    _ ≤ 9 * ∑ i, ∑ k, ∫ x : Space3, F x i k ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h4 i k) (by norm_num)
    _ = _ := by rw [h6]

/-- The bound in `L^{5/3}`. -/
theorem IsRieszFamily.memLp_five_thirds (hP : IsRieszFamily B D P) {F : Space3 → Fin 3 → Fin 3 → ℝ}
    (hF : ∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) :
    MemLp (rieszSum P F) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) ∧ ∫ x : Space3, |rieszSum P F x| ^ ((5 : ℝ) / 3) ≤
      (∑ i, ∑ k, B i k) ^ ((5 : ℝ) / 3) * ∫ x : Space3, (tensorNormSq (F x)) ^ ((5 : ℝ) / 6) := by
  have hm := fun i k => ((hP i k).onL53 _ (hF i k)).1
  have h1 : MemLp (rieszSum P F) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ => hm i k
  have hT := memLp_sqrt_tensorNormSq hF
  set T : Space3 → ℝ := fun x => Real.sqrt (tensorNormSq (F x)) with hTdef
  have hB0 : ∀ i k, 0 ≤ B i k := fun i k => (hP i k).posB.le
  have h2 : ∀ i k, eLpNorm (P i k fun y => F y i k) ((5 : ℝ≥0∞) / 3) volume ≤ ENNReal.ofReal (B i k) * eLpNorm T ((5 : ℝ≥0∞) / 3) volume := by
    intro i k
    refine ((hP i k).onL53 _ (hF i k)).2.trans ?_
    gcongr
    refine eLpNorm_mono_real (hF i k).aestronglyMeasurable fun x => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_sqrt_tensorNormSq (F x) i k
  have h3 : eLpNorm (rieszSum P F) ((5 : ℝ≥0∞) / 3) volume ≤ ENNReal.ofReal (∑ i, ∑ k, B i k) * eLpNorm T ((5 : ℝ≥0∞) / 3) volume := by
    have e1 : rieszSum P F = ∑ i, ∑ k, P i k fun y => F y i k := by
      ext x; simp only [rieszSum, Finset.sum_apply]
    rw [e1, ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => hB0 i k, Finset.sum_mul]
    refine (eLpNorm_sum_le fact_one_le_five_thirds.out).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hB0 i k, Finset.sum_mul]
    exact (eLpNorm_sum_le fact_one_le_five_thirds.out).trans (Finset.sum_le_sum fun k _ => h2 i k)
  have hBs : 0 ≤ ∑ i, ∑ k, B i k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hB0 i k
  have h4 : (eLpNorm (rieszSum P F) ((5 : ℝ≥0∞) / 3) volume).toReal ≤ (∑ i, ∑ k, B i k) * (eLpNorm T ((5 : ℝ≥0∞) / 3) volume).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.eLpNorm_ne_top) h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBs] at this
  have h5 : ∫ x : Space3, (tensorNormSq (F x)) ^ ((5 : ℝ) / 6) = ∫ x : Space3, |T x| ^ ((5 : ℝ) / 3) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hTdef]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (tensorNormSq_nonneg _)]
    norm_num
  refine ⟨h1, ?_⟩
  rw [h5, integral_abs_rpow_eq h1, integral_abs_rpow_eq hT, ← Real.mul_rpow hBs ENNReal.toReal_nonneg]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg h4 (by norm_num)

/-- The far estimate. -/
theorem IsRieszFamily.sum_far (hP : IsRieszFamily B D P) {R : ℝ} {F : Space3 → Fin 3 → Fin 3 → ℝ} (hR : 0 < R)
    (hF : ∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3))
    (hF0 : ∀ x ∈ Metric.ball (0 : Space3) (2 * R), ∀ i k : Fin 3, F x i k = 0)
    (hint : IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y))) (Metric.ball (0 : Space3) (2 * R))ᶜ) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)), |rieszSum P F x| ≤
      (∑ i, ∑ k, D i k) * ∫ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y)) := by
  set w : Space3 → ℝ := fun y => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y)) with hw
  have hw0 : ∀ y, y ∉ (Metric.ball (0 : Space3) (2 * R))ᶜ → w y = 0 := by
    intro y hy
    have h1 : tensorNormSq (F y) = 0 := by
      unfold tensorNormSq
      simp [hF0 y (Set.notMem_compl_iff.1 hy)]
    simp [hw, h1]
  have hwint : Integrable w := (integrableOn_iff_integrable_of_support_subset fun y hy => by
    by_contra h; exact hy (hw0 y h)).1 hint
  have hwI : ∫ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, w y = ∫ y, w y := setIntegral_eq_integral_of_forall_compl_eq_zero hw0
  have hle : ∀ i k y, ‖y‖ ^ (-(3 : ℝ)) * |F y i k| ≤ w y := by
    intro i k y
    have := abs_le_sqrt_tensorNormSq (F y) i k
    simp only [hw]
    gcongr
  have hint' : ∀ i k, Integrable (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |F y i k|) := by
    intro i k
    refine hwint.mono' ?_ (Eventually.of_forall fun y => ?_)
    · have h1 : Measurable fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) := by fun_prop
      exact h1.aestronglyMeasurable.mul (hF i k).aestronglyMeasurable.norm
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle i k y
  have h2 : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)), ∀ i k, |P i k (fun y => F y i k) x| ≤ D i k * ∫ y, w y := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ?_
    filter_upwards [(hP i k).far R _ hR (hF i k) (fun y hy => hF0 y hy i k) (hint' i k)] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left (integral_mono (hint' i k) hwint (hle i k)) (hP i k).posD.le)
  rw [hwI]
  filter_upwards [h2] with x hx
  calc |rieszSum P F x| ≤ ∑ i, |∑ k, P i k (fun y => F y i k) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ k, |P i k (fun y => F y i k) x| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ k, D i k * ∫ y, w y := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hx i k
    _ = _ := by simp only [Finset.sum_mul]

theorem IsRieszFamily.sum_add (hP : IsRieszFamily B D P) {F₁ F₂ : Space3 → Fin 3 → Fin 3 → ℝ}
    (h₁ : ∀ i k : Fin 3, MemLp (fun x : Space3 => F₁ x i k) 2 volume ∨ MemLp (fun x : Space3 => F₁ x i k) ((5 : ℝ≥0∞) / 3) volume)
    (h₂ : ∀ i k : Fin 3, MemLp (fun x : Space3 => F₂ x i k) 2 volume ∨ MemLp (fun x : Space3 => F₂ x i k) ((5 : ℝ≥0∞) / 3) volume) :
    rieszSum P (fun x i k => F₁ x i k + F₂ x i k) =ᵐ[volume] fun x => rieszSum P F₁ x + rieszSum P F₂ x := by
  have h : ∀ᵐ x : Space3, ∀ i k, P i k (fun y => F₁ y i k + F₂ y i k) x = P i k (fun y => F₁ y i k) x + P i k (fun y => F₂ y i k) x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => (hP i k).add _ _ (h₁ i k) (h₂ i k)
  filter_upwards [h] with x hx
  simp only [rieszSum, hx, Finset.sum_add_distrib]

theorem IsRieszFamily.sum_smul (hP : IsRieszFamily B D P) (c : ℝ) {F : Space3 → Fin 3 → Fin 3 → ℝ}
    (hF : ∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) 2 volume ∨ MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) volume) :
    rieszSum P (fun x i k => c * F x i k) =ᵐ[volume] fun x => c * rieszSum P F x := by
  have h : ∀ᵐ x : Space3, ∀ i k, P i k (fun y => c * F y i k) x = c * P i k (fun y => F y i k) x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => (hP i k).smul c _ (hF i k)
  filter_upwards [h] with x hx
  simp only [rieszSum, hx, Finset.mul_sum]

/-! ## Space-time laws -/

/-- On almost every slice the double Riesz transform is the sum of the multipliers applied to the slices. -/
theorem IsRieszFamily.slice (hP : IsRieszFamily B D P) {μ : Measure ℝ} [SFinite μ] {F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    (hF : ∀ i k, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 (μ.prod (volume : Measure Space3))) :
    ∀ᵐ t ∂μ, rieszSum P (F t) =ᵐ[volume] fun x => ∑ i, ∑ k, mult (rieszSym i k) (sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t) x := by
  have h1 : ∀ᵐ t ∂μ, ∀ i k, sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t =ᵐ[volume] fun x => F t x i k :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => sliceL2_ae (hF i k)
  filter_upwards [h1] with t ht
  exact hP.sum_onL2 fun i k => (ht i k).symm

/-- The space-time pairing of the double Riesz transform with a square-integrable function. -/
theorem IsRieszFamily.pairing (hP : IsRieszFamily B D P) {μ : Measure ℝ} [SFinite μ] {F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    (hF : ∀ i k, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 (μ.prod (volume : Measure Space3)))
    {φ : ℝ × Space3 → ℝ} (hφ : MemLp φ 2 (μ.prod (volume : Measure Space3))) :
    ∫ t, (∫ x : Space3, rieszSum P (F t) x * φ (t, x)) ∂μ =
      ∑ i, ∑ k, ∫ t, inner ℝ (mult (rieszSym i k) (sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t)) (sliceL2 φ t) ∂μ := by
  have h1 : ∀ᵐ t ∂μ, ∫ x : Space3, rieszSum P (F t) x * φ (t, x) =
      ∑ i, ∑ k, inner ℝ (mult (rieszSym i k) (sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t)) (sliceL2 φ t) := by
    filter_upwards [hP.slice hF, sliceL2_ae hφ] with t h2 h3
    have h4 : ∫ x : Space3, rieszSum P (F t) x * φ (t, x) =
        ∫ x : Space3, ∑ i, ∑ k, inner ℝ (mult (rieszSym i k) (sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t) x) (sliceL2 φ t x) := by
      refine integral_congr_ae ?_
      filter_upwards [h2, h3] with x e1 e2
      rw [e1, e2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have h5 : ∀ i k, Integrable (fun x : Space3 =>
        inner ℝ (mult (rieszSym i k) (sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t) x) (sliceL2 φ t x)) := fun i k => L2.integrable_inner _ _
    rw [h4, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => h5 i k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => h5 i k]
    rfl
  have h6 : ∀ i k, Integrable (fun t =>
      inner ℝ (mult (rieszSym i k) (sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t)) (sliceL2 φ t)) μ :=
    fun i k => integrable_inner_slices (hF i k) hφ _
  rw [integral_congr_ae h1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => h6 i k]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => h6 i k

/-- Weak continuity in space-time. -/
theorem IsRieszFamily.weak_continuity (hP : IsRieszFamily B D P) {F_seq : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    {F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {a b : ℝ}
    (hFs : ∀ n i k, MemLp (fun tx : ℝ × Space3 => F_seq n tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hF : ∀ i k, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hw : ∀ (i k : Fin 3) (φ : ℝ × Space3 → ℝ), MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
      Tendsto (fun n => ∫ t in Set.Ioo a b, ∫ x : Space3, F_seq n t x i k * φ (t, x)) atTop
        (𝓝 (∫ t in Set.Ioo a b, ∫ x : Space3, F t x i k * φ (t, x))))
    {φ : ℝ × Space3 → ℝ} (hφ : MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) :
    Tendsto (fun n => ∫ t in Set.Ioo a b, ∫ x : Space3, rieszSum P (F_seq n t) x * φ (t, x)) atTop
      (𝓝 (∫ t in Set.Ioo a b, ∫ x : Space3, rieszSum P (F t) x * φ (t, x))) := by
  rw [hP.pairing hF hφ]
  simp only [fun n => hP.pairing (hFs n) hφ]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => ?_
  obtain ⟨θ, hθ, hadj⟩ := exists_slice_adjoint hφ (mult (rieszSym i k))
  rw [hadj _ (hF i k)]
  simp only [fun n => hadj _ (hFs n i k)]
  exact hw i k θ hθ

/-- The pressure of a weak solution is the double Riesz transform of the flux. -/
theorem IsRieszFamily.pressure_eq (hP : IsRieszFamily B D P) {a b : ℝ} {u : ℝ → EnergySpace} {F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    {p : ℝ → Space3 → ℝ}
    (hF : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hp : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (heq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo a b, ∫ x : Space3, (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) -
        ∑ i : Fin 3, ∑ k : Fin 3, F t x i k * partialDerivScalar k (fun y => η (t, y) i) x - p t x * divVec (fun y => η (t, y)) x) = 0) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), p t =ᵐ[volume] rieszSum P (F t) := by
  obtain ⟨ζ, hζ, hdet⟩ := exists_countable_tests
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ n, slicePairing F p (ζ n) t = 0 :=
    ae_all_iff.2 fun n => slicePairing_eq_zero hF hp heq (hζ n)
  have h2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i k, sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t =ᵐ[volume] fun x => F t x i k :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => sliceL2_ae (hF i k)
  filter_upwards [h1, h2, sliceL2_ae hp, hP.slice hF] with t e1 e2 e3 e4
  set f : Fin 3 → Fin 3 → L2Scalar := fun i k => sliceL2 (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) t with hf
  set q : L2Scalar := sliceL2 (fun tx : ℝ × Space3 => p tx.1 tx.2) t with hq
  have h3 : q - ∑ i, ∑ k, mult (rieszSym i k) (f i k) = 0 := by
    refine hdet _ fun n => ?_
    have h4 := e1 n
    rw [slicePairing] at h4
    have h5 : ∫ x : Space3, p t x * laplacianScalar (ζ n) x = inner ℝ q (testL2 (isSmoothCompact_laplacian (hζ n))) := by
      rw [← integral_mul_laplacian_eq_inner q (hζ n)]
      refine integral_congr_ae ?_
      filter_upwards [e3] with x hx
      rw [hx]
    have h6 : ∀ i k, ∫ x : Space3, F t x i k * partialDerivScalar k (partialDerivScalar i (ζ n)) x =
        -inner ℝ (mult (rieszSym i k) (f i k)) (testL2 (isSmoothCompact_laplacian (hζ n))) := by
      intro i k
      rw [← integral_mul_laplacian_eq_inner _ (hζ n), integral_riesz_mul_laplacian (f i k) (hζ n) i k, neg_neg]
      refine integral_congr_ae ?_
      filter_upwards [e2 i k] with x hx
      rw [hx]
    rw [h5] at h4
    simp only [h6, Finset.sum_neg_distrib] at h4
    rw [integral_mul_laplacian_eq_inner _ (hζ n), inner_sub_left, sum_inner]
    simp only [sum_inner]
    linarith
  have h7 : q = ∑ i, ∑ k, mult (rieszSym i k) (f i k) := sub_eq_zero.1 h3
  have h8 : (q : Space3 → ℝ) =ᵐ[volume] fun x => ∑ i, ∑ k, mult (rieszSym i k) (f i k) x := by
    rw [h7]
    have h9 : ∀ᵐ x : Space3, ∀ i, (∑ k, mult (rieszSym i k) (f i k) : L2Scalar) x = ∑ k, mult (rieszSym i k) (f i k) x :=
      ae_all_iff.2 fun i => by
        filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k => mult (rieszSym i k) (f i k)] with x hx
        rw [hx, Finset.sum_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => ∑ k, mult (rieszSym i k) (f i k), h9] with x hx1 hx2
    rw [hx1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hx2 i
  filter_upwards [e3, e4, h8] with x x1 x2 x3
  rw [x2, ← x3, x1]

end Family

end NavierStokesPrevalence.RieszPressure
