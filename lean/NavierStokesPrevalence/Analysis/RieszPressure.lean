-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.RieszPressure.Far
public import NavierStokesPrevalence.Analysis.RieszPressure.Family
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The pressure as a double Riesz transform -/

/-- The symbol `-i ξ_j / |ξ|` of the Riesz transform `R_j`. -/
noncomputable def rieszOneSym (j : Fin 3) (ξ : Space3) : ℂ := -Complex.I * ((ξ j / ‖ξ‖ : ℝ) : ℂ)

/-- The Riesz transforms are bounded on `L^{5/3}(ℝ³)`. `rieszTransformBound_proved` proves it. -/
def RieszTransformBound : Prop := ∀ j : Fin 3, ∃ A : ℝ, 0 < A ∧ ∀ f g : L2Scalar,
  (hatL2 g =ᵐ[volume] fun ξ => rieszOneSym j ξ * hatL2 f ξ) → MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) →
    eLpNorm g ((5 : ℝ≥0∞) / 3) volume ≤ ENNReal.ofReal A * eLpNorm f ((5 : ℝ≥0∞) / 3) volume

namespace RieszPressure

/-! ## The symbols -/

theorem rieszSym_eq (i k : Fin 3) : rieszSym i k = fun ξ => rieszOneSym i ξ * rieszOneSym k ξ := by
  ext ξ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : ξ i * ξ k / ‖ξ‖ ^ 2 = ξ i / ‖ξ‖ * (ξ k / ‖ξ‖) := by rw [div_mul_div_comm, sq]
  rw [rieszSym, rieszOneSym, rieszOneSym, h1]
  push_cast
  linear_combination (-((ξ i : ℂ) / ‖ξ‖ * (ξ k / ‖ξ‖))) * hI

theorem isSymbol_rieszOneSym (j : Fin 3) : IsSymbol (rieszOneSym j) 1 where
  measurable := by
    unfold rieszOneSym
    have h1 : Measurable fun ξ : Space3 => ξ j / ‖ξ‖ := by fun_prop
    exact measurable_const.mul (Complex.measurable_ofReal.comp h1)
  bound ξ := by
    rw [rieszOneSym, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, norm_div, norm_norm]
    exact div_le_one_of_le₀ (PiLp.norm_apply_le ξ j) (norm_nonneg _)
  herm ξ := by
    rw [rieszOneSym, rieszOneSym, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, norm_neg, PiLp.neg_apply, neg_div]
    push_cast
    ring

theorem isHomogeneous_rieszSym (i k : Fin 3) : IsHomogeneousSymbol (rieszSym i k) 1 where
  symbol := isSymbol_rieszSym i k
  homog c ξ hc := by
    rw [rieszSym, rieszSym, norm_smul, Real.norm_eq_abs, abs_of_pos hc, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 2
    by_cases h : ‖ξ‖ = 0
    · simp [h]
    · field_simp
  smooth ξ hξ := by
    have h1 : ∀ j : Fin 3, ContDiff ℝ ∞ fun ζ : Space3 => ζ j := fun j => (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff
    have h2 : ContDiffAt ℝ ∞ (fun ζ : Space3 => -(ζ i * ζ k / ‖ζ‖ ^ 2)) ξ :=
      (((h1 i).mul (h1 k)).contDiffAt.div (contDiff_norm_sq ℝ).contDiffAt (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ))).neg
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h2

theorem isBounded53_rieszOne (hR : RieszTransformBound) (j : Fin 3) : ∃ B : ℝ, IsBounded53 (mult (rieszOneSym j)) B := by
  obtain ⟨A, hA, h⟩ := hR j
  exact ⟨A, hA, fun f hf => h f _ (hatL2_mult (isSymbol_rieszOneSym j) f) hf⟩

theorem isBounded53_riesz (hR : RieszTransformBound) (i k : Fin 3) : ∃ B : ℝ, IsBounded53 (mult (rieszSym i k)) B := by
  obtain ⟨B, hB⟩ := isBounded53_rieszOne hR i
  obtain ⟨B', hB'⟩ := isBounded53_rieszOne hR k
  refine ⟨B * B', ?_⟩
  rw [rieszSym_eq, mult_mul (isSymbol_rieszOneSym i) (isSymbol_rieszOneSym k)]
  exact hB.comp hB'

/-! ## The components of the double Riesz transform -/

theorem exists_decomposition {f : Space3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Space3) ∨ MemLp f ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) :
    ∃ (f₁ : L2Scalar) (f₂ : L53Scalar), f =ᵐ[volume] fun x => f₁ x + f₂ x := by
  rcases hf with hf | hf
  · refine ⟨hf.toLp f, 0, ?_⟩
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero ℝ ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)] with x h1 h2
    rw [h1, h2, Pi.zero_apply, add_zero]
  · refine ⟨0, hf.toLp f, ?_⟩
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x h1 h2
    rw [h1, h2, Pi.zero_apply, zero_add]

theorem exists_rieszComponent (hR : RieszTransformBound) (i k : Fin 3) :
    ∃ (B D : ℝ) (P : (Space3 → ℝ) → Space3 → ℝ), IsRieszComponent (mult (rieszSym i k)) B D P := by
  obtain ⟨B, hB⟩ := isBounded53_riesz hR i k
  obtain ⟨S, P, hS, hSA, hP⟩ := exists_sum_operator hB
  obtain ⟨D, hD, hfar⟩ := exists_far_L53 (isHomogeneous_rieszSym i k) S hSA
  have h53 : ∀ (f : Space3 → ℝ) (g : L53Scalar), f =ᵐ[volume] g → P f =ᵐ[volume] S g := by
    intro f g hfg
    have h1 : f =ᵐ[volume] fun x => (0 : L2Scalar) x + g x := by
      filter_upwards [hfg, Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x h1 h2
      rw [h1, h2, Pi.zero_apply, zero_add]
    have h2 := hP f 0 g h1
    rw [map_zero] at h2
    filter_upwards [h2, Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x h3 h4
    rw [h3, h4, Pi.zero_apply, zero_add]
  refine ⟨B, D, P, ⟨hB.1, hD, fun f => ?_, fun f g hfg => ?_, fun f hf => ?_, fun R f hR' hf hf0 hint => ?_, fun f g hf hg => ?_, fun c f hf => ?_⟩⟩
  · have h1 := (mult (rieszSym i k)).le_opNorm f
    have h2 := norm_mult_le (isSymbol_rieszSym i k)
    nlinarith [norm_nonneg f]
  · have h1 : f =ᵐ[volume] fun x => g x + (0 : L53Scalar) x := by
      filter_upwards [hfg, Lp.coeFn_zero ℝ ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)] with x h1 h2
      rw [h1, h2, Pi.zero_apply, add_zero]
    have h2 := hP f g 0 h1
    rw [map_zero] at h2
    filter_upwards [h2, Lp.coeFn_zero ℝ ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)] with x h3 h4
    rw [h3, h4, Pi.zero_apply, add_zero]
  · have h1 := h53 f (hf.toLp f) hf.coeFn_toLp.symm
    refine ⟨(Lp.memLp (S (hf.toLp f))).ae_eq h1.symm, ?_⟩
    rw [eLpNorm_congr_ae h1]
    have h2 := hS (hf.toLp f)
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp] at h2
    rw [← ENNReal.ofReal_toReal (Lp.memLp (S (hf.toLp f))).eLpNorm_ne_top, ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul hB.1.le]
    exact ENNReal.ofReal_le_ofReal h2
  · have h1 := h53 f (hf.toLp f) hf.coeFn_toLp.symm
    have h2 : (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |hf.toLp f y|) =ᵐ[volume] fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * |f y| := by
      filter_upwards [hf.coeFn_toLp] with y hy
      rw [hy]
    have h3 := hfar R (hf.toLp f) hR' (by
      filter_upwards [hf.coeFn_toLp] with y hy hyR
      rw [hy, hf0 y hyR]) (hint.congr h2.symm)
    rw [integral_congr_ae h2] at h3
    filter_upwards [h3, ae_restrict_of_ae h1] with x h4 h5
    rw [h5]
    exact h4
  · obtain ⟨f₁, f₂, hf'⟩ := exists_decomposition hf
    obtain ⟨g₁, g₂, hg'⟩ := exists_decomposition hg
    have h1 : (fun x => f x + g x) =ᵐ[volume] fun x => (f₁ + g₁ : L2Scalar) x + (f₂ + g₂ : L53Scalar) x := by
      filter_upwards [hf', hg', Lp.coeFn_add f₁ g₁, Lp.coeFn_add f₂ g₂] with x e1 e2 e3 e4
      rw [e1, e2, e3, e4, Pi.add_apply, Pi.add_apply]
      ring
    have h2 := hP _ _ _ h1
    rw [map_add, map_add] at h2
    filter_upwards [h2, hP _ _ _ hf', hP _ _ _ hg', Lp.coeFn_add (mult (rieszSym i k) f₁) (mult (rieszSym i k) g₁),
      Lp.coeFn_add (S f₂) (S g₂)] with x e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, e5, Pi.add_apply, Pi.add_apply]
    ring
  · obtain ⟨f₁, f₂, hf'⟩ := exists_decomposition hf
    have h1 : (fun x => c * f x) =ᵐ[volume] fun x => (c • f₁ : L2Scalar) x + (c • f₂ : L53Scalar) x := by
      filter_upwards [hf', Lp.coeFn_smul c f₁, Lp.coeFn_smul c f₂] with x e1 e3 e4
      rw [e1, e3, e4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h2 := hP _ _ _ h1
    rw [map_smul, map_smul] at h2
    filter_upwards [h2, hP _ _ _ hf', Lp.coeFn_smul c (mult (rieszSym i k) f₁), Lp.coeFn_smul c (S f₂)] with x e1 e2 e4 e5
    rw [e1, e2, e4, e5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

end RieszPressure

open RieszPressure in
/-- The double Riesz transform as a map on tensors, with all laws used for the pressure. -/
theorem exists_rieszPressure (hR : RieszTransformBound) :
    ∃ (rieszPressure : (Space3 → Fin 3 → Fin 3 → ℝ) → (Space3 → ℝ)) (C_CZ2 C_CZ53 C_CZ_far : ℝ), 0 < C_CZ2 ∧ 0 < C_CZ53 ∧ 0 < C_CZ_far ∧
    (∀ F : Space3 → Fin 3 → Fin 3 → ℝ, (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) 2 (volume : Measure Space3)) →
      MemLp (rieszPressure F) 2 (volume : Measure Space3) ∧ ∫ x : Space3, (rieszPressure F x) ^ 2 ≤ C_CZ2 * ∫ x : Space3, tensorNormSq (F x)) ∧
    (∀ F : Space3 → Fin 3 → Fin 3 → ℝ, (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
      MemLp (rieszPressure F) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3) ∧ ∫ x : Space3, |rieszPressure F x| ^ ((5 : ℝ) / 3) ≤
        C_CZ53 * ∫ x : Space3, (tensorNormSq (F x)) ^ ((5 : ℝ) / 6)) ∧
    (∀ (R : ℝ) (F : Space3 → Fin 3 → Fin 3 → ℝ), 0 < R →
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) (volume : Measure Space3)) →
      (∀ x ∈ Metric.ball (0 : Space3) (2 * R), ∀ i k : Fin 3, F x i k = 0) →
      IntegrableOn (fun y : Space3 => ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y))) (Metric.ball (0 : Space3) (2 * R))ᶜ →
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) R)),
        |rieszPressure F x| ≤ C_CZ_far * ∫ y in (Metric.ball (0 : Space3) (2 * R))ᶜ, ‖y‖ ^ (-(3 : ℝ)) * Real.sqrt (tensorNormSq (F y))) ∧
    (∀ F₁ F₂ : Space3 → Fin 3 → Fin 3 → ℝ, (∀ i k : Fin 3, MemLp (fun x : Space3 => F₁ x i k) 2 volume ∨
        MemLp (fun x : Space3 => F₁ x i k) ((5 : ℝ≥0∞) / 3) volume) →
      (∀ i k : Fin 3, MemLp (fun x : Space3 => F₂ x i k) 2 volume ∨ MemLp (fun x : Space3 => F₂ x i k) ((5 : ℝ≥0∞) / 3) volume) →
      rieszPressure (fun x i k => F₁ x i k + F₂ x i k) =ᵐ[volume] fun x => rieszPressure F₁ x + rieszPressure F₂ x) ∧
    (∀ (c0 : ℝ) (F : Space3 → Fin 3 → Fin 3 → ℝ), (∀ i k : Fin 3, MemLp (fun x : Space3 => F x i k) 2 volume ∨
        MemLp (fun x : Space3 => F x i k) ((5 : ℝ≥0∞) / 3) volume) →
      rieszPressure (fun x i k => c0 * F x i k) =ᵐ[volume] fun x => c0 * rieszPressure F x) ∧
    (∀ (F_seq : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (a b : ℝ), a < b →
      (∀ n i k, MemLp (fun tx : ℝ × Space3 => F_seq n tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ i k, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      (∀ (i k : Fin 3) (φ : ℝ × Space3 → ℝ), MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
        Filter.Tendsto (fun n => ∫ t in Set.Ioo a b, ∫ x : Space3, F_seq n t x i k * φ (t, x))
          Filter.atTop (nhds (∫ t in Set.Ioo a b, ∫ x : Space3, F t x i k * φ (t, x)))) →
      ∀ φ : ℝ × Space3 → ℝ, MemLp φ 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) →
        Filter.Tendsto (fun n => ∫ t in Set.Ioo a b, ∫ x : Space3, rieszPressure (F_seq n t) x * φ (t, x))
          Filter.atTop (nhds (∫ t in Set.Ioo a b, ∫ x : Space3, rieszPressure (F t) x * φ (t, x)))) ∧
    (∀ (a b : ℝ) (u : ℝ → EnergySpace) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (p : ℝ → Space3 → ℝ), a < b →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) →
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) → (∀ η : ℝ × Space3 → Space3,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) → ∫ t in Set.Ioo a b, ∫ x : Space3,
          (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3,
                F t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - p t x * divVec (fun y => η (t, y)) x) = 0) →
      ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), p t =ᵐ[volume] rieszPressure (F t)) := by
  choose B D P hP using fun i k => exists_rieszComponent hR i k
  have hfam : IsRieszFamily B D P := hP
  have hBpos : 0 < ∑ i, ∑ k, B i k :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun k _ => (hP i k).posB) Finset.univ_nonempty) Finset.univ_nonempty
  have hDpos : 0 < ∑ i, ∑ k, D i k :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun k _ => (hP i k).posD) Finset.univ_nonempty) Finset.univ_nonempty
  exact ⟨rieszSum P, 9, (∑ i, ∑ k, B i k) ^ ((5 : ℝ) / 3), ∑ i, ∑ k, D i k, by norm_num, Real.rpow_pos_of_pos hBpos _, hDpos,
    fun F hF => hfam.memLp_two hF, fun F hF => hfam.memLp_five_thirds hF,
    fun R F hR hF hF0 hint => hfam.sum_far hR hF hF0 hint, fun F₁ F₂ h₁ h₂ => hfam.sum_add h₁ h₂, fun c0 F hF => hfam.sum_smul c0 hF,
    fun F_seq F a b _ hFs hF hw φ hφ => hfam.weak_continuity hFs hF hw hφ,
    fun a b u F p _ hF hp heq => hfam.pressure_eq hF hp heq⟩

end NavierStokesPrevalence
