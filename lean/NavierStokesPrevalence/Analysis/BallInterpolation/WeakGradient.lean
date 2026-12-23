-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Interpolation
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.BallInterpolation

open scoped BigOperators ContDiff ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Lipschitz fields have a weak gradient -/

lemma lipschitzWith_coord {w : Space3 → Space3} {K : ℝ≥0} (hw : LipschitzWith K w) (k : Fin 3) :
    LipschitzWith K (fun x => w x k) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (w x k) (w y k) = ‖(w x - w y) k‖ := by rw [dist_eq_norm]; rfl
    _ ≤ ‖w x - w y‖ := PiLp.norm_apply_le _ k
    _ ≤ K * dist x y := by rw [← dist_eq_norm]; exact hw.dist_le_mul x y

lemma lineDeriv_coord {w : Space3 → Space3} {x : Space3} (hw : DifferentiableAt ℝ w x) (e : Space3) (k : Fin 3) :
    lineDeriv ℝ (fun y => w y k) x e = fderiv ℝ w x e k := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp x hw.hasFDerivAt
  exact (h.hasLineDerivAt e).lineDeriv

lemma isWeakGradAt_of_lipschitz {w : Space3 → Space3} {K : ℝ≥0} (hw : LipschitzWith K w) :
    IsWeakGradAt w (fun x i => fderiv ℝ w x (basis3 i)) := by
  intro i η hη
  have hηc : ∀ k : Fin 3, HasCompactSupport (fun x => η x k) := fun k =>
    hη.2.comp_left (g := fun z : Space3 => z k) rfl
  obtain ⟨D, hD⟩ := hη.1.lipschitzWith_of_hasCompactSupport hη.2 (by simp)
  have hηk := lipschitzWith_coord hD
  have hwk := lipschitzWith_coord hw
  have hηd : ∀ x, DifferentiableAt ℝ η x := fun x => (hη.1.differentiable (by simp)).differentiableAt
  have hint : ∀ k : Fin 3, Integrable (fun x => lineDeriv ℝ (fun y => w y k) x (basis3 i) * η x k) := fun k =>
    ((hηk k).continuous.integrable_of_hasCompactSupport (hηc k)).bdd_mul
      ((hwk k).memLp_lineDeriv (basis3 i)).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_lineDeriv_le_of_lipschitz ℝ (hwk k))
  have hcs : ∀ k : Fin 3, HasCompactSupport (fun x => lineDeriv ℝ (fun y => η y k) x (basis3 i)) := fun k => by
    have h1 : (fun x => lineDeriv ℝ (fun y => η y k) x (basis3 i)) = fun x => fderiv ℝ η x (basis3 i) k :=
      funext fun x => lineDeriv_coord (hηd x) _ k
    rw [h1]
    exact (hη.2.fderiv ℝ).comp_left (g := fun L : Space3 →L[ℝ] Space3 => L (basis3 i) k) rfl
  have hct : ∀ k : Fin 3, Continuous (fun x => lineDeriv ℝ (fun y => η y k) x (basis3 i)) := fun k => by
    have h1 : (fun x => lineDeriv ℝ (fun y => η y k) x (basis3 i)) = fun x => fderiv ℝ η x (basis3 i) k :=
      funext fun x => lineDeriv_coord (hηd x) _ k
    rw [h1]
    have h2 : Continuous (fderiv ℝ η) := hη.1.continuous_fderiv (by simp)
    fun_prop
  have hint' : ∀ k : Fin 3, Integrable (fun x => w x k * lineDeriv ℝ (fun y => η y k) x (basis3 i)) := fun k =>
    ((hwk k).continuous.mul (hct k)).integrable_of_hasCompactSupport (hcs k).mul_left
  have hL : ∫ x : Space3, inner ℝ (fderiv ℝ w x (basis3 i)) (η x) =
      ∑ k : Fin 3, ∫ x : Space3, lineDeriv ℝ (fun y => w y k) x (basis3 i) * η x k := by
    rw [← integral_finsetSum _ fun k _ => hint k]
    refine integral_congr_ae ?_
    filter_upwards [hw.ae_differentiableAt] with x hx
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lineDeriv_coord hx]
    simp [mul_comm]
  have hR : ∫ x : Space3, inner ℝ (w x) (partialDerivVec i η x) =
      ∑ k : Fin 3, ∫ x : Space3, w x k * lineDeriv ℝ (fun y => η y k) x (basis3 i) := by
    rw [← integral_finsetSum _ fun k _ => hint' k]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change inner ℝ (w x) (fderiv ℝ η x (basis3 i)) = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lineDeriv_coord (hηd x)]
    simp [mul_comm]
  change ∫ x : Space3, inner ℝ (fderiv ℝ w x (basis3 i)) (η x) = _
  rw [hL, hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hwk k).integral_lineDeriv_mul_eq (hηk k) (hηc k), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change lineDeriv ℝ (fun y => η y k) x (-basis3 i) * w x k = -(w x k * lineDeriv ℝ (fun y => η y k) x (basis3 i))
  rw [lineDeriv_neg]
  ring

end NavierStokesPrevalence.BallInterpolation
