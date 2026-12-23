-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.EnergySpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff
open MeasureTheory Filter Topology

/-! ## Section 2: Vector Calculus Identity `∇ × (U_0 × x) = 2 U_0 + (x · ∇) U_0 = U_0` -/

private noncomputable def coordCLM (i : Fin 3) : Space3 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma coord_differentiableAt (i : Fin 3) (x : Space3) :
    DifferentiableAt ℝ (fun y : Space3 => y i) x :=
  (coordCLM i).differentiableAt

private lemma partialDerivScalar_coord (k i : Fin 3) (x : Space3) :
    partialDerivScalar k (fun y : Space3 => y i) x = if i = k then 1 else 0 := by
  unfold partialDerivScalar basis3
  have h : fderiv ℝ (fun y : Space3 => y i) x = coordCLM i :=
    (coordCLM i).fderiv
  rw [h]
  change (EuclideanSpace.single k (1 : ℝ)) i = if i = k then 1 else 0
  simp [EuclideanSpace.single]

private lemma partialDerivScalar_mul {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 3) :
    partialDerivScalar k (fun y => f y * g y) x =
      partialDerivScalar k f x * g x + f x * partialDerivScalar k g x := by
  unfold partialDerivScalar
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDerivScalar_sub {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 3) :
    partialDerivScalar k (fun y => f y - g y) x =
      partialDerivScalar k f x - partialDerivScalar k g x := by
  unfold partialDerivScalar
  have h := (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv
  rw [h]
  simp

private lemma space3_eq_sum_basis3 (x : Space3) :
    x = ∑ k : Fin 3, x k • basis3 k := by
  ext i
  simp [basis3, EuclideanSpace.single, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- Euler's homogeneous function identity for degree `-1` fields on `ℝ³ \ {0}`:
`(x · ∇) U_0(x) = -U_0(x)`. -/
private lemma euler_homog_neg_one
    (U0 : Space3 → Space3)
    (hSmooth : ContDiffOn ℝ ∞ U0 ({(0 : Space3)}ᶜ))
    (hHom : ∀ t : ℝ, 0 < t → ∀ x : Space3, x ≠ 0 → U0 (t • x) = t⁻¹ • U0 x)
    {x : Space3} (hx : x ≠ 0) (i : Fin 3) :
    ∑ k : Fin 3, x k * partialDerivScalar k (fun y => U0 y i) x = -(U0 x i) := by
  have hdiffU0 : DifferentiableAt ℝ U0 x := by
    have hopen : IsOpen ({(0 : Space3)}ᶜ) := isOpen_compl_singleton
    exact (hSmooth.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hdiffi : DifferentiableAt ℝ (fun y : Space3 => U0 y i) x :=
    (coordCLM i).differentiableAt.comp x hdiffU0
  have hray : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hcomp : HasDerivAt (fun t : ℝ => U0 (t • x) i)
      (fderiv ℝ (fun y : Space3 => U0 y i) x x) 1 := by
    have hfd : HasFDerivAt (fun y : Space3 => U0 y i)
        (fderiv ℝ (fun y : Space3 => U0 y i) x) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact hdiffi.hasFDerivAt
    exact hfd.comp_hasDerivAt 1 hray
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹ * U0 x i) (-(U0 x i)) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(1 : ℝ) ^ 2)⁻¹ 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have h2 := h1.mul_const (U0 x i)
    simpa using h2
  have heq_nhds : (fun t : ℝ => U0 (t • x) i) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ => t⁻¹ * U0 x i) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have ht' := congrArg (fun v : Space3 => v i) (hHom t ht x hx)
    simpa [PiLp.smul_apply, smul_eq_mul] using ht'
  have hderiv_eq : fderiv ℝ (fun y : Space3 => U0 y i) x x = -(U0 x i) :=
    hcomp.unique (hinv.congr_of_eventuallyEq heq_nhds)
  rw [← hderiv_eq]
  conv_rhs => arg 2; rw [space3_eq_sum_basis3 x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- Section 2 vector calculus identity:
for any smooth off-zero, divergence-free, homogeneous degree `-1` field `U_0` on `ℝ³ \ {0}`,
`∇ × (U_0 × x) = 2 U_0 + (x · ∇) U_0 = U_0`. -/
theorem sec2_curl_cross_eq_self_proof
    (U0 : Space3 → Space3)
    (hSmooth : ContDiffOn ℝ ∞ U0 ({(0 : Space3)}ᶜ))
    (hDiv : ∀ x : Space3, x ≠ 0 → divVec U0 x = 0)
    (hHom : ∀ t : ℝ, 0 < t → ∀ x : Space3, x ≠ 0 → U0 (t • x) = t⁻¹ • U0 x) :
    ∀ x : Space3, x ≠ 0 → curlVec (fun y => cross3 (U0 y) y) x = U0 x := by
  intro x hx
  have hdiffU0 : DifferentiableAt ℝ U0 x := by
    have hopen : IsOpen ({(0 : Space3)}ᶜ) := isOpen_compl_singleton
    exact (hSmooth.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Space3 => U0 y i) x :=
    fun i => (coordCLM i).differentiableAt.comp x hdiffU0
  have hdiv_exp :
      partialDerivScalar 0 (fun y => U0 y 0) x +
      partialDerivScalar 1 (fun y => U0 y 1) x +
      partialDerivScalar 2 (fun y => U0 y 2) x = 0 := by
    have h0 := hDiv x hx
    unfold divVec at h0
    simpa [Fin.sum_univ_three, add_assoc] using h0
  have heul : ∀ i : Fin 3,
      x 0 * partialDerivScalar 0 (fun y => U0 y i) x +
      x 1 * partialDerivScalar 1 (fun y => U0 y i) x +
      x 2 * partialDerivScalar 2 (fun y => U0 y i) x = -(U0 x i) := by
    intro i
    have h := euler_homog_neg_one U0 hSmooth hHom hx i
    simpa [Fin.sum_univ_three, add_assoc] using h
  have hc0 : (fun y : Space3 => cross3 (U0 y) y 0) = fun y => U0 y 1 * y 2 - U0 y 2 * y 1 := by
    ext y; rfl
  have hc1 : (fun y : Space3 => cross3 (U0 y) y 1) = fun y => U0 y 2 * y 0 - U0 y 0 * y 2 := by
    ext y; rfl
  have hc2 : (fun y : Space3 => cross3 (U0 y) y 2) = fun y => U0 y 0 * y 1 - U0 y 1 * y 0 := by
    ext y; rfl
  ext i
  fin_cases i
  · change partialDerivScalar 1 (fun y => cross3 (U0 y) y 2) x -
        partialDerivScalar 2 (fun y => cross3 (U0 y) y 1) x = U0 x 0
    rw [hc2, hc1,
      partialDerivScalar_sub ((hd 0).fun_mul (coord_differentiableAt 1 x))
        ((hd 1).fun_mul (coord_differentiableAt 0 x)),
      partialDerivScalar_sub ((hd 2).fun_mul (coord_differentiableAt 0 x))
        ((hd 0).fun_mul (coord_differentiableAt 2 x)),
      partialDerivScalar_mul (hd 0) (coord_differentiableAt 1 x),
      partialDerivScalar_mul (hd 1) (coord_differentiableAt 0 x),
      partialDerivScalar_mul (hd 2) (coord_differentiableAt 0 x),
      partialDerivScalar_mul (hd 0) (coord_differentiableAt 2 x),
      partialDerivScalar_coord, partialDerivScalar_coord,
      partialDerivScalar_coord, partialDerivScalar_coord]
    simp only [↓reduceIte, Fin.reduceEq]
    have he0 := heul 0
    have hd0 : x 0 * (partialDerivScalar 0 (fun y => U0 y 0) x +
      partialDerivScalar 1 (fun y => U0 y 1) x +
      partialDerivScalar 2 (fun y => U0 y 2) x) = 0 := by rw [hdiv_exp, mul_zero]
    linarith
  · change partialDerivScalar 2 (fun y => cross3 (U0 y) y 0) x -
        partialDerivScalar 0 (fun y => cross3 (U0 y) y 2) x = U0 x 1
    rw [hc0, hc2,
      partialDerivScalar_sub ((hd 1).fun_mul (coord_differentiableAt 2 x))
        ((hd 2).fun_mul (coord_differentiableAt 1 x)),
      partialDerivScalar_sub ((hd 0).fun_mul (coord_differentiableAt 1 x))
        ((hd 1).fun_mul (coord_differentiableAt 0 x)),
      partialDerivScalar_mul (hd 1) (coord_differentiableAt 2 x),
      partialDerivScalar_mul (hd 2) (coord_differentiableAt 1 x),
      partialDerivScalar_mul (hd 0) (coord_differentiableAt 1 x),
      partialDerivScalar_mul (hd 1) (coord_differentiableAt 0 x),
      partialDerivScalar_coord, partialDerivScalar_coord,
      partialDerivScalar_coord, partialDerivScalar_coord]
    simp only [↓reduceIte, Fin.reduceEq]
    have he1 := heul 1
    have hd1 : x 1 * (partialDerivScalar 0 (fun y => U0 y 0) x +
      partialDerivScalar 1 (fun y => U0 y 1) x +
      partialDerivScalar 2 (fun y => U0 y 2) x) = 0 := by rw [hdiv_exp, mul_zero]
    linarith
  · change partialDerivScalar 0 (fun y => cross3 (U0 y) y 1) x -
        partialDerivScalar 1 (fun y => cross3 (U0 y) y 0) x = U0 x 2
    rw [hc1, hc0,
      partialDerivScalar_sub ((hd 2).fun_mul (coord_differentiableAt 0 x))
        ((hd 0).fun_mul (coord_differentiableAt 2 x)),
      partialDerivScalar_sub ((hd 1).fun_mul (coord_differentiableAt 2 x))
        ((hd 2).fun_mul (coord_differentiableAt 1 x)),
      partialDerivScalar_mul (hd 2) (coord_differentiableAt 0 x),
      partialDerivScalar_mul (hd 0) (coord_differentiableAt 2 x),
      partialDerivScalar_mul (hd 1) (coord_differentiableAt 2 x),
      partialDerivScalar_mul (hd 2) (coord_differentiableAt 1 x),
      partialDerivScalar_coord, partialDerivScalar_coord,
      partialDerivScalar_coord, partialDerivScalar_coord]
    simp only [↓reduceIte, Fin.reduceEq]
    have he2 := heul 2
    have hd2 : x 2 * (partialDerivScalar 0 (fun y => U0 y 0) x +
      partialDerivScalar 1 (fun y => U0 y 1) x +
      partialDerivScalar 2 (fun y => U0 y 2) x) = 0 := by rw [hdiv_exp, mul_zero]
    linarith

end NavierStokesPrevalence
