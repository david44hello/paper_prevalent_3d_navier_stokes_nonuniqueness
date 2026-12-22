-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatTests

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Calculus of partial derivatives for smooth fields on `ℝ³` -/

lemma contDiff_pd {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDerivScalar i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasCompactSupport_pd {f : Space3 → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (partialDerivScalar i f) :=
  hf.fderiv_apply ℝ (basis3 i)

lemma differentiable_of_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

lemma pd_snd {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : Space3) :
    partialDerivScalar i (partialDerivScalar j f) x = fderiv ℝ (fderiv ℝ f) x (basis3 i) (basis3 j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    differentiable_of_smooth (hf.fderiv_right (m := ∞) (by simp)) x
  change fderiv ℝ (fun y => fderiv ℝ f y (basis3 j)) x (basis3 i) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

lemma pd_comm {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    partialDerivScalar i (partialDerivScalar j f) = partialDerivScalar j (partialDerivScalar i f) := by
  funext x
  rw [pd_snd hf, pd_snd hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma pd_sub {f g : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space3) :
    partialDerivScalar i (fun y => f y - g y) x = partialDerivScalar i f x - partialDerivScalar i g x := by
  unfold partialDerivScalar
  rw [fderiv_fun_sub (differentiable_of_smooth hf x) (differentiable_of_smooth hg x)]
  simp

lemma pd_const_mul {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin 3) (x : Space3) :
    partialDerivScalar i (fun y => c * f y) x = c * partialDerivScalar i f x := by
  unfold partialDerivScalar
  rw [fderiv_const_mul (differentiable_of_smooth hf x)]
  simp

lemma pd_sum {ι : Type*} (S : Finset ι) {f : ι → Space3 → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) (i : Fin 3)
    (x : Space3) :
    partialDerivScalar i (fun y => ∑ k ∈ S, f k y) x = ∑ k ∈ S, partialDerivScalar i (f k) x := by
  unfold partialDerivScalar
  rw [fderiv_fun_sum (fun k _ => differentiable_of_smooth (hf k) x)]
  simp

lemma laplacianScalar_eq (f : Space3 → ℝ) (x : Space3) :
    laplacianScalar f x = ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k f) x := rfl

lemma contDiff_laplacianScalar {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (laplacianScalar f) := by
  change ContDiff ℝ ∞ (fun x => ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k f) x)
  exact ContDiff.sum fun k _ => contDiff_pd (contDiff_pd hf k) k

lemma hasCompactSupport_of_zero {E F : Type*} [NormedAddCommGroup E] [Zero F] {f : E → F} {K : Set E}
    (hK : IsCompact K) (h : ∀ x, x ∉ K → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro hK h

lemma pd_eq_zero_of_notMem {f : Space3 → ℝ} {i : Fin 3} {x : Space3} (hx : x ∉ tsupport f) :
    partialDerivScalar i f x = 0 := by
  have h : x ∉ tsupport (fderiv ℝ f) := fun h => hx (tsupport_fderiv_subset ℝ h)
  simp [partialDerivScalar, image_eq_zero_of_notMem_tsupport h]

lemma tsupport_pd_subset (f : Space3 → ℝ) (i : Fin 3) : tsupport (partialDerivScalar i f) ⊆ tsupport f :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (pd_eq_zero_of_notMem h)) (isClosed_tsupport f)

lemma laplacianScalar_eq_zero_of_notMem {f : Space3 → ℝ} {x : Space3} (hx : x ∉ tsupport f) :
    laplacianScalar f x = 0 := by
  rw [laplacianScalar_eq]
  exact Finset.sum_eq_zero fun k _ => pd_eq_zero_of_notMem fun h => hx (tsupport_pd_subset f k h)

lemma pd_laplacianScalar {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : Space3) :
    partialDerivScalar i (laplacianScalar f) x = laplacianScalar (partialDerivScalar i f) x := by
  change partialDerivScalar i (fun y => ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k f) y) x = _
  rw [pd_sum _ fun k => contDiff_pd (contDiff_pd hf k) k, laplacianScalar_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_comm (contDiff_pd hf k) i k, pd_comm hf i k]

lemma laplacianScalar_sub {f g : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space3) :
    laplacianScalar (fun y => f y - g y) x = laplacianScalar f x - laplacianScalar g x := by
  simp only [laplacianScalar_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : partialDerivScalar k (fun y => f y - g y) =
      fun y => partialDerivScalar k f y - partialDerivScalar k g y := funext fun y => pd_sub hf hg k y
  rw [h, pd_sub (contDiff_pd hf k) (contDiff_pd hg k)]

lemma laplacianScalar_sum {ι : Type*} (S : Finset ι) {f : ι → Space3 → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (x : Space3) :
    laplacianScalar (fun y => ∑ k ∈ S, f k y) x = ∑ k ∈ S, laplacianScalar (f k) x := by
  simp only [laplacianScalar_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : partialDerivScalar j (fun y => ∑ k ∈ S, f k y) = fun y => ∑ k ∈ S, partialDerivScalar j (f k) y :=
    funext fun y => pd_sum S hf j y
  rw [h, pd_sum S fun k => contDiff_pd (hf k) j]

lemma contDiff_coord {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η) (i : Fin 3) : ContDiff ℝ ∞ (fun y => η y i) :=
  contDiff_euclidean.1 hη i

lemma hasCompactSupport_coord {η : Space3 → Space3} (hη : HasCompactSupport η) (i : Fin 3) :
    HasCompactSupport (fun y => η y i) :=
  hη.comp_left (g := fun v : Space3 => v i) rfl

lemma tsupport_coord_subset (η : Space3 → Space3) (i : Fin 3) : tsupport (fun y => η y i) ⊆ tsupport η :=
  closure_mono fun x hx => by
    intro h
    exact hx (by simp [h])

lemma contDiff_gradScalar {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradScalar f) :=
  contDiff_euclidean.2 fun i => contDiff_pd hf i

lemma contDiff_laplacianVec {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (laplacianVec η) :=
  contDiff_euclidean.2 fun i => contDiff_laplacianScalar (contDiff_coord hη i)

lemma laplacianVec_eq_zero_of_notMem {η : Space3 → Space3} {x : Space3} (hx : x ∉ tsupport η) :
    laplacianVec η x = 0 := by
  ext i
  exact laplacianScalar_eq_zero_of_notMem fun h => hx (tsupport_coord_subset η i h)

/-- The Laplacian of a solenoidal test field is a solenoidal test field. -/
lemma laplacianVec_test {η : Space3 → Space3} (hη : IsSmoothCompactSolenoidal η) :
    IsSmoothCompactSolenoidal (laplacianVec η) := by
  refine ⟨⟨contDiff_laplacianVec hη.1.1, HasCompactSupport.intro hη.1.2.isCompact fun x hx =>
    laplacianVec_eq_zero_of_notMem hx⟩, fun x => ?_⟩
  have h1 : divVec (laplacianVec η) x =
      ∑ j : Fin 3, laplacianScalar (partialDerivScalar j (fun y => η y j)) x :=
    Finset.sum_congr rfl fun j _ => pd_laplacianScalar (contDiff_coord hη.1.1 j) j x
  rw [h1, ← laplacianScalar_sum _ fun j => contDiff_pd (contDiff_coord hη.1.1 j) j]
  have h2 : (fun y => ∑ j : Fin 3, partialDerivScalar j (fun z => η z j) y) = fun _ => (0 : ℝ) :=
    funext fun y => hη.2 y
  have h3 : ∀ k : Fin 3, partialDerivScalar k (fun _ : Space3 => (0 : ℝ)) = fun _ => 0 := fun k =>
    funext fun y => by simp [partialDerivScalar]
  rw [h2, laplacianScalar_eq]
  exact Finset.sum_eq_zero fun k _ => by rw [h3, h3]

/-- For a scalar test `b` the field `(Δ b) e_i - ∇ ∂_i b` is a solenoidal test field. -/
lemma laplacian_basis_sub_grad_test {b : Space3 → ℝ} (hb : IsSmoothCompactScalar b) (i : Fin 3) :
    IsSmoothCompactSolenoidal
      (fun y => laplacianScalar b y • basis3 i - gradScalar (partialDerivScalar i b) y) := by
  have hpi := contDiff_pd hb.1 i
  refine ⟨⟨((contDiff_laplacianScalar hb.1).smul contDiff_const).sub (contDiff_gradScalar hpi), ?_⟩, fun x => ?_⟩
  · refine HasCompactSupport.intro hb.2.isCompact fun x hx => ?_
    have h1 : gradScalar (partialDerivScalar i b) x = 0 := by
      ext j
      exact pd_eq_zero_of_notMem fun h => hx (tsupport_pd_subset b i h)
    simp [h1, laplacianScalar_eq_zero_of_notMem hx]
  · have h1 : ∀ j : Fin 3, partialDerivScalar j (fun y => (laplacianScalar b y • basis3 i -
        gradScalar (partialDerivScalar i b) y) j) x =
        basis3 i j * partialDerivScalar j (laplacianScalar b) x -
          partialDerivScalar j (partialDerivScalar j (partialDerivScalar i b)) x := by
      intro j
      have h2 : (fun y => (laplacianScalar b y • basis3 i - gradScalar (partialDerivScalar i b) y) j) =
          fun y => basis3 i j * laplacianScalar b y - partialDerivScalar j (partialDerivScalar i b) y := by
        funext y
        change laplacianScalar b y * basis3 i j - partialDerivScalar j (partialDerivScalar i b) y = _
        ring
      rw [h2, pd_sub (contDiff_const.mul (contDiff_laplacianScalar hb.1)) (contDiff_pd hpi j),
        pd_const_mul (contDiff_laplacianScalar hb.1)]
    unfold divVec
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← laplacianScalar_eq,
      ← pd_laplacianScalar hb.1]
    simp [basis3]

end NavierStokesPrevalence.HeatTests
