-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Profile.Calculus
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ProfileAux

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # A smooth field orthogonal to all solenoidal fields is a gradient -/

lemma hasCompactSupport_partialDerivScalar {φ : Space3 → ℝ} (hφ : HasCompactSupport φ) (i : Fin 3) :
    HasCompactSupport (partialDerivScalar i φ) :=
  hφ.fderiv_apply ℝ (basis3 i)

/-- Integration by parts against a compactly supported test function. -/
lemma integral_mul_partialDerivScalar {f ψ : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hψ : IsSmoothCompactScalar ψ) (i : Fin 3) :
    ∫ x : Space3, f x * partialDerivScalar i ψ x = -∫ x : Space3, partialDerivScalar i f x * ψ x := by
  have hfc : Continuous f := hf.continuous
  have hψc : Continuous ψ := hψ.1.continuous
  have hdf : Continuous (partialDerivScalar i f) := (contDiff_partialDerivScalar hf i).continuous
  have hdψ : Continuous (partialDerivScalar i ψ) := (contDiff_partialDerivScalar hψ.1 i).continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hψ.1.differentiable (by simp) x)
  · exact (hdf.mul hψc).integrable_of_hasCompactSupport hψ.2.mul_left
  · exact (hfc.mul hdψ).integrable_of_hasCompactSupport (hasCompactSupport_partialDerivScalar hψ.2 i).mul_left
  · exact (hfc.mul hψc).integrable_of_hasCompactSupport hψ.2.mul_left

lemma partialDerivScalar_comm {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) (x : Space3) :
    partialDerivScalar i (partialDerivScalar j φ) x = partialDerivScalar j (partialDerivScalar i φ) x := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x := hfd.differentiable (by simp) x
  have hexp : ∀ a b : Fin 3, partialDerivScalar a (partialDerivScalar b φ) x
      = fderiv ℝ (fderiv ℝ φ) x (basis3 a) (basis3 b) := by
    intro a b
    change fderiv ℝ (fun y => fderiv ℝ φ y (basis3 b)) x (basis3 a) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hexp i j, hexp j i]
  exact hsymm (basis3 i) (basis3 j)

/-- The divergence-free test field `∂_j ψ e_i - ∂_i ψ e_j`. -/
noncomputable def curlTest (ψ : Space3 → ℝ) (i j : Fin 3) (x : Space3) : Space3 :=
  partialDerivScalar j ψ x • basis3 i - partialDerivScalar i ψ x • basis3 j

lemma inner_basis3 (v : Space3) (i : Fin 3) : inner ℝ v (basis3 i) = v i := by
  simp [basis3, EuclideanSpace.inner_single_right]

lemma inner_curlTest (v : Space3) (ψ : Space3 → ℝ) (i j : Fin 3) (x : Space3) :
    inner ℝ v (curlTest ψ i j x) = v i * partialDerivScalar j ψ x - v j * partialDerivScalar i ψ x := by
  rw [curlTest, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_basis3, inner_basis3]
  ring

lemma memLp_curlTest {ψ : Space3 → ℝ} (hψ : IsSmoothCompactScalar ψ) (i j : Fin 3) :
    MemLp (curlTest ψ i j) 2 (volume : Measure Space3) := by
  have hterm : ∀ a b : Fin 3, MemLp (fun x => partialDerivScalar a ψ x • basis3 b) 2 (volume : Measure Space3) := by
    intro a b
    refine Continuous.memLp_of_hasCompactSupport ?_ ?_
    · exact (contDiff_partialDerivScalar hψ.1 a).continuous.smul continuous_const
    · exact (hasCompactSupport_partialDerivScalar hψ.2 a).smul_right
  exact (hterm j i).sub (hterm i j)

lemma integrable_mul_of_compact {f g : Space3 → ℝ} (hf : Continuous f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun x : Space3 => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left

lemma integral_inner_curlTest {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) {ψ : Space3 → ℝ} (hψ : IsSmoothCompactScalar ψ)
    (i j : Fin 3) : ∫ x : Space3, inner ℝ (v x) (curlTest ψ i j x)
      = ∫ x : Space3, ψ x • (partialDerivScalar i (fun y => v y j) x - partialDerivScalar j (fun y => v y i) x) := by
  have hdψ : ∀ a : Fin 3, Continuous (partialDerivScalar a ψ) := fun a => (contDiff_partialDerivScalar hψ.1 a).continuous
  have hdc : ∀ a : Fin 3, HasCompactSupport (partialDerivScalar a ψ) := fun a => hasCompactSupport_partialDerivScalar hψ.2 a
  have hvc : ∀ a : Fin 3, Continuous (fun x => v x a) := fun a => (contDiff_component hv a).continuous
  have hdv : ∀ a b : Fin 3, Continuous (partialDerivScalar a (fun y => v y b)) :=
    fun a b => (contDiff_partialDerivScalar (contDiff_component hv b) a).continuous
  simp_rw [inner_curlTest]
  rw [integral_sub (integrable_mul_of_compact (hvc i) (hdψ j) (hdc j)) (integrable_mul_of_compact (hvc j) (hdψ i) (hdc i)),
    integral_mul_partialDerivScalar (contDiff_component hv i) hψ j,
    integral_mul_partialDerivScalar (contDiff_component hv j) hψ i, neg_sub_neg,
    ← integral_sub (integrable_mul_of_compact (hdv i j) hψ.1.continuous hψ.2)
      (integrable_mul_of_compact (hdv j i) hψ.1.continuous hψ.2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

lemma curlTest_weaklyDivFree {ψ : Space3 → ℝ} (hψ : IsSmoothCompactScalar ψ) (i j : Fin 3) :
    IsWeaklyDivFree ((memLp_curlTest hψ i j).toLp (curlTest ψ i j)) := by
  intro φ hφ
  have hcongr : (fun x : Space3 => inner ℝ (((memLp_curlTest hψ i j).toLp (curlTest ψ i j)) x) (gradScalar φ x))
      =ᵐ[volume] fun x => inner ℝ (gradScalar φ x) (curlTest ψ i j x) := by
    filter_upwards [(memLp_curlTest hψ i j).coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  rw [integral_congr_ae hcongr, integral_inner_curlTest (contDiff_gradScalar hφ.1) hψ i j]
  have hzero : ∀ x : Space3, ψ x • (partialDerivScalar i (fun y => gradScalar φ y j) x
      - partialDerivScalar j (fun y => gradScalar φ y i) x) = 0 := by
    intro x
    have hcomm : partialDerivScalar i (fun y => gradScalar φ y j) x = partialDerivScalar j (fun y => gradScalar φ y i) x :=
      partialDerivScalar_comm hφ.1 i j x
    rw [hcomm, sub_self, smul_zero]
  simp_rw [hzero]
  exact integral_zero _ _

/-- A smooth field orthogonal to all of `H` is curl free. -/
lemma curlFree_of_orthogonal {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v)
    (horth : ∀ h : EnergySpace, ∫ y : Space3, inner ℝ (v y) (h.1 y) = 0) (i j : Fin 3) (x : Space3) :
    partialDerivScalar i (fun y => v y j) x = partialDerivScalar j (fun y => v y i) x := by
  have hcont : Continuous fun x => partialDerivScalar i (fun y => v y j) x - partialDerivScalar j (fun y => v y i) x :=
    (contDiff_partialDerivScalar (contDiff_component hv j) i).continuous.sub
      (contDiff_partialDerivScalar (contDiff_component hv i) j).continuous
  have hae : ∀ᵐ x : Space3, partialDerivScalar i (fun y => v y j) x - partialDerivScalar j (fun y => v y i) x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable fun ψ hψs hψc => ?_
    have hψ : IsSmoothCompactScalar ψ := ⟨hψs, hψc⟩
    rw [← integral_inner_curlTest hv hψ i j]
    have htest := horth ⟨(memLp_curlTest hψ i j).toLp (curlTest ψ i j), curlTest_weaklyDivFree hψ i j⟩
    rw [← htest]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_curlTest hψ i j).coeFn_toLp] with x hx
    rw [hx]
  have hfun := (Continuous.ae_eq_iff_eq (volume : Measure Space3) hcont continuous_const).1 hae
  exact sub_eq_zero.1 (congrFun hfun x)

lemma eq_sum_basis3 (x : Space3) : x = ∑ i : Fin 3, x i • basis3 i := by
  ext j
  fin_cases j <;> simp [basis3, Fin.sum_univ_three]

lemma fderiv_component {v : Space3 → Space3} {a : Space3} (hv : DifferentiableAt ℝ v a) (w : Space3) (j : Fin 3) :
    fderiv ℝ v a w j = fderiv ℝ (fun y => v y j) a w := by
  have hcomp : HasFDerivAt (fun y => v y j) ((EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).comp (fderiv ℝ v a)) a :=
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt.comp a hv.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

lemma inner_fderiv_eq_sum {v : Space3 → Space3} {a : Space3} (hv : DifferentiableAt ℝ v a) (x y : Space3) :
    inner ℝ (fderiv ℝ v a x) y = ∑ i : Fin 3, ∑ j : Fin 3, x i * y j * partialDerivScalar i (fun z => v z j) a := by
  have hx : fderiv ℝ v a x = ∑ i : Fin 3, x i • fderiv ℝ v a (basis3 i) := by
    conv_lhs => rw [eq_sum_basis3 x]
    simp
  have hbasis : ∀ i : Fin 3, inner ℝ (fderiv ℝ v a (basis3 i)) y = ∑ j : Fin 3, y j * partialDerivScalar i (fun z => v z j) a := by
    intro i
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_component hv]
    rfl
  rw [hx, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, hbasis i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A smooth field orthogonal to all of `H` is a gradient. -/
theorem exists_potential {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v)
    (horth : ∀ h : EnergySpace, ∫ y : Space3, inner ℝ (v y) (h.1 y) = 0) :
    ∃ pr : Space3 → ℝ, Differentiable ℝ pr ∧ ∀ y : Space3, gradScalar pr y = v y := by
  let form : Space3 → Space3 →L[ℝ] ℝ := fun y => innerSL ℝ (v y)
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hform : ∀ a : Space3, HasFDerivAt form ((innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ).comp (fderiv ℝ v a)) a :=
    fun a => (innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ).hasFDerivAt.comp a (hvd a).hasFDerivAt
  have hsymm : ∀ a ∈ (Set.univ : Set Space3), ∀ x y, fderiv ℝ form a x y = fderiv ℝ form a y x := by
    intro a _ x y
    rw [(hform a).fderiv]
    change inner ℝ (fderiv ℝ v a x) y = inner ℝ (fderiv ℝ v a y) x
    rw [inner_fderiv_eq_sum (hvd a), inner_fderiv_eq_sum (hvd a), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [curlFree_of_orthogonal hv horth i j a]
    ring
  obtain ⟨pr, hpr⟩ := (convex_univ : Convex ℝ (Set.univ : Set Space3)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (fun a _ => (hform a).differentiableAt.differentiableWithinAt) hsymm
  refine ⟨pr, fun y => (hpr y trivial).differentiableAt, fun y => ?_⟩
  ext i
  change fderiv ℝ pr y (basis3 i) = v y i
  rw [(hpr y trivial).fderiv]
  exact inner_basis3 (v y) i

end NavierStokesPrevalence.ProfileAux
