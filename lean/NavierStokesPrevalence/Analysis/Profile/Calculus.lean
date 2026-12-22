-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ProfileAux

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Smoothness and scaling of the differential operators -/

lemma contDiff_component {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) (i : Fin 3) : ContDiff ℝ ∞ (fun y => v y i) :=
  (contDiff_euclidean.1 hv) i

lemma contDiff_partialDerivScalar {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDerivScalar i φ) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact hfd.clm_apply contDiff_const

lemma contDiff_gradScalar {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (gradScalar φ) :=
  contDiff_euclidean.2 fun i => contDiff_partialDerivScalar hφ i

lemma contDiff_divVec {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (divVec v) :=
  ContDiff.sum fun i _ => contDiff_partialDerivScalar (contDiff_component hv i) i

lemma contDiff_laplacianVec {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (laplacianVec v) :=
  contDiff_euclidean.2 fun i => contDiff_divVec (contDiff_gradScalar (contDiff_component hv i))

lemma contDiff_divTensor {B : Space3 → Fin 3 → Fin 3 → ℝ} (hB : ∀ i k, ContDiff ℝ ∞ (fun y => B y i k)) :
    ContDiff ℝ ∞ (divTensor B) := by
  refine contDiff_euclidean.2 fun i => ?_
  change ContDiff ℝ ∞ fun x => ∑ k : Fin 3, partialDerivScalar k (fun y => B y i k) x
  exact ContDiff.sum fun k _ => contDiff_partialDerivScalar (hB i k) k

lemma contDiff_outerProd {v w : Space3 → Space3} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (i k : Fin 3) :
    ContDiff ℝ ∞ (fun y => outerProd (v y) (w y) i k) :=
  (contDiff_component hv i).mul (contDiff_component hw k)

lemma contDiff_radialDeriv {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun y => fderiv ℝ v y y) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact hfd.clm_apply contDiff_id

lemma partialDerivScalar_scale {f : Space3 → ℝ} (hf : Differentiable ℝ f) (aa cc : ℝ) (i : Fin 3) (x : Space3) :
    partialDerivScalar i (fun y => aa * f (cc • y)) x = aa * cc * partialDerivScalar i f (cc • x) := by
  have hin : HasFDerivAt (fun y : Space3 => cc • y) (cc • ContinuousLinearMap.id ℝ Space3) x :=
    (hasFDerivAt_id x).const_smul cc
  have hcomp := ((hf (cc • x)).hasFDerivAt.comp x hin).const_mul aa
  have hfd : fderiv ℝ (fun y => aa * f (cc • y)) x = aa • (fderiv ℝ f (cc • x)).comp (cc • ContinuousLinearMap.id ℝ Space3) :=
    hcomp.fderiv
  unfold partialDerivScalar
  rw [hfd]
  simp [mul_assoc]

lemma gradScalar_scale {f : Space3 → ℝ} (hf : Differentiable ℝ f) (aa cc : ℝ) (x : Space3) :
    gradScalar (fun y => aa * f (cc • y)) x = (aa * cc) • gradScalar f (cc • x) := by
  ext i
  exact partialDerivScalar_scale hf aa cc i x

lemma laplacianScalar_scale {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (aa cc : ℝ) (x : Space3) :
    laplacianScalar (fun y => aa * f (cc • y)) x = aa * cc * cc * laplacianScalar f (cc • x) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hinner : ∀ i : Fin 3, (fun y => gradScalar (fun z => aa * f (cc • z)) y i)
      = fun y => (aa * cc) * partialDerivScalar i f (cc • y) := by
    intro i
    funext y
    exact partialDerivScalar_scale hdiff aa cc i y
  unfold laplacianScalar divVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hinner i]
  exact partialDerivScalar_scale ((contDiff_partialDerivScalar hf i).differentiable (by simp)) (aa * cc) cc i x

lemma laplacianVec_scale {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) (aa cc : ℝ) (x : Space3) :
    laplacianVec (fun y => aa • v (cc • y)) x = (aa * cc * cc) • laplacianVec v (cc • x) := by
  ext i
  exact laplacianScalar_scale (contDiff_component hv i) aa cc x

lemma divTensor_scale {B : Space3 → Fin 3 → Fin 3 → ℝ} (hB : ∀ i k, ContDiff ℝ ∞ (fun y => B y i k)) (aa cc : ℝ) (x : Space3) :
    divTensor (fun y i k => aa * B (cc • y) i k) x = (aa * cc) • divTensor B (cc • x) := by
  ext i
  change ∑ k : Fin 3, partialDerivScalar k (fun y => aa * B (cc • y) i k) x
    = (aa * cc) * ∑ k : Fin 3, partialDerivScalar k (fun y => B y i k) (cc • x)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => partialDerivScalar_scale ((hB i k).differentiable (by simp)) aa cc k x

lemma hasDerivAt_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (Real.sqrt s)⁻¹) (-(1 / 2 : ℝ) * ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹)) t := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have h1 := (Real.hasDerivAt_sqrt ht.ne').inv hs
  convert h1 using 1
  field_simp

lemma inv_sqrt_mul_self {t : ℝ} (ht : 0 < t) : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt ht.le]

/-- The time derivative of `t^β V(x/√t)`. -/
lemma deriv_selfSimilar {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) (β : ℝ) {t : ℝ} (ht : 0 < t) (x : Space3) :
    deriv (fun s : ℝ => s ^ β • v ((Real.sqrt s)⁻¹ • x)) t = (t ^ β * t⁻¹) •
      (β • v ((Real.sqrt t)⁻¹ • x) - (1 / 2 : ℝ) • fderiv ℝ v ((Real.sqrt t)⁻¹ • x) ((Real.sqrt t)⁻¹ • x)) := by
  set cc : ℝ := (Real.sqrt t)⁻¹ with hcc
  have hsq : cc * cc = t⁻¹ := inv_sqrt_mul_self ht
  have hpow : HasDerivAt (fun s : ℝ => s ^ β) (β * t ^ (β - 1)) t := Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hin : HasDerivAt (fun s : ℝ => (Real.sqrt s)⁻¹ • x) ((-(1 / 2 : ℝ) * (cc * cc * cc)) • x) t :=
    (hasDerivAt_inv_sqrt ht).smul_const x
  have hvd : HasFDerivAt v (fderiv ℝ v (cc • x)) (cc • x) := (hv.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => v ((Real.sqrt s)⁻¹ • x)) (fderiv ℝ v (cc • x) ((-(1 / 2 : ℝ) * (cc * cc * cc)) • x)) t :=
    hvd.comp_hasDerivAt t hin
  have hall := (hpow.smul hcomp).deriv
  have hrp : t ^ (β - 1) = t ^ β * t⁻¹ := by rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]
  refine hall.trans ?_
  rw [hrp, map_smul, map_smul, hsq]
  module

lemma deriv_selfSimilar_half {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) {t : ℝ} (ht : 0 < t) (x : Space3) :
    deriv (fun s : ℝ => (Real.sqrt s)⁻¹ • v ((Real.sqrt s)⁻¹ • x)) t = ((Real.sqrt t)⁻¹ * t⁻¹) •
      ((-(1 / 2) : ℝ) • v ((Real.sqrt t)⁻¹ • x) - (1 / 2 : ℝ) • fderiv ℝ v ((Real.sqrt t)⁻¹ • x) ((Real.sqrt t)⁻¹ • x)) := by
  have hpow : ∀ s : ℝ, 0 < s → (Real.sqrt s)⁻¹ = s ^ (-(1 / 2) : ℝ) := by
    intro s hs
    rw [Real.rpow_neg hs.le, Real.sqrt_eq_rpow]
  have heq : (fun s : ℝ => (Real.sqrt s)⁻¹ • v ((Real.sqrt s)⁻¹ • x))
      =ᶠ[𝓝 t] fun s : ℝ => s ^ (-(1 / 2) : ℝ) • v ((Real.sqrt s)⁻¹ • x) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [← hpow s hs]
  rw [heq.deriv_eq, deriv_selfSimilar hv _ ht x, ← hpow t ht]

/-- The self-similar form of the Navier--Stokes equations in physical time. -/
theorem selfSimilar_solves_NS {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) {pr : Space3 → ℝ} (hpr : Differentiable ℝ pr)
    (heq : ∀ y : Space3, gradScalar pr y = laplacianVec v y + (1 / 2 : ℝ) • fderiv ℝ v y y + (1 / 2 : ℝ) • v y
      - divTensor (fun z => outerProd (v z) (v z)) y) {t : ℝ} (ht : 0 < t) (x : Space3) :
    deriv (fun s => (Real.sqrt s)⁻¹ • v ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => (Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y)) x + divTensor (fun y =>
          outerProd ((Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y))) x
      + gradScalar (fun y => t⁻¹ * pr ((Real.sqrt t)⁻¹ • y)) x = 0 := by
  have htensor : (fun y => outerProd ((Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y)))
      = fun y i k => t⁻¹ * (fun z => outerProd (v z) (v z)) ((Real.sqrt t)⁻¹ • y) i k := by
    funext y i k
    simp only [outerProd, PiLp.smul_apply, smul_eq_mul]
    rw [← inv_sqrt_mul_self ht]
    ring
  rw [deriv_selfSimilar_half hv ht, laplacianVec_scale hv, htensor,
    divTensor_scale (B := fun z => outerProd (v z) (v z)) (contDiff_outerProd hv hv), gradScalar_scale hpr, heq,
    mul_assoc (Real.sqrt t)⁻¹, inv_sqrt_mul_self ht]
  module

/-- The growing mode of the linearized equations in physical time. -/
theorem selfSimilar_solves_linear {v w : Space3 → Space3} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (lam : ℝ)
    {pr : Space3 → ℝ} (hpr : Differentiable ℝ pr)
    (heq : ∀ y : Space3, gradScalar pr y = laplacianVec w y + (1 / 2 : ℝ) • fderiv ℝ w y y + ((1 / 2 : ℝ) - lam) • w y
      - divTensor (fun z i k => outerProd (v z) (w z) i k + outerProd (w z) (v z) i k) y) {t : ℝ} (ht : 0 < t) (x : Space3) :
    deriv (fun s => s ^ (lam - (1 / 2 : ℝ)) • w ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => t ^ (lam - (1 / 2 : ℝ)) • w ((Real.sqrt t)⁻¹ • y)) x + divTensor (fun y => fun i k =>
          outerProd ((Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y)) (t ^ (lam - (1 / 2 : ℝ)) • w ((Real.sqrt t)⁻¹ • y)) i k +
          outerProd (t ^ (lam - (1 / 2 : ℝ)) • w ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y)) i k) x
      + gradScalar (fun y => t ^ (lam - 1) * pr ((Real.sqrt t)⁻¹ • y)) x = 0 := by
  have hinv : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have hlam : t ^ (lam - 1) = t ^ (lam - (1 / 2 : ℝ)) * (Real.sqrt t)⁻¹ := by
    rw [hinv, ← Real.rpow_add ht]
    congr 1
    ring
  have htensor : (fun (y : Space3) (i k : Fin 3) =>
          outerProd ((Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y)) (t ^ (lam - (1 / 2 : ℝ)) • w ((Real.sqrt t)⁻¹ • y)) i k +
          outerProd (t ^ (lam - (1 / 2 : ℝ)) • w ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • v ((Real.sqrt t)⁻¹ • y)) i k)
      = fun y i k => (t ^ (lam - (1 / 2 : ℝ)) * (Real.sqrt t)⁻¹) *
          (fun z i k => outerProd (v z) (w z) i k + outerProd (w z) (v z) i k) ((Real.sqrt t)⁻¹ • y) i k := by
    funext y i k
    simp only [outerProd, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [deriv_selfSimilar hw _ ht, laplacianVec_scale hw, htensor,
    divTensor_scale (B := fun z i k => outerProd (v z) (w z) i k + outerProd (w z) (v z) i k)
      (fun i k => (contDiff_outerProd hv hw i k).add (contDiff_outerProd hw hv i k)), hlam, gradScalar_scale hpr, heq,
    mul_assoc (t ^ (lam - (1 / 2 : ℝ))), inv_sqrt_mul_self ht]
  module

end NavierStokesPrevalence.ProfileAux
