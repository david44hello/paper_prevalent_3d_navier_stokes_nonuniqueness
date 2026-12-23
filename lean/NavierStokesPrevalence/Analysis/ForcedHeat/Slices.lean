-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.ForcedHeat.Tests
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ForcedHeat

open scoped BigOperators ContDiff ENNReal Topology
open MeasureTheory Filter Set

/-! # The weak equation on one time slice -/

theorem inner_gradSpace (y w : GradSpace) : inner ℝ y w = ∑ k, inner ℝ (y k) (w k) := PiLp.inner_apply _ _

theorem integrable_inner_field (u w : L2Field) :
    Integrable (fun x : Space3 => inner ℝ (u x) (w x)) (volume : Measure Space3) := L2.integrable_inner u w

theorem inner_field (u w : L2Field) : inner ℝ u w = ∫ x : Space3, inner ℝ (u x) (w x) := L2.inner_def u w

/-- The inner product of gradients as one integral. -/
theorem inner_gradSpace_eq_integral (y w : GradSpace) :
    inner ℝ y w = ∫ x : Space3, ∑ k, inner ℝ (y k x) (w k x) := by
  rw [inner_gradSpace, integral_finsetSum _ fun k _ => integrable_inner_field (y k) (w k)]
  exact Finset.sum_congr rfl fun k _ => inner_field _ _

/-- The gradient field of a test in `GradSpace`, after the Leray projection. -/
noncomputable def gradTest (ζ : ℝ × Space3 → Space3) (t : ℝ) : GradSpace :=
  WithLp.toLp 2 fun k => lerayL (slice (dx k ζ) t)

variable {ζ : ℝ × Space3 → Space3}

theorem gradTest_apply (t : ℝ) (k : Fin 3) : gradTest ζ t k = lerayL (slice (dx k ζ) t) := rfl

theorem continuous_gradTest (h : IsTest ζ) : Continuous (gradTest ζ) := by
  have h1 : ∀ k, Continuous fun t => lerayL (slice (dx k ζ) t) := fun k =>
    lerayL.continuous.comp (continuous_slice (h.dx k))
  have h2 : Continuous fun (t : ℝ) (k : Fin 3) => lerayL (slice (dx k ζ) t) := continuous_pi h1
  unfold gradTest
  exact (PiLp.continuous_toLp 2 fun _ : Fin 3 => L2Field).comp h2

theorem gradTrunc_lerayE_slice (h : IsTest ζ) (t : ℝ) (n : ℕ) :
    gradTrunc n (lerayE (slice ζ t)) = cutGrad n (gradTest ζ t) := by
  have h1 : ∀ k, IsDeriv k (lerayE (slice ζ t)).1 (gradTest ζ t k) := by
    intro k
    rw [lerayE_coe, gradTest_apply]
    exact (isDeriv_slice h t k).lerayL
  exact (gradTrunc_eq_iff (lerayE (slice ζ t)) (gradTest ζ t)).2 h1 n

theorem hasDerivAt_lerayE_slice (h : IsTest ζ) (t : ℝ) :
    HasDerivAt (fun s => lerayE (slice ζ s)) (lerayE (slice (dt ζ) t)) t :=
  lerayE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice h t)

/-- The gradient pairs with a test through the Laplacian. -/
theorem inner_grad_gradTest (h : IsTest ζ) (t : ℝ) (v : EnergySpace) (W : GradSpace) (hW : ∀ k, IsDeriv k v.1 (W k)) :
    inner ℝ W (gradTest ζ t) = -inner ℝ v.1 (∑ k, slice (dx k (dx k ζ)) t) := by
  rw [inner_gradSpace, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gradTest_apply, ← inner_lerayL, lerayL_eq_self ((hW k).isWeaklyDivFree v.2), inner_field, inner_field]
  have hw := (weakGrad_iff v.1 fun k => W k).2 hW k _ ((h.dx k).isSmoothCompactVec t)
  have h1 : ∫ x : Space3, inner ℝ (W k x) (slice (dx k ζ) t x) = ∫ x : Space3, inner ℝ (W k x) (dx k ζ (t, x)) := by
    refine integral_congr_ae ?_
    filter_upwards [slice_ae (h.dx k) t] with x hx
    rw [hx]
  have h2 : ∫ x : Space3, inner ℝ (v.1 x) (slice (dx k (dx k ζ)) t x) =
      ∫ x : Space3, inner ℝ (v.1 x) (partialDerivVec k (fun y => dx k ζ (t, y)) x) := by
    refine integral_congr_ae ?_
    filter_upwards [slice_ae ((h.dx k).dx k) t] with x hx
    rw [hx, partialDerivVec_eq (h.dx k)]
  rw [h1, h2, hw]

theorem coeFn_sum_field (f : Fin 3 → L2Field) : (∑ k, f k : L2Field) =ᵐ[volume] fun x => ∑ k, f k x := by
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (f 0 + f 1) (f 2), Lp.coeFn_add (f 0) (f 1)] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.add_apply, Fin.sum_univ_three]

theorem coeFn_sum_scalar (f : Fin 3 → L2Scalar) : (∑ k, f k : L2Scalar) =ᵐ[volume] fun x => ∑ k, f k x := by
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (f 0 + f 1) (f 2), Lp.coeFn_add (f 0) (f 1)] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.add_apply, Fin.sum_univ_three]

/-- The integrand of the weak equation on one time slice. -/
theorem slice_equation (h : IsTest ζ) (t : ℝ) (v : EnergySpace) (W g : GradSpace) (hW : ∀ k, IsDeriv k v.1 (W k))
    (G : Space3 → Fin 3 → Fin 3 → ℝ) (hG : ∀ᵐ x : Space3, ∀ i k, G x i k = g k x i)
    (p : Space3 → ℝ) (hp : p =ᵐ[volume] doubleRiesz fun i k => compL2 i (g k)) :
    ∫ x : Space3, (-inner ℝ (v.1 x) (timeDerivVec ζ t x + laplacianVec (fun y => ζ (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, G x i k * partialDerivScalar k (fun y => ζ (t, y) i) x
        - p x * divVec (fun y => ζ (t, y)) x) =
      -inner ℝ v (lerayE (slice (dt ζ) t)) + inner ℝ (W - g) (gradTest ζ t) := by
  let L : L2Field := ∑ k, slice (dx k (dx k ζ)) t
  let q : L2Scalar := ∑ j, compL2 j (slice (dx j ζ) t)
  let P : L2Scalar := doubleRiesz fun i k => compL2 i (g k)
  have hint : ∫ x : Space3, (-inner ℝ (v.1 x) (timeDerivVec ζ t x + laplacianVec (fun y => ζ (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, G x i k * partialDerivScalar k (fun y => ζ (t, y) i) x
        - p x * divVec (fun y => ζ (t, y)) x) =
      ∫ x : Space3, (-inner ℝ (v.1 x) ((slice (dt ζ) t + L : L2Field) x) - ∑ k, inner ℝ (g k x) (slice (dx k ζ) t x)
        - inner ℝ (P x) (q x)) := by
    refine integral_congr_ae ?_
    filter_upwards [slice_ae h.dt t, coeFn_sum_field fun k => slice (dx k (dx k ζ)) t,
      ae_all_iff.2 fun k => slice_ae ((h.dx k).dx k) t, ae_all_iff.2 fun k => slice_ae (h.dx k) t,
      Lp.coeFn_add (slice (dt ζ) t) L, hG, hp, coeFn_sum_scalar fun j => compL2 j (slice (dx j ζ) t),
      ae_all_iff.2 fun j => compL2_ae j (slice (dx j ζ) t)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    have e1 : (slice (dt ζ) t + L : L2Field) x = timeDerivVec ζ t x + laplacianVec (fun y => ζ (t, y)) x := by
      rw [h5, Pi.add_apply, h1, timeDerivVec_eq h, laplacianVec_eq h, h2]
      simp_rw [h3]
    have e2 : ∑ i : Fin 3, ∑ k : Fin 3, G x i k * partialDerivScalar k (fun y => ζ (t, y) i) x =
        ∑ k, inner ℝ (g k x) (slice (dx k ζ) t x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h6, partialDerivScalar_eq h, h4, RCLike.inner_apply, conj_trivial, mul_comm]
    have e3 : p x * divVec (fun y => ζ (t, y)) x = inner ℝ (P x) (q x) := by
      rw [h7, divVec_eq h, h8, RCLike.inner_apply, conj_trivial, mul_comm]
      simp_rw [h9, h4]
      rfl
    rw [e1, e2, e3]
  have i1 := (integrable_inner_field v.1 (slice (dt ζ) t + L)).neg
  have i2 : Integrable (fun x : Space3 => ∑ k, inner ℝ (g k x) (slice (dx k ζ) t x)) (volume : Measure Space3) :=
    integrable_finsetSum _ fun k _ => integrable_inner_field (g k) (slice (dx k ζ) t)
  have i3 : Integrable (fun x : Space3 => inner ℝ (P x) (q x)) (volume : Measure Space3) := L2.integrable_inner P q
  have hsplit : ∫ x : Space3, (-inner ℝ (v.1 x) ((slice (dt ζ) t + L : L2Field) x)
        - ∑ k, inner ℝ (g k x) (slice (dx k ζ) t x) - inner ℝ (P x) (q x)) =
      -inner ℝ v.1 (slice (dt ζ) t + L) - ∑ k, inner ℝ (g k) (slice (dx k ζ) t) - inner ℝ P q := by
    have s1 := integral_sub (i1.sub i2) i3
    have s2 := integral_sub i1 i2
    simp only [Pi.sub_apply, Pi.neg_apply] at s1 s2
    rw [s1, s2, integral_neg, integral_finsetSum _ fun k _ => integrable_inner_field (g k) (slice (dx k ζ) t),
      inner_field, L2.inner_def P q]
    simp_rw [inner_field]
  have hg : inner ℝ g (gradTest ζ t) = ∑ k, inner ℝ (g k) (slice (dx k ζ) t) + inner ℝ P q := by
    rw [inner_gradSpace]
    exact sum_inner_lerayL_deriv (fun k => g k) (slice ζ t) (fun k => slice (dx k ζ) t) (isDeriv_slice h t)
  rw [hint, hsplit, inner_lerayE, inner_sub_left, inner_grad_gradTest h t v W hW, hg, inner_add_right]
  ring

end NavierStokesPrevalence.ForcedHeat
