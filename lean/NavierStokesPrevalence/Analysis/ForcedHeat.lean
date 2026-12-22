-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
import NavierStokesPrevalence.Analysis.ForcedHeat.Curry
import NavierStokesPrevalence.Analysis.ForcedHeat.Solution
import NavierStokesPrevalence.Analysis.ForcedHeat.Slices
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology ForcedHeat

/-! # The heat equation with a divergence forcing, in `L²` -/

/-- For `G ∈ L²((σ, S) × ℝ³)` and `z₀ ∈ H` the equation `∂_t v - Δ v + div G + ∇ p = 0`, `div v = 0`, `v(σ) = z₀`
has a solution in `C([σ, S]; H)` with a square-integrable gradient, the energy identity, and the pressure `∑ R_i R_k G_{ik}`. -/
theorem forcedHeat_solution (σ S : ℝ) (hσS : σ < S) (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (hG : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) (z₀ : EnergySpace) :
    ∃ (v : ℝ → EnergySpace) (gradV : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
      ContinuousOn v (Set.Icc σ S) ∧ v σ = z₀ ∧
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradV tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo σ S)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradV t x i) (η x) = -(∫ x : Space3, inner ℝ ((v t).1 x) (partialDerivVec i η x))) ∧
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) ∧
      (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
        ∫ t in Set.Ioo σ S, ∫ x : Space3,
          (-inner ℝ ((v t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, G t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - p t x * divVec (fun y => η (t, y)) x) = 0) ∧
      (∀ t ∈ Set.Icc σ S, (1 / 2 : ℝ) * ‖v t‖ ^ 2 + ∫ q in Set.Ioo σ t, ∫ x : Space3, gradNormSq gradV q x =
        (1 / 2 : ℝ) * ‖z₀‖ ^ 2 + ∫ q in Set.Ioo σ t, ∫ x : Space3,
          ∑ i : Fin 3, ∑ k : Fin 3, G q x i k * (gradV q x k) i) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo σ S)), ∃ g : Fin 3 → Fin 3 → L2Scalar,
        (∀ i k : Fin 3, g i k =ᵐ[volume] fun x => G t x i k) ∧ p t =ᵐ[volume] doubleRiesz g) := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  -- the forcing as a curve in the space of gradients
  let GF : Fin 3 → ℝ × Space3 → Space3 := fun k tx => WithLp.toLp 2 fun i => G tx.1 tx.2 i k
  have hG2 : ∀ k : Fin 3, MemLp (GF k) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) := fun k => memLp_piLp_iff.2 fun i => hG i k
  choose gc hgcm hgc2 hgcG using fun k => exists_curry (E := Space3) (hG2 k)
  let g : ℝ → GradSpace := fun t => WithLp.toLp 2 fun k => gc k t
  have hg : MemLp g 2 (volume.restrict (Set.Ioo σ S)) := memLp_piLp_iff.2 hgc2
  have hgG : ∀ᵐ t ∂(volume.restrict (Set.Ioo σ S)), ∀ᵐ x : Space3, ∀ i k, G t x i k = gc k t x i := by
    filter_upwards [ae_all_iff.2 hgcG] with t ht
    filter_upwards [ae_all_iff.2 ht] with x hx i k
    exact congrArg (fun y : Space3 => y i) (hx k)
  obtain ⟨v, W, hvc, hvσ, hWm, hW2, hgraph, hen, heq⟩ := truncSystem.exists_solution hσS z₀ hg
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo σ S)), ∀ k, IsDeriv k (v t).1 (W t k) := by
    filter_upwards [hgraph] with t ht
    exact (gradTrunc_eq_iff _ _).1 ht
  -- a jointly measurable gradient
  have hWkm : ∀ k : Fin 3, StronglyMeasurable fun t => W t k := fun k =>
    (PiLp.proj 2 (fun _ : Fin 3 => L2Field) k : GradSpace →L[ℝ] L2Field).continuous.comp_stronglyMeasurable hWm
  choose WF hWF2 hWFW using fun k => exists_uncurry_memLp (E := Space3) (hWkm k) (memLp_piLp_iff.1 hW2 k)
  have hWF : ∀ t, ∀ᵐ x : Space3, ∀ k, WF k (t, x) = W t k x := fun t => ae_all_iff.2 fun k => hWFW k t
  -- the pressure
  let pc : ℝ → L2Scalar := fun t => doubleRiesz fun i k => compL2 i (gc k t)
  have hpcm : StronglyMeasurable pc := Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      ((mult (rieszSym i k)).comp (compL2 i)).continuous.comp_stronglyMeasurable (hgcm k)
  have hpc2 : MemLp pc 2 (volume.restrict (Set.Ioo σ S)) := memLp_finsetSum _ fun i _ =>
    memLp_finsetSum _ fun k _ => ((mult (rieszSym i k)).comp (compL2 i)).comp_memLp' (hgc2 k)
  obtain ⟨pF, hpF2, hpFp⟩ := exists_uncurry_memLp (E := ℝ) hpcm hpc2
  refine ⟨v, fun t x k => WF k (t, x), fun t x => pF (t, x), hvc, hvσ, hWF2, ?_, hpF2, ?_, ?_, ?_⟩
  · -- the weak gradient
    filter_upwards [hderiv] with t ht i η hη
    rw [← (weakGrad_iff (v t).1 fun k => W t k).2 ht i η hη]
    refine integral_congr_ae ?_
    filter_upwards [hWF t] with x hx
    rw [hx]
  · -- the weak equation
    intro η hη1 hη2 hηs
    have hη : IsTest η := ⟨hη1, hη2⟩
    have hzero : ∀ t ∉ Set.Ioo σ S, slice η t = 0 := fun t ht => slice_eq_zero hη fun x => by
      by_contra h0
      exact ht (hηs (subset_tsupport _ h0)).1
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo σ S)), ∫ x : Space3,
          (-inner ℝ ((v t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, G t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - pF (t, x) * divVec (fun y => η (t, y)) x) =
        -inner ℝ (v t) (lerayE (slice (dt η) t)) + inner ℝ (W t - g t) (gradTest η t) := by
      filter_upwards [hderiv, hgG] with t ht htG
      exact slice_equation hη t (v t) (W t) (g t) ht (G t) htG (fun x => pF (t, x)) (hpFp t)
    rw [integral_congr_ae h1]
    have hec : Continuous fun t => lerayE (slice (dt η) t) := lerayE.continuous.comp (continuous_slice hη.dt)
    have hdc := continuous_gradTest hη
    have h2 := heq (fun t => lerayE (slice η t)) (fun t => lerayE (slice (dt η) t)) (gradTest η)
      (hasDerivAt_lerayE_slice hη) hec hdc (gradTrunc_lerayE_slice hη)
      (by rw [hzero σ (by simp), map_zero]) (by rw [hzero S (by simp), map_zero])
    have i1 : Integrable (fun t => inner ℝ (v t) (lerayE (slice (dt η) t))) (volume.restrict (Set.Ioo σ S)) :=
      ((hvc.inner hec.continuousOn).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have i2 : Integrable (fun t => inner ℝ (W t - g t) (gradTest η t)) (volume.restrict (Set.Ioo σ S)) :=
      integrable_inner_of_memLp (hW2.sub hg) (memLp_two_Ioo_of_continuous hdc σ S)
    have i3 : Integrable (fun t => -inner ℝ (v t) (lerayE (slice (dt η) t))) (volume.restrict (Set.Ioo σ S)) := i1.neg
    rw [integral_add i3 i2, integral_neg, h2, neg_add_cancel]
  · -- the energy identity
    intro t ht
    have h1 : ∀ q, ∫ x : Space3, gradNormSq (fun t x k => WF k (t, x)) q x = ‖W q‖ ^ 2 := by
      intro q
      rw [← real_inner_self_eq_norm_sq, inner_gradSpace_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hWF q] with x hx
      refine Finset.sum_congr rfl fun k _ => ?_
      change ‖WF k (q, x)‖ ^ 2 = _
      rw [hx, real_inner_self_eq_norm_sq]
    have h2 : ∫ q in Set.Ioo σ t, ∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G q x i k * (WF k (q, x)) i =
        ∫ q in Set.Ioo σ t, inner ℝ (g q) (W q) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) hgG] with q hq
      rw [inner_gradSpace_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hWF q, hq] with x hx hx'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx, hx', RCLike.inner_apply, conj_trivial, mul_comm]
    exact (congrArg (fun r : ℝ => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + r) (integral_congr_ae (ae_of_all _ h1))).trans
      ((hen t ht).trans (congrArg (fun r : ℝ => (1 / 2 : ℝ) * ‖z₀‖ ^ 2 + r) h2.symm))
  · -- the pressure is the double Riesz transform
    filter_upwards [hgG] with t ht
    refine ⟨fun i k => compL2 i (gc k t), fun i k => ?_, hpFp t⟩
    filter_upwards [compL2_ae i (gc k t), ht] with x h1 h2
    rw [h1, h2]

end NavierStokesPrevalence
