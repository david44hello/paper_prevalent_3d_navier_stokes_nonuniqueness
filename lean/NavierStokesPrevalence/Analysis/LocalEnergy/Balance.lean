-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.LocalEnergy.Slice
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The energy balance on one time slice -/

theorem integrable_bdd_mul_inner {c : Space3 → ℝ} {C : ℝ} {f g : Space3 → Space3} (hc : AEStronglyMeasurable c volume)
    (hC : ∀ x, |c x| ≤ C) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => c x * inner ℝ (f x) (g x)) volume := by
  refine (integrable_inner_L2 (memLp_bdd_smul hf hc hC) hg).congr (Eventually.of_forall fun x => ?_)
  simp only [real_inner_smul_left]

theorem integrable_bdd_mul_normSq {c : Space3 → ℝ} {C : ℝ} {f : Space3 → Space3} (hc : AEStronglyMeasurable c volume)
    (hC : ∀ x, |c x| ≤ C) (hf : MemLp f 2 volume) : Integrable (fun x => c x * ‖f x‖ ^ 2) volume := by
  refine (integrable_bdd_mul_inner hc hC hf hf).congr (Eventually.of_forall fun x => ?_)
  simp only [real_inner_self_eq_norm_sq]

theorem laplacianScalar_eq (φ : Space3 → ℝ) (x : Space3) :
    laplacianScalar φ x = ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k φ) x := rfl

/-- All terms of the localized energy balance on one time slice. The field `m k` is the `k`-th column of
`w ⊗ b + f + π I`. -/
theorem slice_balance {w : Space3 → Space3} {g : Space3 → Fin 3 → Space3} (hw : MemLp w 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hwg : WeakGrad w g)
    (hwdiv : ∀ ψ : Space3 → ℝ, IsSmoothCompactScalar ψ → ∫ x, inner ℝ (w x) (gradScalar ψ x) = 0)
    {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) {b : Space3 → Space3} {C : ℝ}
    (hbm : AEStronglyMeasurable b volume) (hb : ∀ x, ‖b x‖ ≤ C)
    (hdiv : ∀ ψ : Space3 → ℝ, IsSmoothCompactScalar ψ → ∫ x, inner ℝ (b x) (gradScalar ψ x) = 0)
    {χ : Space3 → ℝ} {C' : ℝ} (hχm : AEStronglyMeasurable χ volume) (hχ : ∀ x, |χ x| ≤ C')
    {f : Space3 → Fin 3 → Fin 3 → ℝ} {π : Space3 → ℝ} {m : Fin 3 → Space3 → Space3}
    (hm : ∀ k, MemLp (m k) 2 volume)
    (hmf : ∀ᵐ x, ∀ k v, inner ℝ (m k x) v = b x k * inner ℝ (w x) v + (∑ i : Fin 3, f x i k * v i) + π x * v k) :
    ∫ x, ((1 / 2 : ℝ) * ‖w x‖ ^ 2 * (χ x + laplacianScalar φ x + inner ℝ (b x) (gradScalar φ x)) +
        ∑ i : Fin 3, ∑ k : Fin 3, f x i k * (φ x * (g x k) i + (w x i) * partialDerivScalar k φ x) +
        π x * inner ℝ (w x) (gradScalar φ x)) =
      (1 / 2 : ℝ) * (∫ x, χ x * ‖w x‖ ^ 2) + (∫ x, φ x * ∑ i : Fin 3, ‖g x i‖ ^ 2) -
        ∑ k : Fin 3, ∫ x, inner ℝ (g x k - m k x) (partialDerivScalar k φ x • w x + φ x • g x k) := by
  obtain ⟨M, hM⟩ := exists_bound_of_smoothCompact hφ
  have hφm : AEStronglyMeasurable φ volume := hφ.1.continuous.aestronglyMeasurable
  have hdφ := fun k => isSmoothCompactScalar_partialDerivScalar hφ k
  have hddφ := fun k => isSmoothCompactScalar_partialDerivScalar (hdφ k) k
  choose D hD using fun k => exists_bound_of_smoothCompact (hdφ k)
  choose D' hD' using fun k => exists_bound_of_smoothCompact (hddφ k)
  obtain ⟨M', hM'⟩ := (hasCompactSupport_gradScalar hφ).exists_bound_of_continuous
    (continuous_gradScalar_of_smooth hφ.1)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hbk : ∀ k, AEStronglyMeasurable (fun x => b x k) volume := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hbm
  -- integrability of every term
  have I1 : Integrable (fun x => χ x * ‖w x‖ ^ 2) volume := integrable_bdd_mul_normSq hχm hχ hw
  have I2 : Integrable (fun x => ‖w x‖ ^ 2 * laplacianScalar φ x) volume := by
    refine (integrable_finsetSum Finset.univ fun k _ =>
      integrable_bdd_mul_normSq (hddφ k).1.continuous.aestronglyMeasurable (hD' k) hw).congr
        (Eventually.of_forall fun x => ?_)
    simp only [laplacianScalar_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have I3 : Integrable (fun x => ‖w x‖ ^ 2 * inner ℝ (b x) (gradScalar φ x)) volume := by
    refine (integrable_bdd_mul_normSq (C := C * M') (hbm.inner
      (continuous_gradScalar_of_smooth hφ.1).aestronglyMeasurable) (fun x => ?_) hw).congr
        (Eventually.of_forall fun x => mul_comm _ _)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb x) (hM' x) (norm_nonneg _) hC0)
  have I4 : Integrable (fun x => φ x * ∑ i : Fin 3, ‖g x i‖ ^ 2) volume := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_bdd_mul_normSq hφm hM (hg i)
  have I5 : ∀ k, Integrable (fun x => partialDerivScalar k φ x * inner ℝ (w x) (g x k)) volume := fun k =>
    integrable_bdd_mul_inner (hdφ k).1.continuous.aestronglyMeasurable (hD k) hw (hg k)
  have I6 : ∀ k, Integrable (fun x => φ x * b x k * inner ℝ (w x) (g x k)) volume := fun k =>
    integrable_bdd_mul_inner (C := M * C) (hφm.mul (hbk k)) (fun x => by
      rw [abs_mul]; exact mul_le_mul (hM x) ((abs_coord_le _ _).trans (hb x)) (abs_nonneg _) hM0) hw (hg k)
  have hy : ∀ k, MemLp (fun x => partialDerivScalar k φ x • w x + φ x • g x k) 2 volume := fun k =>
    (memLp_bdd_smul hw (hdφ k).1.continuous.aestronglyMeasurable (hD k)).add (memLp_bdd_smul (hg k) hφm hM)
  have I7 : ∀ k, Integrable (fun x => inner ℝ (m k x) (partialDerivScalar k φ x • w x + φ x • g x k)) volume :=
    fun k => integrable_inner_L2 (hm k) (hy k)
  -- the pointwise identity for the sum of the flux terms
  have hpt : ∀ᵐ x, ∑ i : Fin 3, ∑ k : Fin 3, f x i k * (φ x * (g x k) i + (w x i) * partialDerivScalar k φ x) +
      π x * inner ℝ (w x) (gradScalar φ x) =
      (∑ k : Fin 3, inner ℝ (m k x) (partialDerivScalar k φ x • w x + φ x • g x k)) -
        ‖w x‖ ^ 2 * inner ℝ (b x) (gradScalar φ x) - ∑ k : Fin 3, φ x * b x k * inner ℝ (w x) (g x k) := by
    filter_upwards [hmf, slice_trace hw hg hwg hwdiv] with x h1 h2
    simp only [h1, inner_gradScalar, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2 ⊢
    linear_combination (-(π x * φ x)) * h2
  have T := slice_transport hw hg hwg hφ hbm hb hdiv
  have L := slice_laplacian hw hg hwg hφ
  -- the gradient terms
  have hgy : ∑ k : Fin 3, ∫ x, inner ℝ (g x k) (partialDerivScalar k φ x • w x + φ x • g x k) =
      -(1 / 2 : ℝ) * (∫ x, ‖w x‖ ^ 2 * laplacianScalar φ x) + ∫ x, φ x * ∑ i : Fin 3, ‖g x i‖ ^ 2 := by
    rw [← L]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_bdd_mul_normSq hφm hM (hg i), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_add (I5 k) (integrable_bdd_mul_normSq hφm hM (hg k))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (w x) (g x k)]
  have hsplit : ∑ k : Fin 3, ∫ x, inner ℝ (g x k - m k x) (partialDerivScalar k φ x • w x + φ x • g x k) =
      (∑ k : Fin 3, ∫ x, inner ℝ (g x k) (partialDerivScalar k φ x • w x + φ x • g x k)) -
        ∑ k : Fin 3, ∫ x, inner ℝ (m k x) (partialDerivScalar k φ x • w x + φ x • g x k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_sub (integrable_inner_L2 (hg k) (hy k)) (I7 k)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_sub_left]
  have J7 := integrable_finsetSum Finset.univ fun k _ => I7 k
  have J6 := integrable_finsetSum Finset.univ fun k _ => I6 k
  have J : Integrable (fun x => (1 / 2 : ℝ) * (χ x * ‖w x‖ ^ 2) + (1 / 2 : ℝ) * (‖w x‖ ^ 2 * laplacianScalar φ x))
      volume := (I1.const_mul _).add (I2.const_mul _)
  have J' : Integrable (fun x => (1 / 2 : ℝ) * (χ x * ‖w x‖ ^ 2) + (1 / 2 : ℝ) * (‖w x‖ ^ 2 * laplacianScalar φ x) +
      (-(1 / 2 : ℝ)) * (‖w x‖ ^ 2 * inner ℝ (b x) (gradScalar φ x))) volume := J.add (I3.const_mul _)
  have J'' : Integrable (fun x => (∑ k : Fin 3, inner ℝ (m k x) (partialDerivScalar k φ x • w x + φ x • g x k)) -
      ∑ k : Fin 3, φ x * b x k * inner ℝ (w x) (g x k)) volume := J7.sub J6
  have hmain : ∫ x, ((1 / 2 : ℝ) * ‖w x‖ ^ 2 * (χ x + laplacianScalar φ x + inner ℝ (b x) (gradScalar φ x)) +
        ∑ i : Fin 3, ∑ k : Fin 3, f x i k * (φ x * (g x k) i + (w x i) * partialDerivScalar k φ x) +
        π x * inner ℝ (w x) (gradScalar φ x)) =
      ∫ x, (((1 / 2 : ℝ) * (χ x * ‖w x‖ ^ 2) + (1 / 2 : ℝ) * (‖w x‖ ^ 2 * laplacianScalar φ x) +
        (-(1 / 2 : ℝ)) * (‖w x‖ ^ 2 * inner ℝ (b x) (gradScalar φ x))) +
        ((∑ k : Fin 3, inner ℝ (m k x) (partialDerivScalar k φ x • w x + φ x • g x k)) -
          ∑ k : Fin 3, φ x * b x k * inner ℝ (w x) (g x k))) := by
    refine integral_congr_ae ?_
    filter_upwards [hpt] with x hx
    rw [add_assoc, hx]
    ring
  rw [hmain, integral_add J' J'', integral_add J (I3.const_mul _), integral_add (I1.const_mul _) (I2.const_mul _),
    integral_sub J7 J6, integral_finsetSum _ fun k _ => I7 k, integral_finsetSum _ fun k _ => I6 k,
    integral_const_mul, integral_const_mul, integral_const_mul, T, hsplit, hgy]
  ring

end NavierStokesPrevalence.LocalEnergy
