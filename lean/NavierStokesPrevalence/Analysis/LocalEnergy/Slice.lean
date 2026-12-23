-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.LocalEnergy.Approx
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Product rules on one time slice -/

theorem exists_bound_of_smoothCompact {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) : ∃ C, ∀ x, |φ x| ≤ C := by
  simpa using hφ.2.exists_bound_of_continuous hφ.1.continuous

theorem inner_gradScalar (v : Space3) (φ : Space3 → ℝ) (x : Space3) :
    inner ℝ v (gradScalar φ x) = ∑ k : Fin 3, v k * partialDerivScalar k φ x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem abs_coord_le (v : Space3) (k : Fin 3) : |v k| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v k

theorem partialDerivScalar_mul_normSq {φ : Space3 → ℝ} {W : Space3 → Space3} (hφ : ContDiff ℝ ∞ φ)
    (hW : ContDiff ℝ ∞ W) (k : Fin 3) (x : Space3) :
    partialDerivScalar k (fun y => φ y * ‖W y‖ ^ 2) x =
      partialDerivScalar k φ x * ‖W x‖ ^ 2 + 2 * φ x * inner ℝ (W x) (partialDerivVec k W x) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt W (fderiv ℝ W x) x := (hW.differentiable (by simp) x).hasFDerivAt
  have h3 := (h1.mul h2.norm_sq).fderiv
  rw [partialDerivScalar, show (fun y => φ y * ‖W y‖ ^ 2) = φ * fun y => ‖W y‖ ^ 2 from rfl, h3]
  simp [partialDerivScalar, partialDerivVec]
  ring

theorem isSmoothCompactScalar_mul_normSq {φ : Space3 → ℝ} {W : Space3 → Space3} (hφ : IsSmoothCompactScalar φ)
    (hW : ContDiff ℝ ∞ W) : IsSmoothCompactScalar (fun y => φ y * ‖W y‖ ^ 2) :=
  ⟨hφ.1.mul (hW.norm_sq ℝ), hφ.2.mul_right⟩

theorem integral_partialDerivScalar_eq_zero {ψ : Space3 → ℝ} (hψ : IsSmoothCompactScalar ψ) (k : Fin 3) :
    ∫ x, partialDerivScalar k ψ x = 0 := by
  have h1 := isSmoothCompactScalar_partialDerivScalar hψ k
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3)) (f := ψ)
    (g := fun _ => (1 : ℝ)) (v := basis3 k)
    (by simp only [mul_one]; exact h1.1.continuous.integrable_of_hasCompactSupport h1.2)
    (by simp) (by simpa using hψ.1.continuous.integrable_of_hasCompactSupport hψ.2)
    (fun x _ => hψ.1.differentiable (by simp) x) (fun x _ => differentiableAt_const _)
  simpa [partialDerivScalar] using h

section Slice

variable {w : Space3 → Space3} {g : Space3 → Fin 3 → Space3}

/-- `∫ b·∇(φ|w|²) = 0` for bounded weakly divergence-free `b` and `w` with a weak gradient in `L²`. -/
theorem weak_product_rule (hw : MemLp w 2 volume) (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hwg : WeakGrad w g)
    {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) {b : Space3 → Space3} {C : ℝ}
    (hbm : AEStronglyMeasurable b volume) (hb : ∀ x, ‖b x‖ ≤ C)
    (hdiv : ∀ ψ : Space3 → ℝ, IsSmoothCompactScalar ψ → ∫ x, inner ℝ (b x) (gradScalar ψ x) = 0) :
    (∫ x, inner ℝ (w x) ((inner ℝ (b x) (gradScalar φ x) : ℝ) • w x)) +
      ∑ k : Fin 3, ∫ x, inner ℝ (w x) ((2 * φ x * b x k) • g x k) = 0 := by
  obtain ⟨W, hW, hWw, hWg⟩ := exists_smooth_approx hw hg hwg
  obtain ⟨M, hM⟩ := exists_bound_of_smoothCompact hφ
  obtain ⟨M', hM'⟩ := (hasCompactSupport_gradScalar hφ).exists_bound_of_continuous
    (continuous_gradScalar_of_smooth hφ.1)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hbk : ∀ k, AEStronglyMeasurable (fun x => b x k) volume := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hbm
  have m1 : AEStronglyMeasurable (fun x => (inner ℝ (b x) (gradScalar φ x) : ℝ)) volume :=
    hbm.inner (continuous_gradScalar_of_smooth hφ.1).aestronglyMeasurable
  have b1 : ∀ x, |(inner ℝ (b x) (gradScalar φ x) : ℝ)| ≤ C * M' := fun x =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb x) (hM' x) (norm_nonneg _) hC0)
  have m2 : ∀ k, AEStronglyMeasurable (fun x => 2 * φ x * b x k) volume := fun k =>
    (hφ.1.continuous.aestronglyMeasurable.const_mul 2).mul (hbk k)
  have b2 : ∀ k x, |2 * φ x * b x k| ≤ 2 * M * C := by
    intro k x
    rw [abs_mul, abs_mul, abs_two]
    have := (abs_coord_le (b x) k).trans (hb x)
    have := hM x
    gcongr
  have T1 := hWw.inner (hWw.const_bdd_smul m1 b1)
  have T2 : ∀ k, _ := fun k => hWw.inner ((hWg k).const_bdd_smul (m2 k) (b2 k))
  have T := T1.add (tendsto_finsetSum Finset.univ fun k _ => T2 k)
  refine tendsto_nhds_unique T ?_
  refine tendsto_const_nhds.congr fun n => ?_
  have h0 := hdiv _ (isSmoothCompactScalar_mul_normSq hφ (hW n))
  have i1 : Integrable (fun x => inner ℝ (W n x) ((inner ℝ (b x) (gradScalar φ x) : ℝ) • W n x)) volume :=
    integrable_inner_L2 (hWw.mem n) (memLp_bdd_smul (hWw.mem n) m1 b1)
  have i2 : ∀ k, Integrable (fun x => inner ℝ (W n x) ((2 * φ x * b x k) • partialDerivVec k (W n) x)) volume :=
    fun k => integrable_inner_L2 (hWw.mem n) (memLp_bdd_smul ((hWg k).mem n) (m2 k) (b2 k))
  rw [← integral_finsetSum _ fun k _ => i2 k, ← integral_add i1 (integrable_finsetSum _ fun k _ => i2 k), ← h0]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_gradScalar, partialDerivScalar_mul_normSq hφ.1 (hW n), real_inner_smul_right,
    real_inner_self_eq_norm_sq, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

/-- The transport term: `∑ ∫ φ b_k ⟨w, ∂_k w⟩ = -½ ∫ |w|² b·∇φ`. -/
theorem slice_transport (hw : MemLp w 2 volume) (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hwg : WeakGrad w g)
    {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) {b : Space3 → Space3} {C : ℝ}
    (hbm : AEStronglyMeasurable b volume) (hb : ∀ x, ‖b x‖ ≤ C)
    (hdiv : ∀ ψ : Space3 → ℝ, IsSmoothCompactScalar ψ → ∫ x, inner ℝ (b x) (gradScalar ψ x) = 0) :
    ∑ k : Fin 3, ∫ x, φ x * b x k * inner ℝ (w x) (g x k) =
      -(1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2 * inner ℝ (b x) (gradScalar φ x) := by
  have h := weak_product_rule hw hg hwg hφ hbm hb hdiv
  have e1 : ∀ x, inner ℝ (w x) ((inner ℝ (b x) (gradScalar φ x) : ℝ) • w x) =
      ‖w x‖ ^ 2 * inner ℝ (b x) (gradScalar φ x) := by
    intro x; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
  have e2 : ∀ k x, inner ℝ (w x) ((2 * φ x * b x k) • g x k) = 2 * (φ x * b x k * inner ℝ (w x) (g x k)) := by
    intro k x; rw [real_inner_smul_right]; ring
  simp_rw [e1, e2, integral_const_mul, ← Finset.mul_sum] at h
  linarith

/-- The diffusion term: `∑ ∫ ∂_kφ ⟨w, ∂_k w⟩ = -½ ∫ |w|² Δφ`. -/
theorem slice_laplacian (hw : MemLp w 2 volume) (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hwg : WeakGrad w g)
    {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    ∑ k : Fin 3, ∫ x, partialDerivScalar k φ x * inner ℝ (w x) (g x k) =
      -(1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2 * laplacianScalar φ x := by
  have hbas : ∀ (k : Fin 3) (ψ : Space3 → ℝ) x, inner ℝ (basis3 k) (gradScalar ψ x) = partialDerivScalar k ψ x := by
    intro k ψ x
    rw [inner_gradScalar]
    simp [basis3]
  have key : ∀ k, ∫ x, partialDerivScalar k φ x * inner ℝ (w x) (g x k) =
      -(1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2 * partialDerivScalar k (partialDerivScalar k φ) x := by
    intro k
    have h := slice_transport hw hg hwg (isSmoothCompactScalar_partialDerivScalar hφ k) (b := fun _ => basis3 k)
      aestronglyMeasurable_const (fun _ => le_rfl) fun ψ hψ => by
        simp_rw [hbas]; exact integral_partialDerivScalar_eq_zero hψ k
    simp_rw [hbas] at h
    rw [← h]
    symm
    rw [Finset.sum_eq_single k]
    · simp [basis3]
    · intro j _ hj
      simp [basis3, hj]
    · simp
  simp_rw [key]
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · simp_rw [← Finset.mul_sum]
    rfl
  · intro k _
    have h2 := isSmoothCompactScalar_partialDerivScalar (isSmoothCompactScalar_partialDerivScalar hφ k) k
    obtain ⟨M, hM⟩ := exists_bound_of_smoothCompact h2
    refine (integrable_inner_L2 hw (memLp_bdd_smul hw h2.1.continuous.aestronglyMeasurable hM)).congr
      (Eventually.of_forall fun x => ?_)
    change inner ℝ (w x) (partialDerivScalar k (partialDerivScalar k φ) x • w x) = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]

/-- The trace of the weak gradient of a weakly divergence-free field vanishes. -/
theorem slice_trace (hw : MemLp w 2 volume) (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hwg : WeakGrad w g)
    (hdiv : ∀ ψ : Space3 → ℝ, IsSmoothCompactScalar ψ → ∫ x, inner ℝ (w x) (gradScalar ψ x) = 0) :
    ∀ᵐ x, ∑ i : Fin 3, g x i i = 0 := by
  have hgi : ∀ i, MemLp (fun x => g x i i) 2 volume := fun i =>
    (hg i).of_le ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hg i).aestronglyMeasurable)
      (Eventually.of_forall fun x => by simpa using abs_coord_le (g x i) i)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun θ hθ hθc => ?_
  · exact (memLp_finsetSum Finset.univ fun i _ => hgi i).locallyIntegrable (by norm_num)
  · have hθ2 : MemLp θ 2 volume := hθ.continuous.memLp_of_hasCompactSupport hθc
    have h1 : ∀ i, ∫ x, θ x * g x i i = -∫ x, w x i * partialDerivScalar i θ x := by
      intro i
      have hη : IsSmoothCompactVec (fun x => θ x • basis3 i) := ⟨hθ.smul contDiff_const, hθc.smul_right⟩
      have h := hwg i _ hη
      have hd : ∀ x, partialDerivVec i (fun x => θ x • basis3 i) x = partialDerivScalar i θ x • basis3 i := by
        intro x
        have h2 := ((hθ.differentiable (by simp) x).hasFDerivAt.smul_const (basis3 i)).fderiv
        rw [partialDerivVec, h2]; rfl
      simp_rw [hd, real_inner_smul_right] at h
      simpa [basis3, EuclideanSpace.inner_single_right, mul_comm] using h
    have h2 : ∀ i, Integrable (fun x => θ x * g x i i) volume := fun i => hθ2.integrable_mul (hgi i)
    have hwi : ∀ i, MemLp (fun x => w x i) 2 volume := fun i =>
      hw.of_le ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
        (Eventually.of_forall fun x => by simpa using abs_coord_le (w x) i)
    have h3 : ∀ i, Integrable (fun x => w x i * partialDerivScalar i θ x) volume := fun i => by
      have h4 := isSmoothCompactScalar_partialDerivScalar ⟨hθ, hθc⟩ i
      have h5 : MemLp (partialDerivScalar i θ) 2 volume := h4.1.continuous.memLp_of_hasCompactSupport h4.2
      exact (hwi i).integrable_mul h5
    simp_rw [smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => h2 i]
    simp_rw [h1]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => h3 i, neg_eq_zero, ← hdiv θ ⟨hθ, hθc⟩]
    exact integral_congr_ae (Eventually.of_forall fun x => (inner_gradScalar _ _ _).symm)

end Slice

end NavierStokesPrevalence.LocalEnergy
