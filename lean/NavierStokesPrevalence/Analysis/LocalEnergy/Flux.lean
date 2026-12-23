-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.LocalEnergy.Increment
public import NavierStokesPrevalence.Analysis.LocalEnergy.TimePairing
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The flux of the equation, and tests of the form `φ u` -/

theorem memLp_of_coord {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Space3}
    (h : ∀ i : Fin 3, MemLp (fun x => f x i) 2 μ) : MemLp f 2 μ := by
  have e : f = fun x => ∑ i : Fin 3, f x i • basis3 i := by
    ext x j
    simp [basis3, Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine memLp_finsetSum _ fun i _ => ?_
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis3 i)).comp_memLp' (h i)

/-- The `i`-th coordinate as a continuous linear map. -/
noncomputable def coordL (i : Fin 3) : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i

theorem coordL_apply (i : Fin 3) (v : Space3) : coordL i v = v i := rfl

theorem partialDerivVec_coord {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η) (i k : Fin 3) (x : Space3) :
    partialDerivScalar k (fun y => η y i) x = partialDerivVec k η x i := by
  have h1 := (coordL i).hasFDerivAt.comp x
    (hη.differentiable (by simp) x).hasFDerivAt
  have h2 : fderiv ℝ (fun y => η y i) x = _ := h1.fderiv
  rw [partialDerivScalar, h2]
  rfl

theorem isSmoothCompactVec_partialDerivVec {η : Space3 → Space3} (hη : IsSmoothCompactVec η) (k : Fin 3) :
    IsSmoothCompactVec (partialDerivVec k η) :=
  ⟨(ContinuousLinearMap.apply ℝ Space3 (basis3 k)).contDiff.comp (hη.1.fderiv_right (by simp)),
    (hη.2.fderiv ℝ).comp_left (g := fun L : Space3 →L[ℝ] Space3 => L (basis3 k)) rfl⟩

theorem laplacianVec_eq {η : Space3 → Space3} (hη : IsSmoothCompactVec η) (x : Space3) :
    laplacianVec η x = ∑ k : Fin 3, partialDerivVec k (partialDerivVec k η) x := by
  ext i
  have h : ∀ k, partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x =
      partialDerivVec k (partialDerivVec k η) x i := by
    intro k
    rw [← partialDerivVec_coord (isSmoothCompactVec_partialDerivVec hη k).1]
    congr 1
    exact funext fun y => partialDerivVec_coord hη.1 i k y
  change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x = _
  simp [h]

/-- The `k`-th column of `R ⊗ B + F + p I`. -/
noncomputable def fluxCol (R : ℝ × Space3 → Space3) (B : ℝ → Space3 → Space3) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (p : ℝ → Space3 → ℝ) (k : Fin 3) (q : ℝ × Space3) : Space3 :=
  B q.1 q.2 k • R q + (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => F q.1 q.2 i k) + p q.1 q.2 • basis3 k

theorem inner_fluxCol (R : ℝ × Space3 → Space3) (B : ℝ → Space3 → Space3) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (p : ℝ → Space3 → ℝ) (k : Fin 3) (q : ℝ × Space3) (v : Space3) : inner ℝ (fluxCol R B F p k q) v =
      B q.1 q.2 k * inner ℝ (R q) v + (∑ i : Fin 3, F q.1 q.2 i k * v i) + p q.1 q.2 * v k := by
  rw [fluxCol, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  congr 1
  · congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · congr 1
    simp [basis3, EuclideanSpace.inner_single_left]

section Flux

variable {a b : ℝ} {R : ℝ × Space3 → Space3} {B : ℝ → Space3 → Space3} {F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
  {p : ℝ → Space3 → ℝ}

theorem ae_slab_mem (a b : ℝ) : ∀ᵐ q ∂(slab a b), q.1 ∈ Set.Ioo a b := by
  rw [slab_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_slab a b)] with q hq using hq.1

theorem memLp_transport (hR : MemLp R 2 (slab a b))
    (hBm : AEStronglyMeasurable (fun q : ℝ × Space3 => B q.1 q.2) (slab a b)) {C : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, ∀ x, ‖B t x‖ ≤ C) (k : Fin 3) :
    MemLp (fun q : ℝ × Space3 => B q.1 q.2 k • R q) 2 (slab a b) := by
  have hm : AEStronglyMeasurable (fun q : ℝ × Space3 => B q.1 q.2 k) (slab a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hBm
  refine hR.of_le_mul (c := C) (hm.smul hR.aestronglyMeasurable) ?_
  filter_upwards [ae_slab_mem a b] with q hq
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (PiLp.norm_apply_le _ _).trans (hB q.1 (Set.Ioo_subset_Icc_self hq) q.2)

theorem memLp_fluxCol (hR : MemLp R 2 (slab a b))
    (hBm : AEStronglyMeasurable (fun q : ℝ × Space3 => B q.1 q.2) (slab a b)) {C : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, ∀ x, ‖B t x‖ ≤ C)
    (hF : ∀ i k : Fin 3, MemLp (fun q : ℝ × Space3 => F q.1 q.2 i k) 2 (slab a b))
    (hp : MemLp (fun q : ℝ × Space3 => p q.1 q.2) 2 (slab a b)) (k : Fin 3) :
    MemLp (fluxCol R B F p k) 2 (slab a b) := by
  refine ((memLp_transport hR hBm hB k).add (memLp_of_coord fun i => ?_)).add ?_
  · exact hF i k
  · exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis3 k)).comp_memLp' hp

variable {u : ℝ → EnergySpace} {gradU : ℝ → Space3 → Fin 3 → Space3}

/-- The equation tested with a fixed smooth field between two times, in divergence form. -/
theorem flux_pairing (hab : a < b) (hu : ContinuousOn u (Set.Icc a b)) (hR : MemLp R 2 (slab a b))
    (hRu : ∀ t ∈ Set.Icc a b, (fun x => R (t, x)) =ᵐ[volume] (u t).1)
    (hG : ∀ i : Fin 3, MemLp (fun q : ℝ × Space3 => gradU q.1 q.2 i) 2 (slab a b))
    (hwg : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), WeakGrad (u t).1 (gradU t))
    (hBm : AEStronglyMeasurable (fun q : ℝ × Space3 => B q.1 q.2) (slab a b)) {C : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, ∀ x, ‖B t x‖ ≤ C)
    (hF : ∀ i k : Fin 3, MemLp (fun q : ℝ × Space3 => F q.1 q.2 i k) 2 (slab a b))
    (hp : MemLp (fun q : ℝ × Space3 => p q.1 q.2) 2 (slab a b))
    (heq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) → ∫ t in Set.Ioo a b, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd ((u t).1 x) (B t x) i k + F t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0)
    {η : Space3 → Space3} (hη : IsSmoothCompactVec η) {s1 s2 : ℝ} (h1 : s1 ∈ Set.Icc a b) (h2 : s2 ∈ Set.Icc a b)
    (h12 : s1 ≤ s2) : ∫ x, inner ℝ ((u s2).1 x - (u s1).1 x) (η x) =
      -∑ k, ∫ q in Set.Ioo s1 s2, ∫ x, inner ℝ (gradU q x k - fluxCol R B F p k (q, x)) (partialDerivVec k η x) := by
  have hη2 : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
  have hdη := fun k => isSmoothCompactVec_partialDerivVec hη k
  have hdη2 : ∀ k, MemLp (partialDerivVec k η) 2 volume := fun k =>
    (hdη k).1.continuous.memLp_of_hasCompactSupport (hdη k).2
  have hddη2 : ∀ k, MemLp (partialDerivVec k (partialDerivVec k η)) 2 volume := fun k =>
    (isSmoothCompactVec_partialDerivVec (hdη k) k).1.continuous.memLp_of_hasCompactSupport
      (isSmoothCompactVec_partialDerivVec (hdη k) k).2
  -- the total flux with a jointly measurable version of `u`
  have hA : ∀ i k : Fin 3, MemLp (fun q : ℝ × Space3 => R q i * B q.1 q.2 k + F q.1 q.2 i k) 2 (slab a b) := by
    intro i k
    refine MemLp.add ?_ (hF i k)
    refine (memLp_congr_ae (Eventually.of_forall fun q => ?_)).1 ((coordL i).comp_memLp' (memLp_transport hR hBm hB k))
    simp [coordL_apply, mul_comm]
  have hpair := time_window_pairing_identity hab u hu (fun t x i k => R (t, x) i * B t x k + F t x i k) hA p hp
    (fun Ψ hΨ hΨc hΨs => by
      rw [← heq Ψ hΨ hΨc hΨs]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      refine integral_congr_ae ?_
      filter_upwards [hRu t (Set.Ioo_subset_Icc_self ht)] with x hx
      simp only [hx, outerProd]) η hη h1 h2 h12
  have hsub : ∫ x, inner ℝ ((u s2).1 x - (u s1).1 x) (η x) =
      (∫ x, inner ℝ ((u s2).1 x) (η x)) - ∫ x, inner ℝ ((u s1).1 x) (η x) := by
    rw [← integral_sub (integrable_inner_L2 (Lp.memLp _) hη2) (integrable_inner_L2 (Lp.memLp _) hη2)]
    simp only [inner_sub_left]
  have hN : ∀ k, MemLp (fun q : ℝ × Space3 => gradU q.1 q.2 k - fluxCol R B F p k q) 2 (slab a b) := fun k =>
    (hG k).sub (memLp_fluxCol hR hBm hB hF hp k)
  have hle : slab s1 s2 ≤ slab a b := slab_mono h1.1 h2.2
  rw [hsub, hpair, ← integral_finsetSum _ fun k _ => slab_pair_integrable ((hN k).mono_measure hle) (hdη2 k),
    ← integral_neg]
  have hres : volume.restrict (Set.Ioo s1 s2) ≤ volume.restrict (Set.Ioo a b) :=
    Measure.restrict_mono (Set.Ioo_subset_Ioo h1.1 h2.2) le_rfl
  refine integral_congr_ae ?_
  have g1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ k, MemLp (fun x => gradU t x k) 2 volume :=
    ae_all_iff.2 fun k => ae_memLp_slice (hG k)
  have g2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ k, MemLp (fun x => fluxCol R B F p k (t, x)) 2 volume :=
    ae_all_iff.2 fun k => ae_memLp_slice (memLp_fluxCol hR hBm hB hF hp k)
  have g3 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), t ∈ Set.Ioo a b := ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_mono hres g1, ae_mono hres g2, ae_mono hres g3, ae_mono hres hwg] with t k1 k2 k3 k4
  have e1 : ∀ k, ∫ x, inner ℝ (gradU t x k) (partialDerivVec k η x) =
      -∫ x, inner ℝ ((u t).1 x) (partialDerivVec k (partialDerivVec k η) x) := fun k => k4 k _ (hdη k)
  have e2 : ∀ k, ∫ x, inner ℝ (gradU t x k - fluxCol R B F p k (t, x)) (partialDerivVec k η x) =
      -(∫ x, inner ℝ ((u t).1 x) (partialDerivVec k (partialDerivVec k η) x)) -
        ∫ x, inner ℝ (fluxCol R B F p k (t, x)) (partialDerivVec k η x) := by
    intro k
    rw [← e1, ← integral_sub (integrable_inner_L2 (k1 k) (hdη2 k)) (integrable_inner_L2 (k2 k) (hdη2 k))]
    simp only [inner_sub_left]
  simp only [e2]
  rw [← Finset.sum_neg_distrib]
  simp only [neg_sub, sub_neg_eq_add]
  have i1 : ∀ k, Integrable (fun x => inner ℝ (fluxCol R B F p k (t, x)) (partialDerivVec k η x)) volume := fun k =>
    integrable_inner_L2 (k2 k) (hdη2 k)
  have i2 : ∀ k, Integrable (fun x => inner ℝ ((u t).1 x) (partialDerivVec k (partialDerivVec k η) x)) volume :=
    fun k => integrable_inner_L2 (Lp.memLp _) (hddη2 k)
  rw [Finset.sum_add_distrib, ← integral_finsetSum _ fun k _ => i1 k, ← integral_finsetSum _ fun k _ => i2 k,
    ← integral_add (integrable_finsetSum _ fun k _ => i1 k) (integrable_finsetSum _ fun k _ => i2 k)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_fluxCol, laplacianVec_eq hη, inner_sum, divVec, partialDerivVec_coord hη.1]
  simp only [Fin.sum_univ_three, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- For almost every time `r`, the equation may be tested with `φ(t, ·) u(r)`. -/
theorem tested_ae (hab : a < b) (hu : ContinuousOn u (Set.Icc a b)) (hR : MemLp R 2 (slab a b))
    (hRu : ∀ t ∈ Set.Icc a b, (fun x => R (t, x)) =ᵐ[volume] (u t).1)
    (hG : ∀ i : Fin 3, MemLp (fun q : ℝ × Space3 => gradU q.1 q.2 i) 2 (slab a b))
    (hwg : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), WeakGrad (u t).1 (gradU t))
    (hBm : AEStronglyMeasurable (fun q : ℝ × Space3 => B q.1 q.2) (slab a b)) {C : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, ∀ x, ‖B t x‖ ≤ C)
    (hF : ∀ i k : Fin 3, MemLp (fun q : ℝ × Space3 => F q.1 q.2 i k) 2 (slab a b))
    (hp : MemLp (fun q : ℝ × Space3 => p q.1 q.2) 2 (slab a b))
    (heq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) → ∫ t in Set.Ioo a b, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd ((u t).1 x) (B t x) i k + F t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0)
    {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {s : ℝ} (hsb : s ≤ b) :
    ∀ᵐ r ∂(volume.restrict (Set.Ioo a s)), TestedAt φ a s (fun t => (u t).1)
      (fun k q => gradU q.1 q.2 k - fluxCol R B F p k q) (fun k q => gradU q.1 q.2 k) r := by
  have hres : volume.restrict (Set.Ioo a s) ≤ volume.restrict (Set.Ioo a b) :=
    Measure.restrict_mono (Set.Ioo_subset_Ioo le_rfl hsb) le_rfl
  have g1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ k, MemLp (fun x => gradU t x k) 2 volume :=
    ae_all_iff.2 fun k => ae_memLp_slice (hG k)
  filter_upwards [ae_mono hres g1, ae_mono hres hwg] with r k1 k2
  intro t s1 h1 s2 h2 h12
  have h1' : s1 ∈ Set.Icc a b := ⟨h1.1, h1.2.trans hsb⟩
  have h2' : s2 ∈ Set.Icc a b := ⟨h2.1, h2.2.trans hsb⟩
  have hN : ∀ k, MemLp (fun q : ℝ × Space3 => gradU q.1 q.2 k - fluxCol R B F p k q) 2 (slab s1 s2) := fun k =>
    ((hG k).sub (memLp_fluxCol hR hBm hB hF hp k)).mono_measure (slab_mono h1'.1 h2'.2)
  exact extend_test hN ((Lp.memLp (u s2).1).sub (Lp.memLp (u s1).1))
    (fun η hη => flux_pairing hab hu hR hRu hG hwg hBm hB hF hp heq hη h1' h2' h12) (Lp.memLp (u r).1) k1 k2
    (isSmoothCompactScalar_slice hφ hφc t)

end Flux

end NavierStokesPrevalence.LocalEnergy
