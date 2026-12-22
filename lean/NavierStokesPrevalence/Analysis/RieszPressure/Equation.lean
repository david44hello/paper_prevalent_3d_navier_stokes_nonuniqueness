-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.RieszPressure.Harmonic
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszPressure

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The equation for the pressure on almost every time slice -/

/-- The test field `θ(t) ∇ζ(x)`. -/
noncomputable def gradTest (θ : ℝ → ℝ) (ζ : Space3 → ℝ) (tx : ℝ × Space3) : Space3 := θ tx.1 • gradScalar ζ tx.2

theorem contDiff_gradScalar {ζ : Space3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) : ContDiff ℝ ∞ (gradScalar ζ) :=
  contDiff_euclidean.2 fun i => contDiff_partialDeriv hζ i

theorem contDiff_gradTest {θ : ℝ → ℝ} {ζ : Space3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hζ : ContDiff ℝ ∞ ζ) : ContDiff ℝ ∞ (gradTest θ ζ) :=
  (hθ.comp contDiff_fst).smul ((contDiff_gradScalar hζ).comp contDiff_snd)

theorem hasCompactSupport_gradTest {θ : ℝ → ℝ} {ζ : Space3 → ℝ} (hθ : HasCompactSupport θ) (hζ : IsSmoothCompactScalar ζ) :
    HasCompactSupport (gradTest θ ζ) := by
  refine HasCompactSupport.intro (hθ.isCompact.prod (hasCompactSupport_gradScalar hζ).isCompact) fun tx htx => ?_
  rw [Set.mem_prod, not_and_or] at htx
  rcases htx with h | h
  · rw [gradTest, image_eq_zero_of_notMem_tsupport h, zero_smul]
  · rw [gradTest, image_eq_zero_of_notMem_tsupport h, smul_zero]

theorem tsupport_gradTest_subset {θ : ℝ → ℝ} (ζ : Space3 → ℝ) {U : Set ℝ} (hθ : tsupport θ ⊆ U) :
    tsupport (gradTest θ ζ) ⊆ U ×ˢ (Set.univ : Set Space3) := by
  have h1 : tsupport (gradTest θ ζ) ⊆ tsupport θ ×ˢ (Set.univ : Set Space3) := by
    refine closure_minimal (fun tx htx => ⟨?_, Set.mem_univ _⟩) ((isClosed_tsupport θ).prod isClosed_univ)
    by_contra h
    exact htx (by rw [gradTest, image_eq_zero_of_notMem_tsupport h, zero_smul])
  exact h1.trans (Set.prod_mono hθ subset_rfl)

theorem timeDeriv_gradTest {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (ζ : Space3 → ℝ) (t : ℝ) (x : Space3) :
    timeDerivVec (gradTest θ ζ) t x = deriv θ t • gradScalar ζ x := by
  change deriv (fun s => θ s • gradScalar ζ x) t = _
  exact deriv_smul_const (hθ.differentiable (by simp) t) _

theorem integral_four {A₁ A₂ A₃ A₄ : Space3 → ℝ} (h₁ : Integrable A₁) (h₂ : Integrable A₂) (h₃ : Integrable A₃) (h₄ : Integrable A₄) (c d : ℝ) :
    ∫ x, (c * A₁ x + d * A₂ x + d * A₃ x + d * A₄ x) = c * (∫ x, A₁ x) + d * (∫ x, A₂ x) + d * (∫ x, A₃ x) + d * ∫ x, A₄ x := by
  have j₁ : Integrable fun x => c * A₁ x := h₁.const_mul c
  have j₂ : Integrable fun x => d * A₂ x := h₂.const_mul d
  have j₃ : Integrable fun x => d * A₃ x := h₃.const_mul d
  have j₄ : Integrable fun x => d * A₄ x := h₄.const_mul d
  have k₂ : Integrable fun x => c * A₁ x + d * A₂ x := j₁.add j₂
  have k₃ : Integrable fun x => c * A₁ x + d * A₂ x + d * A₃ x := k₂.add j₃
  rw [integral_add k₃ j₄, integral_add k₂ j₃, integral_add j₁ j₂, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

theorem partialDeriv_laplacian {ζ : Space3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (i : Fin 3) (x : Space3) :
    laplacianScalar (partialDerivScalar i ζ) x = partialDerivScalar i (laplacianScalar ζ) x := by
  have h1 : ∀ l : Fin 3, ContDiff ℝ ∞ (partialDerivScalar l (partialDerivScalar l ζ)) := fun l =>
    contDiff_partialDeriv (contDiff_partialDeriv hζ l) l
  have h2 : laplacianScalar ζ = fun y => partialDerivScalar 0 (partialDerivScalar 0 ζ) y + partialDerivScalar 1 (partialDerivScalar 1 ζ) y +
      partialDerivScalar 2 (partialDerivScalar 2 ζ) y := by
    ext y; rw [laplacianScalar_eq, Fin.sum_univ_three]
  have h3 : ∀ l : Fin 3, partialDerivScalar l (partialDerivScalar l (partialDerivScalar i ζ)) x =
      partialDerivScalar i (partialDerivScalar l (partialDerivScalar l ζ)) x := by
    intro l
    have h4 : partialDerivScalar l (partialDerivScalar i ζ) = partialDerivScalar i (partialDerivScalar l ζ) :=
      funext fun y => partialDeriv_comm hζ l i y
    rw [h4, partialDeriv_comm (contDiff_partialDeriv hζ l) l i x]
  rw [h2, partialDeriv_add ((h1 0).add (h1 1)) (h1 2), partialDeriv_add (h1 0) (h1 1), laplacianScalar_eq, Fin.sum_univ_three, h3, h3, h3]

theorem laplacian_const_mul {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : Space3) :
    laplacianScalar (fun y => c * f y) x = c * laplacianScalar f x := by
  rw [laplacianScalar_eq, laplacianScalar_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : (partialDerivScalar l fun y => c * f y) = fun y => c * partialDerivScalar l f y :=
    funext fun y => partialDeriv_const_mul hf c l y
  rw [h1, partialDeriv_const_mul (contDiff_partialDeriv hf l)]

theorem laplacianVec_gradTest (θ : ℝ → ℝ) {ζ : Space3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (t : ℝ) (x : Space3) :
    laplacianVec (fun y => gradTest θ ζ (t, y)) x = θ t • gradScalar (laplacianScalar ζ) x := by
  ext i
  change laplacianScalar (fun y => θ t * partialDerivScalar i ζ y) x = θ t * partialDerivScalar i (laplacianScalar ζ) x
  rw [laplacian_const_mul (contDiff_partialDeriv hζ i), partialDeriv_laplacian hζ]

theorem partialDeriv_gradTest (θ : ℝ → ℝ) {ζ : Space3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (t : ℝ) (x : Space3) (i k : Fin 3) :
    partialDerivScalar k (fun y => gradTest θ ζ (t, y) i) x = θ t * partialDerivScalar k (partialDerivScalar i ζ) x :=
  partialDeriv_const_mul (contDiff_partialDeriv hζ i) (θ t) k x

theorem divVec_gradTest (θ : ℝ → ℝ) {ζ : Space3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (t : ℝ) (x : Space3) :
    divVec (fun y => gradTest θ ζ (t, y)) x = θ t * laplacianScalar ζ x := by
  rw [divVec, laplacianScalar_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => partialDeriv_gradTest θ hζ t x i i

/-- The pairing of the flux and the pressure with the derivatives of `ζ` at time `t`. -/
noncomputable def slicePairing (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (p : ℝ → Space3 → ℝ) (ζ : Space3 → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ k : Fin 3, ∫ x : Space3, F t x i k * partialDerivScalar k (partialDerivScalar i ζ) x) + ∫ x : Space3, p t x * laplacianScalar ζ x

section Equation

variable {a b : ℝ} {F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {p : ℝ → Space3 → ℝ}

theorem integrable_slice_pairing {f : ℝ × Space3 → ℝ} (hf : MemLp f 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    {w : Space3 → ℝ} (hw : IsSmoothCompactScalar w) :
    Integrable (fun t => ∫ x : Space3, f (t, x) * w x) (volume.restrict (Set.Ioo a b)) := by
  have h1 : MemLp (fun tx : ℝ × Space3 => w tx.2) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) :=
    (memLp_test hw 2).comp_snd _
  exact (hf.integrable_mul h1).integral_prod_left

theorem integrable_slicePairing
    (hF : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hp : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    {ζ : Space3 → ℝ} (hζ : IsSmoothCompactScalar ζ) : Integrable (slicePairing F p ζ) (volume.restrict (Set.Ioo a b)) :=
  (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_slice_pairing (hF i k) (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hζ i) k)).add
    (integrable_slice_pairing hp (isSmoothCompact_laplacian hζ))

/-- The inner integral of the weak equation for the test field `θ(t) ∇ζ(x)`. -/
theorem integral_weak_gradTest (u : EnergySpace) {f : Space3 → Fin 3 → Fin 3 → ℝ} {q : Space3 → ℝ}
    (hf : ∀ i k, MemLp (fun x => f x i k) 2 (volume : Measure Space3)) (hq : MemLp q 2 (volume : Measure Space3))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {ζ : Space3 → ℝ} (hζ : IsSmoothCompactScalar ζ) (t : ℝ) :
    ∫ x : Space3, (-inner ℝ (u.1 x) (timeDerivVec (gradTest θ ζ) t x + laplacianVec (fun y => gradTest θ ζ (t, y)) x) -
        ∑ i : Fin 3, ∑ k : Fin 3, f x i k * partialDerivScalar k (fun y => gradTest θ ζ (t, y) i) x -
        q x * divVec (fun y => gradTest θ ζ (t, y)) x) =
      -(θ t * ((∑ i : Fin 3, ∑ k : Fin 3, ∫ x : Space3, f x i k * partialDerivScalar k (partialDerivScalar i ζ) x) +
        ∫ x : Space3, q x * laplacianScalar ζ x)) := by
  have hLζ := isSmoothCompact_laplacian hζ
  have i1 := integrable_inner_gradScalar u.1 hζ
  have i2 := integrable_inner_gradScalar u.1 hLζ
  have i3 : ∀ i k : Fin 3, Integrable (fun x : Space3 => f x i k * partialDerivScalar k (partialDerivScalar i ζ) x) := fun i k =>
    (hf i k).integrable_mul (memLp_test (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hζ i) k) 2)
  have i4 : Integrable (fun x : Space3 => q x * laplacianScalar ζ x) := hq.integrable_mul (memLp_test hLζ 2)
  have i5 : Integrable (fun x : Space3 => ∑ i : Fin 3, ∑ k : Fin 3, f x i k * partialDerivScalar k (partialDerivScalar i ζ) x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i3 i k
  have hpt : ∀ x : Space3, (-inner ℝ (u.1 x) (timeDerivVec (gradTest θ ζ) t x + laplacianVec (fun y => gradTest θ ζ (t, y)) x) -
        ∑ i : Fin 3, ∑ k : Fin 3, f x i k * partialDerivScalar k (fun y => gradTest θ ζ (t, y) i) x -
        q x * divVec (fun y => gradTest θ ζ (t, y)) x) =
      -(deriv θ t * inner ℝ (u.1 x) (gradScalar ζ x) + θ t * inner ℝ (u.1 x) (gradScalar (laplacianScalar ζ) x) +
        θ t * ∑ i : Fin 3, ∑ k : Fin 3, f x i k * partialDerivScalar k (partialDerivScalar i ζ) x + θ t * (q x * laplacianScalar ζ x)) := by
    intro x
    have h1 : ∑ i : Fin 3, ∑ k : Fin 3, f x i k * partialDerivScalar k (fun y => gradTest θ ζ (t, y) i) x =
        θ t * ∑ i : Fin 3, ∑ k : Fin 3, f x i k * partialDerivScalar k (partialDerivScalar i ζ) x := by
      simp only [Finset.mul_sum, partialDeriv_gradTest θ hζ.1]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1, timeDeriv_gradTest hθ, laplacianVec_gradTest θ hζ.1, divVec_gradTest θ hζ.1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_neg, integral_four i1 i2 i5 i4, u.2 ζ hζ, u.2 _ hLζ,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i3 i k]
  simp only [integral_finsetSum _ fun k _ => i3 _ k]
  ring

/-- The weak equation, tested with gradients, holds on almost every slice. -/
theorem slicePairing_eq_zero {u : ℝ → EnergySpace}
    (hF : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hp : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (heq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo a b, ∫ x : Space3, (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x) -
        ∑ i : Fin 3, ∑ k : Fin 3, F t x i k * partialDerivScalar k (fun y => η (t, y) i) x - p t x * divVec (fun y => η (t, y)) x) = 0)
    {ζ : Space3 → ℝ} (hζ : IsSmoothCompactScalar ζ) : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), slicePairing F p ζ t = 0 := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (IntegrableOn.locallyIntegrableOn (integrable_slicePairing hF hp hζ)) fun θ hθ hθc hθs => ?_
  have h1 := heq (gradTest θ ζ) (contDiff_gradTest hθ hζ.1) (hasCompactSupport_gradTest hθc hζ) (tsupport_gradTest_subset ζ hθs)
  have h2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∫ x : Space3, (-inner ℝ ((u t).1 x) (timeDerivVec (gradTest θ ζ) t x +
        laplacianVec (fun y => gradTest θ ζ (t, y)) x) - ∑ i : Fin 3, ∑ k : Fin 3, F t x i k * partialDerivScalar k (fun y => gradTest θ ζ (t, y) i) x -
        p t x * divVec (fun y => gradTest θ ζ (t, y)) x) = -(θ t * slicePairing F p ζ t) := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_memLp_slice (hF i k), ae_memLp_slice hp] with t h3 h4
    exact integral_weak_gradTest (u t) h3 h4 hθ hζ t
  rw [integral_congr_ae h2, integral_neg, neg_eq_zero] at h1
  rw [← h1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport fun h => ht (hθs h), zero_smul]

end Equation

end NavierStokesPrevalence.RieszPressure
