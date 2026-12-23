-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.RieszPressure.Slices
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszPressure

open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap Laplacian LineDeriv
open MeasureTheory Filter Topology

/-! # Test functions, their derivatives, and harmonic functions in `L²` -/

/-! ## Derivatives of test functions -/

theorem contDiff_partialDeriv {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : Fin 3) : ContDiff ℝ ∞ (partialDerivScalar k φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem isSmoothCompact_partialDeriv {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) (k : Fin 3) :
    IsSmoothCompactScalar (partialDerivScalar k φ) :=
  ⟨contDiff_partialDeriv hφ.1 k, hφ.2.fderiv_apply (𝕜 := ℝ) (basis3 k)⟩

theorem laplacianScalar_eq (φ : Space3 → ℝ) (x : Space3) :
    laplacianScalar φ x = ∑ l : Fin 3, partialDerivScalar l (partialDerivScalar l φ) x := rfl

theorem isSmoothCompact_laplacian {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) : IsSmoothCompactScalar (laplacianScalar φ) := by
  have h : laplacianScalar φ = fun x => ∑ l : Fin 3, partialDerivScalar l (partialDerivScalar l φ) x := funext (laplacianScalar_eq φ)
  have h1 := fun l => isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ l) l
  rw [h]
  refine ⟨ContDiff.sum fun l _ => (h1 l).1, ?_⟩
  simp only [Fin.sum_univ_three]
  exact ((h1 0).2.add (h1 1).2).add (h1 2).2

theorem memLp_test {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) (p : ℝ≥0∞) : MemLp φ p (volume : Measure Space3) :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

theorem differentiable_of_smooth {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : Differentiable ℝ φ := hφ.differentiable (by simp)

theorem partialDeriv_comm {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i k : Fin 3) (x : Space3) :
    partialDerivScalar i (partialDerivScalar k φ) x = partialDerivScalar k (partialDerivScalar i φ) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h1 : ∀ a b : Fin 3, partialDerivScalar a (partialDerivScalar b φ) x = fderiv ℝ (fderiv ℝ φ) x (basis3 a) (basis3 b) := by
    intro a b
    change fderiv ℝ (fun y => fderiv ℝ φ y (basis3 b)) x (basis3 a) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h1]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- The class of a test function in `L²`. -/
noncomputable def testL2 {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) : L2Scalar := (memLp_test hφ 2).toLp

theorem testL2_ae {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) : testL2 hφ =ᵐ[volume] φ := (memLp_test hφ 2).coeFn_toLp

theorem hatL2_partialDeriv {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) (k : Fin 3) :
    hatL2 (testL2 (isSmoothCompact_partialDeriv hφ k)) =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 (testL2 hφ) ξ := by
  refine (weakDeriv_iff _ _ k).1 fun ψ hψ => ?_
  have h1 : ∫ x : Space3, testL2 (isSmoothCompact_partialDeriv hφ k) x * ψ x = ∫ x : Space3, partialDerivScalar k φ x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [testL2_ae (isSmoothCompact_partialDeriv hφ k)] with x hx
    rw [hx]
  have h2 : ∫ x : Space3, testL2 hφ x * partialDerivScalar k ψ x = ∫ x : Space3, φ x * partialDerivScalar k ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [testL2_ae hφ] with x hx
    rw [hx]
  rw [h1, h2]
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3)) (f := φ) (g := ψ) (v := basis3 k)
    ((memLp_test (isSmoothCompact_partialDeriv hφ k) 2).integrable_mul (memLp_test hψ 2))
    ((memLp_test hφ 2).integrable_mul (memLp_test (isSmoothCompact_partialDeriv hψ k) 2)) ((memLp_test hφ 2).integrable_mul (memLp_test hψ 2))
    (fun x _ => differentiable_of_smooth hφ.1 x) (fun x _ => differentiable_of_smooth hψ.1 x)
  simp only [partialDerivScalar] at h3 ⊢
  rw [h3, neg_neg]

theorem hatL2_laplacian {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    hatL2 (testL2 (isSmoothCompact_laplacian hφ)) =ᵐ[volume] fun ξ => (∑ l : Fin 3, derivSym l ξ * derivSym l ξ) * hatL2 (testL2 hφ) ξ := by
  have h1 : testL2 (isSmoothCompact_laplacian hφ) =
      testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 0) 0) +
      testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 1) 1) +
      testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 2) 2) := by
    apply Lp.ext
    refine (testL2_ae _).trans ?_
    filter_upwards [Lp.coeFn_add (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 0) 0) +
        testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 1) 1))
        (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 2) 2)),
      Lp.coeFn_add (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 0) 0))
        (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 1) 1)),
      testL2_ae (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 0) 0),
      testL2_ae (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 1) 1),
      testL2_ae (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 2) 2)] with x e1 e2 e3 e4 e5
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, e5, laplacianScalar_eq, Fin.sum_univ_three]
  have h2 : ∀ l : Fin 3, hatL2 (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ l) l)) =ᵐ[volume]
      fun ξ => derivSym l ξ * derivSym l ξ * hatL2 (testL2 hφ) ξ := by
    intro l
    filter_upwards [hatL2_partialDeriv (isSmoothCompact_partialDeriv hφ l) l, hatL2_partialDeriv hφ l] with ξ e1 e2
    rw [e1, e2, mul_assoc]
  rw [h1, hatL2_add, hatL2_add]
  filter_upwards [Lp.coeFn_add (hatL2 (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 0) 0)) +
      hatL2 (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 1) 1)))
      (hatL2 (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 2) 2))),
    Lp.coeFn_add (hatL2 (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 0) 0)))
      (hatL2 (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ 1) 1))), h2 0, h2 1, h2 2] with ξ e1 e2 e3 e4 e5
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, e5, Fin.sum_univ_three]
  ring

theorem conj_rieszSym (i k : Fin 3) (ξ : Space3) : (starRingEnd ℂ) (rieszSym i k ξ) = rieszSym i k ξ := Complex.conj_ofReal _

theorem rieszSym_mul_laplacian (i k : Fin 3) (ξ : Space3) :
    rieszSym i k ξ * ∑ l : Fin 3, derivSym l ξ * derivSym l ξ = -(derivSym i ξ * derivSym k ξ) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : ∀ a b : Fin 3, derivSym a ξ * derivSym b ξ = ((-(4 * Real.pi ^ 2) * (ξ a * ξ b) : ℝ) : ℂ) := by
    intro a b
    unfold derivSym
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ξ a : ℂ) * (ξ b : ℂ)) * hI
  simp only [h1]
  rw [rieszSym, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  congr 1
  have h2 : ‖ξ‖ ^ 2 = ∑ l : Fin 3, ξ l * ξ l := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun l _ => sq _
  rw [← Finset.mul_sum, ← h2]
  by_cases h : ‖ξ‖ = 0
  · have h0 : ξ = 0 := norm_eq_zero.1 h
    simp [h0]
  · field_simp

/-- The double Riesz transform of `Δ φ` is `-∂_i ∂_k φ`. -/
theorem mult_riesz_laplacian {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) (i k : Fin 3) :
    mult (rieszSym i k) (testL2 (isSmoothCompact_laplacian hφ)) = -testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ i) k) := by
  apply hatL2_injective
  rw [show -testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ i) k) =
    (-1 : ℝ) • testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ i) k) by rw [neg_smul, one_smul], hatL2_smul]
  apply Lp.ext
  filter_upwards [hatL2_mult (isSymbol_rieszSym i k) (testL2 (isSmoothCompact_laplacian hφ)), hatL2_laplacian hφ,
    hatL2_partialDeriv (isSmoothCompact_partialDeriv hφ i) k, hatL2_partialDeriv hφ i,
    Lp.coeFn_smul ((-1 : ℝ) : ℂ) (hatL2 (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ i) k)))] with ξ e1 e2 e3 e4 e5
  rw [e1, e2, e5, Pi.smul_apply, e3, e4, ← mul_assoc, rieszSym_mul_laplacian, smul_eq_mul]
  push_cast
  ring

/-- `∫ (R_i R_k f) Δφ = -∫ f ∂_k ∂_i φ`. -/
theorem integral_riesz_mul_laplacian (f : L2Scalar) {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) (i k : Fin 3) :
    ∫ x : Space3, mult (rieszSym i k) f x * laplacianScalar φ x = -∫ x : Space3, f x * partialDerivScalar k (partialDerivScalar i φ) x := by
  have h0 : (fun ξ => (starRingEnd ℂ) (rieszSym i k ξ)) = rieszSym i k := funext (conj_rieszSym i k)
  have h1 := inner_mult (isSymbol_rieszSym i k) f (testL2 (isSmoothCompact_laplacian hφ))
  rw [h0, mult_riesz_laplacian hφ, inner_neg_right, L2.inner_def, L2.inner_def] at h1
  have h2 : ∫ x : Space3, mult (rieszSym i k) f x * laplacianScalar φ x =
      ∫ x : Space3, inner ℝ (mult (rieszSym i k) f x) (testL2 (isSmoothCompact_laplacian hφ) x) := by
    refine integral_congr_ae ?_
    filter_upwards [testL2_ae (isSmoothCompact_laplacian hφ)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have h3 : ∫ x : Space3, f x * partialDerivScalar k (partialDerivScalar i φ) x =
      ∫ x : Space3, inner ℝ (f x) (testL2 (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ i) k) x) := by
    refine integral_congr_ae ?_
    filter_upwards [testL2_ae (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hφ i) k)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h2, h3, h1]

/-! ## Harmonic functions in `L²` vanish -/

/-- The dilated cutoffs. -/
noncomputable def cutBump : ContDiffBump (0 : Space3) := ⟨1, 2, zero_lt_one, one_lt_two⟩

theorem partialDeriv_mul {f g : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : Fin 3) (x : Space3) :
    partialDerivScalar k (fun y => f y * g y) x = partialDerivScalar k f x * g x + f x * partialDerivScalar k g x := by
  unfold partialDerivScalar
  rw [fderiv_fun_mul (differentiable_of_smooth hf x) (differentiable_of_smooth hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialDeriv_comp_smul {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (k : Fin 3) (x : Space3) :
    partialDerivScalar k (fun y => f (c • y)) x = c * partialDerivScalar k f (c • x) := by
  unfold partialDerivScalar
  have h1 : HasFDerivAt (fun y : Space3 => f (c • y)) ((fderiv ℝ f (c • x)).comp (c • ContinuousLinearMap.id ℝ Space3)) x :=
    (differentiable_of_smooth hf (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  rw [h1.fderiv]
  simp

theorem partialDeriv_add {f g : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : Fin 3) (x : Space3) :
    partialDerivScalar k (fun y => f y + g y) x = partialDerivScalar k f x + partialDerivScalar k g x := by
  unfold partialDerivScalar
  rw [fderiv_fun_add (differentiable_of_smooth hf x) (differentiable_of_smooth hg x)]
  rfl

theorem partialDeriv_const_mul {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (k : Fin 3) (x : Space3) :
    partialDerivScalar k (fun y => c * f y) x = c * partialDerivScalar k f x := by
  unfold partialDerivScalar
  rw [fderiv_const_mul (differentiable_of_smooth hf x)]
  rfl

/-- The Laplacian of a cut-off function. -/
theorem laplacian_cutoff {χ ζ : Space3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hζ : ContDiff ℝ ∞ ζ) (c : ℝ) (x : Space3) :
    laplacianScalar (fun y => χ (c • y) * ζ y) x = χ (c • x) * laplacianScalar ζ x +
      ∑ l : Fin 3, (c ^ 2 * partialDerivScalar l (partialDerivScalar l χ) (c • x) * ζ x +
        2 * (c * partialDerivScalar l χ (c • x) * partialDerivScalar l ζ x)) := by
  have hχc : ∀ {f : Space3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun y : Space3 => f (c • y) := fun hf => hf.comp (contDiff_const_smul c)
  have h1 : ∀ l : Fin 3, partialDerivScalar l (partialDerivScalar l fun y => χ (c • y) * ζ y) x =
      χ (c • x) * partialDerivScalar l (partialDerivScalar l ζ) x + (c ^ 2 * partialDerivScalar l (partialDerivScalar l χ) (c • x) * ζ x +
        2 * (c * partialDerivScalar l χ (c • x) * partialDerivScalar l ζ x)) := by
    intro l
    have h2 : (partialDerivScalar l fun y => χ (c • y) * ζ y) =
        fun y => c * partialDerivScalar l χ (c • y) * ζ y + χ (c • y) * partialDerivScalar l ζ y := by
      ext y
      rw [partialDeriv_mul (hχc hχ) hζ, partialDeriv_comp_smul hχ]
    have hχl := contDiff_partialDeriv hχ l
    have hζl := contDiff_partialDeriv hζ l
    rw [h2, partialDeriv_add ((contDiff_const.mul (hχc hχl)).mul hζ) ((hχc hχ).mul hζl),
      partialDeriv_mul (contDiff_const.mul (hχc hχl)) hζ, partialDeriv_mul (hχc hχ) hζl, partialDeriv_const_mul (hχc hχl),
      partialDeriv_comp_smul hχl, partialDeriv_comp_smul hχ]
    ring
  rw [laplacianScalar_eq, laplacianScalar_eq, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.mul_sum]

theorem exists_bound_of_test {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- Pairing with the Laplacian of a smooth function that need not have compact support. -/
theorem integral_mul_laplacian_eq_zero (h : L2Scalar)
    (hh : ∀ ζ : Space3 → ℝ, IsSmoothCompactScalar ζ → ∫ x : Space3, h x * laplacianScalar ζ x = 0) {ζ : Space3 → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (h0 : MemLp ζ 2 (volume : Measure Space3)) (h1 : ∀ l, MemLp (partialDerivScalar l ζ) 2 (volume : Measure Space3))
    (h2 : MemLp (laplacianScalar ζ) 2 (volume : Measure Space3)) : ∫ x : Space3, h x * laplacianScalar ζ x = 0 := by
  have hχ : IsSmoothCompactScalar cutBump := ⟨cutBump.contDiff, cutBump.hasCompactSupport⟩
  choose M₁ hM₁0 hM₁ using fun l => exists_bound_of_test (isSmoothCompact_partialDeriv hχ l)
  choose M₂ hM₂0 hM₂ using fun l => exists_bound_of_test (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hχ l) l)
  set cs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hcs
  have hcs0 : ∀ n, 0 < cs n := fun n => by positivity
  have hcs1 : ∀ n, cs n ≤ 1 := fun n => by
    simp only [hcs]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  set E : ℝ → Space3 → ℝ := fun c x => cutBump (c • x) * laplacianScalar ζ x +
      ∑ l : Fin 3, (c ^ 2 * partialDerivScalar l (partialDerivScalar l cutBump) (c • x) * ζ x +
        2 * (c * partialDerivScalar l cutBump (c • x) * partialDerivScalar l ζ x)) with hE
  have htest : ∀ n, ∫ x : Space3, h x * E (cs n) x = 0 := by
    intro n
    have h3 : IsSmoothCompactScalar fun y => cutBump (cs n • y) * ζ y :=
      ⟨(cutBump.contDiff.comp (contDiff_const_smul (cs n))).mul hζ, (hχ.2.comp_smul (hcs0 n).ne').mul_right⟩
    rw [← hh _ h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hE]
    rw [laplacian_cutoff hχ.1 hζ]
  set bd : Space3 → ℝ := fun x => |laplacianScalar ζ x| + ∑ l : Fin 3, (M₂ l * |ζ x| + 2 * (M₁ l * |partialDerivScalar l ζ x|)) with hbd
  have hbdL : MemLp bd 2 (volume : Measure Space3) :=
    h2.abs.add (memLp_finsetSum _ fun l _ => (h0.abs.const_mul (M₂ l)).add (((h1 l).abs.const_mul (M₁ l)).const_mul 2))
  have hle : ∀ n x, |E (cs n) x| ≤ bd x := by
    intro n x
    have hc0 := (hcs0 n).le
    have hc1 := hcs1 n
    refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)))
    · rw [abs_mul, abs_of_nonneg cutBump.nonneg]
      calc _ ≤ 1 * |laplacianScalar ζ x| := by gcongr; exact cutBump.le_one
        _ = _ := one_mul _
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have h4 : cs n ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
        calc _ ≤ 1 * M₂ l * |ζ x| := by gcongr; exact hM₂ l _
          _ = _ := by rw [one_mul]
      · rw [abs_mul, abs_two, abs_mul, abs_mul, abs_of_nonneg hc0]
        calc _ ≤ 2 * (1 * M₁ l * |partialDerivScalar l ζ x|) := by gcongr; exact hM₁ l _
          _ = _ := by rw [one_mul]
  have hcont : ∀ x, Continuous fun c : ℝ => h x * E c x := by
    intro x
    have hsm : Continuous fun c : ℝ => c • x := continuous_id.smul continuous_const
    have e1 := hχ.1.continuous.comp hsm
    have e2 := fun l => (isSmoothCompact_partialDeriv hχ l).1.continuous.comp hsm
    have e3 := fun l => (isSmoothCompact_partialDeriv (isSmoothCompact_partialDeriv hχ l) l).1.continuous.comp hsm
    refine continuous_const.mul ((e1.mul continuous_const).add (continuous_finsetSum _ fun l _ => ?_))
    exact (((continuous_id.pow 2).mul (e3 l)).mul continuous_const).add
      (continuous_const.mul ((continuous_id.mul (e2 l)).mul continuous_const))
  have hE0 : ∀ x, E 0 x = laplacianScalar ζ x := by
    intro x
    have h5 : cutBump (0 : Space3) = 1 := cutBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp [hE, h5]
  have hlim : Tendsto (fun n => ∫ x : Space3, h x * E (cs n) x) atTop (𝓝 (∫ x : Space3, h x * laplacianScalar ζ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |h x| * bd x) (fun n => ?_) ((Lp.memLp h).abs.integrable_mul hbdL)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · refine (Lp.aestronglyMeasurable h).mul ?_
      have h3 : IsSmoothCompactScalar fun y => cutBump (cs n • y) * ζ y :=
        ⟨(cutBump.contDiff.comp (contDiff_const_smul (cs n))).mul hζ, (hχ.2.comp_smul (hcs0 n).ne').mul_right⟩
      refine (isSmoothCompact_laplacian h3).1.continuous.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
      exact laplacian_cutoff hχ.1 hζ _ _
    · rw [Real.norm_eq_abs, abs_mul]
      gcongr
      exact hle n x
    · have h6 := ((hcont x).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [hE0] at h6
      exact h6
  simp only [htest] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds |>.trans rfl

theorem partialDeriv_clm_schwartz (L : ℂ →L[ℝ] ℝ) (G : 𝓢(Space3, ℂ)) (l : Fin 3) :
    partialDerivScalar l (fun x => L (G x)) = fun x => L ((∂_{basis3 l} G : 𝓢(Space3, ℂ)) x) := by
  ext x
  unfold partialDerivScalar
  have h1 : HasFDerivAt (fun x => L (G x)) (L.comp (fderiv ℝ G x)) x := L.hasFDerivAt.comp x G.differentiableAt.hasFDerivAt
  rw [h1.fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rfl

theorem laplacian_clm_schwartz (L : ℂ →L[ℝ] ℝ) (G : 𝓢(Space3, ℂ)) :
    laplacianScalar (fun x => L (G x)) = fun x => L ((Δ G : 𝓢(Space3, ℂ)) x) := by
  ext x
  rw [laplacianScalar_eq, SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ), sum_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialDeriv_clm_schwartz, partialDeriv_clm_schwartz]
  simp [basis3]

theorem memLp_clm_schwartz (L : ℂ →L[ℝ] ℝ) (G : 𝓢(Space3, ℂ)) : MemLp (fun x => L (G x)) 2 (volume : Measure Space3) :=
  L.comp_memLp' (G.memLp 2)

/-- A square-integrable function with vanishing distributional Laplacian is zero. -/
theorem eq_zero_of_harmonic (h : L2Scalar)
    (hh : ∀ ζ : Space3 → ℝ, IsSmoothCompactScalar ζ → ∫ x : Space3, h x * laplacianScalar ζ x = 0) : h = 0 := by
  set hC : Lp ℂ 2 (volume : Measure Space3) := Complex.ofRealCLM.compLp h with hhC
  have hCae : hC =ᵐ[volume] fun x => (h x : ℂ) := Complex.ofRealCLM.coeFn_compLp h
  have key : ∀ (L : ℂ →L[ℝ] ℝ) (G : 𝓢(Space3, ℂ)), ∫ x : Space3, h x * L ((Δ G : 𝓢(Space3, ℂ)) x) = 0 := by
    intro L G
    have h1 := integral_mul_laplacian_eq_zero h hh (ζ := fun x => L (G x)) (L.contDiff.comp G.smooth')
      (memLp_clm_schwartz L G) (fun l => by rw [partialDeriv_clm_schwartz]; exact memLp_clm_schwartz L _)
      (by rw [laplacian_clm_schwartz]; exact memLp_clm_schwartz L _)
    rwa [laplacian_clm_schwartz] at h1
  have hlap : Δ (hC : 𝓢'(Space3, ℂ)) = 0 := by
    ext G
    rw [TemperedDistribution.laplacian_apply_apply, Lp.toTemperedDistribution_apply]
    change _ = (0 : ℂ)
    have h2 : ∫ x : Space3, (Δ G : 𝓢(Space3, ℂ)) x • hC x = ∫ x : Space3, (Δ G : 𝓢(Space3, ℂ)) x * (h x : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hCae] with x hx
      rw [hx, smul_eq_mul]
    have hint : Integrable (fun x : Space3 => (Δ G : 𝓢(Space3, ℂ)) x * (h x : ℂ)) :=
      ((Δ G : 𝓢(Space3, ℂ)).memLp 2).integrable_mul (Lp.memLp h).ofReal
    rw [h2]
    apply Complex.ext
    · have h3 := key Complex.reCLM G
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, Complex.zero_re, ← h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [mul_comm]
    · have h3 := key Complex.imCLM G
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, Complex.zero_im, ← h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [mul_comm]
  have htemp : (fun x : Space3 => Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth := by fun_prop
  have hmul : TemperedDistribution.smulLeftCLM ℂ (fun x : Space3 => Complex.ofReal (‖x‖ ^ 2)) (𝓕 (hC : 𝓢'(Space3, ℂ))) = 0 := by
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM] at hlap
    have h4 : (-(2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by
      have := Real.pi_pos
      have : 0 < (2 * Real.pi) ^ 2 := by positivity
      linarith
    have h5 := (smul_eq_zero.1 hlap).resolve_left h4
    rw [TemperedDistribution.fourierMultiplierCLM_apply] at h5
    have h6 := congrArg (fun T : 𝓢'(Space3, ℂ) => 𝓕 T) h5
    simpa using h6
  have hzero : ∀ᵐ ξ : Space3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * hatL2 h ξ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun g hg hgc => ?_
    · refine ((Lp.memLp (hatL2 h)).locallyIntegrable (by norm_num)).continuous_mul ?_
      fun_prop
    · have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
      have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
      have h7 := congrArg (fun T : 𝓢'(Space3, ℂ) => T (hg₁.toSchwartzMap hg₂)) hmul
      simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.fourier_toTemperedDistribution_eq,
        Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply_apply htemp] at h7
      refine Eq.trans ?_ h7
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      change (g ξ) • (((‖ξ‖ ^ 2 : ℝ) : ℂ) * hatL2 h ξ) = (((‖ξ‖ ^ 2 : ℝ) : ℂ) • ((g ξ : ℝ) : ℂ)) • hatL2 h ξ
      simp only [Complex.real_smul, smul_eq_mul]
      ring
  apply hatL2_injective
  apply Lp.ext
  have h8 : hatL2 (0 : L2Scalar) = 0 := by
    have := hatL2_smul 0 (0 : L2Scalar)
    simpa using this
  have h9 : ∀ᵐ ξ : Space3, ξ ≠ 0 := by simp [ae_iff, measure_singleton]
  rw [h8]
  filter_upwards [hzero, h9, Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with ξ e1 e2 e3
  rw [e3, Pi.zero_apply]
  refine (mul_eq_zero.1 e1).resolve_left ?_
  have : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 e2
  exact_mod_cast pow_ne_zero 2 this

theorem integral_mul_laplacian_eq_inner (h : L2Scalar) {ζ : Space3 → ℝ} (hζ : IsSmoothCompactScalar ζ) :
    ∫ x : Space3, h x * laplacianScalar ζ x = inner ℝ h (testL2 (isSmoothCompact_laplacian hζ)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testL2_ae (isSmoothCompact_laplacian hζ)] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

theorem isSmoothCompact_zero : IsSmoothCompactScalar fun _ => 0 := ⟨contDiff_const, HasCompactSupport.zero⟩

/-- Countably many test functions detect zero. -/
theorem exists_countable_tests : ∃ ζ : ℕ → Space3 → ℝ, (∀ n, IsSmoothCompactScalar (ζ n)) ∧
    ∀ h : L2Scalar, (∀ n, ∫ x : Space3, h x * laplacianScalar (ζ n) x = 0) → h = 0 := by
  set S : Set L2Scalar := {w | ∃ (ζ : Space3 → ℝ) (hζ : IsSmoothCompactScalar ζ), w = testL2 (isSmoothCompact_laplacian hζ)} with hS
  obtain ⟨t, htS, htc, hSt⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hSne : S.Nonempty := ⟨_, _, isSmoothCompact_zero, rfl⟩
  have htne : t.Nonempty := closure_nonempty_iff.1 (hSne.mono hSt)
  obtain ⟨w, hw⟩ := htc.exists_eq_range htne
  have hwS : ∀ n, w n ∈ S := fun n => htS (hw ▸ Set.mem_range_self n)
  choose ζ hζ hwζ using hwS
  refine ⟨ζ, hζ, fun h hh => eq_zero_of_harmonic h fun φ hφ => ?_⟩
  have h1 : t ⊆ {v : L2Scalar | inner ℝ h v = 0} := by
    rw [hw]
    rintro _ ⟨n, rfl⟩
    change inner ℝ h (w n) = 0
    rw [hwζ n, ← integral_mul_laplacian_eq_inner h (hζ n), hh n]
  have h2 : IsClosed {v : L2Scalar | inner ℝ h v = 0} := isClosed_eq (by fun_prop) continuous_const
  rw [integral_mul_laplacian_eq_inner h hφ]
  exact closure_minimal h1 h2 (hSt ⟨φ, hφ, rfl⟩)

end NavierStokesPrevalence.RieszPressure
