-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Fourier
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszPressure

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Bounded operators applied to the time slices of a square-integrable function -/

section Slices

variable {μ : Measure ℝ} [SFinite μ]

/-- Almost every slice of a function in `L²` of the product is in `L²`. -/
theorem ae_memLp_slice {ψ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3))) :
    ∀ᵐ t ∂μ, MemLp (fun x => ψ (t, x)) 2 (volume : Measure Space3) := by
  have h1 := hψ.integrable_sq.prod_right_ae
  have h2 := hψ.aestronglyMeasurable.prodMk_left
  filter_upwards [h1, h2] with t h3 h4
  exact (memLp_two_iff_integrable_sq h4).2 h3

open Classical in
/-- The slices as elements of `L²(ℝ³)`. -/
noncomputable def sliceL2 (ψ : ℝ × Space3 → ℝ) (t : ℝ) : L2Scalar :=
  if h : MemLp (fun x => ψ (t, x)) 2 (volume : Measure Space3) then h.toLp else 0

theorem sliceL2_ae {ψ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3))) :
    ∀ᵐ t ∂μ, sliceL2 ψ t =ᵐ[volume] fun x => ψ (t, x) := by
  filter_upwards [ae_memLp_slice hψ] with t ht
  rw [sliceL2, dite_eq_left ht]
  exact ht.coeFn_toLp

theorem inner_sliceL2 {ψ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3))) (e : L2Scalar) :
    ∀ᵐ t ∂μ, inner ℝ (sliceL2 ψ t) e = ∫ x : Space3, ψ (t, x) * e x := by
  filter_upwards [sliceL2_ae hψ] with t ht
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

theorem aestronglyMeasurable_inner_sliceL2 {ψ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3))) (e : L2Scalar) :
    AEStronglyMeasurable (fun t => inner ℝ (sliceL2 ψ t) e) μ := by
  have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => ψ tx * e tx.2) (μ.prod (volume : Measure Space3)) :=
    hψ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable e).comp_snd
  refine h1.integral_prod_right'.congr ?_
  filter_upwards [inner_sliceL2 hψ e] with t ht
  exact ht.symm

theorem norm_sq_sliceL2 {ψ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3))) :
    ∀ᵐ t ∂μ, ‖sliceL2 ψ t‖ ^ 2 = ∫ x : Space3, ψ (t, x) ^ 2 := by
  filter_upwards [sliceL2_ae hψ] with t ht
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

theorem integrable_norm_sq_sliceL2 {ψ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3))) :
    Integrable (fun t => ‖sliceL2 ψ t‖ ^ 2) μ :=
  hψ.integrable_sq.integral_prod_left.congr (by filter_upwards [norm_sq_sliceL2 hψ] with t ht using ht.symm)

theorem integral_norm_sq_sliceL2 {ψ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3))) :
    ∫ t, ‖sliceL2 ψ t‖ ^ 2 ∂μ = ∫ tx, ψ tx ^ 2 ∂(μ.prod (volume : Measure Space3)) := by
  rw [integral_prod _ hψ.integrable_sq]
  exact integral_congr_ae (norm_sq_sliceL2 hψ)

instance separable_L2Scalar : TopologicalSpace.SeparableSpace L2Scalar := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

/-- Pairings of slices are measurable in time. -/
theorem aestronglyMeasurable_inner_slices {ψ φ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3)))
    (hφ : MemLp φ 2 (μ.prod (volume : Measure Space3))) (A : L2Scalar →L[ℝ] L2Scalar) :
    AEStronglyMeasurable (fun t => inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t)) μ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ L2Scalar
  have : Countable w := by
    have h1 : Pairwise fun i j : w => 1 ≤ dist (b i) (b j) := by
      intro i j hij
      have h2 : ‖b i - b j‖ ^ 2 = 2 := by
        rw [@norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]; norm_num
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (b i - b j)]
    refine Pairwise.countable_of_isOpen_disjoint (s := fun i : w => Metric.ball (b i) (1 / 2)) (fun i j hij => ?_)
      (fun i => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
    exact Metric.ball_disjoint_ball (by linarith [h1 hij])
  have hlim : ∀ t, Tendsto (fun s : Finset w => ∑ i ∈ s, inner ℝ (A (sliceL2 ψ t)) (b i) * inner ℝ (b i) (sliceL2 φ t)) atTop
      (𝓝 (inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t))) := fun t => b.hasSum_inner_mul_inner _ _
  refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset w))) (fun s => ?_) (Eventually.of_forall hlim)
  refine Finset.aestronglyMeasurable_fun_sum s fun i _ => ?_
  refine AEStronglyMeasurable.mul ?_ ?_
  · simp only [← ContinuousLinearMap.adjoint_inner_right]
    exact aestronglyMeasurable_inner_sliceL2 hψ _
  · simp only [real_inner_comm (sliceL2 φ _) (b i)]
    exact aestronglyMeasurable_inner_sliceL2 hφ _

theorem integrable_inner_slices {ψ φ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3)))
    (hφ : MemLp φ 2 (μ.prod (volume : Measure Space3))) (A : L2Scalar →L[ℝ] L2Scalar) :
    Integrable (fun t => inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t)) μ := by
  refine (((integrable_norm_sq_sliceL2 hψ).add (integrable_norm_sq_sliceL2 hφ)).const_mul ‖A‖).mono'
    (aestronglyMeasurable_inner_slices hψ hφ A) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  calc |inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t)| ≤ ‖A (sliceL2 ψ t)‖ * ‖sliceL2 φ t‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖sliceL2 ψ t‖ * ‖sliceL2 φ t‖ := by gcongr; exact A.le_opNorm _
    _ = ‖A‖ * (‖sliceL2 ψ t‖ * ‖sliceL2 φ t‖) := by ring
    _ ≤ ‖A‖ * (‖sliceL2 ψ t‖ ^ 2 + ‖sliceL2 φ t‖ ^ 2) := by
        gcongr
        nlinarith [sq_nonneg (‖sliceL2 ψ t‖ - ‖sliceL2 φ t‖), sq_nonneg ‖sliceL2 ψ t‖, sq_nonneg ‖sliceL2 φ t‖]

theorem memLp_norm_sliceL2 {ψ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3))) :
    MemLp (fun t => ‖sliceL2 ψ t‖) 2 μ := by
  refine (memLp_two_iff_integrable_sq ?_).2 (integrable_norm_sq_sliceL2 hψ)
  have h1 : (fun t => ‖sliceL2 ψ t‖) = fun t => Real.sqrt (‖sliceL2 ψ t‖ ^ 2) := by
    ext t; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [h1]
  exact Real.continuous_sqrt.comp_aestronglyMeasurable (integrable_norm_sq_sliceL2 hψ).aestronglyMeasurable

theorem abs_integral_inner_slices_le {ψ φ : ℝ × Space3 → ℝ} (hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3)))
    (hφ : MemLp φ 2 (μ.prod (volume : Measure Space3))) (A : L2Scalar →L[ℝ] L2Scalar) :
    |∫ t, inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t) ∂μ| ≤
      ‖A‖ * (Real.sqrt (∫ tx, ψ tx ^ 2 ∂(μ.prod (volume : Measure Space3))) *
        Real.sqrt (∫ tx, φ tx ^ 2 ∂(μ.prod (volume : Measure Space3)))) := by
  have h1 := memLp_norm_sliceL2 hψ
  have h2 := memLp_norm_sliceL2 hφ
  have hint : Integrable (fun t => ‖A‖ * (‖sliceL2 ψ t‖ * ‖sliceL2 φ t‖)) μ := (h1.integrable_mul h2).const_mul _
  have h3 : |∫ t, inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t) ∂μ| ≤ ∫ t, ‖A‖ * (‖sliceL2 ψ t‖ * ‖sliceL2 φ t‖) ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    calc |inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t)| ≤ ‖A (sliceL2 ψ t)‖ * ‖sliceL2 φ t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖sliceL2 ψ t‖ * ‖sliceL2 φ t‖ := by gcongr; exact A.le_opNorm _
      _ = _ := by ring
  refine h3.trans ?_
  rw [integral_const_mul]
  gcongr
  have h4 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) (by constructor <;> norm_num)
    (Eventually.of_forall fun t => norm_nonneg (sliceL2 ψ t)) (Eventually.of_forall fun t => norm_nonneg (sliceL2 φ t))
    (by simpa using h1) (by simpa using h2)
  rw [← integral_norm_sq_sliceL2 hψ, ← integral_norm_sq_sliceL2 hφ, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa using h4

theorem sliceL2_add {ψ₁ ψ₂ ψ : ℝ × Space3 → ℝ} (h₁ : MemLp ψ₁ 2 (μ.prod (volume : Measure Space3)))
    (h₂ : MemLp ψ₂ 2 (μ.prod (volume : Measure Space3))) (h : ψ =ᵐ[μ.prod (volume : Measure Space3)] fun tx => ψ₁ tx + ψ₂ tx) :
    ∀ᵐ t ∂μ, sliceL2 ψ t = sliceL2 ψ₁ t + sliceL2 ψ₂ t := by
  have hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3)) := (h₁.add h₂).ae_eq h.symm
  filter_upwards [sliceL2_ae h₁, sliceL2_ae h₂, sliceL2_ae hψ, Measure.ae_ae_of_ae_prod h] with t e1 e2 e3 e4
  apply Lp.ext
  filter_upwards [e1, e2, e3, e4, Lp.coeFn_add (sliceL2 ψ₁ t) (sliceL2 ψ₂ t)] with x h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3, h4]

theorem sliceL2_smul {ψ₁ ψ : ℝ × Space3 → ℝ} (c : ℝ) (h₁ : MemLp ψ₁ 2 (μ.prod (volume : Measure Space3)))
    (h : ψ =ᵐ[μ.prod (volume : Measure Space3)] fun tx => c * ψ₁ tx) :
    ∀ᵐ t ∂μ, sliceL2 ψ t = c • sliceL2 ψ₁ t := by
  have hψ : MemLp ψ 2 (μ.prod (volume : Measure Space3)) := (h₁.const_mul c).ae_eq h.symm
  filter_upwards [sliceL2_ae h₁, sliceL2_ae hψ, Measure.ae_ae_of_ae_prod h] with t e1 e3 e4
  apply Lp.ext
  filter_upwards [e1, e3, e4, Lp.coeFn_smul c (sliceL2 ψ₁ t)] with x h1 h3 h4 h5
  rw [h5, Pi.smul_apply, h1, h3, h4, smul_eq_mul]

theorem sliceL2_congr {ψ₁ ψ : ℝ × Space3 → ℝ} (h₁ : MemLp ψ₁ 2 (μ.prod (volume : Measure Space3)))
    (h : ψ =ᵐ[μ.prod (volume : Measure Space3)] ψ₁) : ∀ᵐ t ∂μ, sliceL2 ψ t = sliceL2 ψ₁ t := by
  filter_upwards [sliceL2_smul (ψ := ψ) 1 h₁ (by simpa using h)] with t ht
  rw [ht, one_smul]

/-- The adjoint of a bounded operator acting on slices, represented by a jointly measurable function. -/
theorem exists_slice_adjoint {φ : ℝ × Space3 → ℝ} (hφ : MemLp φ 2 (μ.prod (volume : Measure Space3))) (A : L2Scalar →L[ℝ] L2Scalar) :
    ∃ θ : ℝ × Space3 → ℝ, MemLp θ 2 (μ.prod (volume : Measure Space3)) ∧ ∀ ψ : ℝ × Space3 → ℝ, MemLp ψ 2 (μ.prod (volume : Measure Space3)) →
      ∫ t, inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t) ∂μ = ∫ t, (∫ x : Space3, ψ (t, x) * θ (t, x)) ∂μ := by
  set H := Lp ℝ 2 (μ.prod (volume : Measure Space3)) with hH
  let L : H →ₗ[ℝ] ℝ :=
    { toFun := fun ψ => ∫ t, inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t) ∂μ
      map_add' := fun ψ₁ ψ₂ => by
        rw [← integral_add (integrable_inner_slices (Lp.memLp ψ₁) hφ A) (integrable_inner_slices (Lp.memLp ψ₂) hφ A)]
        refine integral_congr_ae ?_
        filter_upwards [sliceL2_add (Lp.memLp ψ₁) (Lp.memLp ψ₂) (Lp.coeFn_add ψ₁ ψ₂)] with t ht
        rw [ht, map_add, inner_add_left]
      map_smul' := fun c ψ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [sliceL2_smul c (Lp.memLp ψ) (Lp.coeFn_smul c ψ)] with t ht
        rw [ht, map_smul, real_inner_smul_left] }
  have hbound : ∀ ψ : H, ‖L ψ‖ ≤ ‖A‖ * Real.sqrt (∫ tx, φ tx ^ 2 ∂(μ.prod (volume : Measure Space3))) * ‖ψ‖ := by
    intro ψ
    have h1 := abs_integral_inner_slices_le (Lp.memLp ψ) hφ A
    have h2 : Real.sqrt (∫ tx, ψ tx ^ 2 ∂(μ.prod (volume : Measure Space3))) = ‖ψ‖ := by
      have : ∫ tx, ψ tx ^ 2 ∂(μ.prod (volume : Measure Space3)) = ‖ψ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun tx => ?_)
        simp only [RCLike.inner_apply, conj_trivial, sq]
      rw [this, Real.sqrt_sq (norm_nonneg _)]
    rw [h2] at h1
    refine h1.trans (le_of_eq (by ring))
  let Lc : H →L[ℝ] ℝ := L.mkContinuous _ hbound
  set θ : H := (InnerProductSpace.toDual ℝ H).symm Lc with hθ
  refine ⟨θ, Lp.memLp θ, fun ψ hψ => ?_⟩
  have h1 : inner ℝ θ (hψ.toLp ψ) = Lc (hψ.toLp ψ) := InnerProductSpace.toDual_symm_apply
  have h2 : Lc (hψ.toLp ψ) = ∫ t, inner ℝ (A (sliceL2 ψ t)) (sliceL2 φ t) ∂μ := by
    change ∫ t, inner ℝ (A (sliceL2 (hψ.toLp ψ) t)) (sliceL2 φ t) ∂μ = _
    refine integral_congr_ae ?_
    filter_upwards [sliceL2_congr hψ hψ.coeFn_toLp] with t ht
    rw [ht]
  rw [← h2, ← h1, L2.inner_def]
  have h3 : ∫ tx, inner ℝ (θ tx) ((hψ.toLp ψ) tx) ∂(μ.prod (volume : Measure Space3)) = ∫ tx, ψ tx * θ tx ∂(μ.prod (volume : Measure Space3)) := by
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with tx htx
    rw [htx, RCLike.inner_apply, conj_trivial]
  rw [h3]
  exact integral_prod _ (hψ.integrable_mul (Lp.memLp θ))

end Slices

end NavierStokesPrevalence.RieszPressure
