-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatDrift

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Tools: strong convergence, dominated convergence in `L²`, compact operators -/

section Strong

variable {ι X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : Filter ι}

/-- Strong convergence of bounded operators along a convergent family of vectors. -/
theorem tendsto_clm_apply_of_bdd {A : ι → X →L[ℝ] Y} {v : ι → X} {v₀ : X} {w : Y} {M : ℝ}
    (hM : ∀ᶠ j in l, ‖A j‖ ≤ M) (hA : Tendsto (fun j => A j v₀) l (𝓝 w)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun j => A j (v j)) l (𝓝 w) := by
  have h1 : Tendsto (fun j => M * ‖v j - v₀‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul M
  have h2 : Tendsto (fun j => A j (v j - v₀)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hM] with j hj
    exact ((A j).le_opNorm _).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  simpa using h2.add hA

/-- Strong convergence on a dense set and boundedness give strong convergence. -/
theorem tendsto_clm_of_dense {A : ι → X →L[ℝ] Y} {A₀ : X →L[ℝ] Y} {M : ℝ} (hM : ∀ᶠ j in l, ‖A j‖ ≤ M)
    {D : Set X} (hD : Dense D) (hA : ∀ v ∈ D, Tendsto (fun j => A j v) l (𝓝 (A₀ v))) (v : X) :
    Tendsto (fun j => A j v) l (𝓝 (A₀ v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M' := max M ‖A₀‖ + 1 with hM'
  have hM'pos : 0 < M' := by have := le_max_right M ‖A₀‖; have := norm_nonneg A₀; linarith
  obtain ⟨w, hw, hvw⟩ := Metric.dense_iff.1 hD v (ε / (3 * M')) (by positivity)
  have hvw' : ‖v - w‖ < ε / (3 * M') := by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw
  have hmul : M' * ‖v - w‖ < ε / 3 := by
    calc M' * ‖v - w‖ < M' * (ε / (3 * M')) := mul_lt_mul_of_pos_left hvw' hM'pos
      _ = ε / 3 := by field_simp
  filter_upwards [hM, Metric.tendsto_nhds.1 (hA w hvw) (ε / 3) (by positivity)] with j hj hjw
  rw [dist_eq_norm] at hjw ⊢
  have e1 : A j v - A₀ v = A j (v - w) + (A j w - A₀ w) - A₀ (v - w) := by simp only [map_sub]; abel
  have e2 : ‖A j (v - w)‖ ≤ M' * ‖v - w‖ :=
    ((A j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (by have := le_max_left M ‖A₀‖; linarith) (norm_nonneg _))
  have e3 : ‖A₀ (v - w)‖ ≤ M' * ‖v - w‖ :=
    (A₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by have := le_max_right M ‖A₀‖; linarith) (norm_nonneg _))
  calc ‖A j v - A₀ v‖ ≤ ‖A j (v - w)‖ + ‖A j w - A₀ w‖ + ‖A₀ (v - w)‖ := by
        rw [e1]; exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

/-- A bounded strongly convergent family composed with a compact operator converges in norm. -/
theorem tendsto_comp_compact {A : ι → Y →L[ℝ] Z} {A₀ : Y →L[ℝ] Z} {M : ℝ} (hM : ∀ᶠ j in l, ‖A j‖ ≤ M)
    (hA : ∀ y, Tendsto (fun j => A j y) l (𝓝 (A₀ y))) {C : X →L[ℝ] Y} (hC : IsCompactOperator C) :
    Tendsto (fun j => (A j).comp C) l (𝓝 (A₀.comp C)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M' := max M ‖A₀‖ + 1 with hM'
  have hM'pos : 0 < M' := by have := le_max_right M ‖A₀‖; have := norm_nonneg A₀; linarith
  have hK : IsCompact (closure ((C : X →ₗ[ℝ] Y) '' Metric.closedBall 0 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (C : X →ₗ[ℝ] Y)) hC 1
  obtain ⟨t, -, htfin, ht⟩ := hK.finite_cover_balls (e := ε / (8 * M')) (by positivity)
  have hev : ∀ᶠ j in l, ∀ q ∈ t, dist (A j q) (A₀ q) < ε / 4 :=
    (htfin.eventually_all).2 fun q _ => Metric.tendsto_nhds.1 (hA q) (ε / 4) (by positivity)
  filter_upwards [hM, hev] with j hj hjq
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (C := ε / 2) (by positivity) ?_) (by linarith)
  intro x hx
  have hxmem : C x ∈ closure ((C : X →ₗ[ℝ] Y) '' Metric.closedBall 0 1) :=
    subset_closure ⟨x, by simp [hx], rfl⟩
  obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.1 (ht hxmem)
  rw [Metric.mem_ball, dist_eq_norm] at hxq
  have hmul : M' * ‖C x - q‖ < ε / 8 := by
    calc M' * ‖C x - q‖ < M' * (ε / (8 * M')) := mul_lt_mul_of_pos_left hxq hM'pos
      _ = ε / 8 := by field_simp
  have e0 := hjq q hq
  rw [dist_eq_norm] at e0
  have e1 : ((A j).comp C - A₀.comp C) x = A j (C x - q) + (A j q - A₀ q) - A₀ (C x - q) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  have e2 : ‖A j (C x - q)‖ ≤ M' * ‖C x - q‖ :=
    ((A j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (by have := le_max_left M ‖A₀‖; linarith) (norm_nonneg _))
  have e3 : ‖A₀ (C x - q)‖ ≤ M' * ‖C x - q‖ :=
    (A₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by have := le_max_right M ‖A₀‖; linarith) (norm_nonneg _))
  calc ‖((A j).comp C - A₀.comp C) x‖ ≤ ‖A j (C x - q)‖ + ‖A j q - A₀ q‖ + ‖A₀ (C x - q)‖ := by
        rw [e1]; exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ε / 2 := by linarith

end Strong

section L2

variable {ι α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

theorem norm_sq_Lp_two (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (Lp.memLp f)
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => by positivity
  have h1 : ‖f‖ = (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (2⁻¹ : ℝ) := by
    rw [Lp.norm_def, h]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- Dominated convergence in `L²`, in terms of representatives. -/
theorem tendsto_Lp_two_of_dominated {l : Filter ι} [l.IsCountablyGenerated] {F : ι → Lp E 2 μ} {F₀ : Lp E 2 μ}
    {G : ι → α → E} {G₀ : α → E} {g : α → ℝ} (hg : MemLp g 2 μ) (hFG : ∀ᶠ j in l, F j =ᵐ[μ] G j) (hFG₀ : F₀ =ᵐ[μ] G₀)
    (hG : ∀ᶠ j in l, ∀ᵐ x ∂μ, ‖G j x‖ ≤ g x) (hG₀ : ∀ᵐ x ∂μ, ‖G₀ x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => G j x) l (𝓝 (G₀ x))) : Tendsto F l (𝓝 F₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : Tendsto (fun j => ∫ x, ‖G j x - G₀ x‖ ^ 2 ∂μ) l (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * (g x) ^ 2) ?_ ?_ ?_ ?_
    · filter_upwards [hFG] with j hj
      exact (((Lp.aestronglyMeasurable _).congr hj).sub ((Lp.aestronglyMeasurable _).congr hFG₀)).norm.pow 2
    · filter_upwards [hG] with j hj
      filter_upwards [hj, hG₀] with x hx hx0
      rw [Real.norm_of_nonneg (by positivity)]
      have : ‖G j x - G₀ x‖ ≤ 2 * g x := (norm_sub_le _ _).trans (by linarith)
      calc ‖G j x - G₀ x‖ ^ 2 ≤ (2 * g x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = 4 * g x ^ 2 := by ring
    · exact (hg.integrable_sq).const_mul 4
    · filter_upwards [hlim] with x hx
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx).pow 2
  have h2 : ∀ᶠ j in l, Real.sqrt (∫ x, ‖G j x - G₀ x‖ ^ 2 ∂μ) = ‖F j - F₀‖ := by
    filter_upwards [hFG] with j hj
    rw [← Real.sqrt_sq (norm_nonneg (F j - F₀)), norm_sq_Lp_two]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F j) F₀, hj, hFG₀] with x hx h3 h4
    rw [hx, Pi.sub_apply, h3, h4]
  refine Tendsto.congr' h2 ?_
  have h3 := (Real.continuous_sqrt.tendsto _).comp key
  simp only [integral_zero, Real.sqrt_zero] at h3
  exact h3

end L2

/-! ## Operators with a square-integrable vector-valued kernel are compact -/
section Kernel

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The operator `f ↦ (ξ ↦ F ξ f)` with a kernel `F ∈ L²(μ; X')`. -/
noncomputable def kernelOp : Lp (X →L[ℝ] ℂ) 2 μ →L[ℝ] X →L[ℝ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (F : Lp (X →L[ℝ] ℂ) 2 μ) (f : X) => (ContinuousLinearMap.apply ℝ ℂ f).compLp F)
      (fun F G f => (((ContinuousLinearMap.apply ℝ ℂ f).compLpₗ 2 μ).map_add F G))
      (fun c F f => (((ContinuousLinearMap.apply ℝ ℂ f).compLpₗ 2 μ).map_smul c F))
      (fun F f g => by rw [map_add, ContinuousLinearMap.add_compLp])
      (fun c F f => by rw [map_smul, ContinuousLinearMap.smul_compLp])) 1
    (fun F f => by
      refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
      rw [one_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => ?_
      rw [ContinuousLinearMap.apply_apply, mul_comm]
      exact L.le_opNorm f)

theorem kernelOp_ae (F : Lp (X →L[ℝ] ℂ) 2 μ) (f : X) : kernelOp F f =ᵐ[μ] fun ξ => F ξ f :=
  ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.apply ℝ ℂ f) F

theorem isCompactOperator_kernelOp (F : Lp (X →L[ℝ] ℂ) 2 μ) : IsCompactOperator (kernelOp F) := by
  refine Lp.induction (by norm_num) (motive := fun F => IsCompactOperator (kernelOp F)) ?_ ?_ ?_ F
  · intro c s hs hμs
    have hc : IsCompactOperator c := by
      exact isCompactOperator_of_locallyCompactSpace_dom c
    have h2 := hc.clm_comp ((ContinuousLinearMap.toSpanSingleton ℂ
      (indicatorConstLp 2 hs hμs.ne (1 : ℂ))).restrictScalars ℝ)
    convert h2 using 1
    funext f
    refine Lp.ext ?_
    have e1 := kernelOp_ae (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp (X →L[ℝ] ℂ) 2 μ) f
    have e2 : ((Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp (X →L[ℝ] ℂ) 2 μ) : α → (X →L[ℝ] ℂ)) =ᵐ[μ]
        s.indicator fun _ => c := by
      rw [Lp.simpleFunc.coe_indicatorConst]; exact indicatorConstLp_coeFn
    have e3 : ((c f • indicatorConstLp 2 hs hμs.ne (1 : ℂ) : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
        fun x => c f • (s.indicator (fun _ => (1 : ℂ)) x) := by
      filter_upwards [Lp.coeFn_smul (c f) (indicatorConstLp 2 hs hμs.ne (1 : ℂ) : Lp ℂ 2 μ),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))] with x h1 h2
      rw [h1, Pi.smul_apply, h2]
    filter_upwards [e1, e2, e3] with x h1 h2 h3
    rw [h1, h2]
    refine Eq.trans ?_ h3.symm
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f g hf hg _ h1 h2
    have : kernelOp (hf.toLp f + hg.toLp g) = kernelOp (hf.toLp f) + kernelOp (hg.toLp g) := map_add _ _ _
    rw [this]
    exact h1.add h2
  · exact isClosed_setOfPred_isCompactOperator.preimage (kernelOp (X := X) (μ := μ)).continuous

end Kernel

end NavierStokesPrevalence.HeatDrift
