-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.CitedCIJP
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Proofs.DyadicShells
public import NavierStokesPrevalence.Proofs.NonVacuity
public import NavierStokesPrevalence.Proofs.Section2Curl
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 2: Cutoff Localization `ψ_ρ = U_0 - W_ρ` and Uniform `L²` Defect Bound -/

private lemma space3_smul_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 < a) (f : Space3 → E) :
    ∫ x : Space3, f (a • x) = a ^ (-(3 : ℝ)) • ∫ y : Space3, f y := by
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space3)) f a (hR := ha.le)
  rw [finrank_euclideanSpace_fin] at h1
  have habs : (a ^ 3)⁻¹ = a ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_neg ha.le]; norm_num
  rw [habs] at h1
  exact h1

private lemma proj_contDiff (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space3 => x i) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma cross3_contDiffOn {f g : Space3 → Space3} {s : Set Space3}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => cross3 (f x) (g x)) s := by
  have hcomp : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun x => cross3 (f x) (g x) i) s := by
    have hfi : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun x => f x k) s :=
      fun k => (proj_contDiff k).comp_contDiffOn hf
    have hgi : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun x => g x k) s :=
      fun k => (proj_contDiff k).comp_contDiffOn hg
    intro i
    fin_cases i
    · exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
    · exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
    · exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcomp)

private lemma partialDerivScalar_contDiff {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) :
    ContDiff ℝ ∞ (partialDerivScalar k f) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))

private lemma curlVec_contDiff {A : Space3 → Space3} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (curlVec A) := by
  have hpart : ∀ (k i : Fin 3), ContDiff ℝ ∞ (fun x => partialDerivScalar k (fun y => A y i) x) :=
    fun k i => partialDerivScalar_contDiff ((proj_contDiff i).comp hA) k
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => curlVec A x i) := by
    intro i
    fin_cases i
    · exact (hpart 1 2).sub (hpart 2 1)
    · exact (hpart 2 0).sub (hpart 0 2)
    · exact (hpart 0 1).sub (hpart 1 0)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)

/-- Integration by parts for a single partial derivative on `ℝ³`:
`∫ (∂_k f) g = - ∫ f (∂_k g)` for `f ∈ C^∞(ℝ³)` and `g ∈ C_c^∞(ℝ³)`. -/
private lemma integral_partialDerivScalar_mul_eq_neg {f g : Space3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : IsSmoothCompactScalar g) (k : Fin 3) :
    ∫ x : Space3, partialDerivScalar k f x * g x =
      -(∫ x : Space3, f x * partialDerivScalar k g x) := by
  let v : Space3 := basis3 k
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v, basis3]
    rw [PiLp.norm_eq_of_L2]
    simp [EuclideanSpace.single]
  rcases hg.2.isCompact.isBounded.subset_ball (0 : Space3) with ⟨R0, hR0⟩
  let R : ℝ := max R0 1 + 2
  have hR_pos : 0 < R := by positivity
  have hsupp_sub : tsupport g ⊆ Metric.ball (0 : Space3) (R - 2) :=
    Set.Subset.trans hR0 (Metric.ball_subset_ball (by dsimp [R]; linarith [le_max_left R0 1]))
  let K : Set Space3 := Metric.closedBall (0 : Space3) R
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hf_fderiv_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hg_fderiv_cont : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  rcases hK_comp.exists_bound_of_continuousOn hf_fderiv_cont.continuousOn with ⟨Mf', hMf'⟩
  rcases hK_comp.exists_bound_of_continuousOn hg_fderiv_cont.continuousOn with ⟨Mg', hMg'⟩
  rcases hK_comp.exists_bound_of_continuousOn hf.continuous.continuousOn with ⟨Mf, hMf⟩
  rcases hK_comp.exists_bound_of_continuousOn hg.1.continuous.continuousOn with ⟨Mg, hMg⟩
  -- For any `t ∈ (0, 1]`, the finite-difference shift identity holds by translation invariance.
  have hshift : ∀ t : ℝ, 0 < t →
      ∫ x : Space3, (t⁻¹ * (f (x + t • v) - f x)) * g x =
        ∫ x : Space3, f x * (t⁻¹ * (g (x - t • v) - g x)) := by
    intro t _
    have h1 : Integrable (fun x : Space3 => f (x + t • v) * g x) :=
      ((hf.continuous.comp (continuous_id.add continuous_const)).mul hg.1.continuous).integrable_of_hasCompactSupport
        hg.2.mul_left
    have h2 : Integrable (fun x : Space3 => f x * g x) :=
      (hf.continuous.mul hg.1.continuous).integrable_of_hasCompactSupport hg.2.mul_left
    have h3 : Integrable (fun x : Space3 => f x * g (x - t • v)) :=
      (hf.continuous.mul (hg.1.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        ((hg.2.comp_homeomorph (Homeomorph.subRight (t • v))).mul_left)
    have htrans : ∫ x : Space3, f (x + t • v) * g x = ∫ x : Space3, f x * g (x - t • v) := by
      have h := integral_add_right_eq_self (μ := (volume : Measure Space3))
        (fun x : Space3 => f x * g (x - t • v)) (t • v)
      simpa [add_sub_cancel_right] using h
    have hL : ∫ x : Space3, (t⁻¹ * (f (x + t • v) - f x)) * g x =
        t⁻¹ * ((∫ x : Space3, f (x + t • v) * g x) - ∫ x : Space3, f x * g x) := by
      have hfn : (fun x : Space3 => (t⁻¹ * (f (x + t • v) - f x)) * g x) =
          fun x => t⁻¹ * (f (x + t • v) * g x - f x * g x) := by ext x; ring
      rw [hfn, integral_const_mul, integral_sub h1 h2]
    have hR : ∫ x : Space3, f x * (t⁻¹ * (g (x - t • v) - g x)) =
        t⁻¹ * ((∫ x : Space3, f x * g (x - t • v)) - ∫ x : Space3, f x * g x) := by
      have hfn : (fun x : Space3 => f x * (t⁻¹ * (g (x - t • v) - g x))) =
          fun x => t⁻¹ * (f x * g (x - t • v) - f x * g x) := by ext x; ring
      rw [hfn, integral_const_mul, integral_sub h3 h2]
    rw [hL, hR, htrans]
  -- Dominated convergence for LHS as `t = (n + 1)⁻¹ → 0`.
  have hLHS : Filter.Tendsto
      (fun n : ℕ => ∫ x : Space3, (((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) * g x)
      Filter.atTop (nhds (∫ x : Space3, partialDerivScalar k f x * g x)) := by
    let B : ℝ := (max Mf' 0) * (max Mg 0)
    refine tendsto_integral_of_dominated_convergence (fun x => K.indicator (fun _ => B) x) ?_ ?_ ?_ ?_
    · intro n
      exact ((((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).const_mul _).mul
        hg.1.continuous).aestronglyMeasurable
    · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    · intro n
      filter_upwards with x
      have htn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have htle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      by_cases hx : x ∈ tsupport g
      · have hxB : ‖x‖ < R - 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsupp_sub hx
        have hxK : x ∈ K := by
          simp only [K, Metric.mem_closedBall, dist_zero_right]; linarith
        rw [Set.indicator_of_mem hxK]
        -- MVT on `[0, t]` for `s ↦ f(x + s v)`.
        let φ : ℝ → ℝ := fun s => f (x + s • v)
        have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1)⁻¹,
            HasDerivAt φ (fderiv ℝ f (x + s • v) v) s := by
          intro s _
          have h1 : HasDerivAt (fun r : ℝ => x + r • v) v s := by
            simpa using ((hasDerivAt_id s).smul_const v).const_add x
          exact ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1
        have hbound_φ : ∀ s ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1)⁻¹,
            ‖fderiv ℝ f (x + s • v) v‖ ≤ max Mf' 0 := by
          intro s hs
          have hmemK : x + s • v ∈ K := by
            simp only [K, Metric.mem_closedBall, dist_zero_right]
            calc ‖x + s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_add_le _ _
              _ = ‖x‖ + s * 1 := by rw [norm_smul, Real.norm_of_nonneg hs.1, hv_norm]
              _ ≤ (R - 2) + 1 := by linarith [hs.2]
              _ ≤ R := by linarith
          calc ‖fderiv ℝ f (x + s • v) v‖ ≤ ‖fderiv ℝ f (x + s • v)‖ * ‖v‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ Mf' * 1 := by rw [hv_norm]; gcongr; exact hMf' _ hmemK
            _ ≤ max Mf' 0 := by linarith [le_max_left Mf' 0]
        have hmvt : ‖φ ((n : ℝ) + 1)⁻¹ - φ 0‖ ≤ (max Mf' 0) * ((n : ℝ) + 1)⁻¹ := by
          have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s hs => (hφ_deriv s hs).hasDerivWithinAt)
            hbound_φ (convex_Icc _ _) (Set.left_mem_Icc.mpr htn.le) (Set.right_mem_Icc.mpr htn.le)
          simpa [Real.norm_of_nonneg htn.le] using h
        have hgx : ‖g x‖ ≤ max Mg 0 := le_trans (hMg x hxK) (le_max_left _ _)
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc ‖(((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) * g x‖
            = ((n : ℝ) + 1) * ‖φ ((n : ℝ) + 1)⁻¹ - φ 0‖ * ‖g x‖ := by
              simp only [φ, zero_smul, add_zero, norm_mul, Real.norm_of_nonneg hpos.le, mul_assoc]
          _ ≤ ((n : ℝ) + 1) * ((max Mf' 0) * ((n : ℝ) + 1)⁻¹) * (max Mg 0) := by
              have h1 : ((n : ℝ) + 1) * ‖φ ((n : ℝ) + 1)⁻¹ - φ 0‖ ≤
                  ((n : ℝ) + 1) * ((max Mf' 0) * ((n : ℝ) + 1)⁻¹) :=
                mul_le_mul_of_nonneg_left hmvt hpos.le
              exact mul_le_mul h1 hgx (norm_nonneg _) (by positivity)
          _ = B := by dsimp [B]; field_simp [hpos.ne']
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by dsimp [B]; positivity) x
    · filter_upwards with x
      have hderiv : HasDerivAt (fun s : ℝ => f (x + s • v)) (partialDerivScalar k f x) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => x + s • v) v (0 : ℝ) := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
        have h2 := ((hf.differentiable (by simp) (x + (0 : ℝ) • v)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
        simpa only [Function.comp_def, partialDerivScalar, v, zero_smul, add_zero] using h2
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 ({0}ᶜ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Filter.Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))⟩
      have hlim := (hslope.comp hinv).mul_const (g x)
      simpa [Function.comp_def, smul_eq_mul, inv_inv] using hlim
  -- Dominated convergence for RHS as `t = (n + 1)⁻¹ → 0`.
  have hRHS : Filter.Tendsto
      (fun n : ℕ => ∫ x : Space3, f x * (((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x)))
      Filter.atTop (nhds (-(∫ x : Space3, f x * partialDerivScalar k g x))) := by
    let B : ℝ := (max Mf 0) * (max Mg' 0)
    have hneg_int : ∫ x : Space3, f x * (-partialDerivScalar k g x) =
        -(∫ x : Space3, f x * partialDerivScalar k g x) := by
      simp_rw [mul_neg, integral_neg]
    rw [← hneg_int]
    refine tendsto_integral_of_dominated_convergence (fun x => K.indicator (fun _ => B) x) ?_ ?_ ?_ ?_
    · intro n
      exact (hf.continuous.mul (((hg.1.continuous.comp (continuous_id.sub continuous_const)).sub
        hg.1.continuous).const_mul _)).aestronglyMeasurable
    · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    · intro n
      filter_upwards with x
      have htn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have htle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        -- If `x` is outside `ball 0 (R - 1)`, both `x` and `x - t v` lie outside `tsupport g`.
        by_cases hx_in : ‖x‖ < R - 1
        · let ψ : ℝ → ℝ := fun s => g (x - s • v)
          have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1)⁻¹,
              HasDerivAt ψ (-(fderiv ℝ g (x - s • v) v)) s := by
            intro s _
            have h1 : HasDerivAt (fun r : ℝ => x - r • v) (-v) s := by
              simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_sub x
            have h2 := ((hg.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1
            simpa only [Function.comp_def, ψ, map_neg] using h2
          have hbound_ψ : ∀ s ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1)⁻¹,
              ‖-(fderiv ℝ g (x - s • v) v)‖ ≤ max Mg' 0 := by
            intro s hs
            have hmemK : x - s • v ∈ K := by
              simp only [K, Metric.mem_closedBall, dist_zero_right]
              calc ‖x - s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_sub_le _ _
                _ = ‖x‖ + s * 1 := by rw [norm_smul, Real.norm_of_nonneg hs.1, hv_norm]
                _ ≤ (R - 1) + 1 := by linarith [hs.2]
                _ = R := by ring
            rw [norm_neg]
            calc ‖fderiv ℝ g (x - s • v) v‖ ≤ ‖fderiv ℝ g (x - s • v)‖ * ‖v‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ Mg' * 1 := by rw [hv_norm]; gcongr; exact hMg' _ hmemK
              _ ≤ max Mg' 0 := by linarith [le_max_left Mg' 0]
          have hmvt : ‖ψ ((n : ℝ) + 1)⁻¹ - ψ 0‖ ≤ (max Mg' 0) * ((n : ℝ) + 1)⁻¹ := by
            have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun s hs => (hψ_deriv s hs).hasDerivWithinAt)
              hbound_ψ (convex_Icc _ _) (Set.left_mem_Icc.mpr htn.le) (Set.right_mem_Icc.mpr htn.le)
            simpa [Real.norm_of_nonneg htn.le] using h
          have hfx : ‖f x‖ ≤ max Mf 0 := le_trans (hMf x hxK) (le_max_left _ _)
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          calc ‖f x * (((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x))‖
              = ‖f x‖ * (((n : ℝ) + 1) * ‖ψ ((n : ℝ) + 1)⁻¹ - ψ 0‖) := by
                simp only [ψ, zero_smul, sub_zero, norm_mul, Real.norm_of_nonneg hpos.le]
            _ ≤ (max Mf 0) * (((n : ℝ) + 1) * ((max Mg' 0) * ((n : ℝ) + 1)⁻¹)) := by
                have h1 : ((n : ℝ) + 1) * ‖ψ ((n : ℝ) + 1)⁻¹ - ψ 0‖ ≤
                    ((n : ℝ) + 1) * ((max Mg' 0) * ((n : ℝ) + 1)⁻¹) :=
                  mul_le_mul_of_nonneg_left hmvt hpos.le
                exact mul_le_mul hfx h1 (by positivity) (by positivity)
            _ = B := by dsimp [B]; field_simp [hpos.ne']
        · push Not at hx_in
          have h1 : x ∉ tsupport g := fun h => by
            have hlt : ‖x‖ < R - 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsupp_sub h
            linarith
          have h2 : x - ((n : ℝ) + 1)⁻¹ • v ∉ tsupport g := fun h => by
            have hlt : ‖x - ((n : ℝ) + 1)⁻¹ • v‖ < R - 2 := by
              simpa [Metric.mem_ball, dist_zero_right] using hsupp_sub h
            have htri : ‖x‖ ≤ ‖x - ((n : ℝ) + 1)⁻¹ • v‖ + ‖((n : ℝ) + 1)⁻¹ • v‖ := by
              simpa [sub_add_cancel] using norm_add_le (x - ((n : ℝ) + 1)⁻¹ • v) (((n : ℝ) + 1)⁻¹ • v)
            rw [norm_smul, Real.norm_of_nonneg htn.le, hv_norm] at htri
            linarith
          rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
          simp only [sub_self, mul_zero, norm_zero]
          dsimp [B]; positivity
      · have hgt : R < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
        have h1 : x ∉ tsupport g := fun h => by
          have hlt : ‖x‖ < R - 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsupp_sub h
          linarith
        have h2 : x - ((n : ℝ) + 1)⁻¹ • v ∉ tsupport g := fun h => by
          have hlt : ‖x - ((n : ℝ) + 1)⁻¹ • v‖ < R - 2 := by
            simpa [Metric.mem_ball, dist_zero_right] using hsupp_sub h
          have htri : ‖x‖ ≤ ‖x - ((n : ℝ) + 1)⁻¹ • v‖ + ‖((n : ℝ) + 1)⁻¹ • v‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - ((n : ℝ) + 1)⁻¹ • v) (((n : ℝ) + 1)⁻¹ • v)
          rw [norm_smul, Real.norm_of_nonneg htn.le, hv_norm] at htri
          linarith
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
        simp only [sub_self, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by dsimp [B]; positivity) x
    · filter_upwards with x
      have hderiv : HasDerivAt (fun s : ℝ => g (x - s • v)) (-partialDerivScalar k g x) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => x - s • v) (-v) (0 : ℝ) := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_sub x
        have h2 := ((hg.1.differentiable (by simp) (x - (0 : ℝ) • v)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
        simpa only [Function.comp_def, partialDerivScalar, v, zero_smul, sub_zero, map_neg] using h2
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 ({0}ᶜ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Filter.Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))⟩
      have hlim := (hslope.comp hinv).const_mul (f x)
      simpa [Function.comp_def, smul_eq_mul, inv_inv] using hlim
  have heq_seq : (fun n : ℕ => ∫ x : Space3, (((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) * g x) =
      fun n : ℕ => ∫ x : Space3, f x * (((n : ℝ) + 1) * (g (x - ((n : ℝ) + 1)⁻¹ • v) - g x)) := by
    ext n
    simpa [inv_inv] using hshift ((n : ℝ) + 1)⁻¹ (by positivity)
  rw [← heq_seq] at hRHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Clairaut symmetry of second partial derivatives for `C^∞` scalar functions on `ℝ³`. -/
private lemma partialDerivScalar_comm {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) (x : Space3) :
    partialDerivScalar i (partialDerivScalar j φ) x = partialDerivScalar j (partialDerivScalar i φ) x := by
  have hsym := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have h1 : ∀ a b : Fin 3,
      partialDerivScalar a (partialDerivScalar b φ) x =
        fderiv ℝ (fderiv ℝ φ) x (basis3 a) (basis3 b) := by
    intro a b
    unfold partialDerivScalar
    have hfd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (basis3 b)).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (basis3 b)) ∘ fderiv ℝ φ) x) (basis3 a) = _
    rw [hcomp]
    rfl
  rw [h1 i j, h1 j i, hsym.eq]

/-- Every smooth curl `curlVec A` is weakly divergence-free against all `φ ∈ C_c^∞(ℝ³)`. -/
private lemma integral_inner_curlVec_gradScalar_eq_zero {A : Space3 → Space3}
    (hA : ContDiff ℝ ∞ A) {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    ∫ x : Space3, inner ℝ (curlVec A x) (gradScalar φ x) = 0 := by
  have hAi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => A y i) :=
    fun i => (proj_contDiff i).comp hA
  have hφ_part : ∀ i : Fin 3, IsSmoothCompactScalar (partialDerivScalar i φ) := by
    intro i
    refine ⟨partialDerivScalar_contDiff hφ.1 i, HasCompactSupport.of_support_subset_isCompact hφ.2.isCompact ?_⟩
    intro x hx
    by_contra hnot
    have heq : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ φ x = 0 := by rw [heq.fderiv_eq]; exact fderiv_const_apply 0
    exact hx (by simp [partialDerivScalar, hfd])
  have hinner : ∀ x : Space3,
      inner ℝ (curlVec A x) (gradScalar φ x) =
        (partialDerivScalar 1 (fun y => A y 2) x * partialDerivScalar 0 φ x
          - partialDerivScalar 2 (fun y => A y 1) x * partialDerivScalar 0 φ x) +
        (partialDerivScalar 2 (fun y => A y 0) x * partialDerivScalar 1 φ x
          - partialDerivScalar 0 (fun y => A y 2) x * partialDerivScalar 1 φ x) +
        (partialDerivScalar 0 (fun y => A y 1) x * partialDerivScalar 2 φ x
          - partialDerivScalar 1 (fun y => A y 0) x * partialDerivScalar 2 φ x) := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    have hg0 : gradScalar φ x 0 = partialDerivScalar 0 φ x := rfl
    have hg1 : gradScalar φ x 1 = partialDerivScalar 1 φ x := rfl
    have hg2 : gradScalar φ x 2 = partialDerivScalar 2 φ x := rfl
    have hc0 : curlVec A x 0 = partialDerivScalar 1 (fun y => A y 2) x - partialDerivScalar 2 (fun y => A y 1) x := rfl
    have hc1 : curlVec A x 1 = partialDerivScalar 2 (fun y => A y 0) x - partialDerivScalar 0 (fun y => A y 2) x := rfl
    have hc2 : curlVec A x 2 = partialDerivScalar 0 (fun y => A y 1) x - partialDerivScalar 1 (fun y => A y 0) x := rfl
    change star (gradScalar φ x 0) * curlVec A x 0 + star (gradScalar φ x 1) * curlVec A x 1 +
      star (gradScalar φ x 2) * curlVec A x 2 = _
    simp only [star_trivial, hg0, hg1, hg2, hc0, hc1, hc2]
    ring
  simp_rw [hinner]
  have hint : ∀ (a b c : Fin 3),
      Integrable (fun x => partialDerivScalar a (fun y => A y b) x * partialDerivScalar c φ x) :=
    fun a b c => ((partialDerivScalar_contDiff (hAi b) a).continuous.mul
      (hφ_part c).1.continuous).integrable_of_hasCompactSupport (hφ_part c).2.mul_left
  let f1 : Space3 → ℝ := fun x =>
    partialDerivScalar 1 (fun y => A y 2) x * partialDerivScalar 0 φ x -
    partialDerivScalar 2 (fun y => A y 1) x * partialDerivScalar 0 φ x
  let f2 : Space3 → ℝ := fun x =>
    partialDerivScalar 2 (fun y => A y 0) x * partialDerivScalar 1 φ x -
    partialDerivScalar 0 (fun y => A y 2) x * partialDerivScalar 1 φ x
  let f3 : Space3 → ℝ := fun x =>
    partialDerivScalar 0 (fun y => A y 1) x * partialDerivScalar 2 φ x -
    partialDerivScalar 1 (fun y => A y 0) x * partialDerivScalar 2 φ x
  have h12 : Integrable f1 := (hint 1 2 0).sub (hint 2 1 0)
  have h34 : Integrable f2 := (hint 2 0 1).sub (hint 0 2 1)
  have h56 : Integrable f3 := (hint 0 1 2).sub (hint 1 0 2)
  change ∫ x : Space3, (f1 + f2) x + f3 x = 0
  rw [integral_add (h12.add h34) h56]
  change (∫ x : Space3, f1 x + f2 x) + (∫ x : Space3, f3 x) = 0
  rw [integral_add h12 h34]
  dsimp only [f1, f2, f3]
  rw [integral_sub (hint 1 2 0) (hint 2 1 0),
      integral_sub (hint 2 0 1) (hint 0 2 1),
      integral_sub (hint 0 1 2) (hint 1 0 2),
      integral_partialDerivScalar_mul_eq_neg (hAi 2) (hφ_part 0) 1,
      integral_partialDerivScalar_mul_eq_neg (hAi 1) (hφ_part 0) 2,
      integral_partialDerivScalar_mul_eq_neg (hAi 0) (hφ_part 1) 2,
      integral_partialDerivScalar_mul_eq_neg (hAi 2) (hφ_part 1) 0,
      integral_partialDerivScalar_mul_eq_neg (hAi 1) (hφ_part 2) 0,
      integral_partialDerivScalar_mul_eq_neg (hAi 0) (hφ_part 2) 1]
  have hc01 : (fun x => A x 2 * partialDerivScalar 1 (partialDerivScalar 0 φ) x) =
      (fun x => A x 2 * partialDerivScalar 0 (partialDerivScalar 1 φ) x) := by
    ext x; rw [partialDerivScalar_comm hφ.1 1 0 x]
  have hc02 : (fun x => A x 1 * partialDerivScalar 2 (partialDerivScalar 0 φ) x) =
      (fun x => A x 1 * partialDerivScalar 0 (partialDerivScalar 2 φ) x) := by
    ext x; rw [partialDerivScalar_comm hφ.1 2 0 x]
  have hc12 : (fun x => A x 0 * partialDerivScalar 2 (partialDerivScalar 1 φ) x) =
      (fun x => A x 0 * partialDerivScalar 1 (partialDerivScalar 2 φ) x) := by
    ext x; rw [partialDerivScalar_comm hφ.1 2 1 x]
  rw [hc01, hc02, hc12]
  ring

/-- The cut-off vector potential `A_ρ(x) = θ_ρ(x) (U_0(x) × x)` is `C^∞` on all of `ℝ³`. -/
private lemma cutoffPotential_contDiff (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < ρ / 2
  · have hopen : IsOpen (Metric.ball (0 : Space3) (ρ / 2)) := Metric.isOpen_ball
    have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 x] (fun _ => (0 : Space3)) := by
      filter_upwards [hopen.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)] with y hy
      have hy_le : ‖ρ⁻¹ • y‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
        have hlt : ‖y‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        rw [inv_mul_le_iff₀ hρ]; linarith
      simp [SmoothRadialCutoff.dilate, θ.zero_inner _ hy_le]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx; exact hx (by positivity)
    have hθ : ContDiffAt ℝ ∞ (θ.dilate ρ) x :=
      (θ.smooth.comp ((ρ⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff)).contDiffAt
    have hcr : ContDiffOn ℝ ∞ (fun y => cross3 (c.U0 y) y) ({(0 : Space3)}ᶜ) :=
      cross3_contDiffOn c.U0_smooth_off_zero contDiffOn_id
    exact hθ.smul (hcr.contDiffAt (isOpen_compl_singleton.mem_nhds hx0))

/-- `W_ρ` vanishes on `B_{ρ/2}` and equals `U_0` outside `closedBall 0 ρ`. -/
lemma cutoffTail_eq_zero_inner (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Space3} (hx : ‖x‖ < ρ / 2) :
    cutoffTail c.U0 (θ.dilate ρ) x = 0 := by
  have hopen : IsOpen (Metric.ball (0 : Space3) (ρ / 2)) := Metric.isOpen_ball
  have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 x] (fun _ => (0 : Space3)) := by
    filter_upwards [hopen.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)] with y hy
    have hy_le : ‖ρ⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      have hlt : ‖y‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      rw [inv_mul_le_iff₀ hρ]; linarith
    simp [SmoothRadialCutoff.dilate, θ.zero_inner _ hy_le]
  have hpart : ∀ (k j : Fin 3),
      partialDerivScalar k (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) x = 0 := by
    intro k j
    have heqj : (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [heq] with y hy
      have h := congrArg (fun v : Space3 => v j) hy
      simpa [PiLp.smul_apply, smul_eq_mul] using h
    unfold partialDerivScalar
    rw [heqj.fderiv_eq, fderiv_const_apply]
    simp
  ext i
  fin_cases i <;> simp [cutoffTail, curlVec, hpart]

lemma cutoffTail_eq_U0_outer (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Space3} (hx : ρ < ‖x‖) :
    cutoffTail c.U0 (θ.dilate ρ) x = c.U0 x := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
  have hopen : IsOpen {y : Space3 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 x]
      (fun y => cross3 (c.U0 y) y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy_ge : 1 ≤ ‖ρ⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), le_inv_mul_iff₀ hρ]
      linarith
    simp [SmoothRadialCutoff.dilate, θ.one_outer _ hy_ge]
  have hpart : ∀ (k j : Fin 3),
      partialDerivScalar k (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) x =
        partialDerivScalar k (fun y => cross3 (c.U0 y) y j) x := by
    intro k j
    have heqj : (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) =ᶠ[𝓝 x]
        (fun y => cross3 (c.U0 y) y j) := by
      filter_upwards [heq] with y hy
      have h := congrArg (fun v : Space3 => v j) hy
      simpa [PiLp.smul_apply, smul_eq_mul] using h
    unfold partialDerivScalar
    rw [heqj.fderiv_eq]
  have hcurl_eq : cutoffTail c.U0 (θ.dilate ρ) x = curlVec (fun y => cross3 (c.U0 y) y) x := by
    ext i; fin_cases i <;> simp [cutoffTail, curlVec, hpart]
  rw [hcurl_eq]
  exact sec2_curl_cross_eq_self_proof c.U0 c.U0_smooth_off_zero c.U0_div_free_off_zero
    c.U0_homog_neg_one x hx0

/-- Scaling identity: `W_ρ(x) = ρ⁻¹ • W_1(ρ⁻¹ • x)`. -/
private lemma cutoffTail_dilate_eq (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) (x : Space3) :
    cutoffTail c.U0 (θ.dilate ρ) x = ρ⁻¹ • cutoffTail c.U0 (θ.dilate 1) (ρ⁻¹ • x) := by
  have hA_eq : ∀ y : Space3,
      θ.dilate ρ y • cross3 (c.U0 y) y =
        θ.dilate 1 (ρ⁻¹ • y) • cross3 (c.U0 (ρ⁻¹ • y)) (ρ⁻¹ • y) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      have h0 : θ.theta 0 = 0 := θ.zero_inner 0 (by simp)
      simp [SmoothRadialCutoff.dilate, h0]
    · have hhom := c.U0_homog_neg_one ρ⁻¹ (inv_pos.mpr hρ) y hy
      rw [hhom, inv_inv]
      have hcr : cross3 (ρ • c.U0 y) (ρ⁻¹ • y) = cross3 (c.U0 y) y := by
        ext i; fin_cases i <;>
          (simp [cross3, PiLp.smul_apply, smul_eq_mul]; field_simp [hρ.ne'])
      rw [hcr]
      simp [SmoothRadialCutoff.dilate]
  have hA1 : ContDiff ℝ ∞ (fun z : Space3 => θ.dilate 1 z • cross3 (c.U0 z) z) :=
    cutoffPotential_contDiff c θ zero_lt_one
  have hpart : ∀ (k j : Fin 3),
      partialDerivScalar k (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) x =
        ρ⁻¹ * partialDerivScalar k (fun z => θ.dilate 1 z * cross3 (c.U0 z) z j) (ρ⁻¹ • x) := by
    intro k j
    have hfun : (fun y => θ.dilate ρ y * cross3 (c.U0 y) y j) =
        (fun z => θ.dilate 1 z * cross3 (c.U0 z) z j) ∘ (fun y => ρ⁻¹ • y) := by
      ext y
      have h := congrArg (fun v : Space3 => v j) (hA_eq y)
      simpa [PiLp.smul_apply, smul_eq_mul] using h
    rw [hfun]
    unfold partialDerivScalar
    have hd1 : DifferentiableAt ℝ (fun z => θ.dilate 1 z * cross3 (c.U0 z) z j) (ρ⁻¹ • x) := by
      have hc : ContDiff ℝ ∞ (fun z => (θ.dilate 1 z • cross3 (c.U0 z) z) j) :=
        (proj_contDiff j).comp hA1
      exact hc.differentiable (by simp) _
    have hd2 : HasFDerivAt (fun y : Space3 => ρ⁻¹ • y)
        (ρ⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
      (ρ⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
    have hcomp := (hd1.hasFDerivAt.comp x hd2).fderiv
    rw [hcomp]
    simp [smul_eq_mul]
  ext i
  fin_cases i <;> (simp [cutoffTail, curlVec, hpart]; ring)

/-- Derivative homogeneity of `U_0`: `‖∂_k U_0(x)‖ ≤ C_grad * ‖x‖⁻²` for all `x ≠ 0`. -/
private lemma U0_grad_bound (c : CIJPProfileData) :
    ∃ C_grad : ℝ, 0 < C_grad ∧ ∀ (k i : Fin 3) (x : Space3), x ≠ 0 →
      |partialDerivScalar k (fun y => c.U0 y i) x| ≤ C_grad * (‖x‖ ^ 2)⁻¹ := by
  have hcont_fd : ContinuousOn (fderiv ℝ c.U0) (Metric.sphere (0 : Space3) 1) := by
    have hsub : Metric.sphere (0 : Space3) 1 ⊆ ({(0 : Space3)}ᶜ : Set Space3) := by
      intro x hx h0; rw [h0, Metric.mem_sphere, dist_self] at hx; norm_num at hx
    have hcont_compl : ContinuousOn (fderiv ℝ c.U0) ({(0 : Space3)}ᶜ) := by
      intro x hx
      exact ((c.U0_smooth_off_zero.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).fderiv_right
        (m := ∞) (by simp)).continuousAt.continuousWithinAt
    exact hcont_compl.mono hsub
  have hcomp : IsCompact (Metric.sphere (0 : Space3) 1) := isCompact_sphere 0 1
  rcases hcomp.exists_bound_of_continuousOn hcont_fd with ⟨M, hM⟩
  refine ⟨max M 0 + 1, by positivity, fun k i x hx => ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
  have hu_mem : u ∈ Metric.sphere (0 : Space3) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hfd_scale : fderiv ℝ c.U0 x = (‖x‖ ^ 2)⁻¹ • fderiv ℝ c.U0 u := by
    have heq : c.U0 =ᶠ[𝓝 x] fun y => ‖x‖⁻¹ • c.U0 (‖x‖⁻¹ • y) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      have h1 := c.U0_homog_neg_one ‖x‖⁻¹ (inv_pos.mpr hnx) y hy
      rw [h1, inv_inv, smul_smul, inv_mul_cancel₀ hnx.ne', one_smul]
    rw [heq.fderiv_eq]
    have hd_U0 : DifferentiableAt ℝ c.U0 u :=
      (c.U0_smooth_off_zero.contDiffAt (isOpen_compl_singleton.mem_nhds hu0)).differentiableAt (by simp)
    have hlin : HasFDerivAt (fun y : Space3 => ‖x‖⁻¹ • y)
        (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
    have hcomp := ((hd_U0.hasFDerivAt.comp x hlin).const_smul ‖x‖⁻¹).fderiv
    change fderiv ℝ (‖x‖⁻¹ • (c.U0 ∘ fun y : Space3 => ‖x‖⁻¹ • y)) x = _
    rw [hcomp]
    apply ContinuousLinearMap.ext
    intro v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
    congr 1
    rw [← inv_pow]; ring
  have hcoord : partialDerivScalar k (fun y => c.U0 y i) x = (fderiv ℝ c.U0 x (basis3 k)) i := by
    unfold partialDerivScalar
    have hd : DifferentiableAt ℝ c.U0 x :=
      (c.U0_smooth_off_zero.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
    have hcomp := ((EuclideanSpace.proj i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    change (fderiv ℝ ((EuclideanSpace.proj i) ∘ c.U0) x) (basis3 k) = _
    rw [hcomp]; rfl
  rw [hcoord, hfd_scale]
  have hbi : ‖basis3 k‖ = 1 := by
    dsimp [basis3]
    rw [PiLp.norm_eq_of_L2]
    simp [EuclideanSpace.single]
  calc |(((‖x‖ ^ 2)⁻¹ • fderiv ℝ c.U0 u) (basis3 k)) i|
      ≤ ‖((‖x‖ ^ 2)⁻¹ • fderiv ℝ c.U0 u) (basis3 k)‖ := by
        have h := PiLp.norm_apply_le (((‖x‖ ^ 2)⁻¹ • fderiv ℝ c.U0 u) (basis3 k)) i
        rwa [Real.norm_eq_abs] at h
    _ = (‖x‖ ^ 2)⁻¹ * ‖fderiv ℝ c.U0 u (basis3 k)‖ := by
        rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (‖x‖ ^ 2)⁻¹ * (‖fderiv ℝ c.U0 u‖ * ‖basis3 k‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖x‖ ^ 2)⁻¹ * ((max M 0 + 1) * 1) := by
        rw [hbi]
        have hle : ‖fderiv ℝ c.U0 u‖ ≤ M := hM u hu_mem
        gcongr; linarith [le_max_left M 0]
    _ = (max M 0 + 1) * (‖x‖ ^ 2)⁻¹ := by ring

private lemma ae_ne_zero_space3 : ∀ᵐ x : Space3, x ≠ 0 := by
  rw [ae_iff]
  have h : {x : Space3 | ¬x ≠ 0} = {(0 : Space3)} := by ext x; simp
  rw [h]
  exact measure_singleton 0

private lemma scale_memLp2 {f : Space3 → Space3} {a : ℝ} (ha : 0 < a) (hf : MemLp f 2 volume) :
    MemLp (fun x : Space3 => f (a • x)) 2 volume := by
  have hqmp : QuasiMeasurePreserving (fun x : Space3 => a • x) volume volume :=
    ⟨(continuous_const_smul a).measurable, by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [Measure.map_apply (continuous_const_smul a).measurable hs]
      have hpre : (fun x : Space3 => a • x) ⁻¹' s = (a⁻¹) • s := by
        ext x; simp only [Set.mem_preimage, Set.mem_smul_set]
        constructor
        · intro hx; exact ⟨a • x, hx, by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]⟩
        · rintro ⟨y, hy, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      rw [hpre, Measure.addHaar_smul, h0, mul_zero]⟩
  have hmeas : AEStronglyMeasurable (fun x : Space3 => f (a • x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hf_int : Integrable (fun y : Space3 => ‖f y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr (hf_int.comp_smul ha.ne')

private lemma localizedField_memLp (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {r : ℝ} (hr : 0 < r) :
    MemLp (localizedField c.U0 (θ.dilate r)) 2 (volume : Measure Space3) := by
  rcases c.U0_bound with ⟨C0, _, hU0_bd⟩
  have hW_smooth : ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate r)) :=
    curlVec_contDiff (cutoffPotential_contDiff c θ hr)
  have hU0_meas : AEStronglyMeasurable c.U0 (volume : Measure Space3) := by
    have h1 : AEStronglyMeasurable c.U0 ((volume : Measure Space3).restrict ({(0 : Space3)}ᶜ)) :=
      c.U0_smooth_off_zero.continuousOn.aestronglyMeasurable isOpen_compl_singleton.measurableSet
    have hae : ({(0 : Space3)}ᶜ : Set Space3) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ] at h1
    exact h1
  have hmeas : AEStronglyMeasurable (localizedField c.U0 (θ.dilate r)) volume :=
    hU0_meas.sub hW_smooth.continuous.aestronglyMeasurable
  rcases (isCompact_closedBall (0 : Space3) (2 * r)).exists_bound_of_continuousOn
    hW_smooth.continuous.continuousOn with ⟨MW, hMW⟩
  have hdom_ball : IntegrableOn (fun x : Space3 => 2 * (C0 ^ 2 * (‖x‖ ^ 2)⁻¹) + 2 * (max MW 0) ^ 2)
      (Metric.ball (0 : Space3) (2 * r)) :=
    ((integrableOn_inv_norm_sq_ball (by positivity : 0 < 2 * r)).const_mul _ |>.const_mul 2).add
      (integrableOn_const (hs := measure_ball_lt_top.ne))
  have hsq_int : Integrable (fun x : Space3 => ‖localizedField c.U0 (θ.dilate r) x‖ ^ 2) := by
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) (2 * r) ∪ (Metric.ball (0 : Space3) (2 * r))ᶜ := by
      ext x; simp
    rw [hunion, integrableOn_union]
    constructor
    · refine hdom_ball.mono' (hmeas.norm.pow 2).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_ne_zero_space3] with x hx hx0
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hU0x : ‖c.U0 x‖ ≤ C0 * ‖x‖⁻¹ := hU0_bd x hx0
      have hWx : ‖cutoffTail c.U0 (θ.dilate r) x‖ ≤ max MW 0 :=
        le_trans (hMW x (Metric.ball_subset_closedBall hx)) (le_max_left _ _)
      have htri : ‖localizedField c.U0 (θ.dilate r) x‖ ≤ C0 * ‖x‖⁻¹ + max MW 0 := by
        calc ‖c.U0 x - cutoffTail c.U0 (θ.dilate r) x‖
            ≤ ‖c.U0 x‖ + ‖cutoffTail c.U0 (θ.dilate r) x‖ := norm_sub_le _ _
          _ ≤ C0 * ‖x‖⁻¹ + max MW 0 := add_le_add hU0x hWx
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hquad : (C0 * ‖x‖⁻¹ + max MW 0) ^ 2 ≤ 2 * (C0 ^ 2 * (‖x‖ ^ 2)⁻¹) + 2 * (max MW 0) ^ 2 := by
        have h1 : (C0 * ‖x‖⁻¹) ^ 2 = C0 ^ 2 * (‖x‖ ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
        nlinarith [sq_nonneg (C0 * ‖x‖⁻¹ - max MW 0)]
      exact le_trans hsq hquad
    · refine (integrableOn_zero : IntegrableOn (fun _ : Space3 => (0 : ℝ))
        (Metric.ball (0 : Space3) (2 * r))ᶜ).congr_fun ?_ measurableSet_ball.compl
      intro x hx
      have hgt : r < ‖x‖ := by
        have hge : 2 * r ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
        linarith
      simp [localizedField, cutoffTail_eq_U0_outer c θ hr hgt]
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int

private lemma localizedField_weakDivFree (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsWeaklyDivFree ((localizedField_memLp c θ hρ).toLp (localizedField c.U0 (θ.dilate ρ))) := by
  rcases c.U0_bound with ⟨C0, hC0, hU0_bd⟩
  have hψ_ae := (localizedField_memLp c θ hρ).coeFn_toLp
  intro φ hφ
  have hW_smooth : ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate ρ)) :=
    curlVec_contDiff (cutoffPotential_contDiff c θ hρ)
  have hgrad_supp := hasCompactSupport_gradScalar hφ
  have hgrad_cont := continuous_gradScalar_of_smooth hφ.1
  rcases hgrad_supp.isCompact.isBounded.subset_ball (0 : Space3) with ⟨R, hR⟩
  have hR_pos : 0 < max R 1 := by positivity
  have hR_sub : tsupport (gradScalar φ) ⊆ Metric.ball (0 : Space3) (max R 1) :=
    Set.Subset.trans hR (Metric.ball_subset_ball (le_max_left R 1))
  have hint_U0 : Integrable (fun x : Space3 => inner ℝ (c.U0 x) (gradScalar φ x)) := by
    rcases hgrad_supp.isCompact.exists_bound_of_continuousOn hgrad_cont.continuousOn with ⟨MG, hMG⟩
    have hmeas_U0 : AEStronglyMeasurable (fun x => inner ℝ (c.U0 x) (gradScalar φ x)) volume := by
      have hcont : ContinuousOn (fun x => inner ℝ (c.U0 x) (gradScalar φ x)) ({(0 : Space3)}ᶜ) :=
        c.U0_smooth_off_zero.continuousOn.inner hgrad_cont.continuousOn
      have h1 : AEStronglyMeasurable (fun x => inner ℝ (c.U0 x) (gradScalar φ x))
          ((volume : Measure Space3).restrict ({(0 : Space3)}ᶜ)) :=
        hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet
      have hae : ({(0 : Space3)}ᶜ : Set Space3) =ᵐ[volume] Set.univ := by
        rw [ae_eq_univ, compl_compl]; exact measure_singleton 0
      rw [Measure.restrict_congr_set hae, Measure.restrict_univ] at h1
      exact h1
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) (max R 1) ∪ (Metric.ball (0 : Space3) (max R 1))ᶜ := by
      ext x; simp
    rw [hunion, integrableOn_union]
    constructor
    · have hdom : IntegrableOn (fun x : Space3 => C0 * max MG 0 * ((‖x‖ ^ 2)⁻¹ + 1))
          (Metric.ball (0 : Space3) (max R 1)) :=
        ((integrableOn_inv_norm_sq_ball hR_pos).add
          (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul _
      refine hdom.mono' hmeas_U0.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_ne_zero_space3] with x _ hx0
      have hgx : ‖gradScalar φ x‖ ≤ max MG 0 := by
        by_cases hmem : x ∈ tsupport (gradScalar φ)
        · exact le_trans (hMG x hmem) (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hmem, norm_zero]; exact le_max_right _ _
      have hinv_le : ‖x‖⁻¹ ≤ (‖x‖ ^ 2)⁻¹ + 1 := by
        have h1 : 0 ≤ (‖x‖⁻¹ - 1) ^ 2 := sq_nonneg _
        have h2 : (‖x‖⁻¹) ^ 2 = (‖x‖ ^ 2)⁻¹ := inv_pow ‖x‖ 2
        nlinarith
      calc ‖inner ℝ (c.U0 x) (gradScalar φ x)‖
          ≤ ‖c.U0 x‖ * ‖gradScalar φ x‖ := abs_real_inner_le_norm _ _
        _ ≤ (C0 * ‖x‖⁻¹) * max MG 0 := mul_le_mul (hU0_bd x hx0) hgx (norm_nonneg _) (by positivity)
        _ = C0 * max MG 0 * ‖x‖⁻¹ := by ring
        _ ≤ C0 * max MG 0 * ((‖x‖ ^ 2)⁻¹ + 1) := by gcongr
    · refine (integrableOn_zero : IntegrableOn (fun _ : Space3 => (0 : ℝ))
        (Metric.ball (0 : Space3) (max R 1))ᶜ).congr_fun ?_ measurableSet_ball.compl
      intro x hx
      have hnot : x ∉ tsupport (gradScalar φ) := fun h => hx (hR_sub h)
      change (0 : ℝ) = inner ℝ (c.U0 x) (gradScalar φ x)
      rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right]
  have hint_W : Integrable (fun x : Space3 => inner ℝ (cutoffTail c.U0 (θ.dilate ρ) x) (gradScalar φ x)) :=
    (hW_smooth.continuous.inner hgrad_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hgrad_supp.isCompact fun x hx => by
        by_contra hnot
        apply hx
        change inner ℝ (cutoffTail c.U0 (θ.dilate ρ) x) (gradScalar φ x) = 0
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right])
  have hae_in : (fun x : Space3 =>
      inner ℝ (((localizedField_memLp c θ hρ).toLp (localizedField c.U0 (θ.dilate ρ))) x)
        (gradScalar φ x)) =ᵐ[volume]
      fun x => inner ℝ (c.U0 x) (gradScalar φ x) -
        inner ℝ (cutoffTail c.U0 (θ.dilate ρ) x) (gradScalar φ x) := by
    filter_upwards [hψ_ae] with x hx
    rw [hx, localizedField, inner_sub_left]
  rw [integral_congr_ae hae_in, integral_sub hint_U0 hint_W, c.U0_weak_div_free φ hφ]
  have hcurl0 : ∫ x : Space3, inner ℝ (cutoffTail c.U0 (θ.dilate ρ) x) (gradScalar φ x) = 0 :=
    integral_inner_curlVec_gradScalar_eq_zero (cutoffPotential_contDiff c θ hρ) hφ
  rw [hcurl0, sub_self]

private lemma approxProfile_sub_psi_tendsto (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (ψ : EnergySpace)
    (hψ_ae : (ψ.1 : Space3 → Space3) =ᵐ[volume] localizedField c.U0 (θ.dilate ρ))
    (b : ℝ) (hb : |b| ≤ 1) :
    (∀ t : ℝ, 0 < t →
      MemLp (fun x : Space3 => approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x)
        2 (volume : Measure Space3)) ∧
    Filter.Tendsto
      (fun t : ℝ => ∫ x : Space3, ‖approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdiff_ae : ∀ t : ℝ, 0 < t →
      (fun x : Space3 => approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x) =ᵐ[volume]
        fun x => (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x)) +
          XMode c b t x := by
    intro t ht
    filter_upwards [hψ_ae, ae_ne_zero_space3] with x hx hx0
    rw [hx]
    have hU0t : c.U0 x = (Real.sqrt t)⁻¹ • c.U0 ((Real.sqrt t)⁻¹ • x) := by
      have h := c.U0_homog_neg_one (Real.sqrt t)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr ht)) x hx0
      rw [h, inv_inv, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_smul]
    simp only [approxProfile, localizedField, uStar]
    rw [hU0t, smul_sub]
    abel
  have hmem_t : ∀ t : ℝ, 0 < t →
      MemLp (fun x : Space3 => approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x)
        2 (volume : Measure Space3) := by
    intro t ht
    have h1 : MemLp (fun x => (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x))) 2 volume :=
      (scale_memLp2 (inv_pos.mpr (Real.sqrt_pos.mpr ht)) c.diff_memLp2).const_smul (Real.sqrt t)⁻¹
    have h2 : MemLp (XMode c b t) 2 volume := by
      unfold XMode
      exact (scale_memLp2 (inv_pos.mpr (Real.sqrt_pos.mpr ht)) c.Phi_memLp2).const_smul
        (b * t ^ (c.lam - (1 : ℝ) / 2))
    exact (h1.add h2).ae_eq (hdiff_ae t ht).symm
  refine ⟨hmem_t, ?_⟩
  let D0 : ℝ := ∫ y : Space3, ‖c.U y - c.U0 y‖ ^ 2
  let P0 : ℝ := ∫ y : Space3, ‖c.Phi y‖ ^ 2
  have hbound : ∀ t : ℝ, 0 < t →
      ∫ x : Space3, ‖approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x‖ ^ 2 ≤
        2 * Real.sqrt t * D0 + 2 * (t ^ (2 * c.lam + (1 : ℝ) / 2)) * P0 := by
    intro t ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h1m : MemLp (fun x => (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x))) 2 volume :=
      (scale_memLp2 (inv_pos.mpr hst) c.diff_memLp2).const_smul (Real.sqrt t)⁻¹
    have h2m : MemLp (XMode c b t) 2 volume := by
      unfold XMode
      exact (scale_memLp2 (inv_pos.mpr hst) c.Phi_memLp2).const_smul (b * t ^ (c.lam - (1 : ℝ) / 2))
    have h1_int : Integrable (fun x : Space3 =>
        ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x))‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm h1m.aestronglyMeasurable).mp h1m
    have h2_int : Integrable (fun x : Space3 => ‖XMode c b t x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm h2m.aestronglyMeasurable).mp h2m
    have hLHS_int : Integrable (fun x : Space3 =>
        ‖approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (hmem_t t ht).aestronglyMeasurable).mp (hmem_t t ht)
    have hle_ae : (fun x : Space3 =>
        ‖approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x‖ ^ 2) ≤ᵐ[volume]
        fun x => 2 * ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x))‖ ^ 2 +
          2 * ‖XMode c b t x‖ ^ 2 := by
      filter_upwards [hdiff_ae t ht] with x hx
      rw [hx]
      have htri := norm_add_le
        ((Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x)))
        (XMode c b t x)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x))‖ - ‖XMode c b t x‖)]
    have hI1 : ∫ x : Space3, ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x))‖ ^ 2 =
        Real.sqrt t * D0 := by
      have hfn : ∀ x : Space3,
          ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x))‖ ^ 2 =
            ((Real.sqrt t) ^ 2)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x)‖ ^ 2 := by
        intro x; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le), mul_pow, inv_pow]
      simp_rw [hfn, integral_const_mul,
        space3_smul_integral_eq (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖c.U y - c.U0 y‖ ^ 2),
        smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
      have hpow : ((Real.sqrt t) ^ 2)⁻¹ * (Real.sqrt t) ^ (3 : ℝ) = Real.sqrt t := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        field_simp [hst.ne']
      calc ((Real.sqrt t) ^ 2)⁻¹ * ((Real.sqrt t) ^ (3 : ℝ) * D0)
          = (((Real.sqrt t) ^ 2)⁻¹ * (Real.sqrt t) ^ (3 : ℝ)) * D0 := by ring
        _ = Real.sqrt t * D0 := by rw [hpow]
    have hI2 : ∫ x : Space3, ‖XMode c b t x‖ ^ 2 =
        b ^ 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 := by
      have hfn : ∀ x : Space3, ‖XMode c b t x‖ ^ 2 =
          (b ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2) * ‖c.Phi ((Real.sqrt t)⁻¹ • x)‖ ^ 2 := by
        intro x; unfold XMode
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
      simp_rw [hfn, integral_const_mul,
        space3_smul_integral_eq (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖c.Phi y‖ ^ 2),
        smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
      have hpow : (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * (Real.sqrt t) ^ (3 : ℝ) =
          t ^ (2 * c.lam + (1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le,
          ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        congr 1; norm_num; ring
      calc b ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * ((Real.sqrt t) ^ (3 : ℝ) * P0)
          = b ^ 2 * ((t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * (Real.sqrt t) ^ (3 : ℝ)) * P0 := by ring
        _ = b ^ 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 := by rw [hpow]
    have hb2 : b ^ 2 ≤ 1 := by have := abs_le.mp hb; nlinarith
    have hP0_nn : 0 ≤ P0 := integral_nonneg (fun _ => sq_nonneg _)
    calc ∫ x : Space3, ‖approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x‖ ^ 2
        ≤ ∫ x : Space3, (2 * ‖(Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • x) - c.U0 ((Real.sqrt t)⁻¹ • x))‖ ^ 2 +
            2 * ‖XMode c b t x‖ ^ 2) :=
          integral_mono_ae hLHS_int ((h1_int.const_mul 2).add (h2_int.const_mul 2)) hle_ae
      _ = 2 * (Real.sqrt t * D0) + 2 * (b ^ 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0) := by
          rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
            integral_const_mul, integral_const_mul, hI1, hI2]
      _ ≤ 2 * Real.sqrt t * D0 + 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 := by
          have htp : 0 ≤ t ^ (2 * c.lam + (1 : ℝ) / 2) := Real.rpow_nonneg ht.le _
          have htpP : 0 ≤ t ^ (2 * c.lam + (1 : ℝ) / 2) * P0 := mul_nonneg htp hP0_nn
          have hle2 : b ^ 2 * (t ^ (2 * c.lam + (1 : ℝ) / 2) * P0) ≤ 1 * (t ^ (2 * c.lam + (1 : ℝ) / 2) * P0) :=
            mul_le_mul_of_nonneg_right hb2 htpP
          linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun t : ℝ => 2 * Real.sqrt t * D0 + 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0)
    ?_ (Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))) ?_
  · have h1 : Filter.Tendsto (fun t : ℝ => 2 * Real.sqrt t * D0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsq : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (hsq.const_mul 2).mul_const D0
    have h2 : Filter.Tendsto (fun t : ℝ => 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hexp : 0 < 2 * c.lam + (1 : ℝ) / 2 := by linarith [c.lam_bounds.1]
      have hrp : Filter.Tendsto (fun t : ℝ => t ^ (2 * c.lam + (1 : ℝ) / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        convert ((Real.continuous_rpow_const hexp.le).tendsto 0).mono_left nhdsWithin_le_nhds
        exact (Real.zero_rpow hexp.ne').symm
      simpa using (hrp.const_mul 2).mul_const P0
    simpa using h1.add h2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound t ht

private lemma gradW_L2_bound (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B1 : ℝ, 0 < B1 ∧
      ∀ i k : Fin 3, Integrable (fun x : Space3 => (partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate ρ) y i) x) ^ 2) ∧
        ∫ x : Space3, (partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate ρ) y i) x) ^ 2 ≤ B1 := by
  rcases U0_grad_bound c with ⟨C_grad, hC_grad, hU0_grad⟩
  let W := cutoffTail c.U0 (θ.dilate ρ)
  have hW_smooth : ContDiff ℝ ∞ W := curlVec_contDiff (cutoffPotential_contDiff c θ hρ)
  have hpart_cont : ∀ i k : Fin 3, Continuous (fun x => partialDerivScalar k (fun y => W y i) x) :=
    fun i k => (partialDerivScalar_contDiff ((proj_contDiff i).comp hW_smooth) k).continuous
  have hbound_ball : ∀ i k : Fin 3, ∃ M : ℝ, ∀ x ∈ Metric.closedBall (0 : Space3) (2 * ρ),
      |partialDerivScalar k (fun y => W y i) x| ≤ M := fun i k =>
    (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn (hpart_cont i k).continuousOn
  choose MdW hMdW using hbound_ball
  let Mmax : ℝ := ∑ i : Fin 3, ∑ k : Fin 3, max (MdW i k) 0
  have hle_Mmax : ∀ i k : Fin 3, max (MdW i k) 0 ≤ Mmax := fun i k =>
    le_trans (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ k))
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  let B1 : ℝ := Mmax ^ 2 * (volume (Metric.ball (0 : Space3) (2 * ρ))).toReal +
    C_grad ^ 2 * (∫ x in (Metric.ball (0 : Space3) (2 * ρ))ᶜ, (‖x‖ ^ 4)⁻¹) + 1
  have hB1_pos : 0 < B1 := by
    have h1 : 0 ≤ ∫ x in (Metric.ball (0 : Space3) (2 * ρ))ᶜ, (‖x‖ ^ 4)⁻¹ :=
      integral_nonneg (fun _ => by positivity)
    dsimp [B1]; positivity
  refine ⟨B1, hB1_pos, fun i k => ?_⟩
  have hint_in : IntegrableOn (fun x => (partialDerivScalar k (fun y => W y i) x) ^ 2)
      (Metric.ball (0 : Space3) (2 * ρ)) := by
    refine (integrableOn_const (C := Mmax ^ 2) (hs := measure_ball_lt_top.ne)).mono'
      ((hpart_cont i k).pow 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |partialDerivScalar k (fun y => W y i) x| ≤ Mmax :=
      le_trans (le_trans (hMdW i k x (Metric.ball_subset_closedBall hx)) (le_max_left _ _))
        (hle_Mmax i k)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hint_out : IntegrableOn (fun x => (partialDerivScalar k (fun y => W y i) x) ^ 2)
      (Metric.ball (0 : Space3) (2 * ρ))ᶜ := by
    refine ((integrableOn_inv_norm_pow4_compl_ball (by positivity : 0 < 2 * ρ)).const_mul (C_grad ^ 2)).mono'
      ((hpart_cont i k).pow 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hge : 2 * ρ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hgt : ρ < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have hopen : IsOpen {y : Space3 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have heq : (fun y => W y i) =ᶠ[𝓝 x] (fun y => c.U0 y i) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact congrArg (fun v : Space3 => v i) (cutoffTail_eq_U0_outer c θ hρ hy)
    have hpd : partialDerivScalar k (fun y => W y i) x = partialDerivScalar k (fun y => c.U0 y i) x := by
      unfold partialDerivScalar; rw [heq.fderiv_eq]
    rw [hpd]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hU0_grad k i x hx0) 2
    rw [sq_abs, mul_pow, inv_pow, ← pow_mul] at h2
    exact h2
  have hint_all : Integrable (fun x => (partialDerivScalar k (fun y => W y i) x) ^ 2) := by
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) (2 * ρ) ∪ (Metric.ball (0 : Space3) (2 * ρ))ᶜ := by
      ext x; simp
    rw [hunion, integrableOn_union]; exact ⟨hint_in, hint_out⟩
  refine ⟨hint_all, ?_⟩
  rw [← integral_add_compl measurableSet_ball hint_all]
  have hle1 : ∫ x in Metric.ball (0 : Space3) (2 * ρ), (partialDerivScalar k (fun y => W y i) x) ^ 2 ≤
      Mmax ^ 2 * (volume (Metric.ball (0 : Space3) (2 * ρ))).toReal := by
    calc ∫ x in Metric.ball (0 : Space3) (2 * ρ), (partialDerivScalar k (fun y => W y i) x) ^ 2
        ≤ ∫ _ in Metric.ball (0 : Space3) (2 * ρ), Mmax ^ 2 := by
          refine setIntegral_mono_on hint_in (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball fun x hx => ?_
          have h1 : |partialDerivScalar k (fun y => W y i) x| ≤ Mmax :=
            le_trans (le_trans (hMdW i k x (Metric.ball_subset_closedBall hx)) (le_max_left _ _))
              (hle_Mmax i k)
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (volume (Metric.ball (0 : Space3) (2 * ρ))).toReal * Mmax ^ 2 := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
      _ = Mmax ^ 2 * (volume (Metric.ball (0 : Space3) (2 * ρ))).toReal := by ring
  have hle2 : ∫ x in (Metric.ball (0 : Space3) (2 * ρ))ᶜ, (partialDerivScalar k (fun y => W y i) x) ^ 2 ≤
      C_grad ^ 2 * (∫ x in (Metric.ball (0 : Space3) (2 * ρ))ᶜ, (‖x‖ ^ 4)⁻¹) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_out
      ((integrableOn_inv_norm_pow4_compl_ball (by positivity : 0 < 2 * ρ)).const_mul (C_grad ^ 2))
      measurableSet_ball.compl fun x hx => ?_
    have hge : 2 * ρ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hgt : ρ < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have hopen : IsOpen {y : Space3 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have heq : (fun y => W y i) =ᶠ[𝓝 x] (fun y => c.U0 y i) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact congrArg (fun v : Space3 => v i) (cutoffTail_eq_U0_outer c θ hρ hy)
    have hpd : partialDerivScalar k (fun y => W y i) x = partialDerivScalar k (fun y => c.U0 y i) x := by
      unfold partialDerivScalar; rw [heq.fderiv_eq]
    rw [hpd]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hU0_grad k i x hx0) 2
    rw [sq_abs, mul_pow, inv_pow, ← pow_mul] at h2
    exact h2
  dsimp [B1]; linarith

lemma defectTensor_uniform_L2_bound (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ b : ℝ, |b| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
        (∀ i k : Fin 3,
          MemLp (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x i k)
            2 (volume : Measure Space3)) ∧
        ∫ x : Space3, tensorNormSq (defectTensor c (θ.dilate ρ) b t x) ≤ C_D := by
  rcases c.U0_bound with ⟨C0, hC0, hU0_bd⟩
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  rcases gradW_L2_bound c θ hρ with ⟨B1, hB1, hgradW_bd⟩
  let W := cutoffTail c.U0 (θ.dilate ρ)
  have hW_smooth : ContDiff ℝ ∞ W := curlVec_contDiff (cutoffPotential_contDiff c θ hρ)
  rcases (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn
    hW_smooth.continuous.continuousOn with ⟨MW0, hMW0⟩
  let MW : ℝ := max (max MW0 0) (C0 * ρ⁻¹) + 1
  have hW_glob : ∀ x : Space3, ‖W x‖ ≤ MW := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * ρ
    · have h1 := hMW0 x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      dsimp [MW]; linarith [le_max_left MW0 0, le_max_left (max MW0 0) (C0 * ρ⁻¹)]
    · push Not at hx
      have hgt : ρ < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      rw [show W x = c.U0 x from cutoffTail_eq_U0_outer c θ hρ hgt]
      have h1 := hU0_bd x hx0
      have hinv : ‖x‖⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hgt.le
      have h2 : C0 * ‖x‖⁻¹ ≤ C0 * ρ⁻¹ := mul_le_mul_of_nonneg_left hinv hC0.le
      dsimp [MW]; linarith [le_max_right (max MW0 0) (C0 * ρ⁻¹)]
  let CW_inv : ℝ := max (2 * ρ * MW) C0
  have hCW_inv_pos : 0 < CW_inv := lt_of_lt_of_le hC0 (le_max_right _ _)
  have hW_inv : ∀ x : Space3, ρ / 2 ≤ ‖x‖ → ‖W x‖ ≤ CW_inv * ‖x‖⁻¹ := by
    intro x hx
    by_cases hle : ‖x‖ ≤ 2 * ρ
    · have hnx : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
      calc ‖W x‖ ≤ MW := hW_glob x
        _ = (MW * ‖x‖) * ‖x‖⁻¹ := by field_simp [hnx.ne']
        _ ≤ (2 * ρ * MW) * ‖x‖⁻¹ := by
            have hMW_pos : 0 ≤ MW := by dsimp [MW]; positivity
            have h1 : MW * ‖x‖ ≤ 2 * ρ * MW := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ CW_inv * ‖x‖⁻¹ := by gcongr; exact le_max_left _ _
    · push Not at hle
      have hgt : ρ < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      rw [show W x = c.U0 x from cutoffTail_eq_U0_outer c θ hρ hgt]
      exact le_trans (hU0_bd x hx0) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  let I4 : ℝ := ∫ x in (Metric.ball (0 : Space3) (ρ / 2))ᶜ, (‖x‖ ^ 4)⁻¹
  have hI4_int : IntegrableOn (fun x : Space3 => (‖x‖ ^ 4)⁻¹) (Metric.ball (0 : Space3) (ρ / 2))ᶜ :=
    integrableOn_inv_norm_pow4_compl_ball (by positivity)
  have hI4_nn : 0 ≤ I4 := integral_nonneg (fun _ => by positivity)
  let P2 : ℝ := ∫ y : Space3, ‖c.Phi y‖ ^ 2
  let P4 : ℝ := ∫ y : Space3, ‖c.Phi y‖ ^ 4
  have hP2_nn : 0 ≤ P2 := integral_nonneg (fun _ => sq_nonneg _)
  have hP4_nn : 0 ≤ P4 := integral_nonneg (fun _ => by positivity)
  have hPhi4_int : Integrable (fun y : Space3 => ‖c.Phi y‖ ^ 4) := by
    have h := c.Phi_memLp4.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using h
  have hPhi2_int : Integrable (fun y : Space3 => ‖c.Phi y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm c.Phi_memLp2.aestronglyMeasurable).mp c.Phi_memLp2
  let B_comp : ℝ := 5 * B1 + 5 * P4 + 10 * (2 * (CU * CW_inv) ^ 2 * I4 + 2 * MW ^ 2 * P2) +
    5 * (CW_inv ^ 4 * I4)
  refine ⟨9 * B_comp + 1, by positivity, fun b hb t ht ht1 => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hb2 : b ^ 2 ≤ 1 := by have := abs_le.mp hb; nlinarith
  have hb4 : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg b]
  have hX4_fn : (fun x : Space3 => ‖XMode c b t x‖ ^ 4) =
      fun x => (b ^ 4 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 4) * ‖c.Phi ((Real.sqrt t)⁻¹ • x)‖ ^ 4 := by
    ext x; unfold XMode
    rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_mul, mul_pow]
    have habs4 : |b| ^ 4 = b ^ 4 := by
      calc |b| ^ 4 = (|b| ^ 2) ^ 2 := by ring
        _ = (b ^ 2) ^ 2 := by rw [sq_abs]
        _ = b ^ 4 := by ring
    have htp : 0 ≤ t ^ (c.lam - (1 : ℝ) / 2) := Real.rpow_nonneg ht.le _
    rw [habs4, abs_of_nonneg htp]
  have hX4_int : Integrable (fun x : Space3 => ‖XMode c b t x‖ ^ 4) := by
    rw [hX4_fn]; exact (hPhi4_int.comp_smul (inv_pos.mpr hst).ne').const_mul _
  have hX4_bd : ∫ x : Space3, ‖XMode c b t x‖ ^ 4 ≤ P4 := by
    rw [hX4_fn, integral_const_mul,
      space3_smul_integral_eq (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖c.Phi y‖ ^ 4),
      smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
    have hpow : (t ^ (c.lam - (1 : ℝ) / 2)) ^ 4 * (Real.sqrt t) ^ (3 : ℝ) =
        t ^ (4 * c.lam - (1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul ht.le,
        ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; norm_num; ring
    have htp_le : t ^ (4 * c.lam - (1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one ht.le ht1 (by linarith [c.lam_bounds.1])
    calc b ^ 4 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 4 * ((Real.sqrt t) ^ (3 : ℝ) * P4)
        = b ^ 4 * t ^ (4 * c.lam - (1 : ℝ) / 2) * P4 := by rw [← hpow]; ring
      _ ≤ 1 * 1 * P4 := by
          have h1 : b ^ 4 * t ^ (4 * c.lam - (1 : ℝ) / 2) ≤ 1 * 1 :=
            mul_le_mul hb4 htp_le (Real.rpow_nonneg ht.le _) zero_le_one
          nlinarith
      _ = P4 := by ring
  have hX2_fn : (fun x : Space3 => ‖XMode c b t x‖ ^ 2) =
      fun x => (b ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2) * ‖c.Phi ((Real.sqrt t)⁻¹ • x)‖ ^ 2 := by
    ext x; unfold XMode
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
  have hX2_int : Integrable (fun x : Space3 => ‖XMode c b t x‖ ^ 2) := by
    rw [hX2_fn]; exact (hPhi2_int.comp_smul (inv_pos.mpr hst).ne').const_mul _
  have hX2_bd : ∫ x : Space3, ‖XMode c b t x‖ ^ 2 ≤ P2 := by
    rw [hX2_fn, integral_const_mul,
      space3_smul_integral_eq (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y => ‖c.Phi y‖ ^ 2),
      smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
    have hpow : (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * (Real.sqrt t) ^ (3 : ℝ) =
        t ^ (2 * c.lam + (1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le,
        ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; norm_num; ring
    have htp_le : t ^ (2 * c.lam + (1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one ht.le ht1 (by linarith [c.lam_bounds.1])
    calc b ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * ((Real.sqrt t) ^ (3 : ℝ) * P2)
        = b ^ 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) * P2 := by rw [← hpow]; ring
      _ ≤ 1 * 1 * P2 := by
          have h1 : b ^ 2 * t ^ (2 * c.lam + (1 : ℝ) / 2) ≤ 1 * 1 :=
            mul_le_mul hb2 htp_le (Real.rpow_nonneg ht.le _) zero_le_one
          nlinarith
      _ = P2 := by ring
  have huStar_inv : ∀ x : Space3, x ≠ 0 → ‖uStar c t x‖ ≤ CU * ‖x‖⁻¹ := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    unfold uStar
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
    have h1 := hU_bd ((Real.sqrt t)⁻¹ • x)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)] at h1
    have hden : (Real.sqrt t)⁻¹ * ‖x‖ ≤ 1 + (Real.sqrt t)⁻¹ * ‖x‖ := by linarith
    have hpos1 : 0 < (Real.sqrt t)⁻¹ * ‖x‖ := by positivity
    calc (Real.sqrt t)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • x)‖
        ≤ (Real.sqrt t)⁻¹ * (CU / (1 + (Real.sqrt t)⁻¹ * ‖x‖)) := by gcongr
      _ ≤ (Real.sqrt t)⁻¹ * (CU / ((Real.sqrt t)⁻¹ * ‖x‖)) := by gcongr
      _ = CU * ‖x‖⁻¹ := by field_simp [hst.ne', hnx.ne']
  have huW_int : Integrable (fun x : Space3 => ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) := by
    have hcont : Continuous (fun x : Space3 => ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) := by
      unfold uStar
      exact (((c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹)).const_smul
        (Real.sqrt t)⁻¹).norm.pow 2).mul (hW_smooth.continuous.norm.pow 2)
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) (ρ / 2) ∪ (Metric.ball (0 : Space3) (ρ / 2))ᶜ := by
      ext x; simp
    rw [hunion, integrableOn_union]
    constructor
    · refine (integrableOn_zero : IntegrableOn (fun _ : Space3 => (0 : ℝ))
        (Metric.ball (0 : Space3) (ρ / 2))).congr_fun ?_ measurableSet_ball
      intro x hx
      have hlt : ‖x‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [W, cutoffTail_eq_zero_inner c θ hρ hlt]
    · refine (hI4_int.const_mul ((CU * CW_inv) ^ 2)).mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hge : ρ / 2 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
      have hprod := mul_le_mul (huStar_inv x hx0) (hW_inv x hge) (norm_nonneg _) (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      calc ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2 = (‖uStar c t x‖ * ‖W x‖) ^ 2 := by ring
        _ ≤ (CU * ‖x‖⁻¹ * (CW_inv * ‖x‖⁻¹)) ^ 2 := hsq
        _ = (CU * CW_inv) ^ 2 * (‖x‖ ^ 4)⁻¹ := by
            rw [show CU * ‖x‖⁻¹ * (CW_inv * ‖x‖⁻¹) = (CU * CW_inv) * (‖x‖ ^ 2)⁻¹ by
              rw [← inv_pow]; ring]
            rw [mul_pow, inv_pow, ← pow_mul]
  have huW_bd : ∫ x : Space3, ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2 ≤ (CU * CW_inv) ^ 2 * I4 := by
    rw [← integral_add_compl measurableSet_ball huW_int]
    have h0 : ∫ x in Metric.ball (0 : Space3) (ρ / 2), ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hlt : ‖x‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [W, cutoffTail_eq_zero_inner c θ hρ hlt]
    rw [h0, zero_add]
    calc ∫ x in (Metric.ball (0 : Space3) (ρ / 2))ᶜ, ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2
        ≤ ∫ x in (Metric.ball (0 : Space3) (ρ / 2))ᶜ, (CU * CW_inv) ^ 2 * (‖x‖ ^ 4)⁻¹ := by
          refine setIntegral_mono_on huW_int.integrableOn (hI4_int.const_mul _) measurableSet_ball.compl fun x hx => ?_
          have hge : ρ / 2 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
          have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
          have hprod := mul_le_mul (huStar_inv x hx0) (hW_inv x hge) (norm_nonneg _) (by positivity)
          have hsq := pow_le_pow_left₀ (by positivity) hprod 2
          calc ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2 = (‖uStar c t x‖ * ‖W x‖) ^ 2 := by ring
            _ ≤ (CU * ‖x‖⁻¹ * (CW_inv * ‖x‖⁻¹)) ^ 2 := hsq
            _ = (CU * CW_inv) ^ 2 * (‖x‖ ^ 4)⁻¹ := by
                rw [show CU * ‖x‖⁻¹ * (CW_inv * ‖x‖⁻¹) = (CU * CW_inv) * (‖x‖ ^ 2)⁻¹ by
                  rw [← inv_pow]; ring]
                rw [mul_pow, inv_pow, ← pow_mul]
      _ = (CU * CW_inv) ^ 2 * I4 := integral_const_mul _ _
  have hW4_int : Integrable (fun x : Space3 => ‖W x‖ ^ 4) := by
    have hcont : Continuous (fun x : Space3 => ‖W x‖ ^ 4) := hW_smooth.continuous.norm.pow 4
    rw [← integrableOn_univ]
    have hunion : (Set.univ : Set Space3) = Metric.ball (0 : Space3) (ρ / 2) ∪ (Metric.ball (0 : Space3) (ρ / 2))ᶜ := by
      ext x; simp
    rw [hunion, integrableOn_union]
    constructor
    · refine (integrableOn_zero : IntegrableOn (fun _ : Space3 => (0 : ℝ))
        (Metric.ball (0 : Space3) (ρ / 2))).congr_fun ?_ measurableSet_ball
      intro x hx
      have hlt : ‖x‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [W, cutoffTail_eq_zero_inner c θ hρ hlt]
    · refine (hI4_int.const_mul (CW_inv ^ 4)).mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hge : ρ / 2 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
      simpa [mul_pow, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) (hW_inv x hge) 4
  have hW4_bd : ∫ x : Space3, ‖W x‖ ^ 4 ≤ CW_inv ^ 4 * I4 := by
    rw [← integral_add_compl measurableSet_ball hW4_int]
    have h0 : ∫ x in Metric.ball (0 : Space3) (ρ / 2), ‖W x‖ ^ 4 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hlt : ‖x‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [W, cutoffTail_eq_zero_inner c θ hρ hlt]
    rw [h0, zero_add]
    calc ∫ x in (Metric.ball (0 : Space3) (ρ / 2))ᶜ, ‖W x‖ ^ 4
        ≤ ∫ x in (Metric.ball (0 : Space3) (ρ / 2))ᶜ, CW_inv ^ 4 * (‖x‖ ^ 4)⁻¹ := by
          refine setIntegral_mono_on hW4_int.integrableOn (hI4_int.const_mul _) measurableSet_ball.compl fun x hx => ?_
          have hge : ρ / 2 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
          simpa [mul_pow, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) (hW_inv x hge) 4
      _ = CW_inv ^ 4 * I4 := integral_const_mul _ _
  have hcomp_bound : ∀ (i k : Fin 3),
      MemLp (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x i k) 2 volume ∧
      ∫ x : Space3, (defectTensor c (θ.dilate ρ) b t x i k) ^ 2 ≤ B_comp := by
    intro i k
    have hcont_D : Continuous (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x i k) := by
      unfold defectTensor outerProd uStar XMode
      have h1 := (partialDerivScalar_contDiff ((proj_contDiff i).comp hW_smooth) k).continuous
      have hU_c : Continuous (fun x : Space3 => (Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • x)) :=
        (c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹)).const_smul (Real.sqrt t)⁻¹
      have hX_c : Continuous (fun x : Space3 => (b * t ^ (c.lam - (1 : ℝ) / 2)) • c.Phi ((Real.sqrt t)⁻¹ • x)) :=
        (c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹)).const_smul
          (b * t ^ (c.lam - (1 : ℝ) / 2))
      have hc : ∀ (f : Space3 → Space3) (j : Fin 3), Continuous f → Continuous (fun x => f x j) :=
        fun f j hf => (EuclideanSpace.proj j).continuous.comp hf
      exact ((((h1.add ((hc _ i hX_c).mul (hc _ k hX_c))).sub
        ((hc _ i (hU_c.add hX_c)).mul (hc _ k hW_smooth.continuous))).sub
        ((hc _ i hW_smooth.continuous).mul (hc _ k (hU_c.add hX_c)))).add
        ((hc _ i hW_smooth.continuous).mul (hc _ k hW_smooth.continuous)))
    have hdom_int : Integrable (fun x : Space3 =>
        5 * (partialDerivScalar k (fun y => W y i) x) ^ 2 +
        5 * ‖XMode c b t x‖ ^ 4 +
        10 * (2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) + 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2)) +
        5 * ‖W x‖ ^ 4) :=
      ((((hgradW_bd i k).1.const_mul 5).add (hX4_int.const_mul 5)).add
        (((huW_int.const_mul 2).add ((hX2_int.const_mul (MW ^ 2)).const_mul 2)).const_mul 10)).add
        (hW4_int.const_mul 5)
    have hpt : ∀ x : Space3,
        (defectTensor c (θ.dilate ρ) b t x i k) ^ 2 ≤
          5 * (partialDerivScalar k (fun y => W y i) x) ^ 2 +
          5 * ‖XMode c b t x‖ ^ 4 +
          10 * (2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) + 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2)) +
          5 * ‖W x‖ ^ 4 := by
      intro x
      have h5 : ∀ a1 a2 a3 a4 a5 : ℝ,
          (a1 + a2 - a3 - a4 + a5) ^ 2 ≤ 5 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) := by
        intro a1 a2 a3 a4 a5
        nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 + a3), sq_nonneg (a1 + a4), sq_nonneg (a1 - a5),
          sq_nonneg (a2 + a3), sq_nonneg (a2 + a4), sq_nonneg (a2 - a5),
          sq_nonneg (a3 - a4), sq_nonneg (a3 + a5), sq_nonneg (a4 + a5)]
      have houter : ∀ (v w : Space3) (p q : Fin 3), (outerProd v w p q) ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
        intro v w p q; unfold outerProd; rw [mul_pow]
        have h1 : (v p) ^ 2 ≤ ‖v‖ ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v p) 2
        have h2 : (w q) ^ 2 ≤ ‖w‖ ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le w q) 2
        exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      have hUX : ‖uStar c t x + XMode c b t x‖ ^ 2 * ‖W x‖ ^ 2 ≤
          2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) + 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2) := by
        have hsq1 : ‖uStar c t x + XMode c b t x‖ ^ 2 ≤ 2 * ‖uStar c t x‖ ^ 2 + 2 * ‖XMode c b t x‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (uStar c t x) (XMode c b t x)) 2
          nlinarith [sq_nonneg (‖uStar c t x‖ - ‖XMode c b t x‖)]
        have hWle : ‖W x‖ ^ 2 ≤ MW ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hW_glob x) 2
        have h1 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg ‖W x‖)
        have h2 : 2 * ‖XMode c b t x‖ ^ 2 * ‖W x‖ ^ 2 ≤ 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2) := by
          nlinarith [sq_nonneg ‖XMode c b t x‖]
        nlinarith
      have hXX : (outerProd (XMode c b t x) (XMode c b t x) i k) ^ 2 ≤ ‖XMode c b t x‖ ^ 4 := by
        calc (outerProd (XMode c b t x) (XMode c b t x) i k) ^ 2
            ≤ ‖XMode c b t x‖ ^ 2 * ‖XMode c b t x‖ ^ 2 := houter _ _ i k
          _ = ‖XMode c b t x‖ ^ 4 := by ring
      have hWW : (outerProd (W x) (W x) i k) ^ 2 ≤ ‖W x‖ ^ 4 := by
        calc (outerProd (W x) (W x) i k) ^ 2
            ≤ ‖W x‖ ^ 2 * ‖W x‖ ^ 2 := houter _ _ i k
          _ = ‖W x‖ ^ 4 := by ring
      have hUW1 : (outerProd (uStar c t x + XMode c b t x) (W x) i k) ^ 2 ≤
          2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) + 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2) :=
        le_trans (houter _ _ i k) hUX
      have hUW2 : (outerProd (W x) (uStar c t x + XMode c b t x) i k) ^ 2 ≤
          2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) + 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2) := by
        calc (outerProd (W x) (uStar c t x + XMode c b t x) i k) ^ 2
            ≤ ‖W x‖ ^ 2 * ‖uStar c t x + XMode c b t x‖ ^ 2 := houter _ _ i k
          _ = ‖uStar c t x + XMode c b t x‖ ^ 2 * ‖W x‖ ^ 2 := by ring
          _ ≤ 2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) + 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2) := hUX
      have hdef := h5
        (partialDerivScalar k (fun y => W y i) x)
        (outerProd (XMode c b t x) (XMode c b t x) i k)
        (outerProd (uStar c t x + XMode c b t x) (W x) i k)
        (outerProd (W x) (uStar c t x + XMode c b t x) i k)
        (outerProd (W x) (W x) i k)
      change (_ + _ - _ - _ + _) ^ 2 ≤ _
      linarith
    have hsq_int : Integrable (fun x : Space3 => (defectTensor c (θ.dilate ρ) b t x i k) ^ 2) := by
      refine hdom_int.mono' (hcont_D.pow 2).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt x
    refine ⟨(memLp_two_iff_integrable_sq hcont_D.aestronglyMeasurable).mpr hsq_int, ?_⟩
    calc ∫ x : Space3, (defectTensor c (θ.dilate ρ) b t x i k) ^ 2
        ≤ ∫ x : Space3, (5 * (partialDerivScalar k (fun y => W y i) x) ^ 2 +
            5 * ‖XMode c b t x‖ ^ 4 +
            10 * (2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) + 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2)) +
            5 * ‖W x‖ ^ 4) := integral_mono hsq_int hdom_int hpt
      _ = 5 * (∫ x, (partialDerivScalar k (fun y => W y i) x) ^ 2) +
          5 * (∫ x, ‖XMode c b t x‖ ^ 4) +
          10 * (2 * (∫ x, ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) +
                2 * (MW ^ 2 * (∫ x, ‖XMode c b t x‖ ^ 2))) +
          5 * (∫ x, ‖W x‖ ^ 4) := by
          let g1 : Space3 → ℝ := fun x => 5 * (partialDerivScalar k (fun y => W y i) x) ^ 2
          let g2 : Space3 → ℝ := fun x => 5 * ‖XMode c b t x‖ ^ 4
          let g3 : Space3 → ℝ := fun x =>
            10 * (2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2) + 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2))
          let g4 : Space3 → ℝ := fun x => 5 * ‖W x‖ ^ 4
          have hg1 : Integrable g1 := (hgradW_bd i k).1.const_mul 5
          have hg2 : Integrable g2 := hX4_int.const_mul 5
          have hg3a : Integrable (fun x => 2 * (‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2)) := huW_int.const_mul 2
          have hg3b : Integrable (fun x => 2 * (MW ^ 2 * ‖XMode c b t x‖ ^ 2)) :=
            (hX2_int.const_mul (MW ^ 2)).const_mul 2
          have hg3 : Integrable g3 := (hg3a.add hg3b).const_mul 10
          have hg4 : Integrable g4 := hW4_int.const_mul 5
          change ∫ x, ((g1 + g2) + g3) x + g4 x = _
          rw [integral_add ((hg1.add hg2).add hg3) hg4]
          change (∫ x, (g1 + g2) x + g3 x) + (∫ x, g4 x) = _
          rw [integral_add (hg1.add hg2) hg3]
          change ((∫ x, g1 x + g2 x) + (∫ x, g3 x)) + (∫ x, g4 x) = _
          rw [integral_add hg1 hg2]
          dsimp only [g1, g2, g3, g4]
          rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_add hg3a hg3b, integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ B_comp := by
          have h1 := (hgradW_bd i k).2
          dsimp [B_comp]; nlinarith
  refine ⟨fun i k => (hcomp_bound i k).1, ?_⟩
  unfold tensorNormSq
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq (hcomp_bound i k).1.aestronglyMeasurable).mp (hcomp_bound i k).1]
  have hsum_le : ∑ i : Fin 3, ∫ x : Space3, ∑ k : Fin 3, (defectTensor c (θ.dilate ρ) b t x i k) ^ 2 ≤
      ∑ _i : Fin 3, ∑ _k : Fin 3, B_comp := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq (hcomp_bound i k).1.aestronglyMeasurable).mp (hcomp_bound i k).1]
    exact Finset.sum_le_sum fun k _ => (hcomp_bound i k).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  norm_num at hsum_le
  linarith

/-- Section 2 cutoff localization and uniform `L²` defect bound (`sec2_localized_field_and_defect`). -/
theorem sec2_localized_field_and_defect_proof
    (c : CIJPProfileData) :
    ∀ η : ℝ, 0 < η →
      ∃ (θ : SmoothRadialCutoff) (ρ : ℝ) (ψ : EnergySpace),
        0 < ρ ∧
        SmoothOffOriginCoreSupportedIn ψ c.U0 η ∧
        ((ψ.1 : Space3 → Space3) =ᵐ[volume] localizedField c.U0 (θ.dilate ρ)) ∧
        ‖ψ‖ < η ∧
        (∀ b : ℝ, |b| ≤ 1 →
          (∀ t : ℝ, 0 < t →
            MemLp (fun x : Space3 => approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x)
              2 (volume : Measure Space3)) ∧
          Filter.Tendsto
            (fun t : ℝ => ∫ x : Space3, ‖approxProfile c (θ.dilate ρ) b t x - (ψ.1 : Space3 → Space3) x‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∃ C_D : ℝ, 0 < C_D ∧
          ∀ b : ℝ, |b| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
            (∀ i k : Fin 3,
              MemLp (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x i k)
                2 (volume : Measure Space3)) ∧
            ∫ x : Space3, tensorNormSq (defectTensor c (θ.dilate ρ) b t x) ≤ C_D) := by
  intro η hη
  let θ := nonvac_smooth_radial_cutoff
  let E1 : ℝ := ∫ x : Space3, ‖localizedField c.U0 (θ.dilate 1) x‖ ^ 2
  have hE1_nn : 0 ≤ E1 := integral_nonneg (fun _ => sq_nonneg _)
  let ρ : ℝ := min (η / 2) (η ^ 2 / (2 * (E1 + 1)))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_lt_η : ρ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_E1 : ρ * E1 < η ^ 2 := by
    have hle : ρ ≤ η ^ 2 / (2 * (E1 + 1)) := min_le_right _ _
    have hpos : 0 < 2 * (E1 + 1) := by positivity
    calc ρ * E1 ≤ (η ^ 2 / (2 * (E1 + 1))) * E1 := mul_le_mul_of_nonneg_right hle hE1_nn
      _ < (η ^ 2 / (2 * (E1 + 1))) * (2 * (E1 + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = η ^ 2 := div_mul_cancel₀ _ hpos.ne'
  let ψL2 : L2Field := (localizedField_memLp c θ hρ).toLp (localizedField c.U0 (θ.dilate ρ))
  have hψ_ae : (ψL2 : Space3 → Space3) =ᵐ[volume] localizedField c.U0 (θ.dilate ρ) :=
    (localizedField_memLp c θ hρ).coeFn_toLp
  let ψ : EnergySpace := ⟨ψL2, localizedField_weakDivFree c θ hρ⟩
  refine ⟨θ, ρ, ψ, hρ, ?_, hψ_ae, ?_,
    fun b hb => approxProfile_sub_psi_tendsto c θ ψ hψ_ae b hb,
    defectTensor_uniform_L2_bound c θ hρ⟩
  · refine ⟨localizedField c.U0 (θ.dilate ρ), hψ_ae, ?_, ?_, ρ / 2, by positivity, ?_⟩
    · exact c.U0_smooth_off_zero.sub
        (curlVec_contDiff (cutoffPotential_contDiff c θ hρ)).contDiffOn
    · refine Set.Subset.trans (closure_minimal ?_ (Metric.isClosed_closedBall (x := (0 : Space3)) (ε := ρ)))
        (Metric.closedBall_subset_ball hρ_lt_η)
      intro x hx
      by_contra hnot
      have hgt : ρ < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
      exact hx (by simp [localizedField, cutoffTail_eq_U0_outer c θ hρ hgt])
    · intro x hx _
      have hlt : ‖x‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [localizedField, cutoffTail_eq_zero_inner c θ hρ hlt]
  · have hnorm_sq : ‖ψ‖ ^ 2 = ∫ x : Space3, ‖localizedField c.U0 (θ.dilate ρ) x‖ ^ 2 := by
      change ‖ψL2‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ_ae] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    have hscale_ae : (fun x : Space3 => ‖localizedField c.U0 (θ.dilate ρ) x‖ ^ 2) =ᵐ[volume]
        fun x => (ρ ^ 2)⁻¹ * ‖localizedField c.U0 (θ.dilate 1) (ρ⁻¹ • x)‖ ^ 2 := by
      filter_upwards [ae_ne_zero_space3] with x hx
      have hU0s : c.U0 x = ρ⁻¹ • c.U0 (ρ⁻¹ • x) := by
        have h := c.U0_homog_neg_one ρ⁻¹ (inv_pos.mpr hρ) x hx
        rw [h, inv_inv, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      have hWs := cutoffTail_dilate_eq c θ hρ x
      have hloc : localizedField c.U0 (θ.dilate ρ) x = ρ⁻¹ • localizedField c.U0 (θ.dilate 1) (ρ⁻¹ • x) := by
        simp only [localizedField]; rw [hU0s, hWs, smul_sub]
      rw [hloc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow, inv_pow]
    have hcalc : ∫ x : Space3, ‖localizedField c.U0 (θ.dilate ρ) x‖ ^ 2 = ρ * E1 := by
      rw [integral_congr_ae hscale_ae, integral_const_mul,
        space3_smul_integral_eq ρ⁻¹ (inv_pos.mpr hρ) (fun y => ‖localizedField c.U0 (θ.dilate 1) y‖ ^ 2),
        smul_eq_mul, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le, inv_inv]
      have hpow : (ρ ^ 2)⁻¹ * ρ ^ (3 : ℝ) = ρ := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        field_simp [hρ.ne']
      calc (ρ ^ 2)⁻¹ * (ρ ^ (3 : ℝ) * E1) = ((ρ ^ 2)⁻¹ * ρ ^ (3 : ℝ)) * E1 := by ring
        _ = ρ * E1 := by rw [hpow]
    have hlt_sq : ‖ψ‖ ^ 2 < η ^ 2 := by rw [hnorm_sq, hcalc]; exact hρ_E1
    nlinarith [norm_nonneg ψ]

end NavierStokesPrevalence
