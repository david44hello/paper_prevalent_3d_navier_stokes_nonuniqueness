-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.DyadicShells
public import NavierStokesPrevalence.Proofs.EnergySpaceProps
public import NavierStokesPrevalence.Proofs.Section2Curl
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalAndDeriv
public import NavierStokesPrevalence.Proofs.MultiCenterDim

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Part (b) — Step 1: Multi-Defect `L²` Bound, Rescaled Profile Limit, and Exact `P Y(t)` Derivative -/

namespace Section4PartB

/-! ### 1. Multi-Defect Uniform `L²` Bound and Rescaled Profile Uniform Convergence -/

private lemma cutoffTail_eq_zero_inner_loc (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) {z : Space3} (hz : ‖z‖ < ρ / 2) :
    cutoffTail c.U0 (θ.dilate ρ) z = 0 := by
  have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 z] (fun _ => (0 : Space3)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hz))] with y hy
    have hy_le : ‖ρ⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ]
      have : ‖y‖ < ρ / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy
      linarith
    simp [SmoothRadialCutoff.dilate, θ.zero_inner _ hy_le]
  have hpart0 : ∀ (k j : Fin 3),
      partialDerivScalar k (fun y => θ.dilate ρ y * (cross3 (c.U0 y) y) j) z = 0 := by
    intro k j
    have heqj : (fun y => θ.dilate ρ y * (cross3 (c.U0 y) y) j) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [heq] with y hy
      simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : Space3 => v j) hy
    unfold partialDerivScalar; rw [heqj.fderiv_eq, fderiv_const_apply]; simp
  ext i
  fin_cases i <;> simp [cutoffTail, curlVec, hpart0]

private lemma cutoffTail_eq_U0_outer_loc (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) {z : Space3} (hz : ρ < ‖z‖) :
    cutoffTail c.U0 (θ.dilate ρ) z = c.U0 z := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  have hopen : IsOpen {y : Space3 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have heq : (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) =ᶠ[𝓝 z]
      (fun y => cross3 (c.U0 y) y) := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    have hy_ge : 1 ≤ ‖ρ⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), le_inv_mul_iff₀ hρ]; linarith
    simp [SmoothRadialCutoff.dilate, θ.one_outer _ hy_ge]
  have hpart : ∀ (k j : Fin 3),
      partialDerivScalar k (fun y => θ.dilate ρ y * (cross3 (c.U0 y) y) j) z =
        partialDerivScalar k (fun y => (cross3 (c.U0 y) y) j) z := by
    intro k j
    have heqj : (fun y => θ.dilate ρ y * (cross3 (c.U0 y) y) j) =ᶠ[𝓝 z]
        (fun y => (cross3 (c.U0 y) y) j) := by
      filter_upwards [heq] with y hy
      simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : Space3 => v j) hy
    unfold partialDerivScalar; rw [heqj.fderiv_eq]
  have hcurl : cutoffTail c.U0 (θ.dilate ρ) z = curlVec (fun y => cross3 (c.U0 y) y) z := by
    ext i; fin_cases i <;> simp [cutoffTail, curlVec, hpart]
  rw [hcurl]
  exact sec2_curl_cross_eq_self_proof c.U0 c.U0_smooth_off_zero c.U0_div_free_off_zero c.U0_homog_neg_one z hz0

private lemma cutoffTail_contDiff_loc (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate ρ)) := by
  have hpot : ContDiff ℝ ∞ (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) :=
    LaneA.contDiff_cutoff_potential c θ hρ
  have hpart : ∀ (k i : Fin 3),
      ContDiff ℝ ∞ (fun x => partialDerivScalar k (fun y => (θ.dilate ρ y • cross3 (c.U0 y) y) i) x) :=
    fun k i => (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hpot).fderiv_right (m := ∞) (by simp))
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => cutoffTail c.U0 (θ.dilate ρ) x i) := by
    intro i; fin_cases i
    · exact (hpart 1 2).sub (hpart 2 1)
    · exact (hpart 2 0).sub (hpart 0 2)
    · exact (hpart 0 1).sub (hpart 1 0)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)

private lemma U0_grad_bound_loc (c : CIJPProfileData) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ x : Space3, x ≠ 0 → ∀ i k : Fin 3,
      |partialDerivScalar k (fun y => c.U0 y i) x| ≤ C1 * (‖x‖ ^ 2)⁻¹ := by
  have hcont_fd : ∀ i : Fin 3, ContinuousOn (fderiv ℝ (fun y : Space3 => c.U0 y i)) ({(0 : Space3)}ᶜ) := by
    intro i
    have hcd : ContDiffOn ℝ ∞ (fun y : Space3 => c.U0 y i) ({(0 : Space3)}ᶜ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn c.U0_smooth_off_zero
    exact hcd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hsphere : IsCompact (Metric.sphere (0 : Space3) 1) := isCompact_sphere 0 1
  have hsub : Metric.sphere (0 : Space3) 1 ⊆ ({(0 : Space3)}ᶜ) := by
    intro x hx h0; rw [h0, Metric.mem_sphere, dist_self] at hx; norm_num at hx
  have hbd_i : ∀ i : Fin 3, ∃ Mi : ℝ, ∀ u ∈ Metric.sphere (0 : Space3) 1,
      ‖fderiv ℝ (fun y : Space3 => c.U0 y i) u‖ ≤ Mi := fun i =>
    hsphere.exists_bound_of_continuousOn ((hcont_fd i).mono hsub)
  choose M hM using hbd_i
  let C1 : ℝ := (Finset.univ.sum fun i : Fin 3 => max (M i) 0) + 1
  refine ⟨C1, by positivity, fun x hx i k => ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Space3 := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hU0i_at_u : HasFDerivAt (fun y : Space3 => c.U0 y i)
      (fderiv ℝ (fun y : Space3 => c.U0 y i) u) u := by
    have hcd : ContDiffOn ℝ ∞ (fun y : Space3 => c.U0 y i) ({(0 : Space3)}ᶜ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn c.U0_smooth_off_zero
    exact (hcd.differentiableOn (by simp) u hu_ne).differentiableAt
      (isOpen_compl_singleton.mem_nhds hu_ne) |>.hasFDerivAt
  have hhom_ev : (fun y : Space3 => c.U0 y i) =ᶠ[𝓝 x]
      (fun y : Space3 => ‖x‖⁻¹ * c.U0 (‖x‖⁻¹ • y) i) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have h := c.U0_homog_neg_one ‖x‖⁻¹ (inv_pos.mpr hnx) y hy
    have h2 := congrArg (fun v : Space3 => ‖x‖⁻¹ * v i) h
    simp only [inv_inv, PiLp.smul_apply, smul_eq_mul] at h2
    have h3 : ‖x‖⁻¹ * (‖x‖ * c.U0 y i) = c.U0 y i := by field_simp [hnx.ne']
    linarith
  have hcomp : HasFDerivAt (fun y : Space3 => ‖x‖⁻¹ * c.U0 (‖x‖⁻¹ • y) i)
      (‖x‖⁻¹ • ((fderiv ℝ (fun y : Space3 => c.U0 y i) u).comp
        (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Space3))) x := by
    have hsm : HasFDerivAt (fun y : Space3 => ‖x‖⁻¹ • y) (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
      (hasFDerivAt_id x).const_smul ‖x‖⁻¹
    exact (hU0i_at_u.comp x hsm).const_mul ‖x‖⁻¹
  have hfd_eq : fderiv ℝ (fun y : Space3 => c.U0 y i) x =
      ‖x‖⁻¹ • ((fderiv ℝ (fun y : Space3 => c.U0 y i) u).comp
        (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Space3)) := by
    rw [hhom_ev.fderiv_eq, hcomp.fderiv]
  have hval : partialDerivScalar k (fun y => c.U0 y i) x =
      (‖x‖ ^ 2)⁻¹ * fderiv ℝ (fun y : Space3 => c.U0 y i) u (basis3 k) := by
    unfold partialDerivScalar
    rw [hfd_eq]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    field_simp [hnx.ne']
  rw [hval, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hbk : ‖basis3 k‖ = 1 := by simp [basis3]
  have hle_M : |fderiv ℝ (fun y : Space3 => c.U0 y i) u (basis3 k)| ≤ M i := by
    calc |fderiv ℝ (fun y : Space3 => c.U0 y i) u (basis3 k)|
        = ‖fderiv ℝ (fun y : Space3 => c.U0 y i) u (basis3 k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fun y : Space3 => c.U0 y i) u‖ * ‖basis3 k‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun y : Space3 => c.U0 y i) u‖ := by rw [hbk, mul_one]
      _ ≤ M i := hM i u (by simpa [Metric.mem_sphere, dist_zero_right] using hu_norm)
  have hMi_le : M i ≤ C1 := by
    have h1 : max (M i) 0 ≤ Finset.univ.sum fun j : Fin 3 => max (M j) 0 :=
      Finset.single_le_sum (fun j _ => le_max_right (M j) 0) (Finset.mem_univ i)
    dsimp [C1]; linarith [le_max_left (M i) 0]
  calc (‖x‖ ^ 2)⁻¹ * |fderiv ℝ (fun y : Space3 => c.U0 y i) u (basis3 k)|
      ≤ (‖x‖ ^ 2)⁻¹ * C1 := mul_le_mul_of_nonneg_left (hle_M.trans hMi_le) (by positivity)
    _ = C1 * (‖x‖ ^ 2)⁻¹ := mul_comm _ _

/-- Uniform `L²(ℝ³)` bound on a single-center `defectTensor c (θ.dilate ρ) b t`. -/
lemma singleDefectTensor_uniform_L2_bound (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ b : ℝ, |b| ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
        (∀ p q : Fin 3, MemLp (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x p q) 2 volume) ∧
        ∫ x : Space3, tensorNormSq (defectTensor c (θ.dilate ρ) b t x) ≤ C_D := by
  rcases c.U0_bound with ⟨C0, hC0, hU0_bd⟩
  rcases c.U_pointwise_bound with ⟨CU, hCU, hU_bd⟩
  rcases U0_grad_bound_loc c with ⟨C1, hC1, hU0g⟩
  let W := cutoffTail c.U0 (θ.dilate ρ)
  have hW_cd : ContDiff ℝ ∞ W := cutoffTail_contDiff_loc c θ hρ
  rcases (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn
    hW_cd.continuous.continuousOn with ⟨MW0, hMW0⟩
  let MW : ℝ := max (max MW0 0) (C0 * ρ⁻¹) + 1
  have hW_glob : ∀ x : Space3, ‖W x‖ ≤ MW := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * ρ
    · have h1 := hMW0 x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      dsimp [MW]; linarith [le_max_left MW0 0, le_max_left (max MW0 0) (C0 * ρ⁻¹)]
    · push Not at hx
      have hgt : ρ < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      rw [show W x = c.U0 x from cutoffTail_eq_U0_outer_loc c θ hρ hgt]
      have h2 : C0 * ‖x‖⁻¹ ≤ C0 * ρ⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hρ hgt.le) hC0.le
      have h1 := hU0_bd x hx0
      dsimp [MW]; linarith [le_max_right (max MW0 0) (C0 * ρ⁻¹)]
  let CW_inv : ℝ := max (2 * ρ * MW) C0
  have hW_inv : ∀ x : Space3, ρ / 2 ≤ ‖x‖ → ‖W x‖ ≤ CW_inv * ‖x‖⁻¹ := by
    intro x hx
    by_cases hle : ‖x‖ ≤ 2 * ρ
    · have hnx : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
      have hMW_nn : 0 ≤ MW := by dsimp [MW]; positivity
      calc ‖W x‖ ≤ MW := hW_glob x
        _ = (MW * ‖x‖) * ‖x‖⁻¹ := by field_simp [hnx.ne']
        _ ≤ (2 * ρ * MW) * ‖x‖⁻¹ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ CW_inv * ‖x‖⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hle
      have hgt : ρ < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      rw [show W x = c.U0 x from cutoffTail_eq_U0_outer_loc c θ hρ hgt]
      exact (hU0_bd x hx0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  -- Gradient of `W` in `L²`
  have hgradW_cd : ∀ p q : Fin 3, Continuous (fun x : Space3 => partialDerivScalar q (fun y => W y p) x) :=
    fun p q => (ContinuousLinearMap.apply ℝ ℝ (basis3 q)).continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.comp hW_cd).continuous_fderiv (by simp))
  have hgradW_bd : ∃ B1 : ℝ, 0 < B1 ∧ ∀ p q : Fin 3,
      Integrable (fun x : Space3 => (partialDerivScalar q (fun y => W y p) x) ^ 2) volume ∧
      ∫ x : Space3, (partialDerivScalar q (fun y => W y p) x) ^ 2 ≤ B1 := by
    have hcomp_bd : ∀ p q : Fin 3, ∃ Mpq : ℝ, ∀ x ∈ Metric.closedBall (0 : Space3) (2 * ρ),
        ‖partialDerivScalar q (fun y => W y p) x‖ ≤ Mpq := fun p q =>
      (isCompact_closedBall (0 : Space3) (2 * ρ)).exists_bound_of_continuousOn (hgradW_cd p q).continuousOn
    choose Mpq hMpq using hcomp_bd
    let M0 : ℝ := (∑ p : Fin 3, ∑ q : Fin 3, max (Mpq p q) 0) + 1
    have hI4_int : IntegrableOn (fun x : Space3 => (‖x‖ ^ 4)⁻¹) (Metric.ball (0 : Space3) (2 * ρ))ᶜ :=
      integrableOn_inv_norm_pow4_compl_ball (by positivity)
    let B1 : ℝ := M0 ^ 2 * (volume (Metric.ball (0 : Space3) (2 * ρ))).toReal +
      C1 ^ 2 * (∫ x in (Metric.ball (0 : Space3) (2 * ρ))ᶜ, (‖x‖ ^ 4)⁻¹) + 1
    refine ⟨B1, by
      have h1 : 0 ≤ ∫ x in (Metric.ball (0 : Space3) (2 * ρ))ᶜ, (‖x‖ ^ 4)⁻¹ :=
        integral_nonneg fun _ => by positivity
      positivity, fun p q => ?_⟩
    have hMpq_le : max (Mpq p q) 0 ≤ M0 := by
      have h1 : max (Mpq p q) 0 ≤ ∑ r : Fin 3, max (Mpq p r) 0 :=
        Finset.single_le_sum (fun r _ => le_max_right _ 0) (Finset.mem_univ q)
      have h2 : ∑ r : Fin 3, max (Mpq p r) 0 ≤ ∑ s : Fin 3, ∑ r : Fin 3, max (Mpq s r) 0 :=
        Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun r _ => le_max_right _ 0) (Finset.mem_univ p)
      dsimp [M0]; linarith
    have hon_ball : IntegrableOn (fun x : Space3 => (partialDerivScalar q (fun y => W y p) x) ^ 2)
        (Metric.ball (0 : Space3) (2 * ρ)) :=
      (((hgradW_cd p q).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Space3) (2 * ρ))).mono_set Metric.ball_subset_closedBall
    have hon_compl : IntegrableOn (fun x : Space3 => (partialDerivScalar q (fun y => W y p) x) ^ 2)
        (Metric.ball (0 : Space3) (2 * ρ))ᶜ := by
      refine (hI4_int.const_mul (C1 ^ 2)).mono' (((hgradW_cd p q).pow 2).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      have hge : 2 * ρ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hgt : ρ < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have heq_nbhd : (fun y : Space3 => W y p) =ᶠ[𝓝 x] (fun y : Space3 => c.U0 y p) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        exact congrArg (fun v : Space3 => v p) (cutoffTail_eq_U0_outer_loc c θ hρ hy)
      have hder_eq : partialDerivScalar q (fun y => W y p) x = partialDerivScalar q (fun y => c.U0 y p) x := by
        unfold partialDerivScalar; rw [heq_nbhd.fderiv_eq]
      rw [Real.norm_of_nonneg (sq_nonneg _), hder_eq, ← sq_abs]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hU0g x hx0 p q) 2
      calc |partialDerivScalar q (fun y => c.U0 y p) x| ^ 2
          ≤ (C1 * (‖x‖ ^ 2)⁻¹) ^ 2 := h1
        _ = C1 ^ 2 * (‖x‖ ^ 4)⁻¹ := by ring
    have hint_all : Integrable (fun x : Space3 => (partialDerivScalar q (fun y => W y p) x) ^ 2) volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : Space3) (2 * ρ))]
      exact hon_ball.union hon_compl
    refine ⟨hint_all, ?_⟩
    rw [← integral_add_compl measurableSet_ball hint_all]
    have hball_le : ∫ x in Metric.ball (0 : Space3) (2 * ρ), (partialDerivScalar q (fun y => W y p) x) ^ 2 ≤
        M0 ^ 2 * (volume (Metric.ball (0 : Space3) (2 * ρ))).toReal := by
      have h1 : ∫ x in Metric.ball (0 : Space3) (2 * ρ), (partialDerivScalar q (fun y => W y p) x) ^ 2 ≤
          ∫ _x in Metric.ball (0 : Space3) (2 * ρ), M0 ^ 2 :=
        setIntegral_mono_on hon_ball (integrableOn_const (hs := measure_ball_lt_top.ne))
          measurableSet_ball fun x hx => by
            have hb := hMpq p q x (Metric.ball_subset_closedBall hx)
            rw [Real.norm_eq_abs] at hb
            have hle : |partialDerivScalar q (fun y => W y p) x| ≤ M0 :=
              hb.trans ((le_max_left _ 0).trans hMpq_le)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      linarith
    have hcompl_le : ∫ x in (Metric.ball (0 : Space3) (2 * ρ))ᶜ, (partialDerivScalar q (fun y => W y p) x) ^ 2 ≤
        C1 ^ 2 * ∫ x in (Metric.ball (0 : Space3) (2 * ρ))ᶜ, (‖x‖ ^ 4)⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hon_compl (hI4_int.const_mul (C1 ^ 2)) measurableSet_ball.compl fun x hx => ?_
      have hge : 2 * ρ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hgt : ρ < ‖x‖ := by linarith
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have heq_nbhd : (fun y : Space3 => W y p) =ᶠ[𝓝 x] (fun y : Space3 => c.U0 y p) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        exact congrArg (fun v : Space3 => v p) (cutoffTail_eq_U0_outer_loc c θ hρ hy)
      have hder_eq : partialDerivScalar q (fun y => W y p) x = partialDerivScalar q (fun y => c.U0 y p) x := by
        unfold partialDerivScalar; rw [heq_nbhd.fderiv_eq]
      rw [hder_eq, ← sq_abs]
      calc |partialDerivScalar q (fun y => c.U0 y p) x| ^ 2
          ≤ (C1 * (‖x‖ ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hU0g x hx0 p q) 2
        _ = C1 ^ 2 * (‖x‖ ^ 4)⁻¹ := by ring
    dsimp [B1]; linarith
  rcases hgradW_bd with ⟨B1, hB1, hgradW_int⟩
  have hI4_int : IntegrableOn (fun x : Space3 => (‖x‖ ^ 4)⁻¹) (Metric.ball (0 : Space3) (ρ / 2))ᶜ :=
    integrableOn_inv_norm_pow4_compl_ball (by positivity)
  let I4 : ℝ := ∫ x in (Metric.ball (0 : Space3) (ρ / 2))ᶜ, (‖x‖ ^ 4)⁻¹
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ => by positivity
  let P2 : ℝ := ∫ y : Space3, ‖c.Phi y‖ ^ 2
  let P4 : ℝ := ∫ y : Space3, ‖c.Phi y‖ ^ 4
  have hPhi2_int : Integrable (fun y : Space3 => ‖c.Phi y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm c.Phi_memLp2.aestronglyMeasurable).mp c.Phi_memLp2
  have hPhi4_int : Integrable (fun y : Space3 => ‖c.Phi y‖ ^ 4) := by
    have h := c.Phi_memLp4.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using h
  have hP2_nn : 0 ≤ P2 := integral_nonneg fun _ => sq_nonneg _
  have hP4_nn : 0 ≤ P4 := integral_nonneg fun _ => by positivity
  let B_comp : ℝ := 5 * B1 + 5 * P4 + 10 * (2 * (CU * CW_inv) ^ 2 * I4 + 2 * MW ^ 2 * P2) +
    5 * (CW_inv ^ 4 * I4) + 1
  refine ⟨9 * B_comp + 1, by positivity, fun b hb t ht ht1 => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hb2 : b ^ 2 ≤ 1 := by have := abs_le.mp hb; nlinarith
  have hb4 : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg b]
  have hu_bd_x : ∀ x : Space3, x ≠ 0 → ‖uStar c t x‖ ≤ CU * ‖x‖⁻¹ := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    unfold uStar
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
    have h1 := hU_bd ((Real.sqrt t)⁻¹ • x)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)] at h1
    have hden : (Real.sqrt t)⁻¹ * ‖x‖ ≤ 1 + (Real.sqrt t)⁻¹ * ‖x‖ := by linarith
    have h2 : CU / (1 + (Real.sqrt t)⁻¹ * ‖x‖) ≤ CU / ((Real.sqrt t)⁻¹ * ‖x‖) :=
      div_le_div_of_nonneg_left hCU.le (by positivity) hden
    calc (Real.sqrt t)⁻¹ * ‖c.U ((Real.sqrt t)⁻¹ • x)‖
        ≤ (Real.sqrt t)⁻¹ * (CU / ((Real.sqrt t)⁻¹ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = CU * ‖x‖⁻¹ := by field_simp [hst.ne', hnx.ne']
  -- Integrability & bound for each component `(p, q)`
  have hcomp_bound : ∀ p q : Fin 3,
      MemLp (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x p q) 2 volume ∧
      ∫ x : Space3, (defectTensor c (θ.dilate ρ) b t x p q) ^ 2 ≤ B_comp := by
    intro p q
    have hcont_D : Continuous (fun x : Space3 => defectTensor c (θ.dilate ρ) b t x p q) := by
      unfold defectTensor outerProd
      have hu_c : Continuous (uStar c t) := by
        unfold uStar
        exact (continuous_const_smul (Real.sqrt t)⁻¹).comp
          (c.U_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹))
      have hX_c : Continuous (XMode c b t) := by
        unfold XMode
        exact (continuous_const_smul (b * t ^ (c.lam - (1 / 2 : ℝ)))).comp
          (c.Phi_smooth.continuous.comp (continuous_const_smul (Real.sqrt t)⁻¹))
      have huX_c : Continuous (fun x => uStar c t x + XMode c b t x) := hu_c.add hX_c
      have hW_c : Continuous W := hW_cd.continuous
      have hp_c : ∀ {f : Space3 → Space3}, Continuous f → ∀ r : Fin 3, Continuous (fun x => f x r) :=
        fun hf r => (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hf
      exact ((((hgradW_cd p q).add ((hp_c hX_c p).mul (hp_c hX_c q))).sub
        ((hp_c huX_c p).mul (hp_c hW_c q))).sub ((hp_c hW_c p).mul (hp_c huX_c q))).add
        ((hp_c hW_c p).mul (hp_c hW_c q))
    -- Dominating integrable function on `ℝ³`
    let g_dom : Space3 → ℝ := fun x =>
      5 * (partialDerivScalar q (fun y => W y p) x) ^ 2 +
      5 * ‖XMode c b t x‖ ^ 4 +
      10 * (2 * (CU * CW_inv) ^ 2 * ((Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) x) +
            2 * MW ^ 2 * ‖XMode c b t x‖ ^ 2) +
      5 * (CW_inv ^ 4 * ((Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) x))
    have hX4_int : Integrable (fun x : Space3 => ‖XMode c b t x‖ ^ 4) volume := by
      have hrew : (fun x : Space3 => ‖XMode c b t x‖ ^ 4) =
          fun x => (b ^ 4 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 4) * ‖c.Phi ((Real.sqrt t)⁻¹ • x)‖ ^ 4 := by
        ext x; unfold XMode
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), mul_pow, mul_pow]
        have : |b| ^ 4 = b ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rw [this]
      rw [hrew]
      exact (hPhi4_int.comp_smul (inv_ne_zero hst.ne')).const_mul _
    have hX2_int : Integrable (fun x : Space3 => ‖XMode c b t x‖ ^ 2) volume := by
      have hrew : (fun x : Space3 => ‖XMode c b t x‖ ^ 2) =
          fun x => (b ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2) * ‖c.Phi ((Real.sqrt t)⁻¹ • x)‖ ^ 2 := by
        ext x; unfold XMode
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), mul_pow, mul_pow, sq_abs]
      rw [hrew]
      exact (hPhi2_int.comp_smul (inv_ne_zero hst.ne')).const_mul _
    have hind_int : Integrable ((Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y : Space3 => (‖y‖ ^ 4)⁻¹)) volume :=
      (integrable_indicator_iff measurableSet_ball.compl).mpr hI4_int
    have hg_int : Integrable g_dom volume :=
      ((((hgradW_int p q).1.const_mul 5).add (hX4_int.const_mul 5)).add
        (((hind_int.const_mul (2 * (CU * CW_inv) ^ 2)).add (hX2_int.const_mul (2 * MW ^ 2))).const_mul 10)).add
        ((hind_int.const_mul (CW_inv ^ 4)).const_mul 5)
    have hpw_le : ∀ x : Space3, (defectTensor c (θ.dilate ρ) b t x p q) ^ 2 ≤ g_dom x := by
      intro x
      have h5 : ∀ a1 a2 a3 a4 a5 : ℝ,
          (a1 + a2 - a3 - a4 + a5) ^ 2 ≤ 5 * a1 ^ 2 + 5 * a2 ^ 2 + 5 * a3 ^ 2 + 5 * a4 ^ 2 + 5 * a5 ^ 2 := by
        intro a1 a2 a3 a4 a5
        nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 + a3), sq_nonneg (a1 + a4), sq_nonneg (a1 - a5),
          sq_nonneg (a2 + a3), sq_nonneg (a2 + a4), sq_nonneg (a2 - a5),
          sq_nonneg (a3 - a4), sq_nonneg (a3 + a5), sq_nonneg (a4 + a5)]
      have hcoord : ∀ (v : Space3) (r : Fin 3), |v r| ≤ ‖v‖ := fun v r => PiLp.norm_apply_le v r
      have hprod_sq : ∀ (v w : Space3), (outerProd v w p q) ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
        intro v w; unfold outerProd
        rw [mul_pow]
        exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord v p) 2)
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord w q) 2) (sq_nonneg _) (sq_nonneg _)
      have h1 := h5 (partialDerivScalar q (fun y => W y p) x)
        (outerProd (XMode c b t x) (XMode c b t x) p q)
        (outerProd (uStar c t x + XMode c b t x) (W x) p q)
        (outerProd (W x) (uStar c t x + XMode c b t x) p q)
        (outerProd (W x) (W x) p q)
      have hX4 : (outerProd (XMode c b t x) (XMode c b t x) p q) ^ 2 ≤ ‖XMode c b t x‖ ^ 4 := by
        calc (outerProd (XMode c b t x) (XMode c b t x) p q) ^ 2
            ≤ ‖XMode c b t x‖ ^ 2 * ‖XMode c b t x‖ ^ 2 := hprod_sq _ _
          _ = ‖XMode c b t x‖ ^ 4 := by ring
      have huXW_sq : ‖uStar c t x + XMode c b t x‖ ^ 2 * ‖W x‖ ^ 2 ≤
          2 * (CU * CW_inv) ^ 2 * ((Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) x) +
          2 * MW ^ 2 * ‖XMode c b t x‖ ^ 2 := by
        by_cases hx : ‖x‖ < ρ / 2
        · have hW0 : W x = 0 := cutoffTail_eq_zero_inner_loc c θ hρ hx
          rw [hW0, norm_zero, zero_pow (by norm_num), mul_zero]
          have hnn1 : 0 ≤ (Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y : Space3 => (‖y‖ ^ 4)⁻¹) x :=
            Set.indicator_nonneg (fun _ _ => by positivity) _
          positivity
        · push Not at hx
          have hx_mem : x ∈ (Metric.ball (0 : Space3) (ρ / 2))ᶜ := by
            simpa [Metric.mem_ball, dist_zero_right] using hx
          have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
          rw [Set.indicator_of_mem hx_mem]
          have htri : ‖uStar c t x + XMode c b t x‖ ^ 2 ≤ 2 * ‖uStar c t x‖ ^ 2 + 2 * ‖XMode c b t x‖ ^ 2 := by
            have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (uStar c t x) (XMode c b t x)) 2
            nlinarith [sq_nonneg (‖uStar c t x‖ - ‖XMode c b t x‖)]
          have huW : ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2 ≤ (CU * CW_inv) ^ 2 * (‖x‖ ^ 4)⁻¹ := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hu_bd_x x hx0) 2
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (hW_inv x hx) 2
            calc ‖uStar c t x‖ ^ 2 * ‖W x‖ ^ 2
                ≤ (CU * ‖x‖⁻¹) ^ 2 * (CW_inv * ‖x‖⁻¹) ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
              _ = (CU * CW_inv) ^ 2 * (‖x‖ ^ 4)⁻¹ := by ring
          have hXW : ‖XMode c b t x‖ ^ 2 * ‖W x‖ ^ 2 ≤ MW ^ 2 * ‖XMode c b t x‖ ^ 2 := by
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (hW_glob x) 2
            calc ‖XMode c b t x‖ ^ 2 * ‖W x‖ ^ 2 ≤ ‖XMode c b t x‖ ^ 2 * MW ^ 2 :=
                  mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
              _ = MW ^ 2 * ‖XMode c b t x‖ ^ 2 := mul_comm _ _
          nlinarith [sq_nonneg ‖W x‖]
      have hW4 : (outerProd (W x) (W x) p q) ^ 2 ≤
          CW_inv ^ 4 * ((Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) x) := by
        by_cases hx : ‖x‖ < ρ / 2
        · have hW0 : W x = 0 := cutoffTail_eq_zero_inner_loc c θ hρ hx
          have h0 : outerProd (W x) (W x) p q = 0 := by simp [outerProd, hW0]
          rw [h0, zero_pow (by norm_num)]
          exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
        · push Not at hx
          have hx_mem : x ∈ (Metric.ball (0 : Space3) (ρ / 2))ᶜ := by
            simpa [Metric.mem_ball, dist_zero_right] using hx
          rw [Set.indicator_of_mem hx_mem]
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (hW_inv x hx) 2
          calc (outerProd (W x) (W x) p q) ^ 2
              ≤ ‖W x‖ ^ 2 * ‖W x‖ ^ 2 := hprod_sq _ _
            _ ≤ (CW_inv * ‖x‖⁻¹) ^ 2 * (CW_inv * ‖x‖⁻¹) ^ 2 := mul_le_mul h2 h2 (sq_nonneg _) (by positivity)
            _ = CW_inv ^ 4 * (‖x‖ ^ 4)⁻¹ := by ring
      have h3 := (hprod_sq (uStar c t x + XMode c b t x) (W x)).trans huXW_sq
      have h4 : (outerProd (W x) (uStar c t x + XMode c b t x) p q) ^ 2 ≤
          2 * (CU * CW_inv) ^ 2 * ((Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) x) +
          2 * MW ^ 2 * ‖XMode c b t x‖ ^ 2 := by
        have h := hprod_sq (W x) (uStar c t x + XMode c b t x)
        rw [mul_comm] at h
        exact h.trans huXW_sq
      change (partialDerivScalar q (fun y => W y p) x + outerProd (XMode c b t x) (XMode c b t x) p q -
        outerProd (uStar c t x + XMode c b t x) (W x) p q -
        outerProd (W x) (uStar c t x + XMode c b t x) p q +
        outerProd (W x) (W x) p q) ^ 2 ≤ g_dom x
      dsimp [g_dom]
      linarith
    have hD_sq_int : Integrable (fun x : Space3 => (defectTensor c (θ.dilate ρ) b t x p q) ^ 2) volume :=
      hg_int.mono' (hcont_D.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw_le x)
    refine ⟨(memLp_two_iff_integrable_sq hcont_D.aestronglyMeasurable).mpr hD_sq_int, ?_⟩
    -- Compute integral of `g_dom`
    have hX4_int_le : ∫ x : Space3, ‖XMode c b t x‖ ^ 4 ≤ P4 := by
      have hrew : (fun x : Space3 => ‖XMode c b t x‖ ^ 4) =
          fun x => (b ^ 4 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 4) * ‖c.Phi ((Real.sqrt t)⁻¹ • x)‖ ^ 4 := by
        ext x; unfold XMode
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), mul_pow, mul_pow]
        have : |b| ^ 4 = b ^ 4 := by
          calc |b| ^ 4 = (|b| ^ 2) ^ 2 := by ring
            _ = (b ^ 2) ^ 2 := by rw [sq_abs]
            _ = b ^ 4 := by ring
        rw [this]
      rw [hrew, integral_const_mul,
        space3_smul_integral (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y : Space3 => ‖c.Phi y‖ ^ 4),
        smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
      have hpow_t : (t ^ (c.lam - (1 : ℝ) / 2)) ^ 4 * (Real.sqrt t) ^ (3 : ℝ) = t ^ (4 * c.lam - (1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (t ^ (c.lam - (1 : ℝ) / 2)) 4, ← Real.rpow_mul ht.le,
          Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        congr 1; ring
      have ht_le1 : t ^ (4 * c.lam - (1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one ht.le ht1 (by linarith [c.lam_bounds.1])
      calc b ^ 4 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 4 * ((Real.sqrt t) ^ (3 : ℝ) * P4)
          = (b ^ 4 * t ^ (4 * c.lam - (1 / 2 : ℝ))) * P4 := by rw [← hpow_t]; ring
        _ ≤ (1 * 1) * P4 := mul_le_mul_of_nonneg_right
            (mul_le_mul hb4 ht_le1 (Real.rpow_nonneg ht.le _) zero_le_one) hP4_nn
        _ = P4 := by ring
    have hX2_int_le : ∫ x : Space3, ‖XMode c b t x‖ ^ 2 ≤ P2 := by
      have hrew : (fun x : Space3 => ‖XMode c b t x‖ ^ 2) =
          fun x => (b ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2) * ‖c.Phi ((Real.sqrt t)⁻¹ • x)‖ ^ 2 := by
        ext x; unfold XMode
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), mul_pow, mul_pow, sq_abs]
      rw [hrew, integral_const_mul,
        space3_smul_integral (Real.sqrt t)⁻¹ (inv_pos.mpr hst) (fun y : Space3 => ‖c.Phi y‖ ^ 2),
        smul_eq_mul, Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv]
      have hpow_t : (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * (Real.sqrt t) ^ (3 : ℝ) = t ^ (2 * c.lam + (1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (t ^ (c.lam - (1 : ℝ) / 2)) 2, ← Real.rpow_mul ht.le,
          Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        congr 1; ring
      have ht_le1 : t ^ (2 * c.lam + (1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one ht.le ht1 (by linarith [c.lam_bounds.1])
      calc b ^ 2 * (t ^ (c.lam - (1 : ℝ) / 2)) ^ 2 * ((Real.sqrt t) ^ (3 : ℝ) * P2)
          = (b ^ 2 * t ^ (2 * c.lam + (1 / 2 : ℝ))) * P2 := by rw [← hpow_t]; ring
        _ ≤ (1 * 1) * P2 := mul_le_mul_of_nonneg_right
            (mul_le_mul hb2 ht_le1 (Real.rpow_nonneg ht.le _) zero_le_one) hP2_nn
        _ = P2 := by ring
    have hind_eq : ∫ x : Space3, (Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y : Space3 => (‖y‖ ^ 4)⁻¹) x = I4 :=
      integral_indicator measurableSet_ball.compl
    have hg_eq : ∫ x : Space3, g_dom x =
        5 * (∫ x : Space3, (partialDerivScalar q (fun y => W y p) x) ^ 2) +
        5 * (∫ x : Space3, ‖XMode c b t x‖ ^ 4) +
        10 * (2 * (CU * CW_inv) ^ 2 * I4 + 2 * MW ^ 2 * ∫ x : Space3, ‖XMode c b t x‖ ^ 2) +
        5 * (CW_inv ^ 4 * I4) := by
      have ha1 : Integrable (fun x : Space3 =>
          5 * (partialDerivScalar q (fun y => W y p) x) ^ 2 + 5 * ‖XMode c b t x‖ ^ 4) volume :=
        ((hgradW_int p q).1.const_mul 5).add (hX4_int.const_mul 5)
      have ha2 : Integrable (fun x : Space3 =>
          2 * (CU * CW_inv) ^ 2 * ((Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) x) +
          2 * MW ^ 2 * ‖XMode c b t x‖ ^ 2) volume :=
        (hind_int.const_mul (2 * (CU * CW_inv) ^ 2)).add (hX2_int.const_mul (2 * MW ^ 2))
      have ha12 : Integrable (fun x : Space3 =>
          5 * (partialDerivScalar q (fun y => W y p) x) ^ 2 + 5 * ‖XMode c b t x‖ ^ 4 +
          10 * (2 * (CU * CW_inv) ^ 2 * ((Metric.ball (0 : Space3) (ρ / 2))ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) x) +
                2 * MW ^ 2 * ‖XMode c b t x‖ ^ 2)) volume :=
        ha1.add (ha2.const_mul 10)
      dsimp only [g_dom]
      rw [integral_add ha12 ((hind_int.const_mul (CW_inv ^ 4)).const_mul 5),
        integral_add ha1 (ha2.const_mul 10),
        integral_add ((hgradW_int p q).1.const_mul 5) (hX4_int.const_mul 5),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add (hind_int.const_mul (2 * (CU * CW_inv) ^ 2)) (hX2_int.const_mul (2 * MW ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hind_eq]
    have hmono := integral_mono hD_sq_int hg_int hpw_le
    rw [hg_eq] at hmono
    have hgrad_le := (hgradW_int p q).2
    dsimp [B_comp]
    nlinarith [sq_nonneg MW]
  refine ⟨fun p q => (hcomp_bound p q).1, ?_⟩
  unfold tensorNormSq
  rw [integral_finsetSum _ fun p _ =>
    integrable_finsetSum _ fun q _ => (memLp_two_iff_integrable_sq (hcomp_bound p q).1.aestronglyMeasurable).mp (hcomp_bound p q).1]
  have hsum_le : ∑ p : Fin 3, ∫ x : Space3, ∑ q : Fin 3, (defectTensor c (θ.dilate ρ) b t x p q) ^ 2 ≤
      ∑ _p : Fin 3, (3 * B_comp) := by
    refine Finset.sum_le_sum fun p _ => ?_
    rw [integral_finsetSum _ fun q _ =>
      (memLp_two_iff_integrable_sq (hcomp_bound p q).1.aestronglyMeasurable).mp (hcomp_bound p q).1]
    calc ∑ q : Fin 3, ∫ x : Space3, (defectTensor c (θ.dilate ρ) b t x p q) ^ 2
        ≤ ∑ _q : Fin 3, B_comp := Finset.sum_le_sum fun q _ => (hcomp_bound p q).2
      _ = 3 * B_comp := by simp
  have h9 : (∑ _p : Fin 3, (3 * B_comp)) = 9 * B_comp := by simp; ring
  linarith

/-- Uniform `L²(ℝ³)` bound on the cross-interaction tensor `V_k ⊗ V_l` for distinct centers `k ≠ l`. -/
lemma cross_approxProfile_uniform_L2_bound (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) {k l : Fin m} (hkl : k ≠ l) :
    ∃ C_cross : ℝ, 0 < C_cross ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ), 0 < t → t ≤ 1 →
        ∀ p q : Fin 3,
          MemLp (fun x : Space3 =>
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) 2 volume ∧
          ∫ x : Space3,
            (outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 ≤ C_cross := by
  rcases approxProfile_pointwise_bound c θ (cfg.radii_pos k) with ⟨Ck, hCk, hVk⟩
  rcases approxProfile_pointwise_bound c θ (cfg.radii_pos l) with ⟨Cl, hCl, hVl⟩
  rcases LaneA.exists_min_center_sep cfg with ⟨d_sep, hd_sep_pos, hd_sep⟩
  have hdist_kl : d_sep ≤ dist (cfg.centers k) (cfg.centers l) := hd_sep k l hkl
  let r0 : ℝ := d_sep / 2
  have hr0_pos : 0 < r0 := half_pos hd_sep_pos
  have hI2_int : IntegrableOn (fun y : Space3 => (‖y‖ ^ 2)⁻¹) (Metric.ball (0 : Space3) r0) :=
    integrableOn_inv_norm_sq_ball hr0_pos
  have hI4_int : IntegrableOn (fun y : Space3 => (‖y‖ ^ 4)⁻¹) (Metric.ball (0 : Space3) r0)ᶜ :=
    integrableOn_inv_norm_pow4_compl_ball hr0_pos
  let I2 : ℝ := ∫ y in Metric.ball (0 : Space3) r0, (‖y‖ ^ 2)⁻¹
  let I4 : ℝ := ∫ y in (Metric.ball (0 : Space3) r0)ᶜ, (‖y‖ ^ 4)⁻¹
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => by positivity
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ => by positivity
  let C_cross : ℝ := 2 * (Ck * Cl) ^ 2 * (r0 ^ (-(2 : ℝ)) * I2 + I4) + 1
  refine ⟨C_cross, by positivity, fun b t ht ht1 p q => ?_⟩
  have hcont : Continuous (fun x : Space3 =>
      outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
        (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) := by
    unfold outerProd
    have h1 : Continuous (fun x : Space3 =>
        approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)) :=
      (LaneA.continuous_approxProfile c θ (cfg.radii_pos k) (b k).1 t).comp
        (continuous_id.sub continuous_const)
    have h2 : Continuous (fun x : Space3 =>
        approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) :=
      (LaneA.continuous_approxProfile c θ (cfg.radii_pos l) (b l).1 t).comp
        (continuous_id.sub continuous_const)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp h1).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp h2)
  let dom_k : Space3 → ℝ := fun x =>
    (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) *
      ((Metric.ball (0 : Space3) r0).indicator (fun y => (‖y‖ ^ 2)⁻¹) (x - cfg.centers k)) +
    (Ck * Cl) ^ 2 *
      ((Metric.ball (0 : Space3) r0)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) (x - cfg.centers k))
  let dom_l : Space3 → ℝ := fun x =>
    (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) *
      ((Metric.ball (0 : Space3) r0).indicator (fun y => (‖y‖ ^ 2)⁻¹) (x - cfg.centers l)) +
    (Ck * Cl) ^ 2 *
      ((Metric.ball (0 : Space3) r0)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) (x - cfg.centers l))
  have hdom_int : ∀ z0 : Space3,
      Integrable (fun x : Space3 =>
        (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) *
          ((Metric.ball (0 : Space3) r0).indicator (fun y => (‖y‖ ^ 2)⁻¹) (x - z0)) +
        (Ck * Cl) ^ 2 *
          ((Metric.ball (0 : Space3) r0)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) (x - z0))) volume ∧
      ∫ x : Space3,
        ((Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) *
          ((Metric.ball (0 : Space3) r0).indicator (fun y => (‖y‖ ^ 2)⁻¹) (x - z0)) +
        (Ck * Cl) ^ 2 *
          ((Metric.ball (0 : Space3) r0)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) (x - z0))) =
        (Ck * Cl) ^ 2 * (r0 ^ (-(2 : ℝ)) * I2 + I4) := by
    intro z0
    have h1 : Integrable (fun x : Space3 => (Metric.ball (0 : Space3) r0).indicator (fun y => (‖y‖ ^ 2)⁻¹) (x - z0)) volume :=
      ((integrable_indicator_iff measurableSet_ball).mpr hI2_int).comp_sub_right z0
    have h2 : Integrable (fun x : Space3 => (Metric.ball (0 : Space3) r0)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) (x - z0)) volume :=
      ((integrable_indicator_iff measurableSet_ball.compl).mpr hI4_int).comp_sub_right z0
    refine ⟨(h1.const_mul _).add (h2.const_mul _), ?_⟩
    rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self _ z0, integral_sub_right_eq_self _ z0,
      integral_indicator measurableSet_ball, integral_indicator measurableSet_ball.compl]
    dsimp [I2, I4]; ring
  have hpw : ∀ᵐ x : Space3,
      (outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
        (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 ≤
        dom_k x + dom_l x := by
    have hne_k : ∀ᵐ x : Space3, x ≠ cfg.centers k := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (cfg.centers k)
    have hne_l : ∀ᵐ x : Space3, x ≠ cfg.centers l := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (cfg.centers l)
    filter_upwards [hne_k, hne_l] with x hxk_ne hxl_ne
    have hcoord : ∀ (v : Space3) (r : Fin 3), |v r| ≤ ‖v‖ := fun v r => PiLp.norm_apply_le v r
    have hprod : (outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
        (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 ≤
        ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 *
        ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2 := by
      unfold outerProd; rw [mul_pow]
      exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord _ p) 2)
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord _ q) 2) (sq_nonneg _) (sq_nonneg _)
    have hbk : |(b k).1| ≤ 1 := abs_le.mpr (b k).2
    have hbl : |(b l).1| ≤ 1 := abs_le.mpr (b l).2
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hdom_nn : ∀ z0 : Space3, 0 ≤ (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) *
          ((Metric.ball (0 : Space3) r0).indicator (fun y => (‖y‖ ^ 2)⁻¹) (x - z0)) +
        (Ck * Cl) ^ 2 *
          ((Metric.ball (0 : Space3) r0)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) (x - z0)) := fun z0 =>
      add_nonneg (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _))
        (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _))
    have hnk : 0 < ‖x - cfg.centers k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxk_ne)
    have hnl : 0 < ‖x - cfg.centers l‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxl_ne)
    have hVk2 : ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 ≤
        Ck ^ 2 * (‖x - cfg.centers k‖ ^ 2)⁻¹ := by
      have hden : ‖x - cfg.centers k‖ ≤ Real.sqrt t + ‖x - cfg.centers k‖ := by linarith [hst]
      have h1 := (hVk (b k).1 hbk t ht ht1 (x - cfg.centers k)).trans
        (div_le_div_of_nonneg_left hCk.le hnk hden)
      calc ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2
          ≤ (Ck / ‖x - cfg.centers k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = Ck ^ 2 * (‖x - cfg.centers k‖ ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    have hVl2 : ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2 ≤
        Cl ^ 2 * (‖x - cfg.centers l‖ ^ 2)⁻¹ := by
      have hden : ‖x - cfg.centers l‖ ≤ Real.sqrt t + ‖x - cfg.centers l‖ := by linarith [hst]
      have h1 := (hVl (b l).1 hbl t ht ht1 (x - cfg.centers l)).trans
        (div_le_div_of_nonneg_left hCl.le hnl hden)
      calc ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2
          ≤ (Cl / ‖x - cfg.centers l‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = Cl ^ 2 * (‖x - cfg.centers l‖ ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    have hr0_neg2 : r0 ^ (-(2 : ℝ)) = (r0 ^ 2)⁻¹ := by
      rw [Real.rpow_neg hr0_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    by_cases hxk : ‖x - cfg.centers k‖ < r0
    · have hxl : r0 ≤ ‖x - cfg.centers l‖ := by
        have htri := dist_triangle (cfg.centers k) x (cfg.centers l)
        rw [dist_comm (cfg.centers k) x, dist_eq_norm x (cfg.centers k),
          dist_eq_norm x (cfg.centers l)] at htri
        dsimp [r0] at hxk ⊢; linarith [hdist_kl]
      have hmem : x - cfg.centers k ∈ Metric.ball (0 : Space3) r0 := by
        simpa [Metric.mem_ball, dist_zero_right] using hxk
      have hVl2_r0 : ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2 ≤
          Cl ^ 2 * r0 ^ (-(2 : ℝ)) := by
        rw [hr0_neg2]
        exact hVl2.trans (mul_le_mul_of_nonneg_left
          (inv_anti₀ (sq_pos_of_pos hr0_pos) (pow_le_pow_left₀ hr0_pos.le hxl 2)) (sq_nonneg _))
      have hprod_le : ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 *
          ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2 ≤
          (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) * (‖x - cfg.centers k‖ ^ 2)⁻¹ := by
        calc ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 *
              ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2
            ≤ (Ck ^ 2 * (‖x - cfg.centers k‖ ^ 2)⁻¹) * (Cl ^ 2 * r0 ^ (-(2 : ℝ))) :=
              mul_le_mul hVk2 hVl2_r0 (sq_nonneg _) (by positivity)
          _ = (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) * (‖x - cfg.centers k‖ ^ 2)⁻¹ := by ring
      have hdomk_ge : (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) * (‖x - cfg.centers k‖ ^ 2)⁻¹ ≤ dom_k x := by
        dsimp [dom_k]
        rw [Set.indicator_of_mem hmem]
        have hnn2 : 0 ≤ (Ck * Cl) ^ 2 *
            (Metric.ball (0 : Space3) r0)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) (x - cfg.centers k) :=
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
        linarith
      linarith [hdom_nn (cfg.centers l)]
    · by_cases hxl : ‖x - cfg.centers l‖ < r0
      · push Not at hxk
        have hmem : x - cfg.centers l ∈ Metric.ball (0 : Space3) r0 := by
          simpa [Metric.mem_ball, dist_zero_right] using hxl
        have hVk2_r0 : ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 ≤
            Ck ^ 2 * r0 ^ (-(2 : ℝ)) := by
          rw [hr0_neg2]
          exact hVk2.trans (mul_le_mul_of_nonneg_left
            (inv_anti₀ (sq_pos_of_pos hr0_pos) (pow_le_pow_left₀ hr0_pos.le hxk 2)) (sq_nonneg _))
        have hprod_le : ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 *
            ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2 ≤
            (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) * (‖x - cfg.centers l‖ ^ 2)⁻¹ := by
          calc ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 *
                ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2
              ≤ (Ck ^ 2 * r0 ^ (-(2 : ℝ))) * (Cl ^ 2 * (‖x - cfg.centers l‖ ^ 2)⁻¹) :=
                mul_le_mul hVk2_r0 hVl2 (sq_nonneg _) (by positivity)
            _ = (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) * (‖x - cfg.centers l‖ ^ 2)⁻¹ := by ring
        have hdoml_ge : (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) * (‖x - cfg.centers l‖ ^ 2)⁻¹ ≤ dom_l x := by
          dsimp [dom_l]
          rw [Set.indicator_of_mem hmem]
          have hnn2 : 0 ≤ (Ck * Cl) ^ 2 *
              (Metric.ball (0 : Space3) r0)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹) (x - cfg.centers l) :=
            mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
          linarith
        linarith [hdom_nn (cfg.centers k)]
      · push Not at hxk hxl
        have hmem_k : x - cfg.centers k ∈ (Metric.ball (0 : Space3) r0)ᶜ := by
          simpa [Metric.mem_ball, dist_zero_right] using hxk
        have hmem_l : x - cfg.centers l ∈ (Metric.ball (0 : Space3) r0)ᶜ := by
          simpa [Metric.mem_ball, dist_zero_right] using hxl
        have ham : (‖x - cfg.centers k‖ ^ 2)⁻¹ * (‖x - cfg.centers l‖ ^ 2)⁻¹ ≤
            (‖x - cfg.centers k‖ ^ 4)⁻¹ + (‖x - cfg.centers l‖ ^ 4)⁻¹ := by
          have h1 : (‖x - cfg.centers k‖ ^ 4)⁻¹ = ((‖x - cfg.centers k‖ ^ 2)⁻¹) ^ 2 := by ring
          have h2 : (‖x - cfg.centers l‖ ^ 4)⁻¹ = ((‖x - cfg.centers l‖ ^ 2)⁻¹) ^ 2 := by ring
          rw [h1, h2]
          nlinarith [sq_nonneg ((‖x - cfg.centers k‖ ^ 2)⁻¹ - (‖x - cfg.centers l‖ ^ 2)⁻¹)]
        have hprod_le : ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 *
            ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2 ≤
            (Ck * Cl) ^ 2 * (‖x - cfg.centers k‖ ^ 4)⁻¹ + (Ck * Cl) ^ 2 * (‖x - cfg.centers l‖ ^ 4)⁻¹ := by
          calc ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ^ 2 *
                ‖approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)‖ ^ 2
              ≤ (Ck ^ 2 * (‖x - cfg.centers k‖ ^ 2)⁻¹) * (Cl ^ 2 * (‖x - cfg.centers l‖ ^ 2)⁻¹) :=
                mul_le_mul hVk2 hVl2 (sq_nonneg _) (by positivity)
            _ = (Ck * Cl) ^ 2 * ((‖x - cfg.centers k‖ ^ 2)⁻¹ * (‖x - cfg.centers l‖ ^ 2)⁻¹) := by ring
            _ ≤ (Ck * Cl) ^ 2 * ((‖x - cfg.centers k‖ ^ 4)⁻¹ + (‖x - cfg.centers l‖ ^ 4)⁻¹) :=
                mul_le_mul_of_nonneg_left ham (by positivity)
            _ = (Ck * Cl) ^ 2 * (‖x - cfg.centers k‖ ^ 4)⁻¹ + (Ck * Cl) ^ 2 * (‖x - cfg.centers l‖ ^ 4)⁻¹ := by ring
        have hdomk_ge : (Ck * Cl) ^ 2 * (‖x - cfg.centers k‖ ^ 4)⁻¹ ≤ dom_k x := by
          dsimp [dom_k]; rw [Set.indicator_of_mem hmem_k]
          have hnn1 : 0 ≤ (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) *
              (Metric.ball (0 : Space3) r0).indicator (fun y => (‖y‖ ^ 2)⁻¹) (x - cfg.centers k) :=
            mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
          linarith
        have hdoml_ge : (Ck * Cl) ^ 2 * (‖x - cfg.centers l‖ ^ 4)⁻¹ ≤ dom_l x := by
          dsimp [dom_l]; rw [Set.indicator_of_mem hmem_l]
          have hnn1 : 0 ≤ (Ck * Cl) ^ 2 * r0 ^ (-(2 : ℝ)) *
              (Metric.ball (0 : Space3) r0).indicator (fun y => (‖y‖ ^ 2)⁻¹) (x - cfg.centers l) :=
            mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
          linarith
        linarith
  have hint_dom : Integrable (fun x : Space3 => dom_k x + dom_l x) volume :=
    (hdom_int (cfg.centers k)).1.add (hdom_int (cfg.centers l)).1
  have hint_sq : Integrable (fun x : Space3 =>
      (outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
        (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2) volume :=
    hint_dom.mono' (hcont.pow 2).aestronglyMeasurable (by
      filter_upwards [hpw] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨(memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hint_sq, ?_⟩
  have hmono := integral_mono_ae hint_sq hint_dom hpw
  rw [integral_add (hdom_int (cfg.centers k)).1 (hdom_int (cfg.centers l)).1,
    (hdom_int (cfg.centers k)).2, (hdom_int (cfg.centers l)).2] at hmono
  dsimp [C_cross]; linarith

/-- Uniform global `L²(ℝ³)` bound on `multiDefectTensor c θ cfg b t` over all `b ∈ [-1, 1]^m`
and `0 < t ≤ 1`. -/
lemma multiDefectTensor_uniform_L2_bound (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ), 0 < t → t ≤ 1 →
        (∀ p q : Fin 3, MemLp (fun x : Space3 => multiDefectTensor c θ cfg b t x p q) 2 volume) ∧
        ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b t x) ≤ C_D := by
  classical
  choose C_s hCs_pos hCs using fun k : Fin m => singleDefectTensor_uniform_L2_bound c θ (cfg.radii_pos k)
  have hcross_all : ∀ k l : Fin m, ∃ Ckl : ℝ, 0 < Ckl ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ), 0 < t → t ≤ 1 → ∀ p q : Fin 3,
        MemLp (fun x : Space3 =>
          if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) 2 volume ∧
        ∫ x : Space3,
          (if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 ≤ Ckl := by
    intro k l
    by_cases hkl : k = l
    · refine ⟨1, one_pos, fun _ _ _ _ _ _ => ?_⟩
      simp [hkl]
    · rcases cross_approxProfile_uniform_L2_bound c θ cfg hkl with ⟨Ckl, hCkl, hbd⟩
      refine ⟨Ckl, hCkl, fun b t ht ht1 p q => ?_⟩
      simpa [hkl] using hbd b t ht ht1 p q
  choose C_cr hCcr_pos hCcr using hcross_all
  let B_tot : ℝ := 2 * ((m : ℝ) * (∑ k : Fin m, C_s k) +
      ((m : ℝ) ^ 2) * (∑ k : Fin m, ∑ l : Fin m, C_cr k l)) + 1
  refine ⟨9 * B_tot + 1, by
    have h1 : 0 ≤ ∑ k : Fin m, C_s k := Finset.sum_nonneg fun k _ => (hCs_pos k).le
    have h2 : 0 ≤ ∑ k : Fin m, ∑ l : Fin m, C_cr k l :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => (hCcr_pos k l).le
    positivity, fun b t ht ht1 => ?_⟩
  have hcomp : ∀ p q : Fin 3,
      MemLp (fun x : Space3 => multiDefectTensor c θ cfg b t x p q) 2 volume ∧
      ∫ x : Space3, (multiDefectTensor c θ cfg b t x p q) ^ 2 ≤ B_tot := by
    intro p q
    have hS1_mem : ∀ k : Fin m, MemLp (fun x : Space3 =>
        defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q) 2 volume := fun k =>
      ((hCs k (b k).1 (abs_le.mpr (b k).2) t ht ht1).1 p q).comp_measurePreserving
        (measurePreserving_sub_right volume (cfg.centers k))
    have hS1_sum : MemLp (fun x : Space3 =>
        ∑ k : Fin m, defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q) 2 volume := by
      have h := memLp_finsetSum Finset.univ fun k _ => hS1_mem k
      simpa [Finset.sum_apply] using h
    have hS2_sum : MemLp (fun x : Space3 =>
        ∑ k : Fin m, ∑ l : Fin m,
          if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) 2 volume := by
      have h := memLp_finsetSum Finset.univ fun k _ =>
        memLp_finsetSum Finset.univ fun l _ => (hCcr k l b t ht ht1 p q).1
      simpa [Finset.sum_apply] using h
    have htot_mem : MemLp (fun x : Space3 => multiDefectTensor c θ cfg b t x p q) 2 volume := by
      unfold multiDefectTensor
      exact hS1_sum.add hS2_sum
    refine ⟨htot_mem, ?_⟩
    -- Cauchy-Schwarz for finite sums: `(∑_{i ∈ s} a i)² ≤ s.card * ∑_{i ∈ s} (a i)²`
    have hcs_fin : ∀ (s : Finset (Fin m)) (a : Fin m → ℝ),
        (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
      intro s a
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
      simpa using h
    have hpw : ∀ x : Space3,
        (multiDefectTensor c θ cfg b t x p q) ^ 2 ≤
          2 * ((m : ℝ) * ∑ k : Fin m, (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q) ^ 2) +
          2 * ((m : ℝ) ^ 2 * ∑ k : Fin m, ∑ l : Fin m,
            (if k = l then (0 : ℝ) else
              outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
                (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2) := by
      intro x
      unfold multiDefectTensor
      set A := ∑ k : Fin m, defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q
      set B := ∑ k : Fin m, ∑ l : Fin m,
          if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q
      have hAB : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
      have hA : A ^ 2 ≤ (m : ℝ) * ∑ k : Fin m,
          (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q) ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using hcs_fin Finset.univ
          (fun k : Fin m => defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q)
      have hB1 : B ^ 2 ≤ (m : ℝ) * ∑ k : Fin m,
          (∑ l : Fin m, if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using hcs_fin Finset.univ (fun k : Fin m =>
          ∑ l : Fin m, if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q)
      have hB2 : ∀ k : Fin m,
          (∑ l : Fin m, if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 ≤
          (m : ℝ) * ∑ l : Fin m, (if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 := fun k => by
        simpa [Finset.card_univ, Fintype.card_fin] using hcs_fin Finset.univ (fun l : Fin m =>
          if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q)
      have hB : B ^ 2 ≤ (m : ℝ) ^ 2 * ∑ k : Fin m, ∑ l : Fin m,
          (if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 := by
        calc B ^ 2
            ≤ (m : ℝ) * ∑ k : Fin m, (m : ℝ) * ∑ l : Fin m,
                (if k = l then (0 : ℝ) else
                  outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
                    (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 :=
              hB1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hB2 k) (Nat.cast_nonneg m))
          _ = (m : ℝ) ^ 2 * ∑ k : Fin m, ∑ l : Fin m,
                (if k = l then (0 : ℝ) else
                  outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
                    (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 := by
              rw [← Finset.mul_sum]; ring
      linarith
    have hint_lhs : Integrable (fun x : Space3 => (multiDefectTensor c θ cfg b t x p q) ^ 2) volume :=
      (memLp_two_iff_integrable_sq htot_mem.aestronglyMeasurable).mp htot_mem
    have hint_s1 : ∀ k : Fin m, Integrable (fun x : Space3 =>
        (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q) ^ 2) volume := fun k =>
      (memLp_two_iff_integrable_sq (hS1_mem k).aestronglyMeasurable).mp (hS1_mem k)
    have hint_s2 : ∀ k l : Fin m, Integrable (fun x : Space3 =>
        (if k = l then (0 : ℝ) else
          outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
            (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2) volume := fun k l =>
      (memLp_two_iff_integrable_sq (hCcr k l b t ht ht1 p q).1.aestronglyMeasurable).mp (hCcr k l b t ht ht1 p q).1
    have hint_rhs1 : Integrable (fun x : Space3 =>
        2 * ((m : ℝ) * ∑ k : Fin m, (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q) ^ 2)) volume :=
      ((integrable_finsetSum _ fun k _ => hint_s1 k).const_mul _).const_mul 2
    have hint_rhs2 : Integrable (fun x : Space3 =>
        2 * ((m : ℝ) ^ 2 * ∑ k : Fin m, ∑ l : Fin m,
          (if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2)) volume :=
      ((integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_s2 k l).const_mul _).const_mul 2
    have hint_rhs_sum : Integrable (fun x : Space3 =>
        2 * ((m : ℝ) * ∑ k : Fin m, (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q) ^ 2) +
        2 * ((m : ℝ) ^ 2 * ∑ k : Fin m, ∑ l : Fin m,
          (if k = l then (0 : ℝ) else
            outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
              (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2)) volume :=
      hint_rhs1.add hint_rhs2
    have hmono := integral_mono hint_lhs hint_rhs_sum hpw
    rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => hint_s1 k,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_s2 k l] at hmono
    have hbound1 : ∑ k : Fin m, ∫ x : Space3,
        (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k) p q) ^ 2 ≤
        ∑ k : Fin m, C_s k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_sub_right_eq_self
        (fun y : Space3 => (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t y p q) ^ 2)
        (cfg.centers k)]
      have htot_k := (hCs k (b k).1 (abs_le.mpr (b k).2) t ht ht1).2
      have hle_t : ∀ y : Space3, (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t y p q) ^ 2 ≤
          tensorNormSq (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t y) := fun y => by
        unfold tensorNormSq
        have h1 : (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t y p q) ^ 2 ≤
            ∑ q' : Fin 3, (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t y p q') ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
        have h2 : ∑ q' : Fin 3, (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t y p q') ^ 2 ≤
            ∑ p' : Fin 3, ∑ q' : Fin 3, (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t y p' q') ^ 2 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
        exact h1.trans h2
      have hint_t : Integrable (fun y : Space3 =>
          tensorNormSq (defectTensor c (θ.dilate (cfg.radii k)) (b k).1 t y)) volume := by
        unfold tensorNormSq
        exact integrable_finsetSum _ fun p' _ => integrable_finsetSum _ fun q' _ =>
          (memLp_two_iff_integrable_sq ((hCs k (b k).1 (abs_le.mpr (b k).2) t ht ht1).1 p' q').aestronglyMeasurable).mp
            ((hCs k (b k).1 (abs_le.mpr (b k).2) t ht ht1).1 p' q')
      exact (integral_mono
        ((memLp_two_iff_integrable_sq ((hCs k (b k).1 (abs_le.mpr (b k).2) t ht ht1).1 p q).aestronglyMeasurable).mp
          ((hCs k (b k).1 (abs_le.mpr (b k).2) t ht ht1).1 p q)) hint_t hle_t).trans htot_k
    have hbound2 : ∑ k : Fin m, ∫ x : Space3, ∑ l : Fin m,
        (if k = l then (0 : ℝ) else
          outerProd (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k))
            (approxProfile c (θ.dilate (cfg.radii l)) (b l).1 t (x - cfg.centers l)) p q) ^ 2 ≤
        ∑ k : Fin m, ∑ l : Fin m, C_cr k l := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hint_s2 k l]
      exact Finset.sum_le_sum fun l _ => (hCcr k l b t ht ht1 p q).2
    dsimp [B_tot]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
  refine ⟨fun p q => (hcomp p q).1, ?_⟩
  unfold tensorNormSq
  rw [integral_finsetSum _ fun p _ =>
    integrable_finsetSum _ fun q _ => (memLp_two_iff_integrable_sq (hcomp p q).1.aestronglyMeasurable).mp (hcomp p q).1]
  have hsum_le : ∑ p : Fin 3, ∫ x : Space3, ∑ q : Fin 3, (multiDefectTensor c θ cfg b t x p q) ^ 2 ≤
      ∑ _p : Fin 3, (3 * B_tot) := by
    refine Finset.sum_le_sum fun p _ => ?_
    rw [integral_finsetSum _ fun q _ =>
      (memLp_two_iff_integrable_sq (hcomp p q).1.aestronglyMeasurable).mp (hcomp p q).1]
    calc ∑ q : Fin 3, ∫ x : Space3, (multiDefectTensor c θ cfg b t x p q) ^ 2
        ≤ ∑ _q : Fin 3, B_tot := Finset.sum_le_sum fun q _ => (hcomp p q).2
      _ = 3 * B_tot := by simp
  have h9 : (∑ _p : Fin 3, (3 * B_tot)) = 9 * B_tot := by simp; ring
  linarith

/-- Uniform convergence of the rescaled multi-center drift `r • V_b(r² s, x_i + r y) → u_*(s, y)`
on `[s_min, 1] × closedBall 0 R` as `r ↓ 0` (uniformly over `b ∈ [-1, 1]^m`). -/
lemma multiApproxProfile_rescaled_tendsto (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) (i : Fin m)
    {s_min R : ℝ} (hs_min : 0 < s_min) (hR : 0 < R) :
    ∀ δ : ℝ, 0 < δ → ∃ r0 : ℝ, 0 < r0 ∧
      ∀ (r : ℝ), 0 < r → r < r0 →
        ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (s : ℝ), s_min ≤ s → s ≤ 1 →
          ∀ y ∈ Metric.closedBall (0 : Space3) R,
            ‖r • multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i + r • y) - uStar c s y‖ < δ := by
  classical
  rcases LaneA.exists_min_center_sep cfg with ⟨d_sep, hd_sep_pos, hd_sep⟩
  choose C_k hCk_pos hCk using fun k : Fin m => approxProfile_pointwise_bound c θ (cfg.radii_pos k)
  obtain ⟨MPhi, hMPhi⟩ := (isCompact_closedBall (0 : Space3) (R / Real.sqrt s_min)).exists_bound_of_continuousOn
    c.Phi_smooth.continuous.continuousOn
  let MPhi' : ℝ := max MPhi 0 + 1
  let C_other : ℝ := (∑ k : Fin m, C_k k) * (2 / d_sep) + 1
  have hC_other_pos : 0 < C_other := by
    have h1 : 0 ≤ ∑ k : Fin m, C_k k := Finset.sum_nonneg fun k _ => (hCk_pos k).le
    positivity
  intro δ hδ
  have h2lam : 0 < 2 * c.lam := by linarith [c.lam_bounds.1]
  let r_cut : ℝ := min (cfg.radii i / (2 * R)) (d_sep / (2 * R))
  let r_phi : ℝ := (δ / (2 * MPhi' * s_min ^ (c.lam - (1 / 2 : ℝ)))) ^ (1 / (2 * c.lam))
  let r_rem : ℝ := δ / (2 * C_other)
  let r0 : ℝ := min (min r_cut 1) (min r_phi r_rem)
  have hr_cut_pos : 0 < r_cut := lt_min (by positivity [cfg.radii_pos i]) (by positivity)
  have hr_phi_pos : 0 < r_phi := Real.rpow_pos_of_pos (by
    have hs_pow : 0 < s_min ^ (c.lam - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs_min _
    positivity) _
  have hr_rem_pos : 0 < r_rem := by positivity
  refine ⟨r0, lt_min (lt_min hr_cut_pos one_pos) (lt_min hr_phi_pos hr_rem_pos),
    fun r hr hr0 b s hs_ge hs_le1 y hy => ?_⟩
  have hr_le1 : r < 1 := hr0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs_pos : 0 < s := lt_of_lt_of_le hs_min hs_ge
  have hr2s_pos : 0 < r ^ 2 * s := by positivity
  have hr2s_le1 : r ^ 2 * s ≤ 1 := by nlinarith
  have hsqrt_eq : Real.sqrt (r ^ 2 * s) = r * Real.sqrt s := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  -- Split `multiApproxProfile` into center `i` and centers `k ≠ i`
  have hsplit : r • multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i + r • y) - uStar c s y =
      (r • approxProfile c (θ.dilate (cfg.radii i)) (b i).1 (r ^ 2 * s) (r • y) - uStar c s y) +
      ∑ k ∈ Finset.univ.erase i,
        r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i + r • y - cfg.centers k) := by
    unfold multiApproxProfile
    rw [Finset.smul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hsimp_i : cfg.centers i + r • y - cfg.centers i = r • y := by abel
    rw [hsimp_i]
    abel
  rw [hsplit]
  -- Bound center `i`: `r • uStar(r² s, r y) = uStar(s, y)`, `W_i(r y) = 0`, `r • XMode = O(r^{2λ})`
  have hy_le : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hry_lt : ‖r • y‖ < cfg.radii i / 2 := by
    have hr_c : r < cfg.radii i / (2 * R) :=
      hr0.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖y‖ ≤ r * R := mul_le_mul_of_nonneg_left hy_le hr.le
      _ < (cfg.radii i / (2 * R)) * R := mul_lt_mul_of_pos_right hr_c hR
      _ = cfg.radii i / 2 := by field_simp [hR.ne']
  have hWi0 : cutoffTail c.U0 (θ.dilate (cfg.radii i)) (r • y) = 0 :=
    cutoffTail_eq_zero_inner_loc c θ (cfg.radii_pos i) hry_lt
  have huStar_eq : r • uStar c (r ^ 2 * s) (r • y) = uStar c s y := by
    unfold uStar
    rw [hsqrt_eq, mul_inv, smul_smul, smul_smul]
    have h1 : r * (r⁻¹ * (Real.sqrt s)⁻¹) = (Real.sqrt s)⁻¹ := by field_simp [hr.ne']
    have h2 : r⁻¹ * (Real.sqrt s)⁻¹ * r = (Real.sqrt s)⁻¹ := by field_simp [hr.ne']
    rw [h1, h2]
  have hcenter_i : ‖r • approxProfile c (θ.dilate (cfg.radii i)) (b i).1 (r ^ 2 * s) (r • y) - uStar c s y‖ < δ / 2 := by
    have heq : r • approxProfile c (θ.dilate (cfg.radii i)) (b i).1 (r ^ 2 * s) (r • y) - uStar c s y =
        r • XMode c (b i).1 (r ^ 2 * s) (r • y) := by
      unfold approxProfile
      rw [hWi0, sub_zero, smul_add, huStar_eq]
      abel
    rw [heq]
    unfold XMode
    rw [hsqrt_eq, mul_inv, smul_smul, smul_smul]
    have harg : r⁻¹ * (Real.sqrt s)⁻¹ * r = (Real.sqrt s)⁻¹ := by field_simp [hr.ne']
    rw [harg, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hr2s_pos _)]
    have hcoeff : r * ((r ^ 2 * s) ^ (c.lam - (1 / 2 : ℝ))) = r ^ (2 * c.lam) * s ^ (c.lam - (1 / 2 : ℝ)) := by
      calc r * ((r ^ 2 * s) ^ (c.lam - (1 / 2 : ℝ)))
          = r ^ (1 : ℝ) * ((r ^ (2 : ℝ)) ^ (c.lam - (1 / 2 : ℝ)) * s ^ (c.lam - (1 / 2 : ℝ))) := by
            rw [Real.rpow_one, Real.mul_rpow (sq_nonneg r) hs_pos.le,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ = (r ^ (1 : ℝ) * r ^ (2 * (c.lam - (1 / 2 : ℝ)))) * s ^ (c.lam - (1 / 2 : ℝ)) := by
            rw [← Real.rpow_mul hr.le]; ring
        _ = r ^ (1 + 2 * (c.lam - (1 / 2 : ℝ))) * s ^ (c.lam - (1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr]
        _ = r ^ (2 * c.lam) * s ^ (c.lam - (1 / 2 : ℝ)) := by congr 2; ring
    have hPhi_bd : ‖c.Phi ((Real.sqrt s)⁻¹ • y)‖ ≤ MPhi' := by
      have hmem : (Real.sqrt s)⁻¹ • y ∈ Metric.closedBall (0 : Space3) (R / Real.sqrt s_min) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s))]
        have hsq : Real.sqrt s_min ≤ Real.sqrt s := Real.sqrt_le_sqrt hs_ge
        calc (Real.sqrt s)⁻¹ * ‖y‖ ≤ (Real.sqrt s_min)⁻¹ * R :=
              mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr hs_min) hsq) hy_le (norm_nonneg _) (by positivity)
          _ = R / Real.sqrt s_min := by rw [div_eq_inv_mul]
      have h1 := hMPhi _ hmem
      dsimp [MPhi']; linarith [le_max_left MPhi 0]
    have hs_pow_le : s ^ (c.lam - (1 / 2 : ℝ)) ≤ s_min ^ (c.lam - (1 / 2 : ℝ)) := by
      rw [show c.lam - (1 / 2 : ℝ) = -((1 / 2 : ℝ) - c.lam) by ring,
        Real.rpow_neg hs_pos.le, Real.rpow_neg hs_min.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hs_min _)
        (Real.rpow_le_rpow hs_min.le hs_ge (by linarith [c.lam_bounds.2]))
    have hr_lt_phi : r ^ (2 * c.lam) < δ / (2 * MPhi' * s_min ^ (c.lam - (1 / 2 : ℝ))) := by
      have hlt : r < r_phi := hr0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hpow := Real.rpow_lt_rpow hr.le hlt h2lam
      have heq_phi : r_phi ^ (2 * c.lam) = δ / (2 * MPhi' * s_min ^ (c.lam - (1 / 2 : ℝ))) := by
        dsimp [r_phi]
        rw [← Real.rpow_mul (by
          have : 0 < s_min ^ (c.lam - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs_min _
          positivity), one_div_mul_cancel h2lam.ne', Real.rpow_one]
      rwa [heq_phi] at hpow
    have hbi : |(b i).1| ≤ 1 := abs_le.mpr (b i).2
    have h1 : r * (|(b i).1| * (r ^ 2 * s) ^ (c.lam - (1 / 2 : ℝ))) * ‖c.Phi ((Real.sqrt s)⁻¹ • y)‖ ≤
        r ^ (2 * c.lam) * s_min ^ (c.lam - (1 / 2 : ℝ)) * MPhi' := by
      have hca : r * (|(b i).1| * (r ^ 2 * s) ^ (c.lam - (1 / 2 : ℝ))) ≤
          r ^ (2 * c.lam) * s_min ^ (c.lam - (1 / 2 : ℝ)) := by
        calc r * (|(b i).1| * (r ^ 2 * s) ^ (c.lam - (1 / 2 : ℝ)))
            ≤ r * (1 * (r ^ 2 * s) ^ (c.lam - (1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbi (Real.rpow_nonneg hr2s_pos.le _)) hr.le
          _ = r ^ (2 * c.lam) * s ^ (c.lam - (1 / 2 : ℝ)) := by rw [one_mul, hcoeff]
          _ ≤ r ^ (2 * c.lam) * s_min ^ (c.lam - (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hs_pow_le (Real.rpow_nonneg hr.le _)
      exact mul_le_mul hca hPhi_bd (norm_nonneg _) (by positivity [Real.rpow_pos_of_pos hs_min (c.lam - 1/2)])
    have hprod_lt : r ^ (2 * c.lam) * s_min ^ (c.lam - (1 / 2 : ℝ)) * MPhi' < δ / 2 := by
      have hpos_m : 0 < s_min ^ (c.lam - (1 / 2 : ℝ)) * MPhi' :=
        mul_pos (Real.rpow_pos_of_pos hs_min _) (by positivity)
      calc r ^ (2 * c.lam) * s_min ^ (c.lam - (1 / 2 : ℝ)) * MPhi'
          = r ^ (2 * c.lam) * (s_min ^ (c.lam - (1 / 2 : ℝ)) * MPhi') := by ring
        _ < (δ / (2 * MPhi' * s_min ^ (c.lam - (1 / 2 : ℝ)))) * (s_min ^ (c.lam - (1 / 2 : ℝ)) * MPhi') :=
            mul_lt_mul_of_pos_right hr_lt_phi hpos_m
        _ = δ / 2 := by
            have h1 : s_min ^ (c.lam - (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hs_min _).ne'
            have h2 : MPhi' ≠ 0 := by positivity
            field_simp [h1, h2]
    exact lt_of_le_of_lt h1 hprod_lt
  -- Bound remote centers `k ≠ i`
  have hremote : ‖∑ k ∈ Finset.univ.erase i,
      r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i + r • y - cfg.centers k)‖ < δ / 2 := by
    have hsum_le : ‖∑ k ∈ Finset.univ.erase i,
        r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i + r • y - cfg.centers k)‖ ≤
        ∑ k ∈ Finset.univ.erase i, r * (C_k k * (2 / d_sep)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      have hdist_ik : d_sep ≤ ‖cfg.centers i - cfg.centers k‖ := by
        rw [← dist_eq_norm]; exact hd_sep i k hki.symm
      have hry_sep : ‖r • y‖ ≤ d_sep / 2 := by
        have hr_d : r < d_sep / (2 * R) :=
          hr0.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        calc r * ‖y‖ ≤ r * R := mul_le_mul_of_nonneg_left hy_le hr.le
          _ ≤ (d_sep / (2 * R)) * R := mul_le_mul_of_nonneg_right hr_d.le hR.le
          _ = d_sep / 2 := by field_simp [hR.ne']
      have hnorm_ge : d_sep / 2 ≤ ‖cfg.centers i + r • y - cfg.centers k‖ := by
        have hrew : cfg.centers i - cfg.centers k = (cfg.centers i + r • y - cfg.centers k) - r • y := by abel
        have htri := norm_sub_le (cfg.centers i + r • y - cfg.centers k) (r • y)
        rw [← hrew] at htri
        linarith
      have h1 := hCk k (b k).1 (abs_le.mpr (b k).2) (r ^ 2 * s) hr2s_pos hr2s_le1
        (cfg.centers i + r • y - cfg.centers k)
      have hden : d_sep / 2 ≤ Real.sqrt (r ^ 2 * s) + ‖cfg.centers i + r • y - cfg.centers k‖ := by
        linarith [Real.sqrt_nonneg (r ^ 2 * s)]
      calc ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i + r • y - cfg.centers k)‖
          ≤ C_k k / (Real.sqrt (r ^ 2 * s) + ‖cfg.centers i + r • y - cfg.centers k‖) := h1
        _ ≤ C_k k / (d_sep / 2) := div_le_div_of_nonneg_left (hCk_pos k).le (half_pos hd_sep_pos) hden
        _ = C_k k * (2 / d_sep) := by field_simp [hd_sep_pos.ne']
    have hr_lt_rem : r < δ / (2 * C_other) := hr0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsum_ub : ∑ k ∈ Finset.univ.erase i, r * (C_k k * (2 / d_sep)) ≤ r * C_other := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      have hsub : ∑ k ∈ Finset.univ.erase i, C_k k ≤ ∑ k : Fin m, C_k k :=
        Finset.sum_le_univ_sum_of_nonneg fun k => (hCk_pos k).le
      have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ 2 / d_sep)
      dsimp [C_other]; linarith
    have hlt_half : r * C_other < δ / 2 := by
      calc r * C_other < (δ / (2 * C_other)) * C_other := mul_lt_mul_of_pos_right hr_lt_rem hC_other_pos
        _ = δ / 2 := by field_simp [hC_other_pos.ne']
    exact lt_of_le_of_lt (hsum_le.trans hsum_ub) hlt_half
  calc ‖(r • approxProfile c (θ.dilate (cfg.radii i)) (b i).1 (r ^ 2 * s) (r • y) - uStar c s y) +
        ∑ k ∈ Finset.univ.erase i,
          r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i + r • y - cfg.centers k)‖
      ≤ ‖r • approxProfile c (θ.dilate (cfg.radii i)) (b i).1 (r ^ 2 * s) (r • y) - uStar c s y‖ +
        ‖∑ k ∈ Finset.univ.erase i,
          r • approxProfile c (θ.dilate (cfg.radii k)) (b k).1 (r ^ 2 * s) (cfg.centers i + r • y - cfg.centers k)‖ :=
        norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hcenter_i hremote
    _ = δ := by ring

end Section4PartB

end NavierStokesPrevalence