-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.EnergyExtension.LocalToZero
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Scalar distributional energy inequality and global energy inequalities -/

/-- Scalar distributional energy inequality on `[0, ∞)`:
`-(1/2) ∫_0^∞ θ'(t) e(t) dt + ∫_0^∞ θ(t) D(t) dt ≤ (1/2) θ(0) e₀` for all smooth compactly
supported `θ` with `θ ≥ 0` on `[0, ∞)`. -/
def StarIneq (e D : ℝ → ℝ) (e0 : ℝ) : Prop :=
  ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → (∀ t : ℝ, 0 ≤ t → 0 ≤ θ t) →
    -(1 / 2 : ℝ) * (∫ t in Set.Ioi (0 : ℝ), deriv θ t * e t) +
      ∫ t in Set.Ioi (0 : ℝ), θ t * D t ≤
    (1 / 2 : ℝ) * θ 0 * e0

/-- Smooth spatial cutoff bump on `Space3`: `1` on `closedBall 0 1`, supported in `ball 0 2`. -/
noncomputable def spaceUnitBump : ContDiffBump (0 : Space3) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Rescaling rules for `partialDerivScalar`, `gradScalar`, and `laplacianScalar`. -/
lemma partialDerivScalar_smul_arg {ψ : Space3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (c : ℝ) (i : Fin 3) (x : Space3) :
    partialDerivScalar i (fun y : Space3 => ψ (c • y)) x = c * partialDerivScalar i ψ (c • x) := by
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ (c • x)) (c • x) :=
    (hψ.differentiable (by simp) (c • x)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Space3 => c • y) (c • ContinuousLinearMap.id ℝ Space3) x :=
    (hasFDerivAt_id x).const_smul c
  have hcomp := (h1.comp x h2).fderiv
  unfold partialDerivScalar
  change (fderiv ℝ (ψ ∘ fun y : Space3 => c • y) x) (basis3 i) = _
  rw [hcomp]
  simp

lemma gradScalar_smul_arg {ψ : Space3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (x : Space3) :
    gradScalar (fun y : Space3 => ψ (c • y)) x = c • gradScalar ψ (c • x) := by
  ext i
  change partialDerivScalar i (fun y : Space3 => ψ (c • y)) x = c * partialDerivScalar i ψ (c • x)
  exact partialDerivScalar_smul_arg hψ c i x

lemma laplacianScalar_smul_arg {ψ : Space3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (x : Space3) :
    laplacianScalar (fun y : Space3 => ψ (c • y)) x = c ^ 2 * laplacianScalar ψ (c • x) := by
  unfold laplacianScalar divVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : (fun y : Space3 => gradScalar (fun z : Space3 => ψ (c • z)) y i) =
      fun y => c * partialDerivScalar i ψ (c • y) :=
    funext fun y => partialDerivScalar_smul_arg hψ c i y
  rw [hinner]
  let gi : Space3 → ℝ := fun z => partialDerivScalar i ψ z
  have hgi_cd : ContDiff ℝ ∞ gi :=
    (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).contDiff.comp (hψ.fderiv_right (m := ∞) (by simp))
  have hgi_scale : ContDiff ℝ ∞ (fun y : Space3 => gi (c • y)) :=
    hgi_cd.comp (contDiff_id.const_smul c)
  rw [partialDerivScalar_const_mul hgi_scale c i x, partialDerivScalar_smul_arg hgi_cd c i x]
  have hgi_eq : gi = fun y : Space3 => gradScalar ψ y i := rfl
  rw [hgi_eq]
  ring

/-- Derivatives and uniform bounds of `spaceUnitBump`. -/
lemma spaceUnitBump_deriv_props :
    (∀ y : Space3, ‖y‖ < 1 →
      spaceUnitBump y = 1 ∧ gradScalar spaceUnitBump y = 0 ∧ laplacianScalar spaceUnitBump y = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Space3,
      ‖gradScalar spaceUnitBump y‖ ≤ C ∧ |laplacianScalar spaceUnitBump y| ≤ C := by
  have hcd : ContDiff ℝ ∞ (spaceUnitBump : Space3 → ℝ) := spaceUnitBump.contDiff
  have hgrad_zero_lt1 : ∀ y : Space3, ‖y‖ < 1 → gradScalar spaceUnitBump y = 0 := by
    intro y hy
    have hmem : y ∈ Metric.ball (0 : Space3) 1 := by simpa using hy
    have hev : (spaceUnitBump : Space3 → ℝ) =ᶠ[𝓝 y] (fun _ : Space3 => (1 : ℝ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hz
      exact spaceUnitBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    ext i
    change fderiv ℝ (spaceUnitBump : Space3 → ℝ) y (basis3 i) = 0
    rw [hev.fderiv_eq]
    simp
  have hlap_zero_lt1 : ∀ y : Space3, ‖y‖ < 1 → laplacianScalar spaceUnitBump y = 0 := by
    intro y hy
    have hmem : y ∈ Metric.ball (0 : Space3) 1 := by simpa using hy
    unfold laplacianScalar divVec
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (fun z : Space3 => gradScalar spaceUnitBump z i) =ᶠ[𝓝 y] (fun _ : Space3 => (0 : ℝ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hz
      have hzn : ‖z‖ < 1 := by simpa using hz
      rw [hgrad_zero_lt1 z hzn]
      simp
    unfold partialDerivScalar
    rw [hev.fderiv_eq]
    simp
  have hone_lt1 : ∀ y : Space3, ‖y‖ < 1 →
      spaceUnitBump y = 1 ∧ gradScalar spaceUnitBump y = 0 ∧ laplacianScalar spaceUnitBump y = 0 := by
    intro y hy
    have hcb : y ∈ Metric.closedBall (0 : Space3) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy.le
    exact ⟨spaceUnitBump.one_of_mem_closedBall hcb, hgrad_zero_lt1 y hy, hlap_zero_lt1 y hy⟩
  have hgrad_cont : Continuous (gradScalar spaceUnitBump) :=
    continuous_gradScalar_of_smooth hcd
  have hlap_cont : Continuous (laplacianScalar spaceUnitBump) := by
    unfold laplacianScalar divVec
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have hgi_cd : ContDiff ℝ ∞ (fun z : Space3 => gradScalar spaceUnitBump z i) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).contDiff.comp (hcd.fderiv_right (m := ∞) (by simp))
    exact ((ContinuousLinearMap.apply ℝ ℝ (basis3 i)).contDiff.comp
      (hgi_cd.fderiv_right (m := ∞) (by simp))).continuous
  have hzero_out : ∀ y : Space3, y ∉ Metric.closedBall (0 : Space3) 2 →
      gradScalar spaceUnitBump y = 0 ∧ laplacianScalar spaceUnitBump y = 0 := by
    intro y hy
    have hopen : IsOpen (Metric.closedBall (0 : Space3) 2)ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hev0 : (spaceUnitBump : Space3 → ℝ) =ᶠ[𝓝 y] (fun _ : Space3 => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      have hgt : (2 : ℝ) < dist z 0 := not_le.mp (by simpa [Metric.mem_closedBall] using hz)
      exact spaceUnitBump.zero_of_le_dist hgt.le
    have hgz : ∀ w ∈ (Metric.closedBall (0 : Space3) 2)ᶜ, gradScalar spaceUnitBump w = 0 := by
      intro w hw
      have hevw : (spaceUnitBump : Space3 → ℝ) =ᶠ[𝓝 w] (fun _ : Space3 => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hw] with z hz
        have hgt : (2 : ℝ) < dist z 0 := not_le.mp (by simpa [Metric.mem_closedBall] using hz)
        exact spaceUnitBump.zero_of_le_dist hgt.le
      ext i
      change fderiv ℝ (spaceUnitBump : Space3 → ℝ) w (basis3 i) = 0
      rw [hevw.fderiv_eq]; simp
    refine ⟨hgz y hy, ?_⟩
    unfold laplacianScalar divVec
    refine Finset.sum_eq_zero fun i _ => ?_
    have hevg : (fun z : Space3 => gradScalar spaceUnitBump z i) =ᶠ[𝓝 y]
        (fun _ : Space3 => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      rw [hgz z hz]; simp
    unfold partialDerivScalar
    rw [hevg.fderiv_eq]; simp
  rcases exists_bound_of_continuous_of_support_subset_isCompact
    (isCompact_closedBall (0 : Space3) 2) hgrad_cont (fun y hy => (hzero_out y hy).1) with
    ⟨C1, hC1_nn, hC1⟩
  rcases exists_bound_of_continuous_of_support_subset_isCompact
    (isCompact_closedBall (0 : Space3) 2) hlap_cont (fun y hy => (hzero_out y hy).2) with
    ⟨C2, _, hC2⟩
  refine ⟨hone_lt1, max C1 C2, le_trans hC1_nn (le_max_left _ _), fun y => ⟨?_, ?_⟩⟩
  · exact (hC1 y).trans (le_max_left _ _)
  · simpa only [Real.norm_eq_abs] using (hC2 y).trans (le_max_right _ _)

/-- Letting `R → ∞` in `θ(t) χ(x/R)` yields the scalar distributional energy inequality. -/
lemma scalar_energy_ineq
    {u : ℝ → EnergySpace} {gradU : ℝ → Space3 → Fin 3 → Space3}
    {p : ℝ → Space3 → ℝ} {u_in : EnergySpace}
    (hE : EnergyClass u gradU p)
    (hp_meas : ∀ T : ℝ, 0 < T →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => p tx.1 tx.2) (SpaceTimeMeasure T))
    (hlei : SatisfiesLocalEnergyInequality u gradU p u_in) :
    StarIneq (fun t : ℝ => ‖u t‖ ^ 2)
      (fun t : ℝ => ∫ x : Space3, gradNormSq gradU t x) (‖u_in‖ ^ 2) := by
  intro θ hθ_cd hθ_supp hθ_nn
  rcases spaceUnitBump_deriv_props with ⟨hbump_one, Cχ, hCχ_nn, hCχ⟩
  -- Finite time horizon `T ≥ 2` such that `θ =ᶠ[𝓝 t] 0` for `t > T - 1`.
  rcases hθ_supp.isCompact.bddAbove with ⟨T0, hT0⟩
  let T : ℝ := max 2 (T0 + 2)
  have hT_pos : 0 < T := by positivity
  have hθ_zero_ev : ∀ t : ℝ, T - 1 < t → θ =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := by
    intro t ht
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds ht] with s hs
    have hs' : T - 1 < s := hs
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 : s ≤ T0 := hT0 hmem
    have h2 : T0 + 2 ≤ T := le_max_right _ _
    linarith
  have hθ_zero_ge : ∀ t : ℝ, T ≤ t → θ t = 0 ∧ deriv θ t = 0 := by
    intro t ht
    have hgt : T - 1 < t := by linarith
    have hev := hθ_zero_ev t hgt
    refine ⟨hev.self_of_nhds, ?_⟩
    rw [hev.deriv_eq, deriv_const]
  -- Bounds on `θ` and `deriv θ`.
  have hdθ_cd : ContDiff ℝ ∞ (deriv θ) := by
    have h := contDiff_infty_iff_deriv.mp hθ_cd
    exact h.2
  rcases exists_bound_of_continuous_of_support_subset_isCompact hθ_supp.isCompact hθ_cd.continuous
    (fun t ht => image_eq_zero_of_notMem_tsupport ht) with ⟨Cθ0, hCθ0_nn, hCθ0⟩
  rcases exists_bound_of_continuous_of_support_subset_isCompact hθ_supp.isCompact hdθ_cd.continuous
    (fun t ht => by
      have hev : θ =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds ht] with s hs
        exact image_eq_zero_of_notMem_tsupport hs
      rw [hev.deriv_eq, deriv_const]) with ⟨Cθ1, _, hCθ1⟩
  let Cθ : ℝ := max Cθ0 Cθ1
  have hCθ_nn : 0 ≤ Cθ := le_trans hCθ0_nn (le_max_left _ _)
  have hθ_bd : ∀ t : ℝ, |θ t| ≤ Cθ ∧ |deriv θ t| ≤ Cθ := fun t =>
    ⟨by simpa only [Real.norm_eq_abs] using (hCθ0 t).trans (le_max_left _ _),
     by simpa only [Real.norm_eq_abs] using (hCθ1 t).trans (le_max_right _ _)⟩
  rcases hE T hT_pos with ⟨r, hr_ae, hr_meas, hr_int2, hr_int3, hpr_int, hgrad_int⟩
  -- Sequence of spatial cutoffs `φ_n(t, x) = θ(t) * spaceUnitBump(((n+1)⁻¹) • x)`.
  let cSeq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let φSeq : ℕ → ℝ × Space3 → ℝ := fun n tx => θ tx.1 * spaceUnitBump (cSeq n • tx.2)
  have hineq_n : ∀ n : ℕ,
      (∫ tx : ℝ × Space3, leiIntegrand r gradU p (φSeq n) tx.1 tx.2 ∂(SpaceTimeMeasure T)) ≤
      (1 / 2 : ℝ) *
        ∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (θ 0 * spaceUnitBump (cSeq n • x)) := by
    intro n
    have hcn_pos : 0 < cSeq n := by dsimp [cSeq]; positivity
    have hφn_cd : ContDiff ℝ ∞ (φSeq n) :=
      (hθ_cd.comp contDiff_fst).mul
        (spaceUnitBump.contDiff.comp (contDiff_snd.const_smul (cSeq n)))
    have hφn_supp : HasCompactSupport (φSeq n) := by
      let K : Set (ℝ × Space3) :=
        tsupport θ ×ˢ Metric.closedBall (0 : Space3) (2 * ((n : ℝ) + 1))
      have hK : IsCompact K := hθ_supp.isCompact.prod (isCompact_closedBall _ _)
      refine HasCompactSupport.of_support_subset_isCompact hK fun tx htx => ?_
      by_contra hnot
      apply htx
      by_cases ht_mem : tx.1 ∈ tsupport θ
      · have hx_not : tx.2 ∉ Metric.closedBall (0 : Space3) (2 * ((n : ℝ) + 1)) :=
          fun hx_mem => hnot ⟨ht_mem, hx_mem⟩
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
        have hdist : 2 ≤ dist (cSeq n • tx.2) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hcn_pos.le]
          dsimp [cSeq]
          have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [inv_mul_eq_div, le_div_iff₀ hden]
          exact hx_not.le
        change θ tx.1 * spaceUnitBump (cSeq n • tx.2) = 0
        rw [spaceUnitBump.zero_of_le_dist hdist, mul_zero]
      · change θ tx.1 * spaceUnitBump (cSeq n • tx.2) = 0
        rw [image_eq_zero_of_notMem_tsupport ht_mem, zero_mul]
    have hφn_nn : ∀ t : ℝ, 0 ≤ t → ∀ x : Space3, 0 ≤ φSeq n (t, x) := fun t ht x =>
      mul_nonneg (hθ_nn t ht) spaceUnitBump.nonneg
    have hlei_n :
        (∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
          leiIntegrand (fun s => (u s).1) gradU p (φSeq n) t x) ≤
        (1 / 2 : ℝ) * ∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φSeq n (0, x) :=
      hlei (φSeq n) hφn_cd hφn_supp hφn_nn
    have hzero_ge : ∀ t : ℝ, T ≤ t →
        (∫ x : Space3, leiIntegrand (fun s => (u s).1) gradU p (φSeq n) t x) = 0 := by
      intro t ht
      have hgt : T - 1 < t := by linarith
      have hall : (fun x : Space3 => leiIntegrand (fun s => (u s).1) gradU p (φSeq n) t x) =
          fun _ => 0 := by
        ext x
        have hevt := hθ_zero_ev t hgt
        have hval : φSeq n (t, x) = 0 := by
          change θ t * spaceUnitBump (cSeq n • x) = 0
          rw [hevt.self_of_nhds, zero_mul]
        have htd : timeDerivScalar (φSeq n) t x = 0 := by
          have h1 : (fun s : ℝ => φSeq n (s, x)) =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := by
            filter_upwards [hevt] with s hs
            change θ s * spaceUnitBump (cSeq n • x) = 0
            rw [hs, zero_mul]
          unfold timeDerivScalar
          rw [h1.deriv_eq, deriv_const]
        have hslice0 : (fun y : Space3 => φSeq n (t, y)) = fun _ => 0 := by
          ext y
          change θ t * spaceUnitBump (cSeq n • y) = 0
          rw [hevt.self_of_nhds, zero_mul]
        have hgd : gradScalar (fun y => φSeq n (t, y)) x = 0 := by
          rw [hslice0]; ext i; change fderiv ℝ (fun _ : Space3 => (0 : ℝ)) x (basis3 i) = 0; simp
        have hlp : laplacianScalar (fun y => φSeq n (t, y)) x = 0 := by
          rw [hslice0]
          unfold laplacianScalar divVec
          have hg0 : gradScalar (fun _ : Space3 => (0 : ℝ)) = fun _ => 0 := by
            ext y i; change fderiv ℝ (fun _ : Space3 => (0 : ℝ)) y (basis3 i) = 0; simp
          rw [hg0]; simp [partialDerivScalar]
        simp [leiIntegrand, hval, htd, hgd, hlp]
      rw [hall, integral_zero]
    have hL_n_int : Integrable
        (fun tx : ℝ × Space3 => leiIntegrand r gradU p (φSeq n) tx.1 tx.2)
        (SpaceTimeMeasure T) :=
      integrable_leiIntegrand hr_meas hr_int2 hr_int3 hpr_int hgrad_int (hp_meas T hT_pos)
        hφn_cd hφn_supp
    rw [setIntegral_Ioi_eq_Ioo_of_ge_zero hT_pos hzero_ge] at hlei_n
    have hiter_eq :
        (∫ t in Set.Ioo (0 : ℝ) T, ∫ x : Space3,
          leiIntegrand (fun s => (u s).1) gradU p (φSeq n) t x) =
        ∫ tx : ℝ × Space3, leiIntegrand r gradU p (φSeq n) tx.1 tx.2 ∂(SpaceTimeMeasure T) := by
      rw [SpaceTimeMeasure, integral_prod _ hL_n_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      refine integral_congr_ae ?_
      filter_upwards [hr_ae t ht] with x hx
      simp only [leiIntegrand, hx]
    rwa [hiter_eq] at hlei_n
  -- Explicit derivative formulas for `φSeq n` and dominated convergence as `n → ∞`.
  have hderiv_φn : ∀ (n : ℕ) (t : ℝ) (x : Space3),
      timeDerivScalar (φSeq n) t x = deriv θ t * spaceUnitBump (cSeq n • x) ∧
      gradScalar (fun y => φSeq n (t, y)) x =
        (θ t * cSeq n) • gradScalar spaceUnitBump (cSeq n • x) ∧
      laplacianScalar (fun y => φSeq n (t, y)) x =
        (θ t * (cSeq n) ^ 2) * laplacianScalar spaceUnitBump (cSeq n • x) := by
    intro n t x
    have h1 : timeDerivScalar (φSeq n) t x = deriv θ t * spaceUnitBump (cSeq n • x) :=
      (((hθ_cd.differentiable (by simp) t).hasDerivAt).mul_const
        (spaceUnitBump (cSeq n • x))).deriv
    have hχn_cd : ContDiff ℝ ∞ (fun y : Space3 => spaceUnitBump (cSeq n • y)) :=
      spaceUnitBump.contDiff.comp (contDiff_id.const_smul (cSeq n))
    have h2 : gradScalar (fun y => φSeq n (t, y)) x =
        (θ t * cSeq n) • gradScalar spaceUnitBump (cSeq n • x) := by
      change gradScalar (fun y : Space3 => θ t * spaceUnitBump (cSeq n • y)) x = _
      rw [gradScalar_const_mul hχn_cd (θ t) x,
        gradScalar_smul_arg spaceUnitBump.contDiff (cSeq n) x, smul_smul]
    have h3 : laplacianScalar (fun y => φSeq n (t, y)) x =
        (θ t * (cSeq n) ^ 2) * laplacianScalar spaceUnitBump (cSeq n • x) := by
      change laplacianScalar (fun y : Space3 => θ t * spaceUnitBump (cSeq n • y)) x = _
      rw [laplacianScalar_const_mul hχn_cd (θ t) x,
        laplacianScalar_smul_arg spaceUnitBump.contDiff (cSeq n) x, mul_assoc]
    exact ⟨h1, h2, h3⟩
  let F_lim : ℝ × Space3 → ℝ := fun tx =>
    -(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 * deriv θ tx.1 + gradNormSq gradU tx.1 tx.2 * θ tx.1
  let F_maj : ℝ × Space3 → ℝ := fun tx =>
    ((1 / 2 : ℝ) * (Cθ + Cθ * Cχ)) * ‖r tx.1 tx.2‖ ^ 2 +
      Cθ * gradNormSq gradU tx.1 tx.2 +
      ((1 / 2 : ℝ) * Cθ * Cχ) * ‖r tx.1 tx.2‖ ^ 3 +
      (Cθ * Cχ) * (|p tx.1 tx.2| * ‖r tx.1 tx.2‖)
  have hF_maj_int : Integrable F_maj (SpaceTimeMeasure T) :=
    (((hr_int2.const_mul ((1 / 2 : ℝ) * (Cθ + Cθ * Cχ))).add
      (hgrad_int.const_mul Cθ)).add
      (hr_int3.const_mul ((1 / 2 : ℝ) * Cθ * Cχ))).add
      (hpr_int.const_mul (Cθ * Cχ))
  have hlhs_lim : Filter.Tendsto
      (fun n : ℕ =>
        ∫ tx : ℝ × Space3, leiIntegrand r gradU p (φSeq n) tx.1 tx.2 ∂(SpaceTimeMeasure T))
      Filter.atTop
      (nhds (∫ tx : ℝ × Space3, F_lim tx ∂(SpaceTimeMeasure T))) := by
    refine tendsto_integral_of_dominated_convergence F_maj ?_ hF_maj_int ?_ ?_
    · intro n
      have hφn_cd : ContDiff ℝ ∞ (φSeq n) :=
        (hθ_cd.comp contDiff_fst).mul
          (spaceUnitBump.contDiff.comp (contDiff_snd.const_smul (cSeq n)))
      have hφn_supp : HasCompactSupport (φSeq n) := by
        let K : Set (ℝ × Space3) :=
          tsupport θ ×ˢ Metric.closedBall (0 : Space3) (2 * ((n : ℝ) + 1))
        have hK : IsCompact K :=
          hθ_supp.isCompact.prod (isCompact_closedBall (0 : Space3) (2 * ((n : ℝ) + 1)))
        refine HasCompactSupport.of_support_subset_isCompact hK fun tx htx => ?_
        by_contra hnot
        apply htx
        by_cases ht_mem : tx.1 ∈ tsupport θ
        · have hx_not : tx.2 ∉ Metric.closedBall (0 : Space3) (2 * ((n : ℝ) + 1)) :=
            fun hx_mem => hnot ⟨ht_mem, hx_mem⟩
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
          have hcn_pos : 0 < cSeq n := by dsimp [cSeq]; positivity
          have hdist : 2 ≤ dist (cSeq n • tx.2) 0 := by
            rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hcn_pos.le]
            dsimp [cSeq]
            have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            rw [inv_mul_eq_div, le_div_iff₀ hden]
            exact hx_not.le
          change θ tx.1 * spaceUnitBump (cSeq n • tx.2) = 0
          rw [spaceUnitBump.zero_of_le_dist hdist, mul_zero]
        · change θ tx.1 * spaceUnitBump (cSeq n • tx.2) = 0
          rw [image_eq_zero_of_notMem_tsupport ht_mem, zero_mul]
      exact (integrable_leiIntegrand hr_meas hr_int2 hr_int3 hpr_int hgrad_int
        (hp_meas T hT_pos) hφn_cd hφn_supp).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun tx => ?_
      rcases hderiv_φn n tx.1 tx.2 with ⟨hd1, hd2, hd3⟩
      have hcn_nn : 0 ≤ cSeq n := by dsimp [cSeq]; positivity
      have hcn_le1 : cSeq n ≤ 1 := by
        dsimp [cSeq]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hcn2_le1 : (cSeq n) ^ 2 ≤ 1 := by nlinarith
      have hχ_le1 : |spaceUnitBump (cSeq n • tx.2)| ≤ 1 := by
        rw [abs_of_nonneg spaceUnitBump.nonneg]; exact spaceUnitBump.le_one
      rcases hCχ (cSeq n • tx.2) with ⟨hgχ, hlχ⟩
      rcases hθ_bd tx.1 with ⟨hθ0, hθ1⟩
      dsimp only [leiIntegrand, F_maj]
      rw [hd1, hd2, hd3, real_inner_smul_right, Real.norm_eq_abs]
      have hA : |-(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 *
          (deriv θ tx.1 * spaceUnitBump (cSeq n • tx.2) +
            (θ tx.1 * (cSeq n) ^ 2) * laplacianScalar spaceUnitBump (cSeq n • tx.2))| ≤
          ((1 / 2 : ℝ) * (Cθ + Cθ * Cχ)) * ‖r tx.1 tx.2‖ ^ 2 := by
        have hhalf : |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
        rw [abs_mul, abs_mul, hhalf, abs_of_nonneg (sq_nonneg _)]
        have hs1 : |deriv θ tx.1 * spaceUnitBump (cSeq n • tx.2)| ≤ Cθ := by
          rw [abs_mul]; exact (mul_le_mul hθ1 hχ_le1 (abs_nonneg _) hCθ_nn).trans (by ring_nf; rfl)
        have hs2 : |(θ tx.1 * (cSeq n) ^ 2) * laplacianScalar spaceUnitBump (cSeq n • tx.2)| ≤
            Cθ * Cχ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (cSeq n))]
          have h1 : |θ tx.1| * (cSeq n) ^ 2 ≤ Cθ :=
            (mul_le_mul hθ0 hcn2_le1 (sq_nonneg _) hCθ_nn).trans (by ring_nf; rfl)
          exact mul_le_mul h1 hlχ (abs_nonneg _) hCθ_nn
        have hs : |deriv θ tx.1 * spaceUnitBump (cSeq n • tx.2) +
            (θ tx.1 * (cSeq n) ^ 2) * laplacianScalar spaceUnitBump (cSeq n • tx.2)| ≤
            Cθ + Cθ * Cχ := (abs_add_le _ _).trans (add_le_add hs1 hs2)
        nlinarith [sq_nonneg ‖r tx.1 tx.2‖]
      have hB : |gradNormSq gradU tx.1 tx.2 * φSeq n tx| ≤ Cθ * gradNormSq gradU tx.1 tx.2 := by
        have hgnn : 0 ≤ gradNormSq gradU tx.1 tx.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        change |gradNormSq gradU tx.1 tx.2 * (θ tx.1 * spaceUnitBump (cSeq n • tx.2))| ≤ _
        rw [abs_mul, abs_mul, abs_of_nonneg hgnn]
        have h1 : |θ tx.1| * |spaceUnitBump (cSeq n • tx.2)| ≤ Cθ :=
          (mul_le_mul hθ0 hχ_le1 (abs_nonneg _) hCθ_nn).trans (by ring_nf; rfl)
        nlinarith
      have hC_term : |((1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + p tx.1 tx.2) *
          ((θ tx.1 * cSeq n) * inner ℝ (r tx.1 tx.2) (gradScalar spaceUnitBump (cSeq n • tx.2)))| ≤
          ((1 / 2 : ℝ) * Cθ * Cχ) * ‖r tx.1 tx.2‖ ^ 3 +
            (Cθ * Cχ) * (|p tx.1 tx.2| * ‖r tx.1 tx.2‖) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hcn_nn]
        have h1 : |(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + p tx.1 tx.2| ≤
            (1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + |p tx.1 tx.2| := by
          refine (abs_add_le _ _).trans ?_
          have hnn : 0 ≤ (1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 := by positivity
          rw [abs_of_nonneg hnn]
        have h2 : |θ tx.1| * cSeq n ≤ Cθ :=
          (mul_le_mul hθ0 hcn_le1 hcn_nn hCθ_nn).trans (by ring_nf; rfl)
        have h3 : |inner ℝ (r tx.1 tx.2) (gradScalar spaceUnitBump (cSeq n • tx.2))| ≤
            ‖r tx.1 tx.2‖ * Cχ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hgχ (norm_nonneg _))
        have h23 : (|θ tx.1| * cSeq n) *
            |inner ℝ (r tx.1 tx.2) (gradScalar spaceUnitBump (cSeq n • tx.2))| ≤
            Cθ * (‖r tx.1 tx.2‖ * Cχ) :=
          mul_le_mul h2 h3 (abs_nonneg _) hCθ_nn
        calc |(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + p tx.1 tx.2| *
              ((|θ tx.1| * cSeq n) *
                |inner ℝ (r tx.1 tx.2) (gradScalar spaceUnitBump (cSeq n • tx.2))|)
            ≤ ((1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + |p tx.1 tx.2|) *
                (Cθ * (‖r tx.1 tx.2‖ * Cχ)) :=
              mul_le_mul h1 h23 (by positivity) (by positivity)
          _ = ((1 / 2 : ℝ) * Cθ * Cχ) * ‖r tx.1 tx.2‖ ^ 3 +
                (Cθ * Cχ) * (|p tx.1 tx.2| * ‖r tx.1 tx.2‖) := by ring
      have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c =>
        (abs_sub _ _).trans (add_le_add (abs_add_le a b) le_rfl)
      refine (htri _ _ _).trans ?_
      linarith
    · refine Eventually.of_forall fun tx => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖tx.2‖) fun n hn => ?_
      have hlt1 : ‖cSeq n • tx.2‖ < 1 := by
        have hcn_pos : 0 < cSeq n := by dsimp [cSeq]; positivity
        rw [norm_smul, Real.norm_of_nonneg hcn_pos.le]
        dsimp [cSeq]
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [inv_mul_lt_iff₀ hden, mul_one]
        have hle : ‖tx.2‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        linarith
      rcases hbump_one (cSeq n • tx.2) hlt1 with ⟨hb1, hb2, hb3⟩
      rcases hderiv_φn n tx.1 tx.2 with ⟨hd1, hd2, hd3⟩
      dsimp only [leiIntegrand, F_lim]
      have hφval : φSeq n tx = θ tx.1 := by
        change θ tx.1 * spaceUnitBump (cSeq n • tx.2) = θ tx.1
        rw [hb1, mul_one]
      rw [hd1, hd2, hd3, hφval, hb1, hb2, hb3]
      simp
  have hrhs_lim : Filter.Tendsto
      (fun n : ℕ =>
        (1 / 2 : ℝ) *
          ∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (θ 0 * spaceUnitBump (cSeq n • x)))
      Filter.atTop
      (nhds ((1 / 2 : ℝ) * θ 0 * ‖u_in‖ ^ 2)) := by
    have hint_lim : Filter.Tendsto
        (fun n : ℕ =>
          ∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (θ 0 * spaceUnitBump (cSeq n • x)))
        Filter.atTop
        (nhds (∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * θ 0)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x : Space3 => ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * |θ 0|) ?_
        ((Lp.memLp u_in.1).norm.integrable_sq.mul_const |θ 0|) ?_ ?_
      · intro n
        exact ((Lp.memLp u_in.1).aestronglyMeasurable.norm.pow 2).mul
          (continuous_const.mul
            (spaceUnitBump.continuous.comp (continuous_id.const_smul (cSeq n)))).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg spaceUnitBump.nonneg]
        have h1 : |θ 0| * spaceUnitBump (cSeq n • x) ≤ |θ 0| :=
          mul_le_of_le_one_right (abs_nonneg _) spaceUnitBump.le_one
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      · refine Eventually.of_forall fun x => ?_
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun n hn => ?_
        have hlt1 : ‖cSeq n • x‖ < 1 := by
          have hcn_pos : 0 < cSeq n := by dsimp [cSeq]; positivity
          rw [norm_smul, Real.norm_of_nonneg hcn_pos.le]
          dsimp [cSeq]
          have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [inv_mul_lt_iff₀ hden, mul_one]
          have hle : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
          linarith
        rw [(hbump_one (cSeq n • x) hlt1).1, mul_one]
    have heval : (∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * θ 0) =
        θ 0 * ‖u_in‖ ^ 2 := by
      rw [integral_mul_const, ← norm_sq_energySpace u_in, mul_comm]
    rw [heval] at hint_lim
    simpa [mul_assoc] using hint_lim.const_mul (1 / 2 : ℝ)
  have hlim_ineq : (∫ tx : ℝ × Space3, F_lim tx ∂(SpaceTimeMeasure T)) ≤
      (1 / 2 : ℝ) * θ 0 * ‖u_in‖ ^ 2 :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hineq_n)
  -- Identify `∫ F_lim ∂(SpaceTimeMeasure T)` with the `StarIneq` LHS.
  have hF1_int : Integrable
      (fun tx : ℝ × Space3 => -(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 * deriv θ tx.1)
      (SpaceTimeMeasure T) := by
    refine (hr_int2.const_mul ((1 / 2 : ℝ) * Cθ)).mono'
      (((hr_meas.norm.pow 2).const_mul (-(1 / 2 : ℝ))).mul
        (hdθ_cd.continuous.comp continuous_fst).aestronglyMeasurable)
      (Eventually.of_forall fun tx => ?_)
    have hhalf : |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hhalf, abs_of_nonneg (sq_nonneg _)]
    have h1 := (hθ_bd tx.1).2
    nlinarith [sq_nonneg ‖r tx.1 tx.2‖]
  have hF2_int : Integrable
      (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2 * θ tx.1)
      (SpaceTimeMeasure T) := by
    refine (hgrad_int.const_mul Cθ).mono'
      (hgrad_int.aestronglyMeasurable.mul
        (hθ_cd.continuous.comp continuous_fst).aestronglyMeasurable)
      (Eventually.of_forall fun tx => ?_)
    have hgnn : 0 ≤ gradNormSq gradU tx.1 tx.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgnn, mul_comm Cθ]
    exact mul_le_mul_of_nonneg_left (hθ_bd tx.1).1 hgnn
  have hF_split :
      (∫ tx : ℝ × Space3, F_lim tx ∂(SpaceTimeMeasure T)) =
      -(1 / 2 : ℝ) * (∫ t in Set.Ioi (0 : ℝ), deriv θ t * ‖u t‖ ^ 2) +
        ∫ t in Set.Ioi (0 : ℝ), θ t * (∫ x : Space3, gradNormSq gradU t x) := by
    dsimp only [F_lim]
    rw [integral_add hF1_int hF2_int]
    congr 1
    · rw [SpaceTimeMeasure, integral_prod _ hF1_int,
        setIntegral_Ioi_eq_Ioo_of_ge_zero hT_pos (fun t ht => by
          rw [(hθ_zero_ge t ht).2, zero_mul]),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have heq_x : (∫ x : Space3, -(1 / 2 : ℝ) * ‖r t x‖ ^ 2 * deriv θ t) =
          (-(1 / 2 : ℝ) * deriv θ t) * ∫ x : Space3, ‖r t x‖ ^ 2 := by
        have hcongr : (fun x : Space3 => -(1 / 2 : ℝ) * ‖r t x‖ ^ 2 * deriv θ t) =
            fun x => (-(1 / 2 : ℝ) * deriv θ t) * ‖r t x‖ ^ 2 :=
          funext fun x => by ring
        rw [hcongr, integral_const_mul]
      have hr_u : (∫ x : Space3, ‖r t x‖ ^ 2) = ‖u t‖ ^ 2 := by
        rw [norm_sq_energySpace (u t)]
        refine integral_congr_ae ?_
        filter_upwards [hr_ae t ht] with x hx
        rw [hx]
      rw [heq_x, hr_u]
      ring
    · rw [SpaceTimeMeasure, integral_prod _ hF2_int,
        setIntegral_Ioi_eq_Ioo_of_ge_zero hT_pos (fun t ht => by
          rw [(hθ_zero_ge t ht).1, zero_mul])]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      dsimp only
      rw [integral_mul_const, mul_comm]
  rwa [← hF_split]

/-! ## Purely real derivation of integrated energy inequalities from `StarIneq` -/

/-- Sequence of symmetric 1D bump functions at `0` with radii `1/(2(n+1))` and `1/(n+1)`. -/
noncomputable def bumpSeq (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact one_div_lt_one_div_of_lt h1 (by linarith)

noncomputable def rhoSeq (n : ℕ) : ℝ → ℝ := (bumpSeq n).normed volume

noncomputable def radSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma rhoSeq_props (n : ℕ) :
    ContDiff ℝ ∞ (rhoSeq n) ∧
    Integrable (rhoSeq n) volume ∧
    (∀ x : ℝ, 0 ≤ rhoSeq n x) ∧
    (∀ x : ℝ, rhoSeq n (-x) = rhoSeq n x) ∧
    (∫ x : ℝ, rhoSeq n x = 1) ∧
    (∀ x : ℝ, radSeq n ≤ |x| → rhoSeq n x = 0) := by
  refine ⟨(bumpSeq n).contDiff.div_const _, (bumpSeq n).integrable_normed,
    (bumpSeq n).nonneg_normed, (bumpSeq n).normed_neg, (bumpSeq n).integral_normed, ?_⟩
  intro x hx
  by_contra hne
  have hmem : x ∈ Function.support (rhoSeq n) := hne
  rw [rhoSeq, (bumpSeq n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  change |x| < radSeq n at hmem
  linarith

/-- Smooth trapezoidal cutoff `θ_{n,s,t}(q) = ∫_{s-2}^q (ρ_n(u-s) - ρ_n(u-t)) du`. -/
noncomputable def trapCutoff (n : ℕ) (s t q : ℝ) : ℝ :=
  ∫ u in (s - 2)..q, (rhoSeq n (u - s) - rhoSeq n (u - t))

lemma trapCutoff_props (n : ℕ) {s t : ℝ} (hst : s < t) (hrad : radSeq n < (t - s) / 2) :
    ContDiff ℝ ∞ (trapCutoff n s t) ∧
    (∀ q : ℝ, deriv (trapCutoff n s t) q = rhoSeq n (q - s) - rhoSeq n (q - t)) ∧
    HasCompactSupport (trapCutoff n s t) ∧
    (∀ q : ℝ, trapCutoff n s t q = 0 ∨ q ∈ Set.Icc (s - radSeq n) (t + radSeq n)) ∧
    (∀ q : ℝ, q ≤ s - radSeq n → trapCutoff n s t q = 0) ∧
    (∀ q : ℝ, t + radSeq n ≤ q → trapCutoff n s t q = 0) ∧
    (∀ q : ℝ, s + radSeq n ≤ q → q ≤ t - radSeq n → trapCutoff n s t q = 1) ∧
    (∀ q : ℝ, 0 ≤ trapCutoff n s t q ∧ trapCutoff n s t q ≤ 1) := by
  rcases rhoSeq_props n with ⟨hcd, hint_rho, hnn, _, hint, hzero_out⟩
  have hrad_pos : 0 < radSeq n := by dsimp [radSeq]; positivity
  have hrad_le1 : radSeq n ≤ 1 := by
    dsimp [radSeq]
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hdiff_cd : ContDiff ℝ ∞ (fun u : ℝ => rhoSeq n (u - s) - rhoSeq n (u - t)) :=
    (hcd.comp (contDiff_id.sub contDiff_const)).sub (hcd.comp (contDiff_id.sub contDiff_const))
  have hderiv : ∀ q : ℝ,
      HasDerivAt (trapCutoff n s t) (rhoSeq n (q - s) - rhoSeq n (q - t)) q := fun q =>
    intervalIntegral.integral_hasDerivAt_right (hdiff_cd.continuous.intervalIntegrable (s - 2) q)
      (hdiff_cd.continuous.stronglyMeasurableAtFilter _ _) hdiff_cd.continuous.continuousAt
  have htrap_cd : ContDiff ℝ ∞ (trapCutoff n s t) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun q => (hderiv q).differentiableAt, ?_⟩
    have heq : deriv (trapCutoff n s t) = fun q => rhoSeq n (q - s) - rhoSeq n (q - t) :=
      funext fun q => (hderiv q).deriv
    rwa [heq]
  -- Helper properties of `I(c, q) = ∫_{s-2}^q ρ_n(u - c) du` for `c ≥ s`.
  have hI_split : ∀ q : ℝ, trapCutoff n s t q =
      (∫ u in (s - 2)..q, rhoSeq n (u - s)) - (∫ u in (s - 2)..q, rhoSeq n (u - t)) := fun q =>
    intervalIntegral.integral_sub
      ((hcd.comp (contDiff_id.sub contDiff_const)).continuous.intervalIntegrable _ _)
      ((hcd.comp (contDiff_id.sub contDiff_const)).continuous.intervalIntegrable _ _)
  have hI_zero : ∀ {c q : ℝ}, s ≤ c → q ≤ c - radSeq n →
      (∫ u in (s - 2)..q, rhoSeq n (u - c)) = 0 := by
    intro c q hsc hq
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · exact intervalIntegral.integral_zero
    · have hu_le : u ≤ c - radSeq n := by
        rcases le_total (s - 2) q with h1 | h1
        · rw [Set.uIcc_of_le h1] at hu; linarith [hu.2]
        · rw [Set.uIcc_of_ge h1] at hu; linarith [hu.2]
      apply hzero_out (u - c)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hI_one : ∀ {c q : ℝ}, s ≤ c → c + radSeq n ≤ q →
      (∫ u in (s - 2)..q, rhoSeq n (u - c)) = 1 := by
    intro c q hsc hq
    have hle : s - 2 ≤ q := by linarith
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    have hfull : (∫ u : ℝ, rhoSeq n (u - c)) = 1 := by
      rw [integral_sub_right_eq_self]
      exact hint
    rw [← hfull]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu
    apply hzero_out (u - c)
    rcases hu with hu1 | hu2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hI_bd : ∀ {c q : ℝ}, s - 2 ≤ q →
      0 ≤ (∫ u in (s - 2)..q, rhoSeq n (u - c)) ∧
      (∫ u in (s - 2)..q, rhoSeq n (u - c)) ≤ 1 := by
    intro c q hle
    rw [intervalIntegral.integral_of_le hle]
    refine ⟨setIntegral_nonneg measurableSet_Ioc fun u _ => hnn (u - c), ?_⟩
    have hfull : (∫ u : ℝ, rhoSeq n (u - c)) = 1 := by
      rw [integral_sub_right_eq_self]; exact hint
    rw [← hfull]
    exact setIntegral_le_integral
      (hint_rho.comp_sub_right c)
      (Eventually.of_forall fun u => hnn (u - c))
  have hzl : ∀ q : ℝ, q ≤ s - radSeq n → trapCutoff n s t q = 0 := by
    intro q hq
    rw [hI_split q, hI_zero le_rfl hq, hI_zero hst.le (by linarith), sub_zero]
  have hzr : ∀ q : ℝ, t + radSeq n ≤ q → trapCutoff n s t q = 0 := by
    intro q hq
    rw [hI_split q, hI_one le_rfl (by linarith), hI_one hst.le hq, sub_self]
  have hor : ∀ q : ℝ, trapCutoff n s t q = 0 ∨ q ∈ Set.Icc (s - radSeq n) (t + radSeq n) := by
    intro q
    by_cases h1 : q ≤ s - radSeq n
    · exact Or.inl (hzl q h1)
    · by_cases h2 : t + radSeq n ≤ q
      · exact Or.inl (hzr q h2)
      · push Not at h1 h2
        exact Or.inr ⟨h1.le, h2.le⟩
  have hsupp : HasCompactSupport (trapCutoff n s t) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := s - radSeq n) (b := t + radSeq n)) fun q hq => ?_
    rcases hor q with h0 | hmem
    · exact False.elim (hq h0)
    · exact hmem
  have hone : ∀ q : ℝ, s + radSeq n ≤ q → q ≤ t - radSeq n → trapCutoff n s t q = 1 := by
    intro q hq1 hq2
    rw [hI_split q, hI_one le_rfl hq1, hI_zero hst.le hq2, sub_zero]
  have hbd : ∀ q : ℝ, 0 ≤ trapCutoff n s t q ∧ trapCutoff n s t q ≤ 1 := by
    intro q
    by_cases h1 : q ≤ s - radSeq n
    · rw [hzl q h1]; norm_num
    · push Not at h1
      have hle_s2 : s - 2 ≤ q := by linarith
      rw [hI_split q]
      by_cases h2 : q ≤ t - radSeq n
      · rw [hI_zero hst.le h2, sub_zero]
        exact hI_bd hle_s2
      · push Not at h2
        rw [hI_one le_rfl (by linarith)]
        rcases hI_bd (c := t) hle_s2 with ⟨hb1, hb2⟩
        constructor <;> linarith
  exact ⟨htrap_cd, fun q => (hderiv q).deriv, hsupp, hor, hzl, hzr, hone, hbd⟩

/-- `StarIneq` plus weak lower semicontinuity implies both global energy inequalities. -/
lemma integrated_from_star
    {e D : ℝ → ℝ} {e0 : ℝ}
    (h0 : ∀ t : ℝ, 0 ≤ e t)
    (hb : ∀ T : ℝ, 0 < T → ∃ K : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, e t ≤ K)
    (hm : AEStronglyMeasurable e (volume.restrict (Set.Ioi (0 : ℝ))))
    (hl : ∀ t : ℝ, 0 < t → ∀ κ : ℝ, 0 < κ → ∀ᶠ q in 𝓝 t, e t - κ < e q)
    (hD0 : ∀ t : ℝ, 0 ≤ D t)
    (hD : ∀ T : ℝ, 0 < T → IntegrableOn D (Set.Ioo (0 : ℝ) T) volume)
    (hS : StarIneq e D e0) :
    (∀ t : ℝ, 0 < t → e t + 2 * ∫ q in Set.Ioo (0 : ℝ) t, D q ≤ e0) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ t : ℝ, s ≤ t → e t + 2 * ∫ q in Set.Ioc s t, D q ≤ e s) := by
  -- Helper 1: Integrability of `q ↦ rhoSeq n (q - c) * e q` on `(0, ∞)` when `0 < c - radSeq n`.
  have hrho_e_int : ∀ (n : ℕ) {c : ℝ}, radSeq n < c →
      IntegrableOn (fun q : ℝ => rhoSeq n (q - c) * e q) (Set.Ioi (0 : ℝ)) volume := by
    intro n c hrc
    rcases rhoSeq_props n with ⟨hcd, hint_rho, hnn, _, _, hzero_out⟩
    have hrad_pos : 0 < radSeq n := by dsimp [radSeq]; positivity
    let T : ℝ := c + radSeq n + 1
    have hT_pos : 0 < T := by linarith
    rcases hb T hT_pos with ⟨K0, hK0⟩
    let K : ℝ := max K0 0
    have hrho_int : Integrable (fun q : ℝ => rhoSeq n (q - c)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (hint_rho.comp_sub_right c).restrict
    refine (hrho_int.mul_const K).mono'
      ((hcd.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul hm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [Set.mem_Ioi] at hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn _), abs_of_nonneg (h0 q)]
    by_cases hmem : |q - c| < radSeq n
    · rw [abs_lt] at hmem
      have hqIoo : q ∈ Set.Ioo (0 : ℝ) T := ⟨hq, by dsimp [T]; linarith⟩
      exact mul_le_mul_of_nonneg_left ((hK0 q hqIoo).trans (le_max_left _ _)) (hnn _)
    · push Not at hmem
      rw [hzero_out (q - c) hmem, zero_mul, zero_mul]
  -- Helper 2: Lower semicontinuity bound `e t - κ ≤ ∫_{Ioi 0} rhoSeq n (q - t) * e q` for large `n`.
  have hlsc_rho : ∀ {t κ : ℝ}, 0 < t → 0 < κ →
      ∃ N : ℕ, ∀ n ≥ N, radSeq n < t / 2 ∧
        e t - κ ≤ ∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - t) * e q := by
    intro t κ ht hκ
    rcases Metric.eventually_nhds_iff.mp (hl t ht κ hκ) with ⟨δ, hδ_pos, hδ⟩
    let η : ℝ := min (t / 2) δ
    have hη_pos : 0 < η := lt_min (half_pos ht) hδ_pos
    rcases exists_nat_gt (η⁻¹) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hrad_lt_η : radSeq n < η := by
      dsimp [radSeq]
      have h1 : η⁻¹ < (n : ℝ) + 1 := by
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have h2 : 0 < (n : ℝ) + 1 := by positivity
      rw [one_div]
      exact (inv_lt_comm₀ hη_pos h2).mp h1
    have hrad_lt_t2 : radSeq n < t / 2 := hrad_lt_η.trans_le (min_le_left _ _)
    have hrad_lt_δ : radSeq n < δ := hrad_lt_η.trans_le (min_le_right _ _)
    refine ⟨hrad_lt_t2, ?_⟩
    rcases rhoSeq_props n with ⟨_, hint_rho, hnn, _, hint, hzero_out⟩
    have hrad_lt_t : radSeq n < t := by linarith
    have hmass_Ioi : (∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - t)) = 1 := by
      have hfull : (∫ q : ℝ, rhoSeq n (q - t)) = 1 := by
        rw [integral_sub_right_eq_self]; exact hint
      rw [← hfull]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
      rw [Set.mem_Ioi, not_lt] at hq
      apply hzero_out (q - t)
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hconst_eq : e t - κ = ∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - t) * (e t - κ) := by
      rw [integral_mul_const, hmass_Ioi, one_mul]
    rw [hconst_eq]
    refine integral_mono_ae
      ((hint_rho.comp_sub_right t).restrict.mul_const (e t - κ))
      (hrho_e_int n hrad_lt_t) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q _
    by_cases hmem : |q - t| < radSeq n
    · have hdist : dist q t < δ := by
        rw [Real.dist_eq]; exact hmem.trans hrad_lt_δ
      exact mul_le_mul_of_nonneg_left (hδ hdist).le (hnn _)
    · push Not at hmem
      rw [hzero_out (q - t) hmem, zero_mul, zero_mul]
  -- Helper 3: Shrinking dissipation window limit `∫_{a + c*radSeq n}^{b - radSeq n} D → ∫_a^b D`.
  have hD_lim : ∀ {a b c : ℝ}, 0 ≤ a → a < b → 0 ≤ c →
      Filter.Tendsto
        (fun n : ℕ => ∫ q in Set.Ioo (a + c * radSeq n) (b - radSeq n), D q)
        Filter.atTop (nhds (∫ q in Set.Ioo a b, D q)) := by
    intro a b c ha hab hc
    have hb_pos : 0 < b := lt_of_le_of_lt ha hab
    have hD_ab : IntegrableOn D (Set.Ioo a b) volume :=
      (hD b hb_pos).mono_set (Set.Ioo_subset_Ioo_left ha)
    have hrew : ∀ n : ℕ,
        (∫ q in Set.Ioo (a + c * radSeq n) (b - radSeq n), D q) =
        ∫ q in Set.Ioo a b, Set.indicator (Set.Ioo (a + c * radSeq n) (b - radSeq n)) D q := by
      intro n
      have hsub : Set.Ioo (a + c * radSeq n) (b - radSeq n) ⊆ Set.Ioo a b := by
        have hr_pos : 0 < radSeq n := by dsimp [radSeq]; positivity
        intro q hq
        exact ⟨by nlinarith [hq.1], by linarith [hq.2]⟩
      rw [← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ioo]
      congr 1
      ext q
      by_cases hq : q ∈ Set.Ioo (a + c * radSeq n) (b - radSeq n)
      · simp [Set.indicator, hq, hsub hq]
      · simp [Set.indicator, hq]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence D ?_ hD_ab ?_ ?_
    · intro n
      exact hD_ab.aestronglyMeasurable.indicator measurableSet_Ioo
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      by_cases hq : q ∈ Set.Ioo (a + c * radSeq n) (b - radSeq n)
      · simp [hq, Real.norm_of_nonneg (hD0 q)]
      · simp [hq, hD0 q]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      let δq : ℝ := min ((q - a) / (c + 1)) (b - q)
      have hδq_pos : 0 < δq := by
        refine lt_min ?_ (by linarith [hq.2])
        have h1 : 0 < q - a := by linarith [hq.1]
        positivity
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (δq⁻¹)) fun n hn => ?_
      have hrad_lt : radSeq n < δq := by
        dsimp [radSeq]
        have h1 : δq⁻¹ < (n : ℝ) + 1 := by
          have h2 : δq⁻¹ ≤ (Nat.ceil (δq⁻¹) : ℝ) := Nat.le_ceil _
          have h3 : (Nat.ceil (δq⁻¹) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have h2 : 0 < (n : ℝ) + 1 := by positivity
        rw [one_div]
        exact (inv_lt_comm₀ hδq_pos h2).mp h1
      have hmem : q ∈ Set.Ioo (a + c * radSeq n) (b - radSeq n) := by
        have h1 : radSeq n < (q - a) / (c + 1) := hrad_lt.trans_le (min_le_left _ _)
        have h2 : radSeq n < b - q := hrad_lt.trans_le (min_le_right _ _)
        have hc1 : 0 < c + 1 := by positivity
        have h3 : radSeq n * (c + 1) < q - a := (lt_div_iff₀ hc1).mp h1
        have hr_pos : 0 < radSeq n := by dsimp [radSeq]; positivity
        exact ⟨by nlinarith, by linarith⟩
      simp [hmem]
  -- Part 1: Global energy inequality from `s = 0` for EVERY `t > 0`.
  refine ⟨?_, ?_⟩
  · intro t ht
    have hfor_κ : ∀ κ : ℝ, 0 < κ →
        (e t - κ) + 2 * ∫ q in Set.Ioo (0 : ℝ) t, D q ≤ e0 := by
      intro κ hκ
      rcases hlsc_rho ht hκ with ⟨N1, hN1⟩
      rcases exists_nat_gt (2 : ℝ) with ⟨N2, hN2⟩
      let N0 : ℕ := max N1 N2
      have hineq_from : ∀ n ≥ N0,
          (e t - κ) + 2 * ∫ q in Set.Ioo (0 : ℝ) (t - radSeq n), D q ≤ e0 := by
        intro n hn
        rcases hN1 n (le_trans (le_max_left _ _) hn) with ⟨hrad_t2, hlsc_n⟩
        have hrad_lt_half : radSeq n < (1 / 2 : ℝ) := by
          dsimp [radSeq]
          have h1 : (2 : ℝ) < (n : ℝ) + 1 := by
            have hle : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
            linarith
          rw [one_div, one_div]
          exact inv_strictAnti₀ (by norm_num) h1
        have hrad_trap : radSeq n < (t - (-1 : ℝ)) / 2 := by linarith
        rcases trapCutoff_props n (s := -1) (t := t) (by linarith) hrad_trap with
          ⟨htrap_cd, htrap_deriv, htrap_supp, _, _, htrap_zr, htrap_one, htrap_bd⟩
        have hstar_n := hS (trapCutoff n (-1) t) htrap_cd htrap_supp
          (fun q _ => (htrap_bd q).1)
        have htrap_at_0 : trapCutoff n (-1) t 0 = 1 :=
          htrap_one 0 (by linarith) (by linarith)
        -- On `q > 0`, `rhoSeq n (q - (-1)) = 0` since `q + 1 > 1/2 > radSeq n`.
        have hderiv_Ioi : (∫ q in Set.Ioi (0 : ℝ), deriv (trapCutoff n (-1) t) q * e q) =
            -(∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - t) * e q) := by
          rw [← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
          rw [Set.mem_Ioi] at hq
          rw [htrap_deriv q]
          have hz : rhoSeq n (q - (-1 : ℝ)) = 0 := by
            apply (rhoSeq_props n).2.2.2.2.2 (q - (-1 : ℝ))
            rw [abs_of_pos (by linarith)]
            linarith
          rw [hz]
          ring
        -- Dissipation lower bound on `(0, t - radSeq n)`.
        have hD_trap_int : IntegrableOn (fun q : ℝ => trapCutoff n (-1) t q * D q)
            (Set.Ioi (0 : ℝ)) volume := by
          have hr_pos : 0 < radSeq n := by dsimp [radSeq]; positivity
          have hT_n : 0 < t + radSeq n + 1 := by linarith
          have hD_big : IntegrableOn D (Set.Ioo (0 : ℝ) (t + radSeq n + 1)) volume :=
            hD (t + radSeq n + 1) hT_n
          have heq_ind : Set.indicator (Set.Ioi (0 : ℝ))
              (fun q : ℝ => trapCutoff n (-1) t q * D q) =
              Set.indicator (Set.Ioo (0 : ℝ) (t + radSeq n + 1))
                (fun q : ℝ => trapCutoff n (-1) t q * D q) := by
            ext q
            simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo]
            split_ifs with h1 h2 h2
            · rfl
            · push Not at h2
              have hge : t + radSeq n ≤ q := by linarith [h2 h1]
              rw [htrap_zr q hge, zero_mul]
            · exfalso; exact h1 h2.1
            · rfl
          rw [← integrable_indicator_iff measurableSet_Ioi, heq_ind,
            integrable_indicator_iff measurableSet_Ioo]
          refine hD_big.mono'
            (htrap_cd.continuous.aestronglyMeasurable.mul hD_big.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (htrap_bd q).1, abs_of_nonneg (hD0 q)]
          exact mul_le_of_le_one_left (hD0 q) (htrap_bd q).2
        have hD_sub : (∫ q in Set.Ioo (0 : ℝ) (t - radSeq n), D q) ≤
            ∫ q in Set.Ioi (0 : ℝ), trapCutoff n (-1) t q * D q := by
          have h1 : (∫ q in Set.Ioo (0 : ℝ) (t - radSeq n), D q) =
              ∫ q in Set.Ioo (0 : ℝ) (t - radSeq n), trapCutoff n (-1) t q * D q := by
            refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
            rw [htrap_one q (by linarith [hq.1]) hq.2.le, one_mul]
          rw [h1]
          exact setIntegral_mono_set hD_trap_int
            (Eventually.of_forall fun q => mul_nonneg (htrap_bd q).1 (hD0 q))
            (Eventually.of_forall Set.Ioo_subset_Ioi_self)
        rw [hderiv_Ioi, htrap_at_0] at hstar_n
        linarith
      have hlim_lhs : Filter.Tendsto
          (fun n : ℕ => (e t - κ) + 2 * ∫ q in Set.Ioo (0 : ℝ) (t - radSeq n), D q)
          Filter.atTop (nhds ((e t - κ) + 2 * ∫ q in Set.Ioo (0 : ℝ) t, D q)) := by
        have h1 := hD_lim (a := 0) (b := t) (c := 0) le_rfl ht le_rfl
        simp only [ zero_mul, add_zero] at h1
        exact tendsto_const_nhds.add (h1.const_mul 2)
      exact le_of_tendsto hlim_lhs (eventually_atTop.mpr ⟨N0, hineq_from⟩)
    by_contra hnot
    push Not at hnot
    let κ0 : ℝ := ((e t + 2 * ∫ q in Set.Ioo (0 : ℝ) t, D q) - e0) / 2
    have hκ0_pos : 0 < κ0 := by dsimp [κ0]; linarith
    have hle := hfor_κ κ0 hκ0_pos
    dsimp [κ0] at hle
    linarith
  -- Part 2: Global energy inequality from a.e. `s > 0` for ALL `t ≥ s`.
  · let e_ext : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) e
    have he_loc : LocallyIntegrable e_ext volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      rcases hK.bddAbove with ⟨T0, hT0⟩
      let T : ℝ := max 1 (T0 + 1)
      have hT_pos : 0 < T := by positivity
      rcases hb T hT_pos with ⟨M0, hM0⟩
      let M : ℝ := max M0 0
      have hm_ext : AEStronglyMeasurable e_ext volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hm
      have hconst_K : IntegrableOn (fun _ : ℝ => M) K volume :=
        integrableOn_const (hs := hK.measure_lt_top.ne)
      refine hconst_K.mono' hm_ext.restrict ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with q hqK
      by_cases hq_pos : 0 < q
      · have hqIoi : q ∈ Set.Ioi (0 : ℝ) := hq_pos
        have hqIoo : q ∈ Set.Ioo (0 : ℝ) T := by
          refine ⟨hq_pos, ?_⟩
          have h1 : q ≤ T0 := hT0 hqK
          have h2 : T0 + 1 ≤ T := le_max_right _ _
          linarith
        simp only [e_ext, Set.indicator_of_mem hqIoi, Real.norm_of_nonneg (h0 q)]
        exact (hM0 q hqIoo).trans (le_max_left _ _)
      · have hqnot : q ∉ Set.Ioi (0 : ℝ) := hq_pos
        simp only [e_ext, Set.indicator_of_notMem hqnot, norm_zero]
        exact le_max_right _ _
    have hrad_zero : Filter.Tendsto (fun n : ℕ => (bumpSeq n).rOut) Filter.atTop (nhds 0) := by
      change Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hratio : ∀ᶠ n : ℕ in Filter.atTop, (bumpSeq n).rOut ≤ (2 : ℝ) * (bumpSeq n).rIn := by
      refine Eventually.of_forall fun n => ?_
      change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden]
      exact le_rfl
    have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure ℝ)) hrad_zero hratio he_loc
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae hae_conv] with s hs_pos hs_conv
    rw [Set.mem_Ioi] at hs_pos
    -- Rewrite the convolution limit at `s > 0` as `∫_{Ioi 0} rhoSeq n (q - s) * e q → e s`.
    have hs_lim : Filter.Tendsto
        (fun n : ℕ => ∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - s) * e q)
        Filter.atTop (nhds (e s)) := by
      have he_s : e_ext s = e s := Set.indicator_of_mem hs_pos e
      rw [← he_s]
      rcases exists_nat_gt (s⁻¹) with ⟨Ns, hNs⟩
      refine hs_conv.congr' ?_
      filter_upwards [eventually_ge_atTop Ns] with n hn
      have hrad_s : radSeq n < s := by
        dsimp [radSeq]
        have h1 : s⁻¹ < (n : ℝ) + 1 := by
          have hle : (Ns : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have h2 : 0 < (n : ℝ) + 1 := by positivity
        rw [one_div]
        exact (inv_lt_comm₀ hs_pos h2).mp h1
      simp only [MeasureTheory.convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      change (∫ q : ℝ, rhoSeq n (s - q) * e_ext q) =
        ∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - s) * e q
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      have heven : rhoSeq n (s - q) = rhoSeq n (q - s) := by
        have h1 : s - q = -(q - s) := by ring
        rw [h1, (rhoSeq_props n).2.2.2.1]
      dsimp only
      rw [heven]
      by_cases hq : 0 < q
      · have hqm : q ∈ Set.Ioi (0 : ℝ) := hq
        simp [e_ext, Set.indicator_of_mem hqm]
      · have hqn : q ∉ Set.Ioi (0 : ℝ) := hq
        simp only [e_ext, Set.indicator_of_notMem hqn, mul_zero]
    intro t hst
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp
    · have ht_pos : 0 < t := lt_trans hs_pos hst_lt
      rw [integral_Ioc_eq_integral_Ioo]
      have hfor_κ : ∀ κ : ℝ, 0 < κ →
          (e t - κ) + 2 * ∫ q in Set.Ioo s t, D q ≤ e s := by
        intro κ hκ
        rcases hlsc_rho ht_pos hκ with ⟨N1, hN1⟩
        let ηs : ℝ := min (s / 2) ((t - s) / 2)
        have hηs_pos : 0 < ηs := lt_min (half_pos hs_pos) (half_pos (sub_pos.mpr hst_lt))
        rcases exists_nat_gt (ηs⁻¹) with ⟨N2, hN2⟩
        let N0 : ℕ := max N1 N2
        have hineq_from : ∀ n ≥ N0,
            (e t - κ) + 2 * ∫ q in Set.Ioo (s + 1 * radSeq n) (t - radSeq n), D q ≤
              ∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - s) * e q := by
          intro n hn
          rcases hN1 n (le_trans (le_max_left _ _) hn) with ⟨hrad_t2, hlsc_n⟩
          have hrad_ηs : radSeq n < ηs := by
            dsimp [radSeq]
            have h1 : ηs⁻¹ < (n : ℝ) + 1 := by
              have hle : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
              linarith
            have h2 : 0 < (n : ℝ) + 1 := by positivity
            rw [one_div]
            exact (inv_lt_comm₀ hηs_pos h2).mp h1
          have hrad_s2 : radSeq n < s / 2 := hrad_ηs.trans_le (min_le_left _ _)
          have hrad_ts2 : radSeq n < (t - s) / 2 := hrad_ηs.trans_le (min_le_right _ _)
          rcases trapCutoff_props n hst_lt hrad_ts2 with
            ⟨htrap_cd, htrap_deriv, htrap_supp, _, htrap_zl, htrap_zr, htrap_one, htrap_bd⟩
          have hstar_n := hS (trapCutoff n s t) htrap_cd htrap_supp
            (fun q _ => (htrap_bd q).1)
          have htrap_at_0 : trapCutoff n s t 0 = 0 := htrap_zl 0 (by linarith)
          have hderiv_Ioi : (∫ q in Set.Ioi (0 : ℝ), deriv (trapCutoff n s t) q * e q) =
              (∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - s) * e q) -
              (∫ q in Set.Ioi (0 : ℝ), rhoSeq n (q - t) * e q) := by
            have hcongr : Set.EqOn (fun q : ℝ => deriv (trapCutoff n s t) q * e q)
                (fun q : ℝ => rhoSeq n (q - s) * e q - rhoSeq n (q - t) * e q)
                (Set.Ioi (0 : ℝ)) := fun q _ => by dsimp only; rw [htrap_deriv q]; ring
            rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
            exact integral_sub (hrho_e_int n (by linarith)) (hrho_e_int n (by linarith))
          have hD_trap_int : IntegrableOn (fun q : ℝ => trapCutoff n s t q * D q)
              (Set.Ioi (0 : ℝ)) volume := by
            have hr_pos : 0 < radSeq n := by dsimp [radSeq]; positivity
            have hT_n : 0 < t + radSeq n + 1 := by linarith
            have hD_big : IntegrableOn D (Set.Ioo (0 : ℝ) (t + radSeq n + 1)) volume :=
              hD (t + radSeq n + 1) hT_n
            have heq_ind : Set.indicator (Set.Ioi (0 : ℝ))
                (fun q : ℝ => trapCutoff n s t q * D q) =
                Set.indicator (Set.Ioo (0 : ℝ) (t + radSeq n + 1))
                  (fun q : ℝ => trapCutoff n s t q * D q) := by
              ext q
              simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo]
              split_ifs with h1 h2 h2
              · rfl
              · push Not at h2
                have hge : t + radSeq n ≤ q := by linarith [h2 h1]
                rw [htrap_zr q hge, zero_mul]
              · exfalso; exact h1 h2.1
              · rfl
            rw [← integrable_indicator_iff measurableSet_Ioi, heq_ind,
              integrable_indicator_iff measurableSet_Ioo]
            refine hD_big.mono'
              (htrap_cd.continuous.aestronglyMeasurable.mul hD_big.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (htrap_bd q).1, abs_of_nonneg (hD0 q)]
            exact mul_le_of_le_one_left (hD0 q) (htrap_bd q).2
          have hD_sub : (∫ q in Set.Ioo (s + 1 * radSeq n) (t - radSeq n), D q) ≤
              ∫ q in Set.Ioi (0 : ℝ), trapCutoff n s t q * D q := by
            have h1 : (∫ q in Set.Ioo (s + 1 * radSeq n) (t - radSeq n), D q) =
                ∫ q in Set.Ioo (s + 1 * radSeq n) (t - radSeq n), trapCutoff n s t q * D q := by
              refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
              rw [htrap_one q (by linarith [hq.1]) hq.2.le, one_mul]
            rw [h1]
            have hsub_Ioi : Set.Ioo (s + 1 * radSeq n) (t - radSeq n) ⊆ Set.Ioi (0 : ℝ) := by
              intro q hq
              rw [Set.mem_Ioi]
              have hr_nn : 0 ≤ radSeq n := by dsimp [radSeq]; positivity
              linarith [hq.1]
            exact setIntegral_mono_set hD_trap_int
              (Eventually.of_forall fun q => mul_nonneg (htrap_bd q).1 (hD0 q))
              (Eventually.of_forall hsub_Ioi)
          rw [hderiv_Ioi, htrap_at_0] at hstar_n
          linarith
        have hlim_lhs : Filter.Tendsto
            (fun n : ℕ =>
              (e t - κ) + 2 * ∫ q in Set.Ioo (s + 1 * radSeq n) (t - radSeq n), D q)
            Filter.atTop (nhds ((e t - κ) + 2 * ∫ q in Set.Ioo s t, D q)) :=
          tendsto_const_nhds.add ((hD_lim hs_pos.le hst_lt zero_le_one).const_mul 2)
        exact le_of_tendsto_of_tendsto hlim_lhs hs_lim (eventually_atTop.mpr ⟨N0, hineq_from⟩)
      by_contra hnot
      push Not at hnot
      let κ0 : ℝ := ((e t + 2 * ∫ q in Set.Ioo s t, D q) - e s) / 2
      have hκ0_pos : 0 < κ0 := by dsimp [κ0]; linarith
      have hle := hfor_κ κ0 hκ0_pos
      dsimp [κ0] at hle
      linarith

end NavierStokesPrevalence
