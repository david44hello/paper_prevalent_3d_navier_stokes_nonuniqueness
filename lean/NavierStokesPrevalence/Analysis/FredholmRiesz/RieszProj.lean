-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.FredholmRiesz.Complexify
public import NavierStokesPrevalence.Analysis.FredholmRiesz.Spectrum

@[expose] public section

namespace NavierStokesPrevalence.FredholmRiesz

open Filter Topology Metric MeasureTheory

/-! # Riesz spectral projection, compactness, reality, and power bounds -/

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma ne_zero_of_mem_sphere {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) : z ≠ 0 := by
  intro h0
  rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz
  exact hr.ne hz

/-! ## Algebraic resolvent identities -/

section ResolventAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma mul_resolvent_self' {A : X →L[ℂ] X} {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) :
    A * resolvent A z = z • resolvent A z - 1 := by
  have h1 : (algebraMap ℂ (X →L[ℂ] X) z - A) * resolvent A z = 1 :=
    Ring.mul_inverse_cancel _ hz
  rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul] at h1
  calc A * resolvent A z
      = z • resolvent A z - (z • resolvent A z - A * resolvent A z) := by abel
    _ = z • resolvent A z - 1 := by rw [h1]

lemma resolvent_mul_self {A : X →L[ℂ] X} {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) :
    resolvent A z * A = z • resolvent A z - 1 := by
  have h1 : resolvent A z * (algebraMap ℂ (X →L[ℂ] X) z - A) = 1 :=
    Ring.inverse_mul_cancel _ hz
  rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one] at h1
  calc resolvent A z * A
      = z • resolvent A z - (z • resolvent A z - resolvent A z * A) := by abel
    _ = z • resolvent A z - 1 := by rw [h1]

lemma resolvent_comm_of_comm {A B : X →L[ℂ] X} (hBA : B * A = A * B) {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) :
    B * resolvent A z = resolvent A z * B := by
  let Rz := resolvent A z
  have hL : (algebraMap ℂ (X →L[ℂ] X) z - A) * Rz = 1 := Ring.mul_inverse_cancel _ hz
  have hR : Rz * (algebraMap ℂ (X →L[ℂ] X) z - A) = 1 := Ring.inverse_mul_cancel _ hz
  have hcomm_sub : B * (algebraMap ℂ (X →L[ℂ] X) z - A) =
      (algebraMap ℂ (X →L[ℂ] X) z - A) * B := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, hBA]
  calc B * Rz = (Rz * (algebraMap ℂ (X →L[ℂ] X) z - A)) * (B * Rz) := by rw [hR, one_mul]
    _ = Rz * ((algebraMap ℂ (X →L[ℂ] X) z - A) * B) * Rz := by simp only [mul_assoc]
    _ = Rz * (B * (algebraMap ℂ (X →L[ℂ] X) z - A)) * Rz := by rw [hcomm_sub]
    _ = (Rz * B) * ((algebraMap ℂ (X →L[ℂ] X) z - A) * Rz) := by simp only [mul_assoc]
    _ = Rz * B := by rw [hL, mul_one]

lemma first_resolvent_id {A : X →L[ℂ] X} {z w : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hw : w ∈ resolventSet ℂ A) (hzw : z ≠ w) :
    resolvent A z * resolvent A w =
      (w - z)⁻¹ • (resolvent A z - resolvent A w) := by
  let Rz := resolvent A z
  let Rw := resolvent A w
  have hzR : Rz * (algebraMap ℂ (X →L[ℂ] X) z - A) = 1 := Ring.inverse_mul_cancel _ hz
  have hwL : (algebraMap ℂ (X →L[ℂ] X) w - A) * Rw = 1 := Ring.mul_inverse_cancel _ hw
  have hdiff : Rz - Rw = (w - z) • (Rz * Rw) := by
    calc Rz - Rw = Rz * ((algebraMap ℂ (X →L[ℂ] X) w - A) * Rw) -
            (Rz * (algebraMap ℂ (X →L[ℂ] X) z - A)) * Rw := by
          rw [hwL, hzR, mul_one, one_mul]
      _ = (Rz * (algebraMap ℂ (X →L[ℂ] X) w - A) -
            Rz * (algebraMap ℂ (X →L[ℂ] X) z - A)) * Rw := by
          rw [← mul_assoc Rz _ Rw, ← sub_mul]
      _ = Rz * ((algebraMap ℂ (X →L[ℂ] X) w - A) - (algebraMap ℂ (X →L[ℂ] X) z - A)) * Rw := by
          rw [← mul_sub]
      _ = Rz * ((w - z) • (1 : X →L[ℂ] X)) * Rw := by
          congr 2
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            sub_sub_sub_cancel_right, sub_smul]
      _ = (w - z) • (Rz * Rw) := by
          rw [mul_smul_comm, mul_one, smul_mul_assoc]
  have hwz_ne : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
  rw [hdiff, inv_smul_smul₀ hwz_ne]

lemma second_resolvent_id {A T0 : X →L[ℂ] X} {z : ℂ}
    (hzA : z ∈ resolventSet ℂ A) (hz0 : z ∈ resolventSet ℂ T0) :
    resolvent A z - resolvent T0 z =
      resolvent A z * (A - T0) * resolvent T0 z := by
  let RA := resolvent A z
  let R0 := resolvent T0 z
  have hA_R : RA * (algebraMap ℂ (X →L[ℂ] X) z - A) = 1 := Ring.inverse_mul_cancel _ hzA
  have h0_L : (algebraMap ℂ (X →L[ℂ] X) z - T0) * R0 = 1 := Ring.mul_inverse_cancel _ hz0
  calc RA - R0 = RA * ((algebraMap ℂ (X →L[ℂ] X) z - T0) * R0) -
          (RA * (algebraMap ℂ (X →L[ℂ] X) z - A)) * R0 := by
        rw [h0_L, hA_R, mul_one, one_mul]
    _ = (RA * (algebraMap ℂ (X →L[ℂ] X) z - T0) -
          RA * (algebraMap ℂ (X →L[ℂ] X) z - A)) * R0 := by
        rw [← mul_assoc RA _ R0, ← sub_mul]
    _ = RA * ((algebraMap ℂ (X →L[ℂ] X) z - T0) - (algebraMap ℂ (X →L[ℂ] X) z - A)) * R0 := by
        rw [← mul_sub]
    _ = RA * (A - T0) * R0 := by
        congr 2
        abel

end ResolventAlgebra

/-! ## Circle integral helpers and Riesz spectral operators -/

section ComplexBanach

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

lemma clm_circleIntegral_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    L (∮ z in C(c, R), f z) = ∮ z in C(c, R), L (f z) := by
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hf.out]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact L.map_smul (deriv (circleMap c R) θ) (f (circleMap c R θ))

lemma mul_left_circleIntegral (B : X →L[ℂ] X) {f : ℂ → X →L[ℂ] X} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) :
    B * (∮ z in C(c, R), f z) = ∮ z in C(c, R), B * f z :=
  clm_circleIntegral_comm (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) B) hf

lemma mul_right_circleIntegral (B : X →L[ℂ] X) {f : ℂ → X →L[ℂ] X} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) :
    (∮ z in C(c, R), f z) * B = ∮ z in C(c, R), f z * B :=
  clm_circleIntegral_comm ((ContinuousLinearMap.mul ℂ (X →L[ℂ] X)).flip B) hf

lemma circleIntegral_zpow_const {n : ℤ} (hn : n ≠ -1) (M : X →L[ℂ] X) (R : ℝ) :
    (∮ z in C(0, R), (z ^ n) • M) = 0 := by
  have heq : (fun z : ℂ => (z ^ n) • M) = fun z : ℂ => ((z - 0) ^ n) • M := by
    funext z
    rw [sub_zero]
  rw [heq, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_zpow_of_ne hn 0 0 R, zero_smul]

lemma circleIntegral_inv_const (M : X →L[ℂ] X) {R : ℝ} (hR : R ≠ 0) :
    (∮ z in C(0, R), z⁻¹ • M) = (2 * Real.pi * Complex.I : ℂ) • M := by
  have heq : (fun z : ℂ => z⁻¹ • M) = fun z : ℂ => (z - 0)⁻¹ • M := by
    funext z
    rw [sub_zero]
  rw [heq, circleIntegral.integral_smul_const, circleIntegral.integral_sub_center_inv 0 hR]

lemma differentiableAt_resolvent {A : X →L[ℂ] X} {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) :
    DifferentiableAt ℂ (resolvent A) z :=
  (spectrum.hasDerivAt_resolvent_const_left hz).differentiableAt

lemma continuousOn_resolvent {A : X →L[ℂ] X} {S : Set ℂ}
    (hS : S ⊆ resolventSet ℂ A) :
    ContinuousOn (resolvent A) S :=
  fun _ hz => (differentiableAt_resolvent (hS hz)).continuousAt.continuousWithinAt

lemma circleIntegrable_resolvent {A : X →L[ℂ] X} {r : ℝ} (hr : 0 ≤ r)
    (hS : Metric.sphere (0 : ℂ) r ⊆ resolventSet ℂ A) :
    CircleIntegrable (resolvent A) 0 r :=
  (continuousOn_resolvent hS).circleIntegrable hr

lemma circleIntegrable_zpow_resolvent {A : X →L[ℂ] X} {r : ℝ} (hr : 0 < r)
    (hS : Metric.sphere (0 : ℂ) r ⊆ resolventSet ℂ A) (n : ℤ) :
    CircleIntegrable (fun z : ℂ => (z ^ n) • resolvent A z) 0 r := by
  have hz_cont : ContinuousOn (fun z : ℂ => z ^ n) (Metric.sphere (0 : ℂ) r) :=
    (continuousOn_id' _).zpow₀ n fun z hz => Or.inl (ne_zero_of_mem_sphere hr hz)
  exact (hz_cont.smul (continuousOn_resolvent hS)).circleIntegrable hr.le

/-! ## Riesz spectral projections `rieszSlow` and `rieszFast` -/

/-- Riesz spectral projection onto the slow spectral subspace inside `|z| = ρ`. -/
noncomputable def rieszSlow (A : X →L[ℂ] X) (ρ : ℝ) : X →L[ℂ] X :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ), resolvent A z

/-- Complementary Riesz spectral projection onto the fast spectral subspace outside `|z| = ρ`. -/
noncomputable def rieszFast (A : X →L[ℂ] X) (ρ : ℝ) : X →L[ℂ] X :=
  1 - rieszSlow A ρ

/-- Annulus invariance of `rieszSlow A r`. -/
lemma rieszSlow_eq_of_annulus {A : X →L[ℂ] X} {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (hann : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ resolventSet ℂ A) :
    rieszSlow A R = rieszSlow A r := by
  dsimp only [rieszSlow]
  congr 1
  have hsub : Metric.closedBall (0 : ℂ) R \ Metric.ball (0 : ℂ) r ⊆
      resolventSet ℂ A := by
    rintro z ⟨hzR, hzr⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hzR
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hzr
    exact hann z hzr hzR
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hle
    Set.countable_empty (continuousOn_resolvent hsub) fun z hz => ?_
  refine differentiableAt_resolvent (hsub ⟨Metric.ball_subset_closedBall hz.1.1, ?_⟩)
  intro hball
  exact hz.1.2 (Metric.ball_subset_closedBall hball)

/-- Any operator commuting with `A` commutes with `rieszSlow A ρ`. -/
lemma comm_rieszSlow {A B : X →L[ℂ] X} (hBA : B * A = A * B) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ A) :
    B * rieszSlow A ρ = rieszSlow A ρ * B := by
  dsimp only [rieszSlow]
  have hint : CircleIntegrable (resolvent A) 0 ρ := circleIntegrable_resolvent hρ hS
  rw [mul_smul_comm, smul_mul_assoc, mul_left_circleIntegral B hint,
    mul_right_circleIntegral B hint]
  congr 1
  refine circleIntegral.integral_congr hρ fun z hz => ?_
  exact resolvent_comm_of_comm hBA (hS hz)

/-- Any operator commuting with `A` commutes with `rieszFast A ρ`. -/
lemma comm_rieszFast {A B : X →L[ℂ] X} (hBA : B * A = A * B) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ A) :
    B * rieszFast A ρ = rieszFast A ρ * B := by
  dsimp only [rieszFast]
  rw [mul_sub, sub_mul, mul_one, one_mul, comm_rieszSlow hBA hρ hS]

/-- Helper: Fubini swap for `∮ z in C(0, ρ), ∮ w in C(0, ρ₂), (w - z)⁻¹ • R w` when `0 < ρ < ρ₂`. -/
private lemma double_circleIntegral_outer_vanish {A : X →L[ℂ] X} {ρ ρ₂ : ℝ}
    (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hS₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ A) :
    (∮ z in C(0, ρ), ∮ w in C(0, ρ₂), (w - z)⁻¹ • resolvent A w) = 0 := by
  have hρ₂_pos : 0 < ρ₂ := hρ.trans hρ₂
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let F : ℝ → ℝ → X →L[ℂ] X := fun θ φ =>
    deriv (circleMap 0 ρ) θ • deriv (circleMap 0 ρ₂) φ •
      (circleMap 0 ρ₂ φ - circleMap 0 ρ θ)⁻¹ • resolvent A (circleMap 0 ρ₂ φ)
  have hne : ∀ θ φ : ℝ, circleMap 0 ρ₂ φ - circleMap 0 ρ θ ≠ 0 := by
    intro θ φ h0
    have heq : ‖circleMap 0 ρ₂ φ‖ = ‖circleMap 0 ρ θ‖ := congrArg norm (sub_eq_zero.mp h0)
    simp only [norm_circleMap_zero, abs_of_pos hρ, abs_of_pos hρ₂_pos] at heq
    exact hρ₂.ne' heq
  have hF_cont : Continuous (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    have hd1 : Continuous (fun p : ℝ × ℝ => deriv (circleMap 0 ρ) p.1) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap 0 ρ).comp continuous_fst).mul continuous_const
    have hd2 : Continuous (fun p : ℝ × ℝ => deriv (circleMap 0 ρ₂) p.2) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap 0 ρ₂).comp continuous_snd).mul continuous_const
    have hinv : Continuous (fun p : ℝ × ℝ => (circleMap 0 ρ₂ p.2 - circleMap 0 ρ p.1)⁻¹) :=
      (((continuous_circleMap 0 ρ₂).comp continuous_snd).sub
        ((continuous_circleMap 0 ρ).comp continuous_fst)).inv₀ fun p => hne p.1 p.2
    have hR : Continuous (fun p : ℝ × ℝ => resolvent A (circleMap 0 ρ₂ p.2)) :=
      (continuousOn_resolvent hS₂).comp_continuous
        ((continuous_circleMap 0 ρ₂).comp continuous_snd)
        fun p => circleMap_mem_sphere 0 hρ₂_pos.le p.2
    exact hd1.smul (hd2.smul (hinv.smul hR))
  have hF_int : Integrable (Function.uncurry F) (μI.prod μI) := by
    have hbox : μI.prod μI =
        volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
      Measure.prod_restrict _ _
    rw [hbox]
    let Kbox : Set (ℝ × ℝ) :=
      Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hKbox : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    have hintK : IntegrableOn (Function.uncurry F) Kbox volume :=
      hF_cont.continuousOn.integrableOn_compact hKbox
    exact hintK.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hrewrite : (∮ z in C(0, ρ), ∮ w in C(0, ρ₂), (w - z)⁻¹ • resolvent A w) =
      ∫ θ, (∫ φ, F θ φ ∂μI) ∂μI := by
    unfold circleIntegral
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← MeasureTheory.integral_smul]
  rw [hrewrite, MeasureTheory.integral_integral_swap hF_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun φ => ?_)
  dsimp only
  let w : ℂ := circleMap 0 ρ₂ φ
  have hw_norm : ‖w‖ = ρ₂ := by
    dsimp only [w]
    rw [norm_circleMap_zero, abs_of_pos hρ₂_pos]
  have hinner_eq : (∫ θ, F θ φ ∂μI) =
      deriv (circleMap 0 ρ₂) φ •
        ((∮ z in C(0, ρ), (w - z)⁻¹) • resolvent A w) := by
    have h1 : (fun θ : ℝ => F θ φ) = fun θ : ℝ =>
        deriv (circleMap 0 ρ₂) φ •
          (deriv (circleMap 0 ρ) θ • ((w - circleMap 0 ρ θ)⁻¹ • resolvent A w)) := by
      funext θ
      dsimp only [F, w]
      rw [smul_comm (deriv (circleMap 0 ρ) θ) (deriv (circleMap 0 ρ₂) φ)]
    rw [h1, MeasureTheory.integral_smul, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    change deriv (circleMap 0 ρ₂) φ • (∮ z in C(0, ρ), (w - z)⁻¹ • resolvent A w) = _
    rw [circleIntegral.integral_smul_const]
  rw [hinner_eq]
  have hzero_z : (∮ z in C(0, ρ), (w - z)⁻¹) = 0 := by
    have hdiff : DiffContOnCl ℂ (fun z : ℂ => (w - z)⁻¹) (Metric.ball (0 : ℂ) ρ) := by
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · apply DifferentiableAt.differentiableWithinAt
        refine (differentiableAt_const w |>.sub differentiableAt_id).inv ?_
        rw [Metric.mem_ball, dist_zero_right] at hz
        intro h0
        have : ‖w‖ = ‖z‖ := congrArg norm (sub_eq_zero.mp h0)
        linarith
      · rw [closure_ball (0 : ℂ) hρ.ne'] at hz
        apply ContinuousAt.continuousWithinAt
        refine (continuousAt_const.sub continuousAt_id).inv₀ ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        intro h0
        have : ‖w‖ = ‖z‖ := congrArg norm (sub_eq_zero.mp h0)
        linarith
    exact hdiff.circleIntegral_eq_zero hρ.le
  rw [hzero_z, zero_smul, smul_zero]
  rfl

/-- `rieszSlow A ρ` is an idempotent projection (`E^2 = E`). -/
theorem rieszSlow_idem {A : X →L[ℂ] X} {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → z ∈ resolventSet ℂ A) :
    rieszSlow A ρ * rieszSlow A ρ = rieszSlow A ρ := by
  have hρ₂_pos : 0 < ρ₂ := hρ.trans hρ₂
  have hS₁ : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ A := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann z (le_of_eq hz.symm) (hz.le.trans hρ₂.le)
  have hS₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ A := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann z (hρ₂.le.trans (le_of_eq hz.symm)) hz.le
  nth_rw 2 [← rieszSlow_eq_of_annulus hρ hρ₂.le hann]
  dsimp only [rieszSlow]
  rw [smul_mul_smul_comm]
  have hint₁ : CircleIntegrable (resolvent A) 0 ρ := circleIntegrable_resolvent hρ.le hS₁
  have hint₂ : CircleIntegrable (resolvent A) 0 ρ₂ :=
    circleIntegrable_resolvent hρ₂_pos.le hS₂
  rw [mul_right_circleIntegral _ hint₁]
  have hprod_eq : (∮ z in C(0, ρ), resolvent A z * (∮ w in C(0, ρ₂), resolvent A w)) =
      (2 * Real.pi * Complex.I : ℂ) • ∮ z in C(0, ρ), resolvent A z := by
    have hstep1 : (∮ z in C(0, ρ), resolvent A z *
        (∮ w in C(0, ρ₂), resolvent A w)) =
        ∮ z in C(0, ρ),
          ((2 * Real.pi * Complex.I : ℂ) • resolvent A z -
            ∮ w in C(0, ρ₂), (w - z)⁻¹ • resolvent A w) := by
      refine circleIntegral.integral_congr hρ.le fun z hz => ?_
      rw [mul_left_circleIntegral _ hint₂]
      have hz_norm : ‖z‖ = ρ := by rwa [Metric.mem_sphere, dist_zero_right] at hz
      have hw_ne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ₂, z ≠ w := by
        intro w hw hzw
        rw [Metric.mem_sphere, dist_zero_right, ← hzw, hz_norm] at hw
        exact hρ₂.ne hw
      have hcongr_w : (∮ w in C(0, ρ₂), resolvent A z * resolvent A w) =
          ∮ w in C(0, ρ₂),
            ((w - z)⁻¹ • resolvent A z - (w - z)⁻¹ • resolvent A w) := by
        refine circleIntegral.integral_congr hρ₂_pos.le fun w hw => ?_
        rw [first_resolvent_id (hS₁ hz) (hS₂ hw) (hw_ne w hw), smul_sub]
      have hw_inv_cont : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (Metric.sphere (0 : ℂ) ρ₂) :=
        ((continuousOn_id' _).sub continuousOn_const).inv₀ fun w hw =>
          sub_ne_zero.mpr (hw_ne w hw).symm
      have hi1 : CircleIntegrable (fun w : ℂ => (w - z)⁻¹ • resolvent A z) 0 ρ₂ :=
        (hw_inv_cont.smul continuousOn_const).circleIntegrable hρ₂_pos.le
      have hi2 : CircleIntegrable (fun w : ℂ => (w - z)⁻¹ • resolvent A w) 0 ρ₂ :=
        (hw_inv_cont.smul (continuousOn_resolvent hS₂)).circleIntegrable hρ₂_pos.le
      rw [hcongr_w, circleIntegral.integral_sub hi1 hi2, circleIntegral.integral_smul_const,
        circleIntegral.integral_sub_inv_of_mem_ball
          (by rw [Metric.mem_ball, dist_zero_right, hz_norm]; exact hρ₂)]
    rw [hstep1]
    have hg1 : CircleIntegrable
        (fun z : ℂ => (2 * Real.pi * Complex.I : ℂ) • resolvent A z) 0 ρ :=
      (ContinuousOn.fun_smul continuousOn_const (continuousOn_resolvent hS₁)).circleIntegrable
        hρ.le
    have hg2_cont : ContinuousOn
        (fun z : ℂ => ∮ w in C(0, ρ₂), (w - z)⁻¹ • resolvent A w)
        (Metric.sphere (0 : ℂ) ρ) := by
      let ρ₂_nn : NNReal := ⟨ρ₂, hρ₂_pos.le⟩
      have hp := hasFPowerSeriesOn_cauchy_integral
        (f := resolvent A) (c := 0) (R := ρ₂_nn) hint₂ hρ₂_pos
      have hc_ball : ContinuousOn
          (fun z : ℂ => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
            ∮ w in C(0, ρ₂), (w - z)⁻¹ • resolvent A w)
          (Metric.ball (0 : ℂ) ρ₂) := by
        have h1 := hp.continuousOn
        rwa [Metric.eball_coe] at h1
      have hsub_ball : Metric.sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) ρ₂ := by
        intro z hz
        rw [Metric.mem_sphere, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right, hz]
        exact hρ₂
      have hc_smul : ContinuousOn
          (fun z : ℂ => (2 * Real.pi * Complex.I : ℂ) •
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
              ∮ w in C(0, ρ₂), (w - z)⁻¹ • resolvent A w))
          (Metric.sphere (0 : ℂ) ρ) :=
        ContinuousOn.const_smul (hc_ball.mono hsub_ball) (2 * Real.pi * Complex.I : ℂ)
      refine hc_smul.congr fun z _ => ?_
      exact (smul_inv_smul₀ two_pi_I_ne_zero
        (∮ w in C(0, ρ₂), (w - z)⁻¹ • resolvent A w)).symm
    rw [circleIntegral.integral_sub hg1 (hg2_cont.circleIntegrable hρ.le),
      double_circleIntegral_outer_vanish hρ hρ₂ hS₂, sub_zero, circleIntegral.integral_smul]
  rw [hprod_eq, smul_smul, mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, mul_one]

/-- `rieszFast A ρ = 1 - rieszSlow A ρ` is an idempotent projection (`P^2 = P`). -/
theorem rieszFast_idem {A : X →L[ℂ] X} {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → z ∈ resolventSet ℂ A) :
    rieszFast A ρ * rieszFast A ρ = rieszFast A ρ := by
  dsimp only [rieszFast]
  rw [sub_mul, one_mul, mul_sub, mul_one, rieszSlow_idem hρ hρ₂ hann, sub_self, sub_zero]

/-! ## Compactness of `rieszFast A ρ` -/

/-- For `‖T0‖ ≤ q < ρ` (`0 ≤ q`), `rieszSlow T0 ρ = 1`. -/
lemma rieszSlow_eq_one_of_norm_lt {T0 : X →L[ℂ] X} {q ρ : ℝ}
    (hq0 : 0 ≤ q) (hT0 : ‖T0‖ ≤ q) (hqρ : q < ρ) :
    rieszSlow T0 ρ = 1 := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hq0 hqρ
  have hnorm_le : ∀ m : ℕ, ‖rieszSlow T0 ρ - 1‖ ≤ q * (ρ + (m : ℝ) + 1 - q)⁻¹ := by
    intro m
    let R : ℝ := ρ + (m : ℝ) + 1
    have hρR : ρ ≤ R := by dsimp only [R]; linarith
    have hqR : q < R := lt_of_lt_of_le hqρ hρR
    have hR_pos : 0 < R := lt_of_lt_of_le hρ_pos hρR
    have hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ resolventSet ℂ T0 := fun z hz1 _ =>
      mem_resolventSet_of_norm_lt hq0 hT0 (lt_of_lt_of_le hqρ hz1)
    rw [← rieszSlow_eq_of_annulus hρ_pos hρR hann]
    have hone : (1 : X →L[ℂ] X) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, R), z⁻¹ • (1 : X →L[ℂ] X) := by
      rw [circleIntegral_inv_const _ hR_pos.ne', inv_smul_smul₀ two_pi_I_ne_zero]
    have hS_R : Metric.sphere (0 : ℂ) R ⊆ resolventSet ℂ T0 := fun z hz => by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact mem_resolventSet_of_norm_lt hq0 hT0 (hz.symm ▸ hqR)
    have hint1 : CircleIntegrable (resolvent T0) 0 R :=
      circleIntegrable_resolvent hR_pos.le hS_R
    have hint2 : CircleIntegrable (fun z : ℂ => z⁻¹ • (1 : X →L[ℂ] X)) 0 R :=
      (((continuousOn_id' _).inv₀ fun z hz =>
        ne_zero_of_mem_sphere hR_pos hz).smul continuousOn_const).circleIntegrable hR_pos.le
    dsimp only [rieszSlow]
    nth_rw 1 [hone]
    rw [← smul_sub, ← circleIntegral.integral_sub hint1 hint2]
    have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖resolvent T0 z - z⁻¹ • (1 : X →L[ℂ] X)‖ ≤
          R⁻¹ * q * (R - q)⁻¹ := by
      intro z hz
      have hz_norm : ‖z‖ = R := by rwa [Metric.mem_sphere, dist_zero_right] at hz
      have hz_ne : z ≠ 0 := ne_zero_of_mem_sphere hR_pos hz
      have hid_z : resolvent T0 z - z⁻¹ • (1 : X →L[ℂ] X) =
          z⁻¹ • (T0 * resolvent T0 z) := by
        rw [mul_resolvent_self' (hS_R hz), smul_sub, inv_smul_smul₀ hz_ne]
      rw [hid_z, norm_smul, norm_inv, hz_norm]
      have hres_le : ‖resolvent T0 z‖ ≤ (R - q)⁻¹ := by
        have h1 := norm_resolvent_le hq0 hT0 (hz_norm.symm ▸ hqR)
        rwa [hz_norm] at h1
      calc R⁻¹ * ‖T0 * resolvent T0 z‖
          ≤ R⁻¹ * (‖T0‖ * ‖resolvent T0 z‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
              (inv_nonneg.mpr hR_pos.le)
        _ ≤ R⁻¹ * (q * (R - q)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hT0 hres_le (norm_nonneg _) hq0)
              (inv_nonneg.mpr hR_pos.le)
        _ = R⁻¹ * q * (R - q)⁻¹ := by ring
    calc ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(0, R), (resolvent T0 z - z⁻¹ • (1 : X →L[ℂ] X))‖
        ≤ R * (R⁻¹ * q * (R - q)⁻¹) :=
          circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le hbound
      _ = q * (R - q)⁻¹ := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
  have hlim : Tendsto (fun m : ℕ => q * (ρ + (m : ℝ) + 1 - q)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + (ρ + 1 - q)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun m : ℕ => (ρ + (m : ℝ) + 1 - q)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (h1.congr fun m => ?_)
      ring
    simpa using tendsto_const_nhds.mul h2
  have hle0 : ‖rieszSlow T0 ρ - 1‖ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hnorm_le)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

omit [CompleteSpace X] in
/-- A finite sum of compact operators in `X →L[ℂ] X` is compact. -/
private lemma isCompactOperator_finset_sum {ι : Type*} (s : Finset ι) (f : ι → X →L[ℂ] X)
    (hf : ∀ i ∈ s, IsCompactOperator (f i)) :
    IsCompactOperator ((∑ i ∈ s, f i : X →L[ℂ] X) : X → X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact isCompactOperator_zero
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : IsCompactOperator (f a) := hf a (Finset.mem_insert_self a t)
      have h2 : IsCompactOperator ((∑ i ∈ t, f i : X →L[ℂ] X) : X → X) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact h1.add h2

/-- The interval integral over `[0, 2π]` of a continuous curve of compact operators is compact. -/
private lemma isCompactOperator_intervalIntegral {g : ℝ → X →L[ℂ] X}
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hg_comp : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), IsCompactOperator (g θ)) :
    IsCompactOperator ((∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : X →L[ℂ] X) : X → X) := by
  let S : ℕ → X →L[ℂ] X := fun m =>
    ∑ k ∈ Finset.range (m + 1),
      ((2 * Real.pi / ((m : ℝ) + 1)) : ℝ) •
        g ((k : ℝ) * (2 * Real.pi / ((m : ℝ) + 1)))
  have hS_comp : ∀ m : ℕ, IsCompactOperator (S m) := by
    intro m
    refine isCompactOperator_finset_sum (Finset.range (m + 1)) _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hpos : 0 < (m : ℝ) + 1 := by positivity
    have hmem : (k : ℝ) * (2 * Real.pi / ((m : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      have hkle : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (Nat.le_of_lt hk)
      calc (k : ℝ) * (2 * Real.pi / ((m : ℝ) + 1))
          ≤ ((m : ℝ) + 1) * (2 * Real.pi / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hkle (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ hpos.ne'
    exact (hg_comp _ hmem).smul _
  have hS_lim : Tendsto S atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ)) := by
    have hunif : UniformContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.uniformContinuousOn_iff.mp hunif (ε / (4 * Real.pi))
        (div_pos hε (by positivity)) with ⟨δ, hδ_pos, hδ⟩
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * Real.pi / δ < (M : ℝ) := exists_nat_gt _
    refine ⟨M, fun m hm => ?_⟩
    let h : ℝ := 2 * Real.pi / ((m : ℝ) + 1)
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    have hh_lt_δ : h < δ := by
      dsimp only [h]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have hlt1 : 2 * Real.pi < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM
      have hle2 : (M : ℝ) < (m : ℝ) + 1 := by
        have : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      nlinarith
    let a : ℕ → ℝ := fun k => (k : ℝ) * h
    have ha_mem : ∀ k ≤ m + 1, a k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      intro k hk
      refine ⟨by dsimp only [a]; positivity, ?_⟩
      dsimp only [a, h]
      have hkle : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
      calc (k : ℝ) * (2 * Real.pi / ((m : ℝ) + 1))
          ≤ ((m : ℝ) + 1) * (2 * Real.pi / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hkle (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ (by positivity)
    have hint_seg : ∀ k < m + 1, IntervalIntegrable g volume (a k) (a (k + 1)) := by
      intro k hk
      have hle_ak : a k ≤ a (k + 1) := by
        dsimp only [a]
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith [hh_pos]
      refine (hg_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hle_ak]
      exact Set.Icc_subset_Icc (ha_mem k (Nat.le_of_lt hk)).1 (ha_mem (k + 1) hk).2
    have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
        ∑ k ∈ Finset.range (m + 1), ∫ θ in a k..a (k + 1), g θ := by
      have ha0 : a 0 = 0 := by simp [a]
      have ham : a (m + 1) = 2 * Real.pi := by
        dsimp only [a, h]
        rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
      rw [← ha0, ← ham]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk => hint_seg k hk).symm
    have hSm_eq : S m =
        ∑ k ∈ Finset.range (m + 1), ∫ _θ in a k..a (k + 1), g (a k) := by
      dsimp only [S]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const]
      have hdiff_a : a (k + 1) - a k = h := by
        dsimp only [a]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hdiff_a]
    rw [dist_eq_norm, norm_sub_rev, hsplit, hSm_eq, ← Finset.sum_sub_distrib]
    have hsum_bound : ‖∑ k ∈ Finset.range (m + 1),
          ((∫ θ in a k..a (k + 1), g θ) - ∫ _θ in a k..a (k + 1), g (a k))‖ ≤
        ∑ _k ∈ Finset.range (m + 1), (ε / (4 * Real.pi)) * h := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [Finset.mem_range] at hk
      rw [← intervalIntegral.integral_sub (hint_seg k hk) intervalIntegrable_const]
      have hle_ak : a k ≤ a (k + 1) := by
        dsimp only [a]
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith [hh_pos]
      have hdiff_a : |a (k + 1) - a k| = h := by
        have : a (k + 1) - a k = h := by
          dsimp only [a]
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rw [this, abs_of_pos hh_pos]
      rw [← hdiff_a]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Set.uIoc_of_le hle_ak] at hθ
      have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨le_trans (ha_mem k (Nat.le_of_lt hk)).1 hθ.1.le,
          le_trans hθ.2 (ha_mem (k + 1) hk).2⟩
      have hdist_θ : dist θ (a k) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hθ.1)]
        have : a (k + 1) - a k = h := by
          dsimp only [a]
          rw [Nat.cast_add, Nat.cast_one]
          ring
        linarith [hθ.2]
      have hlt := hδ θ hθ_mem (a k) (ha_mem k (Nat.le_of_lt hk)) hdist_θ
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have htot : ∑ _k ∈ Finset.range (m + 1), (ε / (4 * Real.pi)) * h = ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [h]
      rw [Nat.cast_add, Nat.cast_one]
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      field_simp
      norm_num
    linarith
  exact isCompactOperator_of_tendsto hS_lim (Eventually.of_forall hS_comp)

/-- For `A = T0 + K` with `‖T0‖ ≤ q < ρ` (`0 ≤ q`) and `K` compact, `rieszFast A ρ` is compact. -/
theorem isCompactOperator_rieszFast {A T0 : X →L[ℂ] X} {q ρ : ℝ}
    (hq0 : 0 ≤ q) (hT0 : ‖T0‖ ≤ q) (hK : IsCompactOperator (A - T0)) (hqρ : q < ρ)
    (hSA : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ A) :
    IsCompactOperator (rieszFast A ρ) := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hq0 hqρ
  have hS0 : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ T0 := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact mem_resolventSet_of_norm_lt hq0 hT0 (hz.symm ▸ hqρ)
  have heq : rieszFast A ρ =
      -((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, ρ), resolvent A z * (A - T0) * resolvent T0 z) := by
    dsimp only [rieszFast]
    rw [← rieszSlow_eq_one_of_norm_lt hq0 hT0 hqρ, ← neg_sub (rieszSlow A ρ) (rieszSlow T0 ρ)]
    dsimp only [rieszSlow]
    rw [← smul_sub,
      ← circleIntegral.integral_sub (circleIntegrable_resolvent hρ_pos.le hSA)
        (circleIntegrable_resolvent hρ_pos.le hS0)]
    congr 2
    refine circleIntegral.integral_congr hρ_pos.le fun z hz => ?_
    exact second_resolvent_id (hSA hz) (hS0 hz)
  rw [heq]
  unfold circleIntegral
  let g : ℝ → X →L[ℂ] X := fun θ =>
    deriv (circleMap 0 ρ) θ •
      (resolvent A (circleMap 0 ρ θ) * (A - T0) *
        resolvent T0 (circleMap 0 ρ θ))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    dsimp only [g]
    have hd : ContinuousOn (deriv (circleMap 0 ρ)) (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      rw [show deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * Complex.I from
        funext (deriv_circleMap 0 ρ)]
      exact ((continuous_circleMap 0 ρ).mul continuous_const).continuousOn
    have hRA : ContinuousOn (fun θ : ℝ => resolvent A (circleMap 0 ρ θ))
        (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (continuousOn_resolvent hSA).comp (continuous_circleMap 0 ρ).continuousOn
        fun θ _ => circleMap_mem_sphere 0 hρ_pos.le θ
    have hR0 : ContinuousOn (fun θ : ℝ => resolvent T0 (circleMap 0 ρ θ))
        (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (continuousOn_resolvent hS0).comp (continuous_circleMap 0 ρ).continuousOn
        fun θ _ => circleMap_mem_sphere 0 hρ_pos.le θ
    exact hd.smul ((hRA.mul continuousOn_const).mul hR0)
  have hg_comp : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), IsCompactOperator (g θ) := by
    intro θ _
    dsimp only [g]
    have h1 : IsCompactOperator
        (resolvent A (circleMap 0 ρ θ) * (A - T0)) :=
      hK.clm_comp (resolvent A (circleMap 0 ρ θ))
    have h2 : IsCompactOperator
        ((resolvent A (circleMap 0 ρ θ) * (A - T0)) *
          resolvent T0 (circleMap 0 ρ θ)) :=
      h1.comp_clm (resolvent T0 (circleMap 0 ρ θ))
    exact h2.smul _
  exact ((isCompactOperator_intervalIntegral hg_cont hg_comp).smul
    (2 * Real.pi * Complex.I : ℂ)⁻¹).neg

/-! ## Power bounds on slow and fast Riesz subspaces -/

lemma pow_mul_rieszSlow_eq {A : X →L[ℂ] X} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hS₁ : Metric.sphere (0 : ℂ) ρ₁ ⊆ resolventSet ℂ A) (n : ℕ) :
    A ^ n * rieszSlow A ρ₁ =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, ρ₁), (z ^ n) • resolvent A z := by
  induction n with
  | zero =>
      simp only [pow_zero, one_mul, one_smul, rieszSlow]
  | succ k ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm]
      have hintk : CircleIntegrable (fun z : ℂ => (z ^ (k : ℤ)) • resolvent A z) 0 ρ₁ :=
        circleIntegrable_zpow_resolvent hρ₁ hS₁ (k : ℤ)
      have hintk' : CircleIntegrable (fun z : ℂ => (z ^ k) • resolvent A z) 0 ρ₁ := by
        simpa only [zpow_natCast] using hintk
      rw [mul_left_circleIntegral A hintk']
      congr 1
      have hcongr : (∮ z in C(0, ρ₁), A * ((z ^ k) • resolvent A z)) =
          ∮ z in C(0, ρ₁), ((z ^ (k + 1)) • resolvent A z -
            (z ^ (k : ℤ)) • (1 : X →L[ℂ] X)) := by
        refine circleIntegral.integral_congr hρ₁.le fun z hz => ?_
        rw [mul_smul_comm, mul_resolvent_self' (hS₁ hz), smul_sub, smul_smul, ← pow_succ,
          zpow_natCast]
      have hint_succ : CircleIntegrable
          (fun z : ℂ => (z ^ (k + 1)) • resolvent A z) 0 ρ₁ := by
        simpa only [zpow_natCast] using circleIntegrable_zpow_resolvent hρ₁ hS₁ ((k + 1 : ℕ) : ℤ)
      have hint_const : CircleIntegrable
          (fun z : ℂ => (z ^ (k : ℤ)) • (1 : X →L[ℂ] X)) 0 ρ₁ := by
        have hzc : ContinuousOn (fun z : ℂ => z ^ (k : ℤ)) (Metric.sphere (0 : ℂ) ρ₁) := by
          simpa only [zpow_natCast] using (continuous_pow k).continuousOn
        exact (hzc.smul continuousOn_const).circleIntegrable hρ₁.le
      rw [hcongr, circleIntegral.integral_sub hint_succ hint_const,
        circleIntegral_zpow_const (by omega : (k : ℤ) ≠ -1), sub_zero]

/-- Slow-subspace power bound `‖A^n * rieszSlow A ρ‖ ≤ C_slow * ρ₁^n`. -/
theorem exists_slow_pow_bound {A : X →L[ℂ] X} {ρ₁ ρ : ℝ} (hρ₁ : 0 < ρ₁) (hle : ρ₁ ≤ ρ)
    (hann : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → ‖z‖ ≤ ρ → z ∈ resolventSet ℂ A) :
    ∃ C_slow : ℝ, 0 < C_slow ∧
      ∀ n : ℕ, ‖A ^ n * rieszSlow A ρ‖ ≤ C_slow * ρ₁ ^ n := by
  have hS₁ : Metric.sphere (0 : ℂ) ρ₁ ⊆ resolventSet ℂ A := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann z (le_of_eq hz.symm) (hz.le.trans hle)
  rcases (isCompact_sphere (0 : ℂ) ρ₁).exists_bound_of_continuousOn
      (continuousOn_resolvent hS₁) with ⟨M₀, hM₀⟩
  let M₁ : ℝ := max 1 M₀
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  let C_slow : ℝ := ρ₁ * M₁
  refine ⟨C_slow, mul_pos hρ₁ hM₁_pos, fun n => ?_⟩
  rw [rieszSlow_eq_of_annulus hρ₁ hle hann, pow_mul_rieszSlow_eq hρ₁ hS₁ n]
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) ρ₁,
      ‖(z ^ n) • resolvent A z‖ ≤ ρ₁ ^ n * M₁ := by
    intro z hz
    have hz_norm : ‖z‖ = ρ₁ := by rwa [Metric.mem_sphere, dist_zero_right] at hz
    rw [norm_smul, norm_pow, hz_norm]
    exact mul_le_mul_of_nonneg_left ((hM₀ z hz).trans (le_max_right 1 M₀))
      (pow_nonneg hρ₁.le n)
  calc ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, ρ₁), (z ^ n) • resolvent A z‖
      ≤ ρ₁ * (ρ₁ ^ n * M₁) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ₁.le hbound
    _ = C_slow * ρ₁ ^ n := by dsimp only [C_slow]; ring

/-- Contour integral `-(2πi)⁻¹ ∮_{|z|=ρ₂} z^{-n} (z - A)⁻¹ dz`. -/
noncomputable def rieszInvInt (A : X →L[ℂ] X) (ρ₂ : ℝ) (n : ℕ) : X →L[ℂ] X :=
  -((2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z in C(0, ρ₂), (z ^ (-(n : ℤ))) • resolvent A z)

/-- Partial inverse of `A` on the fast Riesz subspace `rieszFast A ρ`. -/
noncomputable def rieszFastInv (A : X →L[ℂ] X) (ρ ρ₂ : ℝ) : X →L[ℂ] X :=
  rieszFast A ρ * rieszInvInt A ρ₂ 1

lemma mul_rieszInvInt_one {A : X →L[ℂ] X} {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ₂)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → z ∈ resolventSet ℂ A) :
    A * rieszInvInt A ρ₂ 1 = rieszFast A ρ := by
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le hρ hle
  have hS₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ A := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann z (hle.trans (le_of_eq hz.symm)) hz.le
  dsimp only [rieszInvInt]
  rw [mul_neg, mul_smul_comm,
    mul_left_circleIntegral A (circleIntegrable_zpow_resolvent hρ₂_pos hS₂ (-((1 : ℕ) : ℤ)))]
  have hcongr : (∮ z in C(0, ρ₂), A * ((z ^ (-((1 : ℕ) : ℤ))) • resolvent A z)) =
      ∮ z in C(0, ρ₂), (resolvent A z - z⁻¹ • (1 : X →L[ℂ] X)) := by
    refine circleIntegral.integral_congr hρ₂_pos.le fun z hz => ?_
    have hz_ne : z ≠ 0 := ne_zero_of_mem_sphere hρ₂_pos hz
    rw [Nat.cast_one, zpow_neg_one, mul_smul_comm, mul_resolvent_self' (hS₂ hz), smul_sub,
      inv_smul_smul₀ hz_ne]
  have hint_R : CircleIntegrable (resolvent A) 0 ρ₂ :=
    circleIntegrable_resolvent hρ₂_pos.le hS₂
  have hint_inv : CircleIntegrable (fun z : ℂ => z⁻¹ • (1 : X →L[ℂ] X)) 0 ρ₂ := by
    have hzc : ContinuousOn (fun z : ℂ => z⁻¹) (Metric.sphere (0 : ℂ) ρ₂) :=
      (continuousOn_id' _).inv₀ fun z hz => ne_zero_of_mem_sphere hρ₂_pos hz
    exact (hzc.smul continuousOn_const).circleIntegrable hρ₂_pos.le
  rw [hcongr, circleIntegral.integral_sub hint_R hint_inv, smul_sub,
    circleIntegral_inv_const _ hρ₂_pos.ne', inv_smul_smul₀ two_pi_I_ne_zero]
  change -(rieszSlow A ρ₂ - 1) = 1 - rieszSlow A ρ
  rw [rieszSlow_eq_of_annulus hρ hle hann, neg_sub]

lemma rieszInvInt_succ_mul {A : X →L[ℂ] X} {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (hS₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ A) {n : ℕ} (hn : 1 ≤ n) :
    rieszInvInt A ρ₂ (n + 1) * A = rieszInvInt A ρ₂ n := by
  dsimp only [rieszInvInt]
  rw [neg_mul, smul_mul_assoc,
    mul_right_circleIntegral A (circleIntegrable_zpow_resolvent hρ₂ hS₂ (-((n + 1 : ℕ) : ℤ)))]
  congr 2
  have hcongr : (∮ z in C(0, ρ₂),
        ((z ^ (-((n + 1 : ℕ) : ℤ))) • resolvent A z) * A) =
      ∮ z in C(0, ρ₂),
        ((z ^ (-(n : ℤ))) • resolvent A z -
          (z ^ (-((n + 1 : ℕ) : ℤ))) • (1 : X →L[ℂ] X)) := by
    refine circleIntegral.integral_congr hρ₂.le fun z hz => ?_
    have hz_ne : z ≠ 0 := ne_zero_of_mem_sphere hρ₂ hz
    rw [smul_mul_assoc, resolvent_mul_self (hS₂ hz), smul_sub, smul_smul]
    congr 2
    have hpow : z ^ (-((n + 1 : ℕ) : ℤ)) * z = z ^ (-((n + 1 : ℕ) : ℤ) + 1) := by
      simpa using (zpow_add_one₀ hz_ne (-((n + 1 : ℕ) : ℤ))).symm
    rw [hpow]
    congr 1
    omega
  have hint1 : CircleIntegrable (fun z : ℂ => (z ^ (-(n : ℤ))) • resolvent A z) 0 ρ₂ :=
    circleIntegrable_zpow_resolvent hρ₂ hS₂ (-(n : ℤ))
  have hint2 : CircleIntegrable
      (fun z : ℂ => (z ^ (-((n + 1 : ℕ) : ℤ))) • (1 : X →L[ℂ] X)) 0 ρ₂ := by
    have hzc : ContinuousOn (fun z : ℂ => z ^ (-((n + 1 : ℕ) : ℤ))) (Metric.sphere (0 : ℂ) ρ₂) :=
      (continuousOn_id' _).zpow₀ _ fun z hz => Or.inl (ne_zero_of_mem_sphere hρ₂ hz)
    exact (hzc.smul continuousOn_const).circleIntegrable hρ₂.le
  rw [hcongr, circleIntegral.integral_sub hint1 hint2,
    circleIntegral_zpow_const (by omega : -((n + 1 : ℕ) : ℤ) ≠ -1), sub_zero]

lemma comm_rieszFast_rieszInvInt {A : X →L[ℂ] X} {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hρ₂ : 0 < ρ₂)
    (hS₁ : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ A)
    (hS₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ A) (n : ℕ) :
    rieszFast A ρ * rieszInvInt A ρ₂ n = rieszInvInt A ρ₂ n * rieszFast A ρ := by
  have hPA : rieszFast A ρ * A = A * rieszFast A ρ :=
    (comm_rieszFast rfl hρ.le hS₁).symm
  dsimp only [rieszInvInt]
  rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  have hint : CircleIntegrable (fun z : ℂ => (z ^ (-(n : ℤ))) • resolvent A z) 0 ρ₂ :=
    circleIntegrable_zpow_resolvent hρ₂ hS₂ (-(n : ℤ))
  rw [mul_left_circleIntegral _ hint, mul_right_circleIntegral _ hint]
  congr 2
  refine circleIntegral.integral_congr hρ₂.le fun z hz => ?_
  rw [mul_smul_comm, smul_mul_assoc, resolvent_comm_of_comm hPA (hS₂ hz)]

lemma mul_rieszFastInv {A : X →L[ℂ] X} {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → z ∈ resolventSet ℂ A) :
    A * rieszFastInv A ρ ρ₂ = rieszFast A ρ := by
  have hS₁ : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ A := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann z (le_of_eq hz.symm) (hz.le.trans hρ₂.le)
  dsimp only [rieszFastInv]
  rw [← mul_assoc, comm_rieszFast rfl hρ.le hS₁, mul_assoc,
    mul_rieszInvInt_one hρ hρ₂.le hann, rieszFast_idem hρ hρ₂ hann]

lemma rieszFastInv_pow_eq {A : X →L[ℂ] X} {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → z ∈ resolventSet ℂ A) :
    ∀ k : ℕ, (rieszFastInv A ρ ρ₂) ^ (k + 1) = rieszFast A ρ * rieszInvInt A ρ₂ (k + 1) := by
  have hρ₂_pos : 0 < ρ₂ := hρ.trans hρ₂
  have hS₁ : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ A := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann z (le_of_eq hz.symm) (hz.le.trans hρ₂.le)
  have hS₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ A := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann z (hρ₂.le.trans (le_of_eq hz.symm)) hz.le
  intro k
  induction k with
  | zero =>
      rw [zero_add, pow_one]
      rfl
  | succ m ih =>
      rw [pow_succ, ih, ← rieszInvInt_succ_mul hρ₂_pos hS₂ (Nat.succ_le_succ (Nat.zero_le m))]
      calc (rieszFast A ρ * (rieszInvInt A ρ₂ (m + 1 + 1) * A)) * rieszFastInv A ρ ρ₂
          = rieszFast A ρ * rieszInvInt A ρ₂ (m + 1 + 1) * (A * rieszFastInv A ρ ρ₂) := by
            simp only [mul_assoc]
        _ = rieszFast A ρ * rieszInvInt A ρ₂ (m + 1 + 1) * rieszFast A ρ := by
            rw [mul_rieszFastInv hρ hρ₂ hann]
        _ = rieszFast A ρ * (rieszFast A ρ * rieszInvInt A ρ₂ (m + 1 + 1)) := by
            rw [mul_assoc, comm_rieszFast_rieszInvInt hρ hρ₂_pos hS₁ hS₂ (m + 1 + 1)]
        _ = (rieszFast A ρ * rieszFast A ρ) * rieszInvInt A ρ₂ (m + 1 + 1) :=
            (mul_assoc _ _ _).symm
        _ = rieszFast A ρ * rieszInvInt A ρ₂ (m + 1 + 1) := by
            rw [rieszFast_idem hρ hρ₂ hann]

/-- Fast-subspace inverse power bound `‖(rieszFastInv A ρ ρ₂)^n‖ ≤ C₂ * (ρ₂⁻¹)^n` for all `n ≥ 1`. -/
theorem exists_fast_inv_pow_bound {A : X →L[ℂ] X} {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → z ∈ resolventSet ℂ A) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ n : ℕ, 1 ≤ n → ‖(rieszFastInv A ρ ρ₂) ^ n‖ ≤ C₂ * (ρ₂⁻¹) ^ n := by
  have hρ₂_pos : 0 < ρ₂ := hρ.trans hρ₂
  have hS₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ A := fun z hz => by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hann z (hρ₂.le.trans (le_of_eq hz.symm)) hz.le
  rcases (isCompact_sphere (0 : ℂ) ρ₂).exists_bound_of_continuousOn
      (continuousOn_resolvent hS₂) with ⟨M₀, hM₀⟩
  let M₂ : ℝ := max 1 M₀
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  let Pnorm : ℝ := max 1 ‖rieszFast A ρ‖
  have hPnorm_pos : 0 < Pnorm := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let C₂ : ℝ := Pnorm * (ρ₂ * M₂)
  refine ⟨C₂, mul_pos hPnorm_pos (mul_pos hρ₂_pos hM₂_pos), fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [rieszFastInv_pow_eq hρ hρ₂ hann k]
  have hinv_norm : ‖rieszInvInt A ρ₂ (k + 1)‖ ≤ (ρ₂ * M₂) * (ρ₂⁻¹) ^ (k + 1) := by
    dsimp only [rieszInvInt]
    rw [norm_neg]
    have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) ρ₂,
        ‖(z ^ (-((k + 1 : ℕ) : ℤ))) • resolvent A z‖ ≤ (ρ₂⁻¹) ^ (k + 1) * M₂ := by
      intro z hz
      have hz_norm : ‖z‖ = ρ₂ := by rwa [Metric.mem_sphere, dist_zero_right] at hz
      rw [norm_smul, norm_zpow, hz_norm, zpow_neg, zpow_natCast, ← inv_pow]
      exact mul_le_mul_of_nonneg_left ((hM₀ z hz).trans (le_max_right 1 M₀))
        (pow_nonneg (inv_nonneg.mpr hρ₂_pos.le) _)
    calc ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(0, ρ₂), (z ^ (-((k + 1 : ℕ) : ℤ))) • resolvent A z‖
        ≤ ρ₂ * ((ρ₂⁻¹) ^ (k + 1) * M₂) :=
          circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ₂_pos.le hbound
      _ = (ρ₂ * M₂) * (ρ₂⁻¹) ^ (k + 1) := by ring
  calc ‖rieszFast A ρ * rieszInvInt A ρ₂ (k + 1)‖
      ≤ ‖rieszFast A ρ‖ * ‖rieszInvInt A ρ₂ (k + 1)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Pnorm * ((ρ₂ * M₂) * (ρ₂⁻¹) ^ (k + 1)) :=
        mul_le_mul (le_max_right 1 _) hinv_norm (norm_nonneg _) hPnorm_pos.le
    _ = C₂ * (ρ₂⁻¹) ^ (k + 1) := by dsimp only [C₂]; ring

end ComplexBanach

/-! ## Reality of Riesz operators on `Complexify H` -/

section Reality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open Complexify

lemma conj_mem_resolventSet {A₀ : H →L[ℝ] H} {z : ℂ}
    (hz : z ∈ resolventSet ℂ (complexifyCLM A₀)) :
    starRingEnd ℂ z ∈ resolventSet ℂ (complexifyCLM A₀) ∧
      conjOp (resolvent (complexifyCLM A₀) z) =
        resolvent (complexifyCLM A₀) (starRingEnd ℂ z) := by
  let A := complexifyCLM A₀
  let Rz := resolvent A z
  have hL : (algebraMap ℂ (Complexify H →L[ℂ] Complexify H) z - A) * Rz = 1 :=
    Ring.mul_inverse_cancel _ hz
  have hR : Rz * (algebraMap ℂ (Complexify H →L[ℂ] Complexify H) z - A) = 1 :=
    Ring.inverse_mul_cancel _ hz
  have hconj_sub : conjOp (algebraMap ℂ (Complexify H →L[ℂ] Complexify H) z - A) =
      algebraMap ℂ (Complexify H →L[ℂ] Complexify H) (starRingEnd ℂ z) - A := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_sub,
      conjOp_complex_smul, conjOp_one, conjOp_complexifyCLM]
  have hL' : (algebraMap ℂ (Complexify H →L[ℂ] Complexify H) (starRingEnd ℂ z) - A) *
      conjOp Rz = 1 := by
    have := congrArg conjOp hL
    rwa [conjOp_mul, hconj_sub, conjOp_one] at this
  have hR' : conjOp Rz *
      (algebraMap ℂ (Complexify H →L[ℂ] Complexify H) (starRingEnd ℂ z) - A) = 1 := by
    have := congrArg conjOp hR
    rwa [conjOp_mul, hconj_sub, conjOp_one] at this
  let u : (Complexify H →L[ℂ] Complexify H)ˣ :=
    ⟨algebraMap ℂ _ (starRingEnd ℂ z) - A, conjOp Rz, hL', hR'⟩
  have hu : IsUnit (algebraMap ℂ (Complexify H →L[ℂ] Complexify H) (starRingEnd ℂ z) - A) :=
    ⟨u, rfl⟩
  refine ⟨hu, ?_⟩
  change conjOp Rz = Ring.inverse (↑u : Complexify H →L[ℂ] Complexify H)
  rw [Ring.inverse_unit]
  rfl

private lemma star_circleMap_zero' (r θ : ℝ) :
    starRingEnd ℂ (circleMap 0 r θ) = circleMap 0 r (2 * Real.pi - θ) := by
  simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, mul_neg]
  congr 1
  have h2 : ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I =
      -((θ : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Conjugation invariance of `(2πi)⁻¹ • ∮_{|z|=r} z^k • resolvent (complexifyCLM A₀) z dz`. -/
lemma conjOp_two_pi_I_inv_circleIntegral_zpow_resolvent (A₀ : H →L[ℝ] H) {r : ℝ} (hr : 0 < r)
    (hS : Metric.sphere (0 : ℂ) r ⊆ resolventSet ℂ (complexifyCLM A₀)) (k : ℤ) :
    conjOp ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ z in C(0, r), (z ^ k) • resolvent (complexifyCLM A₀) z) =
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ z in C(0, r), (z ^ k) • resolvent (complexifyCLM A₀) z := by
  let A := complexifyCLM A₀
  let J : Complexify H →L[ℂ] Complexify H :=
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ z in C(0, r), (z ^ k) • resolvent A z
  let F : ℝ → Complexify H →L[ℂ] Complexify H := fun θ =>
    (circleMap 0 r θ * (circleMap 0 r θ) ^ k) • resolvent A (circleMap 0 r θ)
  have hJ_eq : J = ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
    dsimp only [J]
    unfold circleIntegral
    have hint_zk : CircleIntegrable (fun z : ℂ => (z ^ k) • resolvent A z) 0 r :=
      circleIntegrable_zpow_resolvent hr hS k
    let L1 : (Complexify H →L[ℂ] Complexify H) →L[ℂ] (Complexify H →L[ℂ] Complexify H) :=
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _
    have h1 : (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ k • resolvent A (circleMap 0 r θ))) =
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.pi * Complex.I : ℂ)⁻¹ •
            (deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ k • resolvent A (circleMap 0 r θ))) :=
      (L1.intervalIntegral_comp_comm hint_zk.out).symm
    have hF_cont : Continuous F := by
      dsimp only [F]
      have hc_map : Continuous (circleMap 0 r) := continuous_circleMap 0 r
      have hc_pow : Continuous (fun θ : ℝ => (circleMap 0 r θ) ^ k) :=
        hc_map.zpow₀ k fun θ => Or.inl (circleMap_ne_center hr.ne')
      have hc_res : Continuous (fun θ : ℝ => resolvent A (circleMap 0 r θ)) :=
        (continuousOn_resolvent hS).comp_continuous hc_map fun θ =>
          circleMap_mem_sphere 0 hr.le θ
      exact (hc_map.mul hc_pow).smul hc_res
    let L2 : (Complexify H →L[ℂ] Complexify H) →L[ℂ] (Complexify H →L[ℂ] Complexify H) :=
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _
    have h2 : (((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • F θ :=
      (L2.intervalIntegral_comp_comm (hF_cont.intervalIntegrable 0 (2 * Real.pi))).symm
    rw [h1, h2]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [F]
    rw [deriv_circleMap, smul_smul, smul_smul, smul_smul]
    congr 1
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp
  change conjOp J = J
  let conjOp' : @LinearIsometry ℝ ℝ _ _ (RingHom.id ℝ)
      (Complexify H →L[ℂ] Complexify H) (Complexify H →L[ℂ] Complexify H)
      _ _ NormedSpace.toModule NormedSpace.toModule :=
    { toFun := conjOpAux
      map_add' := conjOpAux_add
      map_smul' := fun r B => by
        change conjOp ((r : ℂ) • B) = (r : ℂ) • conjOp B
        rw [conjOp_complex_smul, Complex.conj_ofReal]
      norm_map' := conjOpAux_norm_eq }
  have hcomm_conj : conjOp (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), conjOp (F θ) :=
    (conjOp'.intervalIntegral_comp_comm F).symm
  rw [hJ_eq, conjOp.map_smul, hcomm_conj]
  congr 1
  have hF_conj : ∀ θ : ℝ, conjOp (F θ) = F (2 * Real.pi - θ) := by
    intro θ
    dsimp only [F]
    have hmem : circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr.le θ
    rw [conjOp_complex_smul, (conj_mem_resolventSet (hS hmem)).2, map_mul, map_zpow₀,
      star_circleMap_zero']
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), conjOp (F θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F (2 * Real.pi - θ) :=
    intervalIntegral.integral_congr fun θ _ => hF_conj θ
  rw [hcongr, intervalIntegral.integral_comp_sub_left F (2 * Real.pi), sub_self, sub_zero]

lemma conjOp_rieszSlow (A₀ : H →L[ℝ] H) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ (complexifyCLM A₀)) :
    conjOp (rieszSlow (complexifyCLM A₀) ρ) = rieszSlow (complexifyCLM A₀) ρ := by
  have h := conjOp_two_pi_I_inv_circleIntegral_zpow_resolvent A₀ hρ hS 0
  simp only [zpow_zero, one_smul] at h
  exact h

lemma conjOp_rieszFast (A₀ : H →L[ℝ] H) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ (complexifyCLM A₀)) :
    conjOp (rieszFast (complexifyCLM A₀) ρ) = rieszFast (complexifyCLM A₀) ρ := by
  dsimp only [rieszFast]
  rw [map_sub, conjOp_one, conjOp_rieszSlow A₀ hρ hS]

lemma conjOp_rieszFastInv (A₀ : H →L[ℝ] H) {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hρ₂ : 0 < ρ₂)
    (hS₁ : Metric.sphere (0 : ℂ) ρ ⊆ resolventSet ℂ (complexifyCLM A₀))
    (hS₂ : Metric.sphere (0 : ℂ) ρ₂ ⊆ resolventSet ℂ (complexifyCLM A₀)) :
    conjOp (rieszFastInv (complexifyCLM A₀) ρ ρ₂) = rieszFastInv (complexifyCLM A₀) ρ ρ₂ := by
  dsimp only [rieszFastInv, rieszInvInt]
  rw [conjOp_mul, conjOp_rieszFast A₀ hρ hS₁, map_neg]
  have h := conjOp_two_pi_I_inv_circleIntegral_zpow_resolvent A₀ hρ₂ hS₂ (-((1 : ℕ) : ℤ))
  rw [h]

end Reality

end NavierStokesPrevalence.FredholmRiesz
