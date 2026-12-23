-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Profile.Calculus
public import NavierStokesPrevalence.Analysis.Profile.Potential
public import NavierStokesPrevalence.Analysis.Profile.Radial
public import NavierStokesPrevalence.Analysis.Profile.LeadingField
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The profile of Cadiot, Ionescu, Jia and Palasek, as printed -/

/-- The facts on the profile that the proofs use. `CIJPProfileData.exists_facts` derives them from the printed statements. -/
structure ProfileFacts where
  /-- Smooth solenoidal self-similar Navier--Stokes profile `U : ℝ³ → ℝ³`. -/
  U : Space3 → Space3
  /-- Smooth solenoidal unstable linear eigenfunction `Φ : ℝ³ → ℝ³`. -/
  Phi : Space3 → Space3
  /-- Smooth off-zero solenoidal homogeneous degree `-1` leading field `U_0 : ℝ³ → ℝ³`. -/
  U0 : Space3 → Space3
  /-- Associated pointwise scalar pressure fields for `u_*` and linearized `X_1` (no separate smoothness or `MemLp` binder; gradients enter the
    pointwise equations below). -/
  PStar : Space3 → ℝ
  PPhi : Space3 → ℝ
  /-- Real unstable growth exponent `λ ∈ [0.23, 0.24]`. -/
  lam : ℝ
  /-- `0.23 ≤ λ ≤ 0.24` (CIJP Proposition 1.2). -/
  lam_bounds : (23 / 100 : ℝ) ≤ lam ∧ lam ≤ (24 / 100 : ℝ)
  /-- `U` is smooth and divergence-free on `ℝ³`. -/
  U_smooth : ContDiff ℝ ∞ U
  U_div_free : ∀ y : Space3, divVec U y = 0
  /-- `Φ` is smooth, divergence-free, and has strictly positive `L²` mass on some ball `B_R` (`R ≥ 1`). -/
  Phi_smooth : ContDiff ℝ ∞ Phi
  Phi_div_free : ∀ y : Space3, divVec Phi y = 0
  Phi_nontrivial : ∃ R : ℝ, 1 ≤ R ∧ 0 < ∫ y in Metric.ball (0 : Space3) R, ‖Phi y‖ ^ 2
  /-- `U_0` is smooth off the origin, nonzero at some point off the origin, divergence-free off the origin, and homogeneous of degree `-1`. -/
  U0_smooth_off_zero : ContDiffOn ℝ ∞ U0 ({(0 : Space3)}ᶜ)
  U0_nonzero : ∃ x : Space3, x ≠ 0 ∧ U0 x ≠ 0
  U0_div_free_off_zero : ∀ x : Space3, x ≠ 0 → divVec U0 x = 0
  U0_homog_neg_one : ∀ t : ℝ, 0 < t → ∀ x : Space3, x ≠ 0 → U0 (t • x) = t⁻¹ • U0 x
  /-- Pointwise bound `|U_0(x)| ≤ C_0 / |x|` on `ℝ³ \ {0}`. -/
  U0_bound : ∃ C0 : ℝ, 0 < C0 ∧ ∀ x : Space3, x ≠ 0 → ‖U0 x‖ ≤ C0 * ‖x‖⁻¹
  /-- Self-similar 3D Navier--Stokes equation for `u_*(t, x) = t^{-1/2} U(x/√t)` (CIJP (2.91), using pointwise pressure gradient). -/
  uStar_solves_NS : ∀ t : ℝ, 0 < t → ∀ x : Space3, deriv (fun s => (Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => (Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) x + divTensor (fun y =>
          outerProd ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y))) x
      + gradScalar (fun y => t⁻¹ * PStar ((Real.sqrt t)⁻¹ • y)) x = 0
  /-- Linearized Navier--Stokes equation at `u_*` for `X_1(t, x) = t^{λ - 1/2} Φ(x/√t)` (CIJP (2.91), using pointwise pressure gradient). -/
  XMode_solves_linear : ∀ t : ℝ, 0 < t → ∀ x : Space3, deriv (fun s => s ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y)) x + divTensor (fun y => fun i k =>
          outerProd ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) (t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y)) i k +
          outerProd (t ^ (lam - (1 / 2 : ℝ)) • Phi ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • U ((Real.sqrt t)⁻¹ • y)) i k) x
      + gradScalar (fun y => t ^ (lam - 1) * PPhi ((Real.sqrt t)⁻¹ • y)) x = 0
  /-- Far-field decay `|U(y) - U_0(y)| ≤ C |y|⁻³` for `|y| ≥ 1`, hence `U - U_0 ∈ L²(ℝ³)`. -/
  diff_decay : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖U y - U0 y‖ ≤ C * ‖y‖ ^ (-(3 : ℝ))
  /-- Far-field decay `|Φ(y)| ≤ C |y|⁻⁴` for `|y| ≥ 1`, hence `Φ ∈ L²(ℝ³) ∩ L⁴(ℝ³)`. -/
  Phi_decay : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖Phi y‖ ≤ C * ‖y‖ ^ (-(4 : ℝ))
  /-- `U - U_0 ∈ L²(ℝ³)`, `Φ ∈ L²(ℝ³) ∩ L⁴(ℝ³)`, and `∇U, ∇Φ ∈ L²(ℝ³)`. -/
  diff_memLp2 : MemLp (fun y : Space3 => U y - U0 y) 2 (volume : Measure Space3)
  Phi_memLp2 : MemLp Phi 2 (volume : Measure Space3)
  Phi_memLp4 : MemLp Phi 4 (volume : Measure Space3)
  gradU_L2 : Integrable (fun y : Space3 => ∑ i : Fin 3, ‖partialDerivVec i U y‖ ^ 2)
  gradPhi_L2 : Integrable (fun y : Space3 => ∑ i : Fin 3, ‖partialDerivVec i Phi y‖ ^ 2)
  /-- Pointwise bound `|U(y)| ≤ C / (1 + |y|)` on `ℝ³`. -/
  U_pointwise_bound : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖)
  /-- Distributional divergence-free property of `U_0` across `0` (vanishing small-sphere flux `O(r)`). -/
  U0_weak_div_free : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ x : Space3, inner ℝ (U0 x) (gradScalar φ x) = 0

open ProfileAux in
lemma cijpU0_eq_leadReg : cijpU0 = leadReg 0 := by
  funext x
  have hcoef : 130 / ‖x‖ ^ 4 = 130 / (‖x‖ ^ 2 + 0) ^ 2 := by rw [add_zero, ← pow_mul]
  change (130 / ‖x‖ ^ 4) • leadNum x = (130 / (‖x‖ ^ 2 + 0) ^ 2) • leadNum x
  rw [hcoef]

namespace CIJPProfileData

open ProfileAux

variable (s : CIJPProfileData)

lemma rpow_neg_add_natCast {rr : ℝ} (hr : 0 < rr) (aa mm : ℕ) : rr ^ (-((aa : ℝ) + (mm : ℝ))) = (rr ^ (aa + mm))⁻¹ := by
  rw [Real.rpow_neg hr.le, ← Nat.cast_add, Real.rpow_natCast]

lemma diff_bound (m : ℕ) : ∃ CC : ℝ, 0 < CC ∧ ∀ y : Space3, 1 ≤ ‖y‖ →
    ‖iteratedFDeriv ℝ m (fun x => s.U x - cijpU0 x) y‖ ≤ CC / ‖y‖ ^ (3 + m) := by
  obtain ⟨CC, hCC, hbd⟩ := s.diff_decay_all m
  refine ⟨CC, hCC, fun y hy => (hbd y hy).trans (le_of_eq ?_)⟩
  have hpow := rpow_neg_add_natCast (show 0 < ‖y‖ by linarith) 3 m
  rw [div_eq_mul_inv, ← hpow]
  norm_num

lemma Phi_bound (m : ℕ) : ∃ CC : ℝ, 0 < CC ∧ ∀ y : Space3, ‖iteratedFDeriv ℝ m s.Phi y‖ ≤ CC / (1 + ‖y‖) ^ (4 + m) := by
  obtain ⟨CC, hCC, hbd⟩ := s.Phi_decay_all m
  refine ⟨CC, hCC, fun y => (hbd y).trans (le_of_eq ?_)⟩
  have hpow := rpow_neg_add_natCast (show 0 < 1 + ‖y‖ by positivity) 4 m
  rw [div_eq_mul_inv, ← hpow]
  norm_num

lemma norm_cijpU0_le (y : Space3) : ‖cijpU0 y‖ ≤ 260 * ‖y‖⁻¹ := by
  rw [cijpU0_eq_leadReg]
  exact norm_leadReg_le le_rfl y

lemma diff_decay_zero : ∃ CC : ℝ, 0 < CC ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖s.U y - cijpU0 y‖ ≤ CC / ‖y‖ ^ 3 := by
  obtain ⟨CC, hCC, hbd⟩ := s.diff_bound 0
  refine ⟨CC, hCC, fun y hy => ?_⟩
  have hy' := hbd y hy
  rwa [norm_iteratedFDeriv_zero] at hy'

lemma Phi_decay_zero : ∃ CC : ℝ, 0 < CC ∧ ∀ y : Space3, ‖s.Phi y‖ ≤ CC / (1 + ‖y‖) ^ 4 := by
  obtain ⟨CC, hCC, hbd⟩ := s.Phi_bound 0
  refine ⟨CC, hCC, fun y => ?_⟩
  have hy' := hbd y
  rwa [norm_iteratedFDeriv_zero] at hy'

lemma U_global_bound : ∃ CC : ℝ, 0 < CC ∧ ∀ y : Space3, ‖s.U y‖ ≤ CC / (1 + ‖y‖) ^ 1 := by
  obtain ⟨CC, hCC, hbd⟩ := s.diff_decay_zero
  refine global_power_bound s.U_smooth.continuous 1 (show 0 ≤ CC + 260 by positivity) fun y hy => ?_
  have hn : 0 < ‖y‖ := by linarith
  have hcube : CC / ‖y‖ ^ 3 ≤ CC / ‖y‖ ^ 1 :=
    div_le_div_of_nonneg_left hCC.le (by positivity) (pow_le_pow_right₀ hy (by norm_num))
  calc ‖s.U y‖ = ‖(s.U y - cijpU0 y) + cijpU0 y‖ := by rw [sub_add_cancel]
    _ ≤ ‖s.U y - cijpU0 y‖ + ‖cijpU0 y‖ := norm_add_le _ _
    _ ≤ CC / ‖y‖ ^ 1 + 260 * ‖y‖⁻¹ := add_le_add ((hbd y hy).trans hcube) (norm_cijpU0_le y)
    _ = (CC + 260) / ‖y‖ ^ 1 := by
        rw [pow_one]
        ring

lemma gradU_global_bound : ∃ CC : ℝ, 0 < CC ∧ ∀ y : Space3, ‖fderiv ℝ s.U y‖ ≤ CC / (1 + ‖y‖) ^ 2 := by
  obtain ⟨CC, hCC, hbd⟩ := s.diff_bound 1
  obtain ⟨DD, hDD, hlead⟩ := exists_fderiv_leadReg_zero_bound
  refine global_power_bound (s.U_smooth.continuous_fderiv (by simp)) 2 (show 0 ≤ CC + DD by positivity) fun y hy => ?_
  have hn : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.1 hn
  have hUd : DifferentiableAt ℝ s.U y := s.U_smooth.differentiable (by simp) y
  have hLd : DifferentiableAt ℝ cijpU0 y := by
    rw [cijpU0_eq_leadReg]
    exact (contDiffAt_leadReg (by positivity)).differentiableAt (by simp)
  have hsplit : fderiv ℝ s.U y = fderiv ℝ (fun x => s.U x - cijpU0 x) y + fderiv ℝ cijpU0 y := by
    rw [fderiv_fun_sub hUd hLd, sub_add_cancel]
  have hdiff : ‖fderiv ℝ (fun x => s.U x - cijpU0 x) y‖ ≤ CC / ‖y‖ ^ (3 + 1) := by
    rw [← norm_iteratedFDeriv_one]
    exact hbd y hy
  have hpow : CC / ‖y‖ ^ (3 + 1) ≤ CC / ‖y‖ ^ 2 :=
    div_le_div_of_nonneg_left hCC.le (by positivity) (pow_le_pow_right₀ hy (by norm_num))
  have hleadU : ‖fderiv ℝ cijpU0 y‖ ≤ DD / ‖y‖ ^ 2 := by
    rw [cijpU0_eq_leadReg]
    exact hlead y hy0
  calc ‖fderiv ℝ s.U y‖ ≤ ‖fderiv ℝ (fun x => s.U x - cijpU0 x) y‖ + ‖fderiv ℝ cijpU0 y‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ CC / ‖y‖ ^ 2 + DD / ‖y‖ ^ 2 := add_le_add (hdiff.trans hpow) hleadU
    _ = (CC + DD) / ‖y‖ ^ 2 := by ring

lemma gradPhi_global_bound : ∃ CC : ℝ, 0 < CC ∧ ∀ y : Space3, ‖fderiv ℝ s.Phi y‖ ≤ CC / (1 + ‖y‖) ^ 5 := by
  obtain ⟨CC, hCC, hbd⟩ := s.Phi_bound 1
  refine ⟨CC, hCC, fun y => ?_⟩
  rw [← norm_iteratedFDeriv_one]
  exact hbd y

lemma aestronglyMeasurable_diff : AEStronglyMeasurable (fun y : Space3 => s.U y - cijpU0 y) (volume : Measure Space3) := by
  have hlead : AEStronglyMeasurable cijpU0 (volume : Measure Space3) := by
    have hres : AEStronglyMeasurable (leadReg 0) ((volume : Measure Space3).restrict ({(0 : Space3)}ᶜ)) :=
      contDiffOn_leadReg_zero.continuousOn.aestronglyMeasurable (measurableSet_singleton 0).compl
    have hmem : ∀ᵐ x : Space3, x ∈ ({(0 : Space3)}ᶜ : Set Space3) := ae_ne_zero_space3
    rw [cijpU0_eq_leadReg]
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hres
  exact s.U_smooth.continuous.aestronglyMeasurable.sub hlead

lemma diff_near_bound : ∃ MM : ℝ, 0 ≤ MM ∧ ∀ y : Space3, y ≠ 0 → ‖y‖ < 1 → ‖s.U y - cijpU0 y‖ ^ 2 ≤ MM * (‖y‖ ^ 2)⁻¹ := by
  obtain ⟨CC, hCC, hbd⟩ := s.U_global_bound
  refine ⟨(CC + 260) ^ 2, by positivity, fun y hy0 hy => ?_⟩
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hU : ‖s.U y‖ ≤ CC * ‖y‖⁻¹ := by
    rw [← div_eq_mul_inv]
    refine (hbd y).trans (div_le_div_of_nonneg_left hCC.le hn ?_)
    rw [pow_one]
    linarith
  have hsum : ‖s.U y - cijpU0 y‖ ≤ (CC + 260) * ‖y‖⁻¹ := by
    refine (norm_sub_le _ _).trans ((add_le_add hU (norm_cijpU0_le y)).trans (le_of_eq ?_))
    ring
  calc ‖s.U y - cijpU0 y‖ ^ 2 ≤ ((CC + 260) * ‖y‖⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ = (CC + 260) ^ 2 * (‖y‖ ^ 2)⁻¹ := by rw [mul_pow, inv_pow]

lemma diff_far_bound : ∃ MM : ℝ, 0 ≤ MM ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖s.U y - cijpU0 y‖ ^ 2 ≤ MM * ((1 + ‖y‖) ^ 6)⁻¹ := by
  obtain ⟨CC, hCC, hbd⟩ := s.diff_decay_zero
  refine ⟨CC ^ 2 * 2 ^ 6, by positivity, fun y hy => ?_⟩
  have hn : 0 < ‖y‖ := by linarith
  have hpow : (1 + ‖y‖) ^ 6 ≤ 2 ^ 6 * ‖y‖ ^ 6 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 6
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖s.U y - cijpU0 y‖ ^ 2 * (1 + ‖y‖) ^ 6 ≤ (CC / ‖y‖ ^ 3) ^ 2 * (2 ^ 6 * ‖y‖ ^ 6) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbd y hy) 2) hpow (by positivity) (by positivity)
    _ = CC ^ 2 * 2 ^ 6 := by
        field_simp

lemma memLp_diff : MemLp (fun y : Space3 => s.U y - cijpU0 y) 2 (volume : Measure Space3) := by
  obtain ⟨MM, hMM, hnear⟩ := s.diff_near_bound
  obtain ⟨NN, hNN, hfar⟩ := s.diff_far_bound
  refine (memLp_two_iff_integrable_sq_norm s.aestronglyMeasurable_diff).2 ?_
  have hdom := (integrable_ball_weight 1 MM).add ((integrable_inv_one_add_norm_pow (p := 6) (by norm_num)).const_mul NN)
  refine hdom.mono' (s.aestronglyMeasurable_diff.norm.pow 2) ?_
  filter_upwards [ae_ne_zero_space3] with y hy0
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · rw [Set.indicator_of_mem (by simpa using hy)]
    have hrest : 0 ≤ NN * ((1 + ‖y‖) ^ 6)⁻¹ := by positivity
    linarith [hnear y hy0 hy]
  · rw [Set.indicator_of_notMem (by simpa using hy), zero_add]
    exact hfar y hy

lemma Phi_mass : ∃ R : ℝ, 1 ≤ R ∧ 0 < ∫ y in Metric.ball (0 : Space3) R, ‖s.Phi y‖ ^ 2 := by
  obtain ⟨y0, hy0⟩ := s.Phi_ne_zero
  have hcont : Continuous fun y : Space3 => ‖s.Phi y‖ ^ 2 := s.Phi_smooth.continuous.norm.pow 2
  refine ⟨‖y0‖ + 1, by linarith [norm_nonneg y0], ?_⟩
  have hint : IntegrableOn (fun y : Space3 => ‖s.Phi y‖ ^ 2) (Metric.ball 0 (‖y0‖ + 1)) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) (‖y0‖ + 1))).mono_set Metric.ball_subset_closedBall
  refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => by positivity) hint).2 ?_
  have hopen : IsOpen (Function.support (fun y : Space3 => ‖s.Phi y‖ ^ 2) ∩ Metric.ball 0 (‖y0‖ + 1)) :=
    hcont.isOpen_support.inter Metric.isOpen_ball
  refine hopen.measure_pos _ ⟨y0, ?_, by simp⟩
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hy0)

/-- The pressure of a Leray projection: `p - g` is a gradient. -/
lemma exists_pressure {g p : Space3 → Space3} (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ p) (hproj : IsLerayProjection g p) :
    ∃ pr : Space3 → ℝ, Differentiable ℝ pr ∧ ∀ y : Space3, gradScalar pr y = p y - g y := by
  refine exists_potential (hp.sub hg) fun h => ?_
  have hneg : ∀ y : Space3, inner ℝ (p y - g y) (h.1 y) = -inner ℝ (g y - p y) (h.1 y) := by
    intro y
    rw [← inner_neg_left, neg_sub]
  simp_rw [hneg]
  rw [integral_neg, hproj.2.2.2 h, neg_zero]

lemma contDiff_linearPart {v : Space3 → Space3} (hv : ContDiff ℝ ∞ v) (aa : ℝ) :
    ContDiff ℝ ∞ fun y => laplacianVec v y + (1 / 2 : ℝ) • fderiv ℝ v y y + aa • v y :=
  ((contDiff_laplacianVec hv).add ((contDiff_radialDeriv hv).const_smul _)).add (hv.const_smul _)

lemma exists_pressure_U : ∃ pr : Space3 → ℝ, Differentiable ℝ pr ∧ ∀ y : Space3, gradScalar pr y
    = laplacianVec s.U y + (1 / 2 : ℝ) • fderiv ℝ s.U y y + (1 / 2 : ℝ) • s.U y
      - divTensor (fun z => outerProd (s.U z) (s.U z)) y :=
  exists_pressure (contDiff_divTensor (contDiff_outerProd s.U_smooth s.U_smooth)) (contDiff_linearPart s.U_smooth _) s.U_equation

lemma exists_pressure_Phi : ∃ pr : Space3 → ℝ, Differentiable ℝ pr ∧ ∀ y : Space3, gradScalar pr y
    = laplacianVec s.Phi y + (1 / 2 : ℝ) • fderiv ℝ s.Phi y y + ((1 / 2 : ℝ) - s.lam) • s.Phi y
      - divTensor (fun z i k => outerProd (s.U z) (s.Phi z) i k + outerProd (s.Phi z) (s.U z) i k) y :=
  exists_pressure (contDiff_divTensor fun i k =>
      (contDiff_outerProd s.U_smooth s.Phi_smooth i k).add (contDiff_outerProd s.Phi_smooth s.U_smooth i k))
    (contDiff_linearPart s.Phi_smooth _) s.Phi_equation

lemma cijpU0_nonzero : ∃ x : Space3, x ≠ 0 ∧ cijpU0 x ≠ 0 := by
  have hcoord : (basis3 0) 0 = (1 : ℝ) := by simp [basis3]
  have hne : basis3 0 ≠ 0 := by
    intro h0
    rw [h0] at hcoord
    simp at hcoord
  refine ⟨basis3 0, hne, fun hzero => ?_⟩
  have hval : cijpU0 (basis3 0) 0 = 130 := by
    change (130 / ‖basis3 0‖ ^ 4) * (basis3 0 0 * (basis3 0 0 ^ 2 + basis3 0 1 ^ 2 - basis3 0 2 ^ 2)) = 130
    simp [basis3]
  rw [hzero] at hval
  simp at hval

lemma cijpU0_div_free (x : Space3) (hx : x ≠ 0) : divVec cijpU0 x = 0 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [cijpU0_eq_leadReg, divVec_leadReg (by positivity)]
  simp

lemma diff_decay_rpow : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖s.U y - cijpU0 y‖ ≤ C * ‖y‖ ^ (-(3 : ℝ)) := by
  obtain ⟨CC, hCC, hbd⟩ := s.diff_decay_zero
  refine ⟨CC, hCC, fun y hy => (hbd y hy).trans (le_of_eq ?_)⟩
  rw [Real.rpow_neg (norm_nonneg y), div_eq_mul_inv]
  norm_cast

lemma Phi_decay_rpow : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖s.Phi y‖ ≤ C * ‖y‖ ^ (-(4 : ℝ)) := by
  obtain ⟨CC, hCC, hbd⟩ := s.Phi_decay_zero
  refine ⟨CC, hCC, fun y hy => ?_⟩
  have hn : 0 < ‖y‖ := by linarith
  have hpow : CC / (1 + ‖y‖) ^ 4 ≤ CC / ‖y‖ ^ 4 :=
    div_le_div_of_nonneg_left hCC.le (by positivity) (pow_le_pow_left₀ hn.le (by linarith) 4)
  refine ((hbd y).trans hpow).trans (le_of_eq ?_)
  rw [Real.rpow_neg (norm_nonneg y), div_eq_mul_inv]
  norm_cast

end CIJPProfileData

open ProfileAux in
/-- Everything in `ProfileFacts` follows from the printed statements. -/
theorem CIJPProfileData.exists_facts (s : CIJPProfileData) :
    ∃ c : ProfileFacts, c.U = s.U ∧ c.Phi = s.Phi ∧ c.U0 = cijpU0 ∧ c.lam = s.lam := by
  obtain ⟨pStar, hpStar, hUeq⟩ := s.exists_pressure_U
  obtain ⟨pPhi, hpPhi, hPhieq⟩ := s.exists_pressure_Phi
  obtain ⟨CU, hCU, hUbd⟩ := s.U_global_bound
  obtain ⟨CG, _, hGbd⟩ := s.gradU_global_bound
  obtain ⟨CP, _, hPbd⟩ := s.Phi_decay_zero
  obtain ⟨CH, _, hHbd⟩ := s.gradPhi_global_bound
  have hPhiMeas : AEStronglyMeasurable s.Phi (volume : Measure Space3) := s.Phi_smooth.continuous.aestronglyMeasurable
  refine ⟨{ U := s.U, Phi := s.Phi, U0 := cijpU0, PStar := pStar, PPhi := pPhi, lam := s.lam
            lam_bounds := s.lam_bounds
            U_smooth := s.U_smooth
            U_div_free := s.U_div_free
            Phi_smooth := s.Phi_smooth
            Phi_div_free := s.Phi_div_free
            Phi_nontrivial := s.Phi_mass
            U0_smooth_off_zero := cijpU0_eq_leadReg ▸ contDiffOn_leadReg_zero
            U0_nonzero := CIJPProfileData.cijpU0_nonzero
            U0_div_free_off_zero := CIJPProfileData.cijpU0_div_free
            U0_homog_neg_one := fun t ht x _ => by
              rw [cijpU0_eq_leadReg]
              exact leadReg_zero_smul ht x
            U0_bound := ⟨260, by norm_num, fun x _ => CIJPProfileData.norm_cijpU0_le x⟩
            uStar_solves_NS := fun t ht x => selfSimilar_solves_NS s.U_smooth hpStar hUeq ht x
            XMode_solves_linear := fun t ht x => selfSimilar_solves_linear s.U_smooth s.Phi_smooth s.lam hpPhi hPhieq ht x
            diff_decay := s.diff_decay_rpow
            Phi_decay := s.Phi_decay_rpow
            diff_memLp2 := s.memLp_diff
            Phi_memLp2 := by exact_mod_cast memLp_of_bound (q := 2) hPhiMeas (by norm_num) (by norm_num) hPbd
            Phi_memLp4 := by exact_mod_cast memLp_of_bound (q := 4) hPhiMeas (by norm_num) (by norm_num) hPbd
            gradU_L2 := integrable_gradSq_of_bound s.U_smooth le_rfl hGbd
            gradPhi_L2 := integrable_gradSq_of_bound s.Phi_smooth (by norm_num) hHbd
            U_pointwise_bound := ⟨CU, hCU, fun y => by simpa using hUbd y⟩
            U0_weak_div_free := fun φ hφ => by
              rw [cijpU0_eq_leadReg]
              exact leadReg_weak_div_free hφ }, rfl, rfl, rfl, rfl⟩


/-- The facts derived from the printed statements. -/
noncomputable def CIJPProfileData.facts (c : CIJPProfileData) : ProfileFacts := c.exists_facts.choose
theorem CIJPProfileData.facts_U (c : CIJPProfileData) : c.facts.U = c.U := c.exists_facts.choose_spec.1
theorem CIJPProfileData.facts_Phi (c : CIJPProfileData) : c.facts.Phi = c.Phi := c.exists_facts.choose_spec.2.1
theorem CIJPProfileData.facts_U0 (c : CIJPProfileData) : c.facts.U0 = c.U0 := c.exists_facts.choose_spec.2.2.1
theorem CIJPProfileData.facts_lam (c : CIJPProfileData) : c.facts.lam = c.lam := c.exists_facts.choose_spec.2.2.2
/-- The pressures of the profile and of the mode. -/
noncomputable def CIJPProfileData.PStar (c : CIJPProfileData) : Space3 → ℝ := c.facts.PStar
noncomputable def CIJPProfileData.PPhi (c : CIJPProfileData) : Space3 → ℝ := c.facts.PPhi
theorem CIJPProfileData.facts_PStar (c : CIJPProfileData) : c.facts.PStar = c.PStar := rfl
theorem CIJPProfileData.facts_PPhi (c : CIJPProfileData) : c.facts.PPhi = c.PPhi := rfl
theorem CIJPProfileData.Phi_nontrivial (c : CIJPProfileData) : ∃ R : ℝ, 1 ≤ R ∧ 0 < ∫ y in Metric.ball (0 : Space3) R, ‖c.Phi y‖ ^ 2 := by
  have h := c.facts.Phi_nontrivial
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.U0_smooth_off_zero (c : CIJPProfileData) : ContDiffOn ℝ ∞ c.U0 ({(0 : Space3)}ᶜ) := by
  have h := c.facts.U0_smooth_off_zero
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.U0_nonzero (c : CIJPProfileData) : ∃ x : Space3, x ≠ 0 ∧ c.U0 x ≠ 0 := by
  have h := c.facts.U0_nonzero
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.U0_div_free_off_zero (c : CIJPProfileData) : ∀ x : Space3, x ≠ 0 → divVec c.U0 x = 0 := by
  have h := c.facts.U0_div_free_off_zero
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.U0_homog_neg_one (c : CIJPProfileData) : ∀ t : ℝ, 0 < t → ∀ x : Space3, x ≠ 0 → c.U0 (t • x) = t⁻¹ • c.U0 x := by
  have h := c.facts.U0_homog_neg_one
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.U0_bound (c : CIJPProfileData) : ∃ C0 : ℝ, 0 < C0 ∧ ∀ x : Space3, x ≠ 0 → ‖c.U0 x‖ ≤ C0 * ‖x‖⁻¹ := by
  have h := c.facts.U0_bound
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.uStar_solves_NS (c : CIJPProfileData) : ∀ t : ℝ, 0 < t → ∀ x : Space3, deriv (fun s => (Real.sqrt s)⁻¹ • c.U ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => (Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)) x + divTensor (fun y =>
          outerProd ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y))) x
      + gradScalar (fun y => t⁻¹ * c.PStar ((Real.sqrt t)⁻¹ • y)) x = 0 := by
  have h := c.facts.uStar_solves_NS
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.XMode_solves_linear (c : CIJPProfileData) : ∀ t : ℝ, 0 < t → ∀ x : Space3, deriv (fun s => s ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt s)⁻¹ • x)) t
      - laplacianVec (fun y => t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) x + divTensor (fun y => fun i k =>
          outerProd ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)) (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) i k +
          outerProd (t ^ (c.lam - (1 / 2 : ℝ)) • c.Phi ((Real.sqrt t)⁻¹ • y)) ((Real.sqrt t)⁻¹ • c.U ((Real.sqrt t)⁻¹ • y)) i k) x
      + gradScalar (fun y => t ^ (c.lam - 1) * c.PPhi ((Real.sqrt t)⁻¹ • y)) x = 0 := by
  have h := c.facts.XMode_solves_linear
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.diff_decay (c : CIJPProfileData) : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖c.U y - c.U0 y‖ ≤ C * ‖y‖ ^ (-(3 : ℝ)) := by
  have h := c.facts.diff_decay
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.Phi_decay (c : CIJPProfileData) : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, 1 ≤ ‖y‖ → ‖c.Phi y‖ ≤ C * ‖y‖ ^ (-(4 : ℝ)) := by
  have h := c.facts.Phi_decay
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.diff_memLp2 (c : CIJPProfileData) : MemLp (fun y : Space3 => c.U y - c.U0 y) 2 (volume : Measure Space3) := by
  have h := c.facts.diff_memLp2
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.Phi_memLp2 (c : CIJPProfileData) : MemLp c.Phi 2 (volume : Measure Space3) := by
  have h := c.facts.Phi_memLp2
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.Phi_memLp4 (c : CIJPProfileData) : MemLp c.Phi 4 (volume : Measure Space3) := by
  have h := c.facts.Phi_memLp4
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.gradU_L2 (c : CIJPProfileData) : Integrable (fun y : Space3 => ∑ i : Fin 3, ‖partialDerivVec i c.U y‖ ^ 2) := by
  have h := c.facts.gradU_L2
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.gradPhi_L2 (c : CIJPProfileData) : Integrable (fun y : Space3 => ∑ i : Fin 3, ‖partialDerivVec i c.Phi y‖ ^ 2) := by
  have h := c.facts.gradPhi_L2
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.U_pointwise_bound (c : CIJPProfileData) : ∃ C : ℝ, 0 < C ∧ ∀ y : Space3, ‖c.U y‖ ≤ C / (1 + ‖y‖) := by
  have h := c.facts.U_pointwise_bound
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h
theorem CIJPProfileData.U0_weak_div_free (c : CIJPProfileData) : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ x : Space3, inner ℝ (c.U0 x) (gradScalar φ x) = 0 := by
  have h := c.facts.U0_weak_div_free
  simpa only [c.facts_U, c.facts_Phi, c.facts_U0, c.facts_lam, c.facts_PStar, c.facts_PPhi] using h

end NavierStokesPrevalence
