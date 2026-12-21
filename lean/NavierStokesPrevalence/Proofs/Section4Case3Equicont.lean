-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.TextbookInputs
public import NavierStokesPrevalence.Proofs.Section2Cutoff
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31Full
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalBound
public import NavierStokesPrevalence.Proofs.Section4Rescaling
public import NavierStokesPrevalence.Proofs.Section4RescalingB
public import NavierStokesPrevalence.Proofs.Section4Case3Bounds
public import NavierStokesPrevalence.Proofs.Section4Case3Rescaled
public import NavierStokesPrevalence.Proofs.Section4Case3Step

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology Classical

/-! ## Section 4 Case 3 Nonlinear `L^{10/3}`/`L^{5/3}` Decay & Equicontinuity Bounds -/

/-- Elementary weighted Young / Hölder inequality:
`∫ f * g ≤ (∫ f^p)^{1/p} * (∫ g^q)^{1/q}` for `p, q > 1`, `1/p + 1/q = 1`, `f, g ≥ 0`. -/
lemma integral_mul_le_rpow_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1)
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable (fun x => (f x) ^ p) μ) (hg_int : Integrable (fun x => (g x) ^ q) μ)
    (hfg_meas : AEStronglyMeasurable (fun x => f x * g x) μ) :
    Integrable (fun x => f x * g x) μ ∧
    ∫ x, f x * g x ∂μ ≤ (∫ x, (f x) ^ p ∂μ) ^ p⁻¹ * (∫ x, (g x) ^ q ∂μ) ^ q⁻¹ := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hdom : Integrable (fun x => p⁻¹ * (f x) ^ p + q⁻¹ * (g x) ^ q) μ :=
    (hf_int.const_mul _).add (hg_int.const_mul _)
  have hfg_int : Integrable (fun x => f x * g x) μ := by
    refine hdom.mono' hfg_meas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) (hg_nn x))]
    have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le)
      (Real.rpow_nonneg (hf_nn x) p) (Real.rpow_nonneg (hg_nn x) q) hpq
    rw [← Real.rpow_mul (hf_nn x), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (hg_nn x), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hgm
    exact hgm
  refine ⟨hfg_int, ?_⟩
  let A : ℝ := ∫ x, (f x) ^ p ∂μ
  let B : ℝ := ∫ x, (g x) ^ q ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun x => Real.rpow_nonneg (hf_nn x) p
  have hB_nn : 0 ≤ B := integral_nonneg fun x => Real.rpow_nonneg (hg_nn x) q
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hae0 : ∀ᵐ x ∂μ, (f x) ^ p = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hf_nn x) p) hf_int).mp hA0.symm
    have hfg0 : (fun x => f x * g x) =ᵐ[μ] (fun _ => (0 : ℝ)) := hae0.mono fun x hx => by
      have hf0 : f x = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hf_nn x) (Ne.symm hne)) p).ne' hx
      simp [hf0]
    rw [integral_congr_ae hfg0, integral_zero]
    exact mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _)
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hae0 : ∀ᵐ x ∂μ, (g x) ^ q = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hg_nn x) q) hg_int).mp hB0.symm
      have hfg0 : (fun x => f x * g x) =ᵐ[μ] (fun _ => (0 : ℝ)) := hae0.mono fun x hx => by
        have hg0 : g x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hg_nn x) (Ne.symm hne)) q).ne' hx
        simp [hg0]
      rw [integral_congr_ae hfg0, integral_zero]
      exact mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _)
    · let a0 : ℝ := A ^ p⁻¹
      let b0 : ℝ := B ^ q⁻¹
      have ha0 : 0 < a0 := Real.rpow_pos_of_pos hA_pos _
      have hb0 : 0 < b0 := Real.rpow_pos_of_pos hB_pos _
      have hpt : ∀ x, f x * g x ≤ (a0 * b0) * (p⁻¹ * A⁻¹ * (f x) ^ p + q⁻¹ * B⁻¹ * (g x) ^ q) := fun x => by
        have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le)
          (div_nonneg (Real.rpow_nonneg (hf_nn x) p) hA_pos.le)
          (div_nonneg (Real.rpow_nonneg (hg_nn x) q) hB_pos.le) hpq
        rw [Real.div_rpow (Real.rpow_nonneg (hf_nn x) p) hA_pos.le, ← Real.rpow_mul (hf_nn x),
          mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
          Real.div_rpow (Real.rpow_nonneg (hg_nn x) q) hB_pos.le, ← Real.rpow_mul (hg_nn x),
          mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hgm
        have hmul := mul_le_mul_of_nonneg_left hgm (mul_nonneg ha0.le hb0.le)
        have hlhs : a0 * b0 * (f x / a0 * (g x / b0)) = f x * g x := by field_simp [ha0.ne', hb0.ne']
        rw [hlhs] at hmul
        refine le_trans hmul (le_of_eq ?_)
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      calc ∫ x, f x * g x ∂μ
          ≤ ∫ x, (a0 * b0) * (p⁻¹ * A⁻¹ * (f x) ^ p + q⁻¹ * B⁻¹ * (g x) ^ q) ∂μ :=
            integral_mono hfg_int (((hf_int.const_mul _).add (hg_int.const_mul _)).const_mul _) hpt
        _ = (a0 * b0) * (p⁻¹ * A⁻¹ * A + q⁻¹ * B⁻¹ * B) := by
            rw [integral_const_mul, integral_add (hf_int.const_mul _) (hg_int.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = a0 * b0 := by
            rw [mul_assoc p⁻¹, inv_mul_cancel₀ hA_pos.ne', mul_one,
              mul_assoc q⁻¹, inv_mul_cancel₀ hB_pos.ne', mul_one, hpq, mul_one]

/-- Elementary monotone power domination: `u^p ≤ 1 + u^q` for `u ≥ 0` and `0 ≤ p ≤ q`. -/
private lemma rpow_le_one_add_rpow {u p q : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) (hpq : p ≤ q) :
    u ^ p ≤ 1 + u ^ q := by
  by_cases h1 : u ≤ 1
  · have : u ^ p ≤ 1 := Real.rpow_le_one hu h1 hp
    linarith [Real.rpow_nonneg hu q]
  · push Not at h1
    have : u ^ p ≤ u ^ q := Real.rpow_le_rpow_of_exponent_le h1.le hpq
    linarith

/-- Single-step `L^{10/3}` ball bound on `z_rep` and `J_{h_sc} z_rep`, plus `L^{5/3}` bound
on the inner nonlinear Riesz pressure `ns.rieszPressure (B_in s)` and `L^∞` bound on the
outer nonlinear Riesz pressure `ns.rieszPressure (B_out s)`. Constants depend ONLY on `(ns, a, M, R)`. -/
lemma rescaled_L10_3_and_B_pressure_bounds
    (ns : GeneralMollifiedNSInputs) (ker : MollifierKernel)
    {a : ℝ} (ha1 : (23 / 100 : ℝ) < a) (ha2 : a < (1 : ℝ) / 4)
    {R M : ℝ} (hR : 2 ≤ R) (hM : 0 < M) :
    ∃ C_nl C_far : ℝ, 0 < C_nl ∧ 0 < C_far ∧
      ∀ {σ S r h_sc : ℝ} {z_rep : ℝ → Space3 → Space3} {gradZ : ℝ → Space3 → Fin 3 → Space3},
        0 ≤ σ → σ < S → S ≤ 1 → 0 < r → r ≤ 1 → 0 < h_sc → h_sc ≤ 1 →
        MemLp (fun tx : ℝ × Space3 => z_rep tx.1 tx.2) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) →
        (∀ s ∈ Set.Icc σ S, MemLp (z_rep s) 2 volume) →
        (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) →
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
          ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
            ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
              -(∫ y : Space3, inner ℝ (z_rep s y) (partialDerivVec i η y))) →
        (∀ s ∈ Set.Icc σ S, ∀ ρ : ℝ, 1 ≤ ρ →
          ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) →
        (∀ ρ : ℝ, 1 ≤ ρ →
          ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq gradZ s y ≤
            M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) →
        let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
          r ^ (2 * a) * outerProd (z_rep s y) (mollify ker h_sc (z_rep s) y) p q
        let B_in : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
          if y ∈ Metric.ball (0 : Space3) (2 * R) then B_sc s y p q else 0
        let B_out : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
          if y ∈ Metric.ball (0 : Space3) (2 * R) then 0 else B_sc s y p q
        (Integrable (fun tx : ℝ × Space3 => ‖z_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3))
          ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) (2 * R + 1)))) ∧
         ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3) ≤ C_nl) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
          IntegrableOn (fun y : Space3 => ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) (2 * R)) ∧
          ∫ y in Metric.ball (0 : Space3) (2 * R), ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3) ≤
            ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
          (∀ p q : Fin 3, MemLp (fun y : Space3 => B_in s y p q) ((5 : ℝ≥0∞) / 3) volume) ∧
          MemLp (ns.rieszPressure (B_in s)) ((5 : ℝ≥0∞) / 3) volume ∧
          ∫ y : Space3, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3) ≤
            ns.C_CZ53 * (r ^ (2 * a)) ^ ((5 : ℝ) / 3) *
              ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) ∧
        (∀ s ∈ Set.Icc σ S,
          (∀ p q : Fin 3, MemLp (fun y : Space3 => B_out s y p q) 2 volume) ∧
          (∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Space3) R)),
            |ns.rieszPressure (B_out s) y| ≤ C_far * M ^ 2 * R ^ (2 * ((1 : ℝ) / 2 + 2 * a) - 3) * r ^ (2 * a))) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
          ns.rieszPressure (B_sc s) =ᵐ[volume] fun y => ns.rieszPressure (B_in s) y + ns.rieszPressure (B_out s) y) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  let R1 : ℝ := 2 * R + 1
  have hR_pos : 0 < R := by linarith
  have hR1_ge1 : 1 ≤ R1 := by dsimp [R1]; linarith
  have hR1_pos : 0 < R1 := by linarith
  let E0 : ℝ := M ^ 2 * R1 ^ (2 * d)
  have hE0_nn : 0 ≤ E0 := mul_nonneg (sq_nonneg M) (Real.rpow_nonneg hR1_pos.le _)
  let C_nl : ℝ := ns.C_GN * E0 ^ ((2 : ℝ) / 3) * (E0 + R1 ^ (-(2 : ℝ)) * E0) + 1
  have hC_nl_pos : 0 < C_nl := by
    have h1 : 0 ≤ E0 ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hE0_nn _
    have h2 : 0 ≤ R1 ^ (-(2 : ℝ)) := Real.rpow_nonneg hR1_pos.le _
    have : 0 ≤ ns.C_GN * E0 ^ ((2 : ℝ) / 3) * (E0 + R1 ^ (-(2 : ℝ)) * E0) :=
      mul_nonneg (mul_nonneg ns.C_GN_pos.le h1) (add_nonneg hE0_nn (mul_nonneg h2 hE0_nn))
    dsimp [C_nl]; linarith
  rcases rieszPressure_B_far_bound ns ker ha1 ha2 with ⟨C_far, hC_far_pos, hfar_bd⟩
  refine ⟨C_nl, C_far, hC_nl_pos, hC_far_pos, ?_⟩
  intro σ S r h_sc z_rep gradZ hσ hσS hS1 hr hr1 hh_pos hh_le1 hz_mem hz_sl hgrad_mem hweak hz_ball hgrad_ball
  dsimp only
  let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
    r ^ (2 * a) * outerProd (z_rep s y) (mollify ker h_sc (z_rep s) y) p q
  let B_in : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
    if y ∈ Metric.ball (0 : Space3) (2 * R) then B_sc s y p q else 0
  let B_out : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
    if y ∈ Metric.ball (0 : Space3) (2 * R) then 0 else B_sc s y p q
  -- (1) Gagliardo-Nirenberg on `(σ, S) × B_{2R + 1}(0)`.
  have hGN := ns.gagliardo_nirenberg_3d_ball σ S R1 E0 E0 z_rep gradZ hσS hR1_pos hE0_nn hE0_nn
    (hz_mem.aestronglyMeasurable.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
    (fun i => (hgrad_mem i).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
    (hweak.mono fun s hs i η hη _ => hs i η hη)
    (fun s hs => ⟨MemLp.restrict (Metric.ball (0 : Space3) R1) (hz_sl s (Set.Ioo_subset_Icc_self hs)),
      hz_ball s (Set.Ioo_subset_Icc_self hs) R1 hR1_ge1⟩)
    (hgrad_ball R1 hR1_ge1)
  have hGN_int : Integrable (fun tx : ℝ × Space3 => ‖z_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3))
      ((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R1))) := by
    have h1 := hGN.1
    have hp_ne0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
    have hp_neT : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have htoReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
    refine ⟨(Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (10 : ℝ) / 3)).comp_aestronglyMeasurable h1.aestronglyMeasurable.norm, ?_⟩
    rw [HasFiniteIntegral]
    have hlt := h1.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_neT h1.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm, htoReal] at hlt
    have hfin : ∫⁻ tx : ℝ × Space3, ‖z_rep tx.1 tx.2‖ₑ ^ ((10 : ℝ) / 3)
        ∂((volume.restrict (Set.Ioo σ S)).prod (volume.restrict (Metric.ball (0 : Space3) R1))) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl _ hlt
    have heq : (fun tx : ℝ × Space3 => ‖‖z_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3)‖ₑ) =
        fun tx => ‖z_rep tx.1 tx.2‖ₑ ^ ((10 : ℝ) / 3) := by
      ext tx; rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 10 / 3), ofReal_norm]
    rwa [heq]
  have hGN_bd : ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) R1, ‖z_rep s y‖ ^ ((10 : ℝ) / 3) ≤ C_nl := by
    have hSb : S - σ ≤ 1 := by linarith
    have h1 : E0 + R1 ^ (-(2 : ℝ)) * (S - σ) * E0 ≤ E0 + R1 ^ (-(2 : ℝ)) * E0 := by
      have : R1 ^ (-(2 : ℝ)) * (S - σ) * E0 ≤ R1 ^ (-(2 : ℝ)) * 1 * E0 := by gcongr
      linarith
    have h2 : ns.C_GN * E0 ^ ((2 : ℝ) / 3) * (E0 + R1 ^ (-(2 : ℝ)) * (S - σ) * E0) ≤
        ns.C_GN * E0 ^ ((2 : ℝ) / 3) * (E0 + R1 ^ (-(2 : ℝ)) * E0) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg ns.C_GN_pos.le (Real.rpow_nonneg hE0_nn _))
    exact le_trans hGN.2 (by dsimp [C_nl]; linarith)
  -- (2) Slicewise `L^{10/3}` mollifier bound.
  have hae_z10 : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      IntegrableOn (fun y : Space3 => ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) R1) :=
    (integrable_prod_iff hGN_int.aestronglyMeasurable).mp hGN_int |>.1
  have hmoll_10 : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      IntegrableOn (fun y : Space3 => ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) (2 * R)) ∧
      ∫ y in Metric.ball (0 : Space3) (2 * R), ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3) ≤
        ∫ y in Metric.ball (0 : Space3) R1, ‖z_rep s y‖ ^ ((10 : ℝ) / 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_z10] with s hs hz10
    have hsub : Metric.ball (0 : Space3) (2 * R + h_sc) ⊆ Metric.ball (0 : Space3) R1 :=
      Metric.ball_subset_ball (by dsimp [R1]; linarith)
    have h1 := integral_ball_mollify_rpow_10_3_le ker hh_pos (by positivity : 0 < 2 * R)
      (hz_sl s (Set.Ioo_subset_Icc_self hs)) (hz10.mono_set hsub)
    refine ⟨h1.1, le_trans h1.2 (setIntegral_mono_set hz10 (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall hsub))⟩
  -- (3) Slicewise `B_in` `L^{5/3}` bound via `ns.rieszPressure_L53`.
  have hBin_53 : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      (∀ p q : Fin 3, MemLp (fun y : Space3 => B_in s y p q) ((5 : ℝ≥0∞) / 3) volume) ∧
      MemLp (ns.rieszPressure (B_in s)) ((5 : ℝ≥0∞) / 3) volume ∧
      ∫ y : Space3, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3) ≤
        ns.C_CZ53 * (r ^ (2 * a)) ^ ((5 : ℝ) / 3) *
          ∫ y in Metric.ball (0 : Space3) R1, ‖z_rep s y‖ ^ ((10 : ℝ) / 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_z10, hmoll_10] with s hs hz10 hm10
    have hz_s := hz_sl s (Set.Ioo_subset_Icc_self hs)
    have hm_s := (integral_mollify_sq_le ker hh_pos hz_s).1
    have hsub2 : Metric.ball (0 : Space3) (2 * R) ⊆ Metric.ball (0 : Space3) R1 :=
      Metric.ball_subset_ball (by dsimp [R1]; linarith)
    have hz10_2R : IntegrableOn (fun y : Space3 => ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) (2 * R)) :=
      hz10.mono_set hsub2
    have hdom_B : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) (2 * R))
        (fun y => (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ ((10 : ℝ) / 3) +
          (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3))) y) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (((hz10_2R.const_mul _).add (hm10.1.const_mul _)).const_mul _)
    have hpt_tens : ∀ y : Space3, (tensorNormSq (B_in s y)) ^ ((5 : ℝ) / 6) ≤
        Set.indicator (Metric.ball (0 : Space3) (2 * R))
          (fun y => (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ ((10 : ℝ) / 3) +
            (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3))) y := by
      intro y
      by_cases hy : y ∈ Metric.ball (0 : Space3) (2 * R)
      · simp only [Set.indicator, hy, ↓reduceIte, B_in]
        have hsq : tensorNormSq (B_sc s y) = (r ^ (2 * a) * (‖z_rep s y‖ * ‖mollify ker h_sc (z_rep s) y‖)) ^ 2 := by
          unfold tensorNormSq B_sc outerProd
          have h1 : ∑ p : Fin 3, (z_rep s y p) ^ 2 = ‖z_rep s y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          have h2 : ∑ q : Fin 3, (mollify ker h_sc (z_rep s) y q) ^ 2 = ‖mollify ker h_sc (z_rep s) y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          calc ∑ p : Fin 3, ∑ q : Fin 3, (r ^ (2 * a) * (z_rep s y p * mollify ker h_sc (z_rep s) y q)) ^ 2
              = (r ^ (2 * a)) ^ 2 * ((∑ p : Fin 3, (z_rep s y p) ^ 2) * (∑ q : Fin 3, (mollify ker h_sc (z_rep s) y q) ^ 2)) := by
                simp [Fin.sum_univ_three]; ring
            _ = (r ^ (2 * a)) ^ 2 * (‖z_rep s y‖ ^ 2 * ‖mollify ker h_sc (z_rep s) y‖ ^ 2) := by rw [h1, h2]
            _ = _ := by ring
        rw [hsq, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hr.le _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))),
          show ((2 : ℕ) : ℝ) * ((5 : ℝ) / 6) = (5 : ℝ) / 3 by norm_num,
          Real.mul_rpow (Real.rpow_nonneg hr.le _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _)
        have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (Real.rpow_nonneg (norm_nonneg (z_rep s y)) ((10 : ℝ) / 3))
          (Real.rpow_nonneg (norm_nonneg (mollify ker h_sc (z_rep s) y)) ((10 : ℝ) / 3)) (by norm_num)
        rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
          show ((10 : ℝ) / 3) * (1 / 2) = (5 : ℝ) / 3 by norm_num] at hgm
        exact hgm
      · simp only [Set.indicator, hy, ↓reduceIte, B_in]
        have h0 : tensorNormSq (fun (_ _ : Fin 3) => (0 : ℝ)) = 0 := by unfold tensorNormSq; simp
        rw [h0, Real.zero_rpow (by norm_num)]
    have hBin_mem53 : ∀ p q : Fin 3, MemLp (fun y : Space3 => B_in s y p q) ((5 : ℝ≥0∞) / 3) volume := by
      intro p q
      have hm_B : AEStronglyMeasurable (fun y : Space3 => B_sc s y p q) volume :=
        aestronglyMeasurable_const.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp_aestronglyMeasurable hz_s.aestronglyMeasurable).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp_aestronglyMeasurable hm_s.aestronglyMeasurable))
      have hm_in : AEStronglyMeasurable (fun y : Space3 => B_in s y p q) volume := by
        have heq : (fun y : Space3 => B_in s y p q) = Set.indicator (Metric.ball (0 : Space3) (2 * R)) (fun y => B_sc s y p q) := by
          ext y; by_cases hy : y ∈ Metric.ball (0 : Space3) (2 * R) <;> simp only [B_in, Set.indicator, hy, ↓reduceIte]
        rw [heq]; exact hm_B.indicator measurableSet_ball
      have hp_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
      have hp_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
      have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp_ne0 hp_neT hm_in, htoReal]
      have hfin : ∫⁻ y : Space3, ‖B_in s y p q‖ₑ ^ ((5 : ℝ) / 3) < ⊤ := by
        have hle : ∀ y : Space3, ‖B_in s y p q‖ₑ ^ ((5 : ℝ) / 3) ≤
            ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (2 * R))
              (fun y => (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ ((10 : ℝ) / 3) +
                (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3))) y) := fun y => by
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 3)]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hpt_tens y))
          have h1 : (B_in s y p q) ^ 2 ≤ tensorNormSq (B_in s y) := by
            unfold tensorNormSq
            exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ q))
              (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p))
          have h2 : |B_in s y p q| ^ ((5 : ℝ) / 3) = ((B_in s y p q) ^ 2) ^ ((5 : ℝ) / 6) := by
            rw [← sq_abs, ← Real.rpow_natCast |B_in s y p q| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num
          rw [h2]; exact Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
        calc ∫⁻ y : Space3, ‖B_in s y p q‖ₑ ^ ((5 : ℝ) / 3)
            ≤ ∫⁻ y : Space3, ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (2 * R))
                (fun y => (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ ((10 : ℝ) / 3) +
                  (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3))) y) := lintegral_mono hle
          _ < ⊤ := by
              rw [← ofReal_integral_eq_lintegral_ofReal hdom_B (Filter.Eventually.of_forall fun y => by
                by_cases hy : y ∈ Metric.ball (0 : Space3) (2 * R) <;> simp [Set.indicator, hy]
                exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _)
                  (add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))
                    (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))))]
              exact ENNReal.ofReal_lt_top
      exact hfin
    have hcz := ns.rieszPressure_L53 (B_in s) hBin_mem53
    have ht_int : Integrable (fun y : Space3 => (tensorNormSq (B_in s y)) ^ ((5 : ℝ) / 6)) volume := by
      have hm_t : AEStronglyMeasurable (fun y : Space3 => (tensorNormSq (B_in s y)) ^ ((5 : ℝ) / 6)) volume :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 6)).comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum _ fun p _ => Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
            (hBin_mem53 p q).aestronglyMeasurable.pow 2)
      refine hdom_B.mono' hm_t (Filter.Eventually.of_forall fun y => ?_)
      have ht_nn : 0 ≤ tensorNormSq (B_in s y) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_nn _)]
      exact hpt_tens y
    refine ⟨hBin_mem53, hcz.1, ?_⟩
    calc ∫ y : Space3, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3)
        ≤ ns.C_CZ53 * ∫ y : Space3, (tensorNormSq (B_in s y)) ^ ((5 : ℝ) / 6) := hcz.2
      _ ≤ ns.C_CZ53 * ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) (2 * R))
            (fun y => (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ ((10 : ℝ) / 3) +
              (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3))) y :=
          mul_le_mul_of_nonneg_left (integral_mono ht_int hdom_B hpt_tens) ns.C_CZ53_pos.le
      _ = ns.C_CZ53 * ((r ^ (2 * a)) ^ ((5 : ℝ) / 3) *
            ((1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) (2 * R), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) +
             (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) (2 * R), ‖mollify ker h_sc (z_rep s) y‖ ^ ((10 : ℝ) / 3)))) := by
          rw [integral_indicator measurableSet_ball, integral_const_mul,
            integral_add (hz10_2R.const_mul _) (hm10.1.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ ns.C_CZ53 * ((r ^ (2 * a)) ^ ((5 : ℝ) / 3) *
            ((1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R1, ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) +
             (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R1, ‖z_rep s y‖ ^ ((10 : ℝ) / 3)))) := by
          have hz_mono : ∫ y in Metric.ball (0 : Space3) (2 * R), ‖z_rep s y‖ ^ ((10 : ℝ) / 3) ≤
              ∫ y in Metric.ball (0 : Space3) R1, ‖z_rep s y‖ ^ ((10 : ℝ) / 3) :=
            setIntegral_mono_set hz10 (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall hsub2)
          have hm_le := hm10.2
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hz_mono (by norm_num)) (mul_le_mul_of_nonneg_left hm_le (by norm_num)))
            (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _)) ns.C_CZ53_pos.le
      _ = ns.C_CZ53 * (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ∫ y in Metric.ball (0 : Space3) R1, ‖z_rep s y‖ ^ ((10 : ℝ) / 3) := by ring
  -- (4) Outer Riesz pressure `L^∞(B_R)` bound at EVERY `s ∈ [σ, S]`.
  have hBout_far : ∀ s ∈ Set.Icc σ S,
      (∀ p q : Fin 3, MemLp (fun y : Space3 => B_out s y p q) 2 volume) ∧
      (∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Space3) R)),
        |ns.rieszPressure (B_out s) y| ≤ C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a)) := fun s hs => by
    have h1 := hfar_bd hR hM hr hh_pos hh_le1 (hz_sl s hs) (hz_ball s hs)
    exact ⟨h1.1, h1.2.2⟩
  -- (5) Exact splitting `rieszPressure B_sc = rieszPressure B_in + rieszPressure B_out`.
  have hsplit : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      ns.rieszPressure (B_sc s) =ᵐ[volume] fun y => ns.rieszPressure (B_in s) y + ns.rieszPressure (B_out s) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hBin_53] with s hs hBin_s
    have hBout_s := (hBout_far s (Set.Ioo_subset_Icc_self hs)).1
    have hsum_eq : B_sc s = fun y p q => B_in s y p q + B_out s y p q := by
      ext y p q; by_cases hy : y ∈ Metric.ball (0 : Space3) (2 * R) <;> simp only [B_in, B_out, hy, ↓reduceIte, add_zero, zero_add]
    rw [hsum_eq]
    exact ns.rieszPressure_add (B_in s) (B_out s) (fun p q => Or.inr (hBin_s.1 p q)) (fun p q => Or.inl (hBout_s p q))
  exact ⟨⟨hGN_int, hGN_bd⟩, hmoll_10, hBin_53, hBout_far, hsplit⟩

set_option maxHeartbeats 800000 in
/-- Nonlinear local-energy error decay: for ANY smooth compactly supported spatial cutoff `χ : Space3 → ℝ`,
the two nonlinear terms in the rescaled local energy identity vanish uniformly as `O(r^{2a})`. -/
lemma rescaled_nonlinear_local_energy_decay
    (ns : GeneralMollifiedNSInputs) (ker : MollifierKernel)
    {a : ℝ} (ha1 : (23 / 100 : ℝ) < a) (ha2 : a < (1 : ℝ) / 4)
    {M : ℝ} (hM : 0 < M)
    (χ : Space3 → ℝ) (hχ_sm : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ) :
    ∃ C_nl_err : ℝ, 0 < C_nl_err ∧
      ∀ {σ S r h_sc : ℝ} {z_rep : ℝ → Space3 → Space3} {gradZ : ℝ → Space3 → Fin 3 → Space3},
        0 ≤ σ → σ < S → S ≤ 1 → 0 < r → r ≤ 1 → 0 < h_sc → h_sc ≤ 1 →
        MemLp (fun tx : ℝ × Space3 => z_rep tx.1 tx.2) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) →
        (∀ s ∈ Set.Icc σ S, MemLp (z_rep s) 2 volume) →
        (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) →
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
          ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
            ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
              -(∫ y : Space3, inner ℝ (z_rep s y) (partialDerivVec i η y))) →
        (∀ s ∈ Set.Icc σ S, ∀ ρ : ℝ, 1 ≤ ρ →
          ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) →
        (∀ ρ : ℝ, 1 ≤ ρ →
          ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq gradZ s y ≤
            M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) →
        let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
          r ^ (2 * a) * outerProd (z_rep s y) (mollify ker h_sc (z_rep s) y) p q
        ∀ s_end ∈ Set.Icc σ S,
          |∫ q in Set.Ioo σ s_end, ∫ y : Space3,
              (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
                inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)| ≤ C_nl_err * r ^ (2 * a) ∧
          (∀ pB : ℝ → Space3 → ℝ,
            (∀ᵐ q ∂(volume.restrict (Set.Ioo σ S)), pB q =ᵐ[volume] ns.rieszPressure (B_sc q)) →
            IntegrableOn (fun q => ∫ y : Space3, pB q y * inner ℝ (z_rep q y) (gradScalar χ y)) (Set.Ioo σ s_end) →
            |∫ q in Set.Ioo σ s_end, ∫ y : Space3, pB q y * inner ℝ (z_rep q y) (gradScalar χ y)| ≤ C_nl_err * r ^ (2 * a)) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  rcases hχ_supp.isCompact.isBounded.subset_closedBall (0 : Space3) with ⟨R0, hR0⟩
  let R : ℝ := max R0 2 + 1
  have hR_ge2 : 2 ≤ R := by dsimp [R]; linarith [le_max_right R0 2]
  have hR_pos : 0 < R := by linarith
  have hgrad_supp : tsupport (gradScalar χ) ⊆ Metric.ball (0 : Space3) R := by
    have h1 : tsupport (gradScalar χ) ⊆ tsupport χ := by
      refine closure_minimal ?_ (isClosed_tsupport χ)
      intro x hx; by_contra hnot
      have hev : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0 : gradScalar χ x = 0 := by
        ext i; unfold gradScalar partialDerivScalar; simp only [WithLp.equiv_symm_apply]; rw [hev.fderiv_eq]; simp
      exact hx h0
    refine Set.Subset.trans h1 (Set.Subset.trans hR0 ?_)
    exact Metric.closedBall_subset_ball (by dsimp [R]; linarith [le_max_left R0 2])
  have hgrad_cont : Continuous (gradScalar χ) := continuous_gradScalar_of_smooth hχ_sm
  rcases (hasCompactSupport_gradScalar ⟨hχ_sm, hχ_supp⟩).isCompact.exists_bound_of_continuousOn hgrad_cont.continuousOn with ⟨Mg0, hMg0⟩
  let Mg : ℝ := max Mg0 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hMg_bd : ∀ y : Space3, ‖gradScalar χ y‖ ≤ Mg := fun y => by
    by_cases hy : y ∈ tsupport (gradScalar χ)
    · exact le_trans (hMg0 y hy) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact hMg_nn
  rcases rescaled_L10_3_and_B_pressure_bounds ns ker ha1 ha2 hR_ge2 hM with ⟨C_nl, C_far, hC_nl_pos, hC_far_pos, hbounds⟩
  let volR : ℝ := (volume (Metric.ball (0 : Space3) R)).toReal
  have hvolR_nn : 0 ≤ volR := ENNReal.toReal_nonneg
  let C_trilin : ℝ := (1 / 2 : ℝ) * Mg * (volR + C_nl)
  let C_pB_in : ℝ := Mg * (((3 : ℝ) / 5) * ns.C_CZ53 * C_nl + ((2 : ℝ) / 5) * (volR + C_nl))
  let C_pB_out : ℝ := Mg * (C_far * M ^ 2 * R ^ (2 * d - 3)) * (volR + M ^ 2 * R ^ (2 * d))
  let C_nl_err : ℝ := max C_trilin (C_pB_in + C_pB_out) + 1
  have hC_err_pos : 0 < C_nl_err := by
    have : 0 ≤ C_trilin := by positivity
    dsimp [C_nl_err]; linarith [le_max_left C_trilin (C_pB_in + C_pB_out)]
  refine ⟨C_nl_err, hC_err_pos, ?_⟩
  intro σ S r h_sc z_rep gradZ hσ hσS hS1 hr hr1 hh_pos hh_le1 hz_mem hz_sl hgrad_mem hweak hz_ball hgrad_ball
  dsimp only
  let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
    r ^ (2 * a) * outerProd (z_rep s y) (mollify ker h_sc (z_rep s) y) p q
  let B_in : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
    if y ∈ Metric.ball (0 : Space3) (2 * R) then B_sc s y p q else 0
  let B_out : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y p q =>
    if y ∈ Metric.ball (0 : Space3) (2 * R) then 0 else B_sc s y p q
  have ⟨⟨hGN_int, hGN_bd⟩, hmoll_10, hBin_53, hBout_far, hsplit⟩ :=
    hbounds hσ hσS hS1 hr hr1 hh_pos hh_le1 hz_mem hz_sl hgrad_mem hweak hz_ball hgrad_ball
  have hsubR : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (2 * R + 1) :=
    Metric.ball_subset_ball (by linarith)
  have hsubR2 : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (2 * R) :=
    Metric.ball_subset_ball (by linarith)
  intro s_end hs_end
  have hIoo_sub : Set.Ioo σ s_end ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo_right hs_end.2
  have hs_diff_le1 : s_end - σ ≤ 1 := by linarith [hs_end.2]
  have hvol_int : ∫ _ in Set.Ioo σ s_end, volR ≤ volR := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_end.1), smul_eq_mul]
    nlinarith
  have hZ10_int_t : IntegrableOn (fun q => ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) (Set.Ioo σ s_end) :=
    IntegrableOn.mono_set hGN_int.integral_prod_left hIoo_sub
  have hZ10_bd_t : ∫ q in Set.Ioo σ s_end, ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3) ≤ C_nl := by
    refine le_trans (setIntegral_mono_set hGN_int.integral_prod_left
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall hIoo_sub)) hGN_bd
  have hdom_trilin_t : IntegrableOn (fun q => (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
      (volR + ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3))) (Set.Ioo σ s_end) :=
    ((integrableOn_const_lt_top volR measure_Ioo_lt_top).add hZ10_int_t).const_mul _
  constructor
  · -- Part 1: Trilinear term `≤ C_trilin * r^{2a} ≤ C_nl_err * r^{2a}`.
    have hslice_trilin : ∀ᵐ q ∂(volume.restrict (Set.Ioo σ s_end)),
        |∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
          inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)| ≤
        (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
          (volR + ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) := by
      have hae_z10 := (integrable_prod_iff hGN_int.aestronglyMeasurable).mp hGN_int |>.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hIoo_sub (ae_restrict_mem measurableSet_Ioo),
        ae_restrict_of_ae_restrict_of_subset hIoo_sub hae_z10,
        ae_restrict_of_ae_restrict_of_subset hIoo_sub hmoll_10] with q hq hz10 hm10
      have hz_s := hz_sl q (Set.Ioo_subset_Icc_self hq)
      have hm_s := (integral_mollify_sq_le ker hh_pos hz_s).1
      have hdom_y : IntegrableOn (fun y : Space3 => (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
          (1 + (2 / 3 : ℝ) * ‖z_rep q y‖ ^ ((10 : ℝ) / 3) + (1 / 3 : ℝ) * ‖mollify ker h_sc (z_rep q) y‖ ^ ((10 : ℝ) / 3)))
          (Metric.ball (0 : Space3) R) :=
        (((integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top).add ((IntegrableOn.mono_set hz10 hsubR).const_mul _)).add
          ((IntegrableOn.mono_set hm10.1 hsubR2).const_mul _)).const_mul _
      have hpt_y : ∀ y : Space3,
          |(1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)| ≤
          Set.indicator (Metric.ball (0 : Space3) R)
            (fun y => (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
              (1 + (2 / 3 : ℝ) * ‖z_rep q y‖ ^ ((10 : ℝ) / 3) + (1 / 3 : ℝ) * ‖mollify ker h_sc (z_rep q) y‖ ^ ((10 : ℝ) / 3))) y := by
        intro y
        by_cases hy : y ∈ Metric.ball (0 : Space3) R
        · simp only [Set.indicator, hy, ↓reduceIte]
          rw [real_inner_smul_left, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hr.le _)]
          have h1 : |inner ℝ (mollify ker h_sc (z_rep q) y) (gradScalar χ y)| ≤ ‖mollify ker h_sc (z_rep q) y‖ * Mg :=
            le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hMg_bd y) (norm_nonneg _))
          have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 2 / 3)
            (by norm_num : (0 : ℝ) ≤ 1 / 3) (pow_nonneg (norm_nonneg (z_rep q y)) 3)
            (pow_nonneg (norm_nonneg (mollify ker h_sc (z_rep q) y)) 3) (by norm_num)
          rw [← Real.rpow_natCast ‖z_rep q y‖ 3, ← Real.rpow_mul (norm_nonneg _),
            ← Real.rpow_natCast ‖mollify ker h_sc (z_rep q) y‖ 3, ← Real.rpow_mul (norm_nonneg _),
            show ((3 : ℕ) : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hgm
          have h3a : ‖z_rep q y‖ ^ 3 ≤ 1 + ‖z_rep q y‖ ^ ((10 : ℝ) / 3) := by
            simpa [Real.rpow_natCast] using rpow_le_one_add_rpow (norm_nonneg (z_rep q y)) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 10 / 3)
          have h3b : ‖mollify ker h_sc (z_rep q) y‖ ^ 3 ≤ 1 + ‖mollify ker h_sc (z_rep q) y‖ ^ ((10 : ℝ) / 3) := by
            simpa [Real.rpow_natCast] using rpow_le_one_add_rpow (norm_nonneg (mollify ker h_sc (z_rep q) y)) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 10 / 3)
          have hprod : ‖z_rep q y‖ ^ 2 * ‖mollify ker h_sc (z_rep q) y‖ ≤
              1 + (2 / 3 : ℝ) * ‖z_rep q y‖ ^ ((10 : ℝ) / 3) + (1 / 3 : ℝ) * ‖mollify ker h_sc (z_rep q) y‖ ^ ((10 : ℝ) / 3) := by
            simp only [Real.rpow_natCast] at hgm
            linarith
          have hmul1 : (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * (r ^ (2 * a) * |inner ℝ (mollify ker h_sc (z_rep q) y) (gradScalar χ y)|) ≤
              (1 / 2 : ℝ) * Mg * r ^ (2 * a) * (‖z_rep q y‖ ^ 2 * ‖mollify ker h_sc (z_rep q) y‖) := by
            have hnn_f : 0 ≤ (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * r ^ (2 * a) :=
              mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg hr.le _)
            calc (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * (r ^ (2 * a) * |inner ℝ (mollify ker h_sc (z_rep q) y) (gradScalar χ y)|)
                = ((1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * r ^ (2 * a)) * |inner ℝ (mollify ker h_sc (z_rep q) y) (gradScalar χ y)| := by ring
              _ ≤ ((1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * r ^ (2 * a)) * (‖mollify ker h_sc (z_rep q) y‖ * Mg) :=
                  mul_le_mul_of_nonneg_left h1 hnn_f
              _ = (1 / 2 : ℝ) * Mg * r ^ (2 * a) * (‖z_rep q y‖ ^ 2 * ‖mollify ker h_sc (z_rep q) y‖) := by ring
          exact le_trans hmul1 (mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg (by norm_num) hMg_nn) (Real.rpow_nonneg hr.le _)))
        · simp only [Set.indicator, hy, ↓reduceIte]
          have hnot : y ∉ tsupport (gradScalar χ) := fun h => hy (hgrad_supp h)
          rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right, mul_zero, abs_zero]
      have hint_f : Integrable (fun y : Space3 => (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
          inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)) volume := by
        have hm : AEStronglyMeasurable (fun y : Space3 => (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
            inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)) volume :=
          ((hz_s.aestronglyMeasurable.norm.pow 2).const_mul (1 / 2 : ℝ)).mul
            ((hm_s.aestronglyMeasurable.const_smul (r ^ (2 * a))).inner hgrad_cont.aestronglyMeasurable)
        refine ((integrable_indicator_iff measurableSet_ball).mpr hdom_y).mono' hm (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]; exact hpt_y y
      have hconst1 : ∫ _ in Metric.ball (0 : Space3) R, (1 : ℝ) = volR := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
      have hz_mono : ∫ y in Metric.ball (0 : Space3) R, ‖z_rep q y‖ ^ ((10 : ℝ) / 3) ≤
          ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3) :=
        setIntegral_mono_set hz10 (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall hsubR)
      have hm_mono : ∫ y in Metric.ball (0 : Space3) R, ‖mollify ker h_sc (z_rep q) y‖ ^ ((10 : ℝ) / 3) ≤
          ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3) :=
        le_trans (setIntegral_mono_set hm10.1 (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Filter.Eventually.of_forall hsubR2)) hm10.2
      have hi1 : IntegrableOn (fun _ : Space3 => (1 : ℝ)) (Metric.ball (0 : Space3) R) :=
        integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top
      have hi2 : IntegrableOn (fun y : Space3 => (2 / 3 : ℝ) * ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) R) :=
        (IntegrableOn.mono_set hz10 hsubR).const_mul _
      have hi3 : IntegrableOn (fun y : Space3 => (1 / 3 : ℝ) * ‖mollify ker h_sc (z_rep q) y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) R) :=
        (IntegrableOn.mono_set hm10.1 hsubR2).const_mul _
      have hi12 : IntegrableOn (fun y : Space3 => (1 : ℝ) + (2 / 3 : ℝ) * ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) R) :=
        hi1.add hi2
      calc |∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)|
          ≤ ∫ y : Space3, |(1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 * inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R)
              (fun y => (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
                (1 + (2 / 3 : ℝ) * ‖z_rep q y‖ ^ ((10 : ℝ) / 3) + (1 / 3 : ℝ) * ‖mollify ker h_sc (z_rep q) y‖ ^ ((10 : ℝ) / 3))) y :=
            integral_mono hint_f.abs ((integrable_indicator_iff measurableSet_ball).mpr hdom_y) hpt_y
        _ = (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
              (volR + (2 / 3 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) +
                (1 / 3 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖mollify ker h_sc (z_rep q) y‖ ^ ((10 : ℝ) / 3))) := by
            rw [integral_indicator measurableSet_ball, integral_const_mul,
              integral_add hi12 hi3, integral_add hi1 hi2,
              hconst1, integral_const_mul, integral_const_mul]
        _ ≤ (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
              (volR + ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
    have hint_outer : IntegrableOn (fun q => ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
        inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)) (Set.Ioo σ s_end) := by
      -- Joint measurability of `mollify ker h_sc (z_rep q) y` on `(σ, s_end) × ℝ³`!
      let μq := (volume.restrict (Set.Ioo σ s_end)).prod (volume : Measure Space3)
      let K : Space3 → ℝ := fun u => h_sc ^ (-(3 : ℝ)) * ker.j (h_sc⁻¹ • u)
      have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h_sc⁻¹))
      have hm_z : AEStronglyMeasurable (fun tx : ℝ × Space3 => z_rep tx.1 tx.2) μq :=
        hz_mem.aestronglyMeasurable.mono_measure (Measure.prod_mono (Measure.restrict_mono hIoo_sub le_rfl) le_rfl)
      have hm_moll : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h_sc (z_rep tx.1) tx.2) μq := by
        let e : (ℝ × Space3) × Space3 ≃ᵐ (ℝ × Space3) × Space3 :=
          { toFun := fun p => ((p.1.1, p.2), p.1.2)
            invFun := fun p => ((p.1.1, p.2), p.1.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            measurable_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable
            measurable_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable }
        have hmp : MeasurePreserving e (μq.prod volume) (μq.prod volume) := by
          dsimp [μq, e]
          have h1 := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioo σ s_end)) (volume : Measure Space3) (volume : Measure Space3)
          have h2 := Measure.measurePreserving_swap (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
          exact (h1.symm.comp ((MeasurePreserving.id _).prod h2)).comp h1
        have hqmp : QuasiMeasurePreserving (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) (μq.prod volume) μq := by
          have hm_p : Measurable (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) :=
            (continuous_fst.comp continuous_fst).measurable.prodMk continuous_snd.measurable
          refine ⟨hm_p, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
          rw [Measure.map_apply hm_p hE]
          have hpre : (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) ⁻¹' E = e ⁻¹' (E ×ˢ Set.univ) := by ext; simp [e]
          rw [hpre, hmp.measure_preimage (hE.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, hE0, zero_mul]
        exact ((hK_c.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable.smul
          (hm_z.comp_quasiMeasurePreserving hqmp)).integral_prod_right'
      have hm_all : AEStronglyMeasurable (fun tx : ℝ × Space3 => (1 / 2 : ℝ) * ‖z_rep tx.1 tx.2‖ ^ 2 *
          inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep tx.1) tx.2) (gradScalar χ tx.2)) μq :=
        ((hm_z.norm.pow 2).const_mul (1 / 2 : ℝ)).mul
          ((hm_moll.const_smul (r ^ (2 * a))).inner (hgrad_cont.comp continuous_snd).aestronglyMeasurable)
      refine hdom_trilin_t.mono' hm_all.integral_prod_right' ?_
      filter_upwards [hslice_trilin] with q hq
      rw [Real.norm_eq_abs]; exact hq
    calc |∫ q in Set.Ioo σ s_end, ∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
            inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)|
        ≤ ∫ q in Set.Ioo σ s_end, |∫ y : Space3, (1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
            inner ℝ (r ^ (2 * a) • mollify ker h_sc (z_rep q) y) (gradScalar χ y)| := abs_integral_le_integral_abs
      _ ≤ ∫ q in Set.Ioo σ s_end, (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
            (volR + ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) :=
          integral_mono_ae hint_outer.abs hdom_trilin_t hslice_trilin
      _ = (1 / 2 : ℝ) * Mg * r ^ (2 * a) *
            ((∫ _ in Set.Ioo σ s_end, volR) +
              ∫ q in Set.Ioo σ s_end, ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) := by
          rw [integral_const_mul, integral_add (integrableOn_const_lt_top volR measure_Ioo_lt_top) hZ10_int_t]
      _ ≤ (1 / 2 : ℝ) * Mg * r ^ (2 * a) * (volR + C_nl) := by gcongr
      _ = C_trilin * r ^ (2 * a) := by dsimp [C_trilin]; ring
      _ ≤ C_nl_err * r ^ (2 * a) := mul_le_mul_of_nonneg_right (by dsimp [C_nl_err]; linarith [le_max_left C_trilin (C_pB_in + C_pB_out)]) (Real.rpow_nonneg hr.le _)
  · -- Part 2: Nonlinear pressure term `≤ (C_pB_in + C_pB_out) * r^{2a} ≤ C_nl_err * r^{2a}`.
    intro pB hpB_eq hpB_int
    have hae_z10 := (integrable_prod_iff hGN_int.aestronglyMeasurable).mp hGN_int |>.1
    have hdom_pB_t : IntegrableOn (fun q => Mg * r ^ (2 * a) *
        ((((3 : ℝ) / 5) * ns.C_CZ53 + (2 : ℝ) / 5) * (∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) +
          ((2 : ℝ) / 5) * volR + C_far * M ^ 2 * R ^ (2 * d - 3) * (volR + M ^ 2 * R ^ (2 * d)))) (Set.Ioo σ s_end) :=
      (((hZ10_int_t.const_mul _).add (integrableOn_const_lt_top _ measure_Ioo_lt_top)).add
        (integrableOn_const_lt_top _ measure_Ioo_lt_top)).const_mul _
    have hslice_pB : ∀ᵐ q ∂(volume.restrict (Set.Ioo σ s_end)),
        |∫ y : Space3, pB q y * inner ℝ (z_rep q y) (gradScalar χ y)| ≤
        Mg * r ^ (2 * a) *
          ((((3 : ℝ) / 5) * ns.C_CZ53 + (2 : ℝ) / 5) * (∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) +
            ((2 : ℝ) / 5) * volR + C_far * M ^ 2 * R ^ (2 * d - 3) * (volR + M ^ 2 * R ^ (2 * d))) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hIoo_sub (ae_restrict_mem measurableSet_Ioo),
        ae_restrict_of_ae_restrict_of_subset hIoo_sub hpB_eq,
        ae_restrict_of_ae_restrict_of_subset hIoo_sub hsplit,
        ae_restrict_of_ae_restrict_of_subset hIoo_sub hBin_53,
        ae_restrict_of_ae_restrict_of_subset hIoo_sub hae_z10] with q hq hpB_q hspl_q hBin_q hz10_q
      have hz_s := hz_sl q (Set.Ioo_subset_Icc_self hq)
      have hBout_q := hBout_far q (Set.Ioo_subset_Icc_self hq)
      have hp_eq_split : pB q =ᵐ[volume] fun y => ns.rieszPressure (B_in q) y + ns.rieszPressure (B_out q) y :=
        hpB_q.trans hspl_q
      have hdom_in : IntegrableOn (fun y : Space3 =>
          (3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3) +
          (2 / 5 : ℝ) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ ((10 : ℝ) / 3))) (Metric.ball (0 : Space3) R) := by
        have h1 : Integrable (fun y : Space3 => |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)) volume := by
          have hm := hBin_q.2.1
          have hp_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
          have hp_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
          have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
          refine ⟨(Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 3)).comp_aestronglyMeasurable hm.aestronglyMeasurable.norm, ?_⟩
          rw [HasFiniteIntegral]
          have hlt := hm.eLpNorm_lt_top
          rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_neT hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm, htoReal] at hlt
          have hfin : ∫⁻ y : Space3, ‖ns.rieszPressure (B_in q) y‖ₑ ^ ((5 : ℝ) / 3) < ⊤ := by
            by_contra htop; rw [not_lt, top_le_iff] at htop
            rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
          have heq : (fun y : Space3 => ‖|ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)‖ₑ) =
              fun y => ‖ns.rieszPressure (B_in q) y‖ₑ ^ ((5 : ℝ) / 3) := by
            ext y; rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
              ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 3), ← Real.enorm_eq_ofReal_abs]
          rwa [heq]
        exact (h1.integrableOn.const_mul _).add
          (((integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top).add (IntegrableOn.mono_set hz10_q hsubR)).const_mul _)
      have hdom_out : IntegrableOn (fun y : Space3 =>
          C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ 2)) (Metric.ball (0 : Space3) R) :=
        ((integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top).add
          ((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn).const_mul _
      have hdom_tot : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) R)
          (fun y => Mg * (((3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3) +
              (2 / 5 : ℝ) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ ((10 : ℝ) / 3))) +
            C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ 2))) y) volume :=
        (integrable_indicator_iff measurableSet_ball).mpr ((hdom_in.add hdom_out).const_mul Mg)
      have hae_pt : ∀ᵐ y : Space3,
          |pB q y * inner ℝ (z_rep q y) (gradScalar χ y)| ≤
          Set.indicator (Metric.ball (0 : Space3) R)
            (fun y => Mg * (((3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3) +
                (2 / 5 : ℝ) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ ((10 : ℝ) / 3))) +
              C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ 2))) y := by
        have hfar_ae : ∀ᵐ y : Space3, y ∈ Metric.ball (0 : Space3) R →
            |ns.rieszPressure (B_out q) y| ≤ C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) :=
          (ae_restrict_iff' measurableSet_ball).mp hBout_q.2
        filter_upwards [hp_eq_split, hfar_ae] with y hy_p hy_far
        by_cases hy : y ∈ Metric.ball (0 : Space3) R
        · simp only [Set.indicator, hy, ↓reduceIte]
          rw [hy_p, abs_mul]
          have h1 : |inner ℝ (z_rep q y) (gradScalar χ y)| ≤ ‖z_rep q y‖ * Mg :=
            le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hMg_bd y) (norm_nonneg _))
          have h2 : |ns.rieszPressure (B_in q) y + ns.rieszPressure (B_out q) y| ≤
              |ns.rieszPressure (B_in q) y| + |ns.rieszPressure (B_out q) y| := abs_add_le _ _
          have hr2a_pos : 0 < r ^ (2 * a) := Real.rpow_pos_of_pos hr _
          -- Young on `|p_in| * ‖z‖ = r^{2a} * ((|p_in| / r^{2a}) * ‖z‖)`.
          have hin_le : |ns.rieszPressure (B_in q) y| * ‖z_rep q y‖ ≤
              (3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3) +
              (2 / 5 : ℝ) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) := by
            have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 3 / 5)
              (by norm_num : (0 : ℝ) ≤ 2 / 5)
              (Real.rpow_nonneg (div_nonneg (abs_nonneg (ns.rieszPressure (B_in q) y)) hr2a_pos.le) ((5 : ℝ) / 3))
              (Real.rpow_nonneg (norm_nonneg (z_rep q y)) ((5 : ℝ) / 2)) (by norm_num)
            rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hr2a_pos.le),
              ← Real.rpow_mul (norm_nonneg _),
              show ((5 : ℝ) / 3) * (3 / 5) = 1 by norm_num, Real.rpow_one,
              show ((5 : ℝ) / 2) * (2 / 5) = 1 by norm_num, Real.rpow_one] at hgm
            have hpow_div : r ^ (2 * a) * ((|ns.rieszPressure (B_in q) y| / r ^ (2 * a)) ^ ((5 : ℝ) / 3)) =
                (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3) := by
              rw [Real.div_rpow (abs_nonneg _) hr2a_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hr2a_pos.le, mul_comm (|_| ^ _), ← mul_assoc]
              congr 1
              conv_lhs => arg 1; rw [← Real.rpow_one (r ^ (2 * a))]
              rw [← Real.rpow_add hr2a_pos]; congr 1; norm_num
            have hz52 : ‖z_rep q y‖ ^ ((5 : ℝ) / 2) ≤ 1 + ‖z_rep q y‖ ^ ((10 : ℝ) / 3) :=
              rpow_le_one_add_rpow (norm_nonneg _) (by norm_num) (by norm_num)
            have hmul := mul_le_mul_of_nonneg_left hgm hr2a_pos.le
            have hlhs : r ^ (2 * a) * (|ns.rieszPressure (B_in q) y| / r ^ (2 * a) * ‖z_rep q y‖) =
                |ns.rieszPressure (B_in q) y| * ‖z_rep q y‖ := by field_simp [hr2a_pos.ne']
            rw [hlhs, mul_add] at hmul
            have ht1 : r ^ (2 * a) * ((3 / 5 : ℝ) * (|ns.rieszPressure (B_in q) y| / r ^ (2 * a)) ^ ((5 : ℝ) / 3)) =
                (3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3) := by
              rw [← mul_assoc, mul_comm (r ^ (2 * a)), mul_assoc, hpow_div]; ring
            have ht2 : r ^ (2 * a) * ((2 / 5 : ℝ) * ‖z_rep q y‖ ^ ((5 : ℝ) / 2)) ≤
                (2 / 5 : ℝ) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) := by
              have := mul_le_mul_of_nonneg_left hz52 (by positivity : 0 ≤ (2 / 5 : ℝ) * r ^ (2 * a))
              linarith
            linarith
          have hout_le : |ns.rieszPressure (B_out q) y| * ‖z_rep q y‖ ≤
              C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ 2) := by
            have hz12 : ‖z_rep q y‖ ≤ 1 + ‖z_rep q y‖ ^ 2 := by nlinarith [sq_nonneg (‖z_rep q y‖ - 1)]
            have hnn_far : 0 ≤ C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) :=
              mul_nonneg (mul_nonneg (mul_nonneg hC_far_pos.le (sq_nonneg M)) (Real.rpow_nonneg hR_pos.le _)) (Real.rpow_nonneg hr.le _)
            exact mul_le_mul (hy_far hy) hz12 (norm_nonneg _) hnn_far
          calc |ns.rieszPressure (B_in q) y + ns.rieszPressure (B_out q) y| * |inner ℝ (z_rep q y) (gradScalar χ y)|
              ≤ (|ns.rieszPressure (B_in q) y| + |ns.rieszPressure (B_out q) y|) * (‖z_rep q y‖ * Mg) :=
                mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
            _ = Mg * (|ns.rieszPressure (B_in q) y| * ‖z_rep q y‖ + |ns.rieszPressure (B_out q) y| * ‖z_rep q y‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hin_le hout_le) hMg_nn
        · simp only [Set.indicator, hy, ↓reduceIte]
          have hnot : y ∉ tsupport (gradScalar χ) := fun h => hy (hgrad_supp h)
          rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right, mul_zero, abs_zero]
      have hpB_y_int : Integrable (fun y : Space3 => pB q y * inner ℝ (z_rep q y) (gradScalar χ y)) volume := by
        have hm_pB : AEStronglyMeasurable (pB q) volume :=
          (hBin_q.2.1.aestronglyMeasurable.add (ns.rieszPressure_L2 _ hBout_q.1).1.aestronglyMeasurable).congr hp_eq_split.symm
        refine hdom_tot.mono' (hm_pB.mul (hz_s.aestronglyMeasurable.inner hgrad_cont.aestronglyMeasurable)) ?_
        filter_upwards [hae_pt] with y hy; rw [Real.norm_eq_abs]; exact hy
      have hconst1 : ∫ _ in Metric.ball (0 : Space3) R, (1 : ℝ) = volR := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
      have hpow_can : (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * (r ^ (2 * a)) ^ ((5 : ℝ) / 3) = r ^ (2 * a) := by
        rw [← Real.rpow_add (Real.rpow_pos_of_pos hr _)]; norm_num
      have hBin_int_le : ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3) ≤
          ns.C_CZ53 * (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3) := by
        have h1 : Integrable (fun y : Space3 => |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)) volume := by
          have hm := hBin_q.2.1
          have hp_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
          have hp_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
          have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
          refine ⟨(Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 3)).comp_aestronglyMeasurable hm.aestronglyMeasurable.norm, ?_⟩
          rw [HasFiniteIntegral]
          have hlt := hm.eLpNorm_lt_top
          rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_neT hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm, htoReal] at hlt
          have hfin : ∫⁻ y : Space3, ‖ns.rieszPressure (B_in q) y‖ₑ ^ ((5 : ℝ) / 3) < ⊤ := by
            by_contra htop; rw [not_lt, top_le_iff] at htop
            rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
          have heq : (fun y : Space3 => ‖|ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)‖ₑ) =
              fun y => ‖ns.rieszPressure (B_in q) y‖ₑ ^ ((5 : ℝ) / 3) := by
            ext y; rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
              ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 3), ← Real.enorm_eq_ofReal_abs]
          rwa [heq]
        exact le_trans (setIntegral_le_integral h1 (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hBin_q.2.2
      have hz10_mono : ∫ y in Metric.ball (0 : Space3) R, ‖z_rep q y‖ ^ ((10 : ℝ) / 3) ≤
          ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3) :=
        setIntegral_mono_set hz10_q (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall hsubR)
      have hz2_bd := hz_ball q (Set.Ioo_subset_Icc_self hq) R (by linarith)
      calc |∫ y : Space3, pB q y * inner ℝ (z_rep q y) (gradScalar χ y)|
          ≤ ∫ y : Space3, |pB q y * inner ℝ (z_rep q y) (gradScalar χ y)| := abs_integral_le_integral_abs
        _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R)
              (fun y => Mg * (((3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3) +
                  (2 / 5 : ℝ) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ ((10 : ℝ) / 3))) +
                C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * (1 + ‖z_rep q y‖ ^ 2))) y :=
            integral_mono_ae hpB_y_int.abs hdom_tot hae_pt
        _ = Mg * (((3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) *
                (∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)) +
              (2 / 5 : ℝ) * r ^ (2 * a) * (volR + ∫ y in Metric.ball (0 : Space3) R, ‖z_rep q y‖ ^ ((10 : ℝ) / 3))) +
            C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * (volR + ∫ y in Metric.ball (0 : Space3) R, ‖z_rep q y‖ ^ 2)) := by
            rw [integral_indicator measurableSet_ball, integral_const_mul, integral_add hdom_in hdom_out]
            have h1_i : IntegrableOn (fun y : Space3 => |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)) (Metric.ball (0 : Space3) R) := by
              have hm := hBin_q.2.1
              have hp_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
              have hp_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
              have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
              have hglob : Integrable (fun y : Space3 => |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)) volume := by
                refine ⟨(Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 3)).comp_aestronglyMeasurable hm.aestronglyMeasurable.norm, ?_⟩
                rw [HasFiniteIntegral]
                have hlt := hm.eLpNorm_lt_top
                rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_neT hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm, htoReal] at hlt
                have hfin : ∫⁻ y : Space3, ‖ns.rieszPressure (B_in q) y‖ₑ ^ ((5 : ℝ) / 3) < ⊤ := by
                  by_contra htop; rw [not_lt, top_le_iff] at htop
                  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
                have heq : (fun y : Space3 => ‖|ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)‖ₑ) =
                    fun y => ‖ns.rieszPressure (B_in q) y‖ₑ ^ ((5 : ℝ) / 3) := by
                  ext y; rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
                    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 3), ← Real.enorm_eq_ofReal_abs]
                rwa [heq]
              exact hglob.integrableOn
            have h2_i : IntegrableOn (fun y : Space3 => ‖z_rep q y‖ ^ 2) (Metric.ball (0 : Space3) R) :=
              ((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn
            have h1_plus_z10 : IntegrableOn (fun y : Space3 => (1 : ℝ) + ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) R) :=
              (integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top).add (IntegrableOn.mono_set hz10_q hsubR)
            rw [integral_add (h1_i.const_mul _) (h1_plus_z10.const_mul _),
              integral_const_mul, integral_const_mul, integral_add (integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top) (IntegrableOn.mono_set hz10_q hsubR),
              integral_const_mul, integral_add (integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top) h2_i, hconst1]
        _ ≤ Mg * r ^ (2 * a) *
              ((((3 : ℝ) / 5) * ns.C_CZ53 + (2 : ℝ) / 5) * (∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) +
                ((2 : ℝ) / 5) * volR + C_far * M ^ 2 * R ^ (2 * d - 3) * (volR + M ^ 2 * R ^ (2 * d))) := by
            have hterm1 : (3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) *
                (∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in q) y| ^ ((5 : ℝ) / 3)) ≤
                (3 / 5 : ℝ) * ns.C_CZ53 * r ^ (2 * a) * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3) := by
              calc _ ≤ (3 / 5 : ℝ) * (r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) *
                      (ns.C_CZ53 * (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) :=
                    mul_le_mul_of_nonneg_left hBin_int_le (mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _))
                _ = (3 / 5 : ℝ) * ns.C_CZ53 * ((r ^ (2 * a)) ^ (-(2 / 3 : ℝ)) * (r ^ (2 * a)) ^ ((5 : ℝ) / 3)) *
                      ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3) := by ring
                _ = (3 / 5 : ℝ) * ns.C_CZ53 * r ^ (2 * a) * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3) := by
                    rw [hpow_can]
            have hterm2 : (2 / 5 : ℝ) * r ^ (2 * a) * (volR + ∫ y in Metric.ball (0 : Space3) R, ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) ≤
                (2 / 5 : ℝ) * r ^ (2 * a) * (volR + ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hz10_mono volR) (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _))
            have hterm3 : C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * (volR + ∫ y in Metric.ball (0 : Space3) R, ‖z_rep q y‖ ^ 2) ≤
                C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) * (volR + M ^ 2 * R ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hz2_bd volR)
                (mul_nonneg (mul_nonneg (mul_nonneg hC_far_pos.le (sq_nonneg M)) (Real.rpow_nonneg hR_pos.le _)) (Real.rpow_nonneg hr.le _))
            have hsum_le := add_le_add (add_le_add hterm1 hterm2) hterm3
            have hmul := mul_le_mul_of_nonneg_left hsum_le hMg_nn
            exact le_trans hmul (le_of_eq (by ring))
    have hconst_le : ∀ K0 : ℝ, 0 ≤ K0 → ∫ _ in Set.Ioo σ s_end, K0 ≤ K0 := fun K0 hK0 => by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs_end.1), smul_eq_mul]
      nlinarith
    calc |∫ q in Set.Ioo σ s_end, ∫ y : Space3, pB q y * inner ℝ (z_rep q y) (gradScalar χ y)|
        ≤ ∫ q in Set.Ioo σ s_end, |∫ y : Space3, pB q y * inner ℝ (z_rep q y) (gradScalar χ y)| := abs_integral_le_integral_abs
      _ ≤ ∫ q in Set.Ioo σ s_end, Mg * r ^ (2 * a) *
            ((((3 : ℝ) / 5) * ns.C_CZ53 + (2 : ℝ) / 5) * (∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) +
              ((2 : ℝ) / 5) * volR + C_far * M ^ 2 * R ^ (2 * d - 3) * (volR + M ^ 2 * R ^ (2 * d))) :=
          integral_mono_ae hpB_int.abs hdom_pB_t hslice_pB
      _ = Mg * r ^ (2 * a) *
            ((((3 : ℝ) / 5) * ns.C_CZ53 + (2 : ℝ) / 5) *
                (∫ q in Set.Ioo σ s_end, ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) +
              (∫ _ in Set.Ioo σ s_end, ((2 : ℝ) / 5) * volR) +
              (∫ _ in Set.Ioo σ s_end, C_far * M ^ 2 * R ^ (2 * d - 3) * (volR + M ^ 2 * R ^ (2 * d)))) := by
          have h12_t : IntegrableOn (fun q => (((3 : ℝ) / 5) * ns.C_CZ53 + (2 : ℝ) / 5) *
              (∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep q y‖ ^ ((10 : ℝ) / 3)) + ((2 : ℝ) / 5) * volR) (Set.Ioo σ s_end) :=
            (hZ10_int_t.const_mul _).add (integrableOn_const_lt_top _ measure_Ioo_lt_top)
          rw [integral_const_mul,
            integral_add h12_t (integrableOn_const_lt_top _ measure_Ioo_lt_top),
            integral_add (hZ10_int_t.const_mul _) (integrableOn_const_lt_top _ measure_Ioo_lt_top),
            integral_const_mul]
      _ ≤ Mg * r ^ (2 * a) *
            ((((3 : ℝ) / 5) * ns.C_CZ53 + (2 : ℝ) / 5) * C_nl +
              ((2 : ℝ) / 5) * volR + C_far * M ^ 2 * R ^ (2 * d - 3) * (volR + M ^ 2 * R ^ (2 * d))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hMg_nn (Real.rpow_nonneg hr.le _))
          have h1 := mul_le_mul_of_nonneg_left hZ10_bd_t (add_nonneg (mul_nonneg (by norm_num) ns.C_CZ53_pos.le) (by norm_num) : 0 ≤ (3 : ℝ) / 5 * ns.C_CZ53 + 2 / 5)
          have h2 := hconst_le (((2 : ℝ) / 5) * volR) (mul_nonneg (by norm_num) hvolR_nn)
          have h3 := hconst_le (C_far * M ^ 2 * R ^ (2 * d - 3) * (volR + M ^ 2 * R ^ (2 * d)))
            (mul_nonneg (mul_nonneg (mul_nonneg hC_far_pos.le (sq_nonneg M)) (Real.rpow_nonneg hR_pos.le _))
              (add_nonneg hvolR_nn (mul_nonneg (sq_nonneg M) (Real.rpow_nonneg hR_pos.le _))))
          linarith
      _ = (C_pB_in + C_pB_out) * r ^ (2 * a) := by dsimp [C_pB_in, C_pB_out]; ring
      _ ≤ C_nl_err * r ^ (2 * a) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_nl_err]; linarith [le_max_right C_trilin (C_pB_in + C_pB_out)]) (Real.rpow_nonneg hr.le _)

set_option maxHeartbeats 1000000 in
/-- Uniform equicontinuity bound for ANY smooth compact test `η : Space3 → Space3` (not necessarily
solenoidal) along rescaled solutions on `[σ, S] ⊆ [0, 1]`. -/
lemma rescaled_test_equicontinuity_bound
    (ns : GeneralMollifiedNSInputs) (ker : MollifierKernel)
    {a : ℝ} (ha1 : (23 / 100 : ℝ) < a) (ha2 : a < (1 : ℝ) / 4)
    {M C_G : ℝ} (hM : 0 < M) (hC_G : 0 < C_G)
    (η : Space3 → Space3) (hη : IsSmoothCompactVec η) :
    ∃ C_eq : ℝ, 0 < C_eq ∧
      ∀ {σ S r h_sc : ℝ} {zH : ℝ → EnergySpace} {z_rep : ℝ → Space3 → Space3}
        {gradZ : ℝ → Space3 → Fin 3 → Space3}
        {G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {p_sc : ℝ → Space3 → ℝ},
        0 ≤ σ → σ < S → S ≤ 1 → 0 < r → r ≤ 1 → 0 < h_sc → h_sc ≤ 1 →
        ContinuousOn zH (Set.Icc σ S) →
        MemLp (fun tx : ℝ × Space3 => z_rep tx.1 tx.2) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) →
        (∀ s ∈ Set.Icc σ S, z_rep s =ᵐ[volume] (zH s).1) →
        (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) →
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
          ∀ i : Fin 3, ∀ φ : Space3 → Space3, IsSmoothCompactVec φ →
            ∫ y : Space3, inner ℝ (gradZ s y i) (φ y) =
              -(∫ y : Space3, inner ℝ (z_rep s y) (partialDerivVec i φ y))) →
        (∀ s ∈ Set.Icc σ S, ∀ ρ : ℝ, 1 ≤ ρ →
          ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) →
        (∀ ρ : ℝ, 1 ≤ ρ →
          ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq gradZ s y ≤
            M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) →
        (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_sc tx.1 tx.2 i k) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) →
        (∫ s in Set.Ioo σ S, ∫ y : Space3, tensorNormSq (G_sc s y) ≤ C_G * (M ^ 2 + 1)) →
        MemLp (fun tx : ℝ × Space3 => p_sc tx.1 tx.2) 2
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) →
        (let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
          r ^ (2 * a) * outerProd (z_rep s y) (mollify ker h_sc (z_rep s) y) i k
         ∀ ψ : ℝ × Space3 → Space3, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
          ∫ s in Set.Ioo σ S, ∫ y : Space3,
            (-inner ℝ (z_rep s y) (timeDerivVec ψ s y + laplacianVec (fun z => ψ (s, z)) y)
              - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => ψ (s, z) i) y
              - p_sc s y * divVec (fun z => ψ (s, z)) y) = 0) →
        (let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
          r ^ (2 * a) * outerProd (z_rep s y) (mollify ker h_sc (z_rep s) y) i k
         ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
          p_sc s =ᵐ[volume] fun y => ns.rieszPressure (B_sc s) y + ns.rieszPressure (G_sc s) y) →
        ∀ s1 ∈ Set.Icc σ S, ∀ s2 ∈ Set.Icc σ S,
          |(∫ y : Space3, inner ℝ (z_rep s2 y) (η y)) - (∫ y : Space3, inner ℝ (z_rep s1 y) (η y))| ≤
            C_eq * (|s2 - s1| + |s2 - s1| ^ ((1 : ℝ) / 2) + |s2 - s1| ^ ((2 : ℝ) / 5)) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  rcases hη.2.isCompact.isBounded.subset_closedBall (0 : Space3) with ⟨R0, hR0⟩
  let R : ℝ := max R0 2 + 1
  have hR_ge2 : 2 ≤ R := by dsimp [R]; linarith [le_max_right R0 2]
  have hR_pos : 0 < R := by linarith
  have hη_supp_R : tsupport η ⊆ Metric.ball (0 : Space3) R :=
    Set.Subset.trans hR0 (Metric.closedBall_subset_ball (by dsimp [R]; linarith [le_max_left R0 2]))
  -- Continuity and compact support bounds for `Δη`, `∂_k η_i`, `div η`.
  have hΔ_cont : Continuous (laplacianVec η) := by
    have hcomp : ∀ i : Fin 3, Continuous (fun x => laplacianVec η x i) := fun i => by
      change Continuous (fun x => ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x)
      refine continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => ?_
      have h1 : ContDiff ℝ ∞ (fun y => partialDerivScalar k (fun z => η z i) y) :=
        (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1).fderiv_right (by simp))
      exact (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp (h1.continuous_fderiv (by simp))
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi hcomp)
  have hΔ_supp : HasCompactSupport (laplacianVec η) := by
    refine HasCompactSupport.of_support_subset_isCompact hη.2.isCompact ?_
    intro x hx; by_contra hnot
    have h0 : laplacianVec η x = 0 := by
      ext i; unfold laplacianVec laplacianScalar
      change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hev2 : partialDerivScalar k (fun y => η y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        have hevy : (fun z => η z i) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        unfold partialDerivScalar; rw [hevy.fderiv_eq]; simp
      change fderiv ℝ (partialDerivScalar k (fun y => η y i)) x (basis3 k) = 0
      rw [hev2.fderiv_eq]; simp
    exact hx h0
  have hgrad_cont : ∀ i k : Fin 3, Continuous (fun x => partialDerivScalar k (fun y => η y i) x) := fun i k =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1).continuous_fderiv (by simp))
  have hgrad_supp : ∀ i k : Fin 3, HasCompactSupport (fun x => partialDerivScalar k (fun y => η y i) x) := fun i k => by
    refine HasCompactSupport.of_support_subset_isCompact hη.2.isCompact ?_
    intro x hx; by_contra hnot
    have hev : (fun y => η y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    apply hx; change fderiv ℝ (fun y => η y i) x (basis3 k) = 0; rw [hev.fderiv_eq]; simp
  have hdiv_cont : Continuous (divVec η) := continuous_finsetSum _ fun i _ => hgrad_cont i i
  have hdiv_supp : HasCompactSupport (divVec η) := by
    refine HasCompactSupport.of_support_subset_isCompact hη.2.isCompact ?_
    intro x hx; by_contra hnot
    have h0 : divVec η x = 0 := by
      unfold divVec; refine Finset.sum_eq_zero fun i _ => ?_
      have hev : (fun y => η y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      change fderiv ℝ (fun y => η y i) x (basis3 i) = 0; rw [hev.fderiv_eq]; simp
    exact hx h0
  have hΔ_tsupp_R : tsupport (laplacianVec η) ⊆ Metric.ball (0 : Space3) R := by
    refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport η)) hη_supp_R
    intro x hx; by_contra hnot
    have h0 : laplacianVec η x = 0 := by
      ext i; unfold laplacianVec laplacianScalar
      change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => η y i)) x = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hev2 : partialDerivScalar k (fun y => η y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        have hevy : (fun z => η z i) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        unfold partialDerivScalar; rw [hevy.fderiv_eq]; simp
      change fderiv ℝ (partialDerivScalar k (fun y => η y i)) x (basis3 k) = 0
      rw [hev2.fderiv_eq]; simp
    exact hx h0
  have hgrad_tsupp_R : ∀ i k : Fin 3, tsupport (fun x => partialDerivScalar k (fun y => η y i) x) ⊆ Metric.ball (0 : Space3) R := fun i k => by
    refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport η)) hη_supp_R
    intro x hx; by_contra hnot
    have hev : (fun y => η y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    apply hx; change fderiv ℝ (fun y => η y i) x (basis3 k) = 0; rw [hev.fderiv_eq]; simp
  have hdiv_tsupp_R : tsupport (divVec η) ⊆ Metric.ball (0 : Space3) R := by
    refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport η)) hη_supp_R
    intro x hx; by_contra hnot
    have h0 : divVec η x = 0 := by
      unfold divVec; refine Finset.sum_eq_zero fun i _ => ?_
      have hev : (fun y => η y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      change fderiv ℝ (fun y => η y i) x (basis3 i) = 0; rw [hev.fderiv_eq]; simp
    exact hx h0
  rcases hΔ_supp.isCompact.exists_bound_of_continuousOn hΔ_cont.continuousOn with ⟨MΔ0, hMΔ0⟩
  rcases hdiv_supp.isCompact.exists_bound_of_continuousOn hdiv_cont.continuousOn with ⟨Mdiv0, hMdiv0⟩
  have hgrad_bd : ∀ i k : Fin 3, ∃ M0 : ℝ, ∀ x : Space3, |partialDerivScalar k (fun y => η y i) x| ≤ M0 := fun i k => by
    rcases (hgrad_supp i k).isCompact.exists_bound_of_continuousOn (hgrad_cont i k).continuousOn with ⟨M0, hM0⟩
    refine ⟨max M0 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (fun y => partialDerivScalar k (fun z => η z i) y)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM0 x hx) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  choose Mgrad hMgrad using hgrad_bd
  let MΔ : ℝ := max MΔ0 0
  let Mdiv : ℝ := max Mdiv0 0
  let Mgrad_sum : ℝ := ∑ i : Fin 3, ∑ k : Fin 3, max (Mgrad i k) 0
  let volR : ℝ := (volume (Metric.ball (0 : Space3) R)).toReal
  have hvolR_nn : 0 ≤ volR := ENNReal.toReal_nonneg
  have hMΔ_bd : ∀ x : Space3, ‖laplacianVec η x‖ ≤ MΔ := fun x => by
    by_cases hx : x ∈ tsupport (laplacianVec η)
    · exact le_trans (hMΔ0 x hx) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  have hMdiv_bd : ∀ x : Space3, |divVec η x| ≤ Mdiv := fun x => by
    by_cases hx : x ∈ tsupport (divVec η)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMdiv0 x hx) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  rcases rescaled_L10_3_and_B_pressure_bounds ns ker ha1 ha2 hR_ge2 hM with ⟨C_nl, C_far, hC_nl_pos, hC_far_pos, hbounds⟩
  let C_lin1 : ℝ := MΔ * (volR + M ^ 2 * R ^ (2 * d)) +
    Mgrad_sum * M ^ 2 * (R + 1) ^ (2 * d) +
    Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3))
  let C_L2_half : ℝ := (Mgrad_sum * Real.sqrt volR + Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2) *
    Real.sqrt (C_G * (M ^ 2 + 1))
  let C_53_twofifths : ℝ := Mdiv * volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * C_nl) ^ ((3 : ℝ) / 5)
  let C_eq : ℝ := max C_lin1 (max C_L2_half C_53_twofifths) + 1
  have hC_eq_pos : 0 < C_eq := by
    have h1 : 0 ≤ MΔ := le_max_right _ _
    have h2 : 0 ≤ Mgrad_sum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h3 : 0 ≤ Mdiv := le_max_right _ _
    have : 0 ≤ C_lin1 := add_nonneg (add_nonneg
      (mul_nonneg h1 (add_nonneg hvolR_nn (mul_nonneg (sq_nonneg M) (Real.rpow_nonneg hR_pos.le _))))
      (mul_nonneg (mul_nonneg h2 (sq_nonneg M)) (Real.rpow_nonneg (by linarith : 0 ≤ R + 1) _)))
      (mul_nonneg (mul_nonneg h3 hvolR_nn) (mul_nonneg (mul_nonneg hC_far_pos.le (sq_nonneg M)) (Real.rpow_nonneg hR_pos.le _)))
    dsimp [C_eq]; linarith [le_max_left C_lin1 (max C_L2_half C_53_twofifths)]
  refine ⟨C_eq, hC_eq_pos, ?_⟩
  intro σ S r h_sc zH z_rep gradZ G_sc p_sc hσ hσS hS1 hr hr1 hh_pos hh_le1 hzH_cont hz_mem hz_ae
    hgrad_mem hweak hz_ball hgrad_ball hG_mem hG_bd hp_mem hdist hp_riesz
  dsimp only at hdist hp_riesz
  have hz_sl : ∀ s ∈ Set.Icc σ S, MemLp (z_rep s) 2 volume := fun s hs =>
    MemLp.ae_eq (hz_ae s hs).symm (Lp.memLp (zH s).1)
  have ⟨⟨hGN_int, hGN_bd⟩, _, hBin_53, hBout_far, hsplit⟩ :=
    hbounds hσ hσS hS1 hr hr1 hh_pos hh_le1 hz_mem hz_sl hgrad_mem hweak hz_ball hgrad_ball
  let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
    r ^ (2 * a) * outerProd (z_rep s y) (mollify ker h_sc (z_rep s) y) i k
  let B_in : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
    if y ∈ Metric.ball (0 : Space3) (2 * R) then B_sc s y i k else 0
  let B_out : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
    if y ∈ Metric.ball (0 : Space3) (2 * R) then 0 else B_sc s y i k
  let f_fn : ℝ → ℝ := fun s => ∫ y : Space3, inner ℝ (z_rep s y) (η y)
  let h_fn : ℝ → ℝ := fun s => ∫ y : Space3,
    (inner ℝ (z_rep s y) (laplacianVec η y) +
      (∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η z i) y) +
      p_sc s y * divVec η y)
  have hη_mem : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
  have hf_cont : ContinuousOn f_fn (Set.Icc σ S) := by
    have heq : Set.EqOn f_fn (fun s => inner ℝ (zH s).1 (hη_mem.toLp η)) (Set.Icc σ S) := fun s hs => by
      dsimp [f_fn]; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hz_ae s hs, hη_mem.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2]
    exact ((continuous_subtype_val.continuousOn.comp hzH_cont (Set.mapsTo_univ _ _)).inner continuousOn_const).congr heq
  -- Weak time-derivative equation `∫ (-f_fn s * deriv χ s - h_fn s * χ s) = 0` from `hdist`.
  have hweak_fn : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo σ S →
      ∫ s in Set.Ioo σ S, (-f_fn s * deriv χ s - h_fn s * χ s) = 0 := by
    intro χ hχ1 hχ2 hχ3
    let ψ : ℝ × Space3 → Space3 := fun tx => χ tx.1 • η tx.2
    have hψ_sm : ContDiff ℝ ∞ ψ := (hχ1.comp contDiff_fst).smul (hη.1.comp contDiff_snd)
    have hψ_supp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (hχ2.isCompact.prod hη.2.isCompact) fun tx htx =>
        ⟨subset_tsupport χ fun h0 => htx (by simp [ψ, h0]), subset_tsupport η fun h0 => htx (by simp [ψ, h0])⟩
    have hψ_sub : tsupport ψ ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) := by
      refine Set.Subset.trans (closure_minimal ?_ ((isClosed_tsupport χ).prod isClosed_univ))
        (Set.prod_mono hχ3 le_rfl)
      intro tx htx; exact ⟨subset_tsupport χ fun h0 => htx (by simp [ψ, h0]), trivial⟩
    have htd : ∀ s y, timeDerivVec ψ s y = deriv χ s • η y := fun s y => by
      unfold timeDerivVec; exact ((hχ1.differentiable (by simp) s).hasDerivAt.smul_const (η y)).deriv
    have hlap : ∀ s y, laplacianVec (fun z => ψ (s, z)) y = χ s • laplacianVec η y := fun s y => by
      ext i; unfold laplacianVec laplacianScalar
      change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun z => χ s * η z i)) y =
        χ s * ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun z => η z i)) y
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : partialDerivScalar k (fun z => χ s * η z i) = fun z => χ s * partialDerivScalar k (fun u => η u i) z := by
        ext z; unfold partialDerivScalar
        have hd : HasFDerivAt (fun u : Space3 => η u i) (fderiv ℝ (fun u : Space3 => η u i) z) z :=
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1).differentiable (by simp) z).hasFDerivAt
        rw [(hd.const_mul (χ s)).fderiv]; simp
      rw [h1]; unfold partialDerivScalar
      have hcd2 : ContDiff ℝ ∞ (fun u : Space3 => partialDerivScalar k (fun v => η v i) u) :=
        (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1).fderiv_right (by simp))
      have hd2 : HasFDerivAt (fun u : Space3 => partialDerivScalar k (fun v => η v i) u)
          (fderiv ℝ (fun u : Space3 => partialDerivScalar k (fun v => η v i) u) y) y :=
        (hcd2.differentiable (by simp) y).hasFDerivAt
      dsimp only [partialDerivScalar] at hd2 ⊢
      rw [(hd2.const_mul (χ s)).fderiv]; simp
    have hpd : ∀ s y i k, partialDerivScalar k (fun z => ψ (s, z) i) y = χ s * partialDerivScalar k (fun z => η z i) y := by
      intro s y i k; unfold partialDerivScalar
      have hd : HasFDerivAt (fun z : Space3 => η z i) (fderiv ℝ (fun z : Space3 => η z i) y) y :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1).differentiable (by simp) y).hasFDerivAt
      have hfn : (fun z : Space3 => ψ (s, z) i) = fun z => χ s * η z i := funext fun z => by simp [ψ]
      rw [hfn, (hd.const_mul (χ s)).fderiv]; simp
    have hdiv : ∀ s y, divVec (fun z => ψ (s, z)) y = χ s * divVec η y := fun s y => by
      unfold divVec; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hpd s y i i
    have hG_sl : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i k : Fin 3, MemLp (fun y : Space3 => G_sc s y i k) 2 volume := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
      have hsq := (memLp_two_iff_integrable_sq (hG_mem i k).aestronglyMeasurable).mp (hG_mem i k)
      filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
        ae_slice_aestronglyMeasurable (f := fun s y => G_sc s y i k) (hG_mem i k).aestronglyMeasurable] with s hs_int hs_m
      exact (memLp_two_iff_integrable_sq hs_m).mpr hs_int
    have hp_sl : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), MemLp (p_sc s) 2 volume := by
      have hsq := (memLp_two_iff_integrable_sq hp_mem.aestronglyMeasurable).mp hp_mem
      filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
        ae_slice_aestronglyMeasurable hp_mem.aestronglyMeasurable] with s hs_int hs_m
      exact (memLp_two_iff_integrable_sq hs_m).mpr hs_int
    have hraw := hdist ψ hψ_sm hψ_supp hψ_sub
    rw [← hraw]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_sl, hp_sl] with s hs hGs hps
    have hz_s := hz_sl s (Set.Ioo_subset_Icc_self hs)
    have hm_s := (integral_mollify_sq_le ker hh_pos hz_s).1
    have hpt_eq : ∀ y : Space3,
        (-inner ℝ (z_rep s y) (timeDerivVec ψ s y + laplacianVec (fun z => ψ (s, z)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => ψ (s, z) i) y
          - p_sc s y * divVec (fun z => ψ (s, z)) y) =
        (-deriv χ s) * inner ℝ (z_rep s y) (η y) -
        χ s * (inner ℝ (z_rep s y) (laplacianVec η y) +
          (∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η z i) y) +
          p_sc s y * divVec η y) := fun y => by
      rw [htd, hlap, inner_add_right, real_inner_smul_right, real_inner_smul_right, hdiv]
      simp_rw [hpd]; simp only [Fin.sum_univ_three]; ring
    have hi1 : Integrable (fun y : Space3 => inner ℝ (z_rep s y) (η y)) volume := memLp_integrable_inner hz_s hη_mem
    have hi2a : Integrable (fun y : Space3 => inner ℝ (z_rep s y) (laplacianVec η y)) volume :=
      memLp_integrable_inner hz_s (hΔ_cont.memLp_of_hasCompactSupport hΔ_supp)
    have hi2b : Integrable (fun y : Space3 => ∑ i : Fin 3, ∑ k : Fin 3,
        (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η z i) y) volume := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      have hzi : MemLp (fun y : Space3 => z_rep s y i) 2 volume :=
        hz_s.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_s.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => PiLp.norm_apply_le _ i)
      have hmk : MemLp (fun y : Space3 => mollify ker h_sc (z_rep s) y k) 2 volume :=
        hm_s.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hm_s.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => PiLp.norm_apply_le _ k)
      have hB_i : Integrable (fun y : Space3 => B_sc s y i k * partialDerivScalar k (fun z => η z i) y) volume := by
        have hprod := (hzi.integrable_mul hmk).const_mul (r ^ (2 * a))
        refine (hprod.abs.const_mul (max (Mgrad i k) 0)).mono'
          (hprod.aestronglyMeasurable.mul (hgrad_cont i k).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
        change |B_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
          max (Mgrad i k) 0 * |r ^ (2 * a) * (z_rep s y i * mollify ker h_sc (z_rep s) y k)|
        dsimp [B_sc, outerProd]; rw [abs_mul, mul_comm (max _ _)]
        exact mul_le_mul_of_nonneg_left (le_trans (hMgrad i k y) (le_max_left _ _)) (abs_nonneg _)
      have hG_i : Integrable (fun y : Space3 => G_sc s y i k * partialDerivScalar k (fun z => η z i) y) volume :=
        (hGs i k).integrable_mul (((hgrad_cont i k).memLp_of_hasCompactSupport (hgrad_supp i k)) : MemLp _ 2 volume)
      exact (hB_i.add hG_i).congr (Filter.Eventually.of_forall fun y => by
        change B_sc s y i k * partialDerivScalar k (fun z => η z i) y +
          G_sc s y i k * partialDerivScalar k (fun z => η z i) y = _; ring)
    have hi2c : Integrable (fun y : Space3 => p_sc s y * divVec η y) volume :=
      hps.integrable_mul ((hdiv_cont.memLp_of_hasCompactSupport hdiv_supp) : MemLp _ 2 volume)
    have hi2 : Integrable (fun y : Space3 => inner ℝ (z_rep s y) (laplacianVec η y) +
        (∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η z i) y) +
        p_sc s y * divVec η y) volume := (hi2a.add hi2b).add hi2c
    have hcongr : (∫ y : Space3,
        (-inner ℝ (z_rep s y) (timeDerivVec ψ s y + laplacianVec (fun z => ψ (s, z)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => ψ (s, z) i) y
          - p_sc s y * divVec (fun z => ψ (s, z)) y)) =
        ∫ y : Space3, ((-deriv χ s) * inner ℝ (z_rep s y) (η y) -
          χ s * (inner ℝ (z_rep s y) (laplacianVec η y) +
            (∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η z i) y) +
            p_sc s y * divVec η y)) :=
      integral_congr_ae (Filter.Eventually.of_forall hpt_eq)
    rw [hcongr, integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
    dsimp [f_fn, h_fn]; ring
  -- Pointwise-in-`s` upper bound on `|h_fn s|` by a sum of `O(1)`, `L²_t`, and `L^{5/3}_t` terms!
  have hG_ts_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_sc tx.1 tx.2))
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq (hG_mem i k).aestronglyMeasurable).mp (hG_mem i k)
  let term_L2 : ℝ → ℝ := fun s =>
    (Mgrad_sum * Real.sqrt volR + Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2) *
      Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y))
  let term_53 : ℝ → ℝ := fun s =>
    Mdiv * volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5)
  have hG_sp_t : IntegrableOn (fun s => ∫ y : Space3, tensorNormSq (G_sc s y)) (Set.Ioo σ S) :=
    hG_ts_int.integral_prod_left
  have hZ10_sp_t : IntegrableOn (fun s => ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) (Set.Ioo σ S) :=
    hGN_int.integral_prod_left
  have hL2_sq_int : IntegrableOn (fun s => (term_L2 s) ^ 2) (Set.Ioo σ S) := by
    have hpt : (fun s => (term_L2 s) ^ 2) = fun s =>
        (Mgrad_sum * Real.sqrt volR + Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2) ^ 2 *
          ∫ y : Space3, tensorNormSq (G_sc s y) := funext fun s => by
      dsimp [term_L2]; rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => (show 0 ≤ tensorNormSq _ from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    rw [hpt]; exact hG_sp_t.const_mul _
  have h53_pow_int : IntegrableOn (fun s => (term_53 s) ^ ((5 : ℝ) / 3)) (Set.Ioo σ S) := by
    have hpt : (fun s => (term_53 s) ^ ((5 : ℝ) / 3)) = fun s =>
        (Mdiv * volR ^ ((2 : ℝ) / 5)) ^ ((5 : ℝ) / 3) * (ns.C_CZ53 *
          ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) := funext fun s => by
      have hnn1 : 0 ≤ Mdiv * volR ^ ((2 : ℝ) / 5) := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _)
      have hnn2 : 0 ≤ ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3) :=
        mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      dsimp [term_53]; rw [Real.mul_rpow hnn1 (Real.rpow_nonneg hnn2 _), ← Real.rpow_mul hnn2]
      norm_num
    rw [hpt]; exact (hZ10_sp_t.const_mul _).const_mul _
  have hdom_int : IntegrableOn (fun s => C_lin1 + term_L2 s + term_53 s) (Set.Ioo σ S) := by
    have htL2 : IntegrableOn term_L2 (Set.Ioo σ S) := by
      refine ((integrableOn_const_lt_top (1 : ℝ) measure_Ioo_lt_top).add hL2_sq_int).mono'
        (aestronglyMeasurable_const.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hG_sp_t.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun s => ?_)
      have hcoeff_nn : 0 ≤ Mgrad_sum * Real.sqrt volR + Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2 :=
        add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Real.sqrt_nonneg _))
          (mul_nonneg (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      have hnn : 0 ≤ term_L2 s := mul_nonneg hcoeff_nn (Real.sqrt_nonneg _)
      change ‖term_L2 s‖ ≤ 1 + (term_L2 s) ^ 2
      rw [Real.norm_of_nonneg hnn]; nlinarith [sq_nonneg (term_L2 s - 1)]
    have ht53 : IntegrableOn term_53 (Set.Ioo σ S) := by
      refine ((integrableOn_const_lt_top (1 : ℝ) measure_Ioo_lt_top).add h53_pow_int).mono'
        (aestronglyMeasurable_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)).comp_aestronglyMeasurable (hZ10_sp_t.aestronglyMeasurable.const_mul _)))
        (Filter.Eventually.of_forall fun s => ?_)
      have hnn : 0 ≤ term_53 s := mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _))
        (Real.rpow_nonneg (mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)
      rw [Real.norm_of_nonneg hnn]
      simpa using rpow_le_one_add_rpow hnn zero_le_one (by norm_num : (1 : ℝ) ≤ 5 / 3)
    exact ((integrableOn_const_lt_top C_lin1 measure_Ioo_lt_top).add htL2).add ht53
  -- Bound `|h_fn s| ≤ C_lin1 + term_L2 s + term_53 s` for a.e. `s ∈ (σ, S)`.
  have hh_ae_bd : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), |h_fn s| ≤ C_lin1 + term_L2 s + term_53 s := by
    have hG_sl : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i k : Fin 3, MemLp (fun y : Space3 => G_sc s y i k) 2 volume := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
      have hsq := (memLp_two_iff_integrable_sq (hG_mem i k).aestronglyMeasurable).mp (hG_mem i k)
      filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
        ae_slice_aestronglyMeasurable (f := fun s y => G_sc s y i k) (hG_mem i k).aestronglyMeasurable] with s hs_int hs_m
      exact (memLp_two_iff_integrable_sq hs_m).mpr hs_int
    have hp_sl : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), MemLp (p_sc s) 2 volume := by
      have hsq := (memLp_two_iff_integrable_sq hp_mem.aestronglyMeasurable).mp hp_mem
      filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
        ae_slice_aestronglyMeasurable hp_mem.aestronglyMeasurable] with s hs_int hs_m
      exact (memLp_two_iff_integrable_sq hs_m).mpr hs_int
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hp_riesz, hsplit, hBin_53, hG_sl, hp_sl]
      with s hs hpr hspl hBin_s hGs hps
    have hz_s := hz_sl s (Set.Ioo_subset_Icc_self hs)
    have hm_s := (integral_mollify_sq_le ker hh_pos hz_s).1
    have hBout_s := hBout_far s (Set.Ioo_subset_Icc_self hs)
    have hconst1 : ∫ _ in Metric.ball (0 : Space3) R, (1 : ℝ) = volR := by
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
    have h1_lap : |∫ y : Space3, inner ℝ (z_rep s y) (laplacianVec η y)| ≤ MΔ * (volR + M ^ 2 * R ^ (2 * d)) := by
      have hi1 : Integrable (fun y : Space3 => inner ℝ (z_rep s y) (laplacianVec η y)) volume :=
        memLp_integrable_inner hz_s (hΔ_cont.memLp_of_hasCompactSupport hΔ_supp)
      have hdom : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) R) (fun y => MΔ * (1 + ‖z_rep s y‖ ^ 2)) y) volume :=
        (integrable_indicator_iff measurableSet_ball).mpr (((integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top).add
          ((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn).const_mul MΔ)
      have hpt : ∀ y : Space3, |inner ℝ (z_rep s y) (laplacianVec η y)| ≤
          Set.indicator (Metric.ball (0 : Space3) R) (fun y => MΔ * (1 + ‖z_rep s y‖ ^ 2)) y := fun y => by
        by_cases hy : y ∈ Metric.ball (0 : Space3) R
        · simp only [Set.indicator, hy, ↓reduceIte]
          have h1 := le_trans (abs_real_inner_le_norm (z_rep s y) (laplacianVec η y))
            (mul_le_mul_of_nonneg_left (hMΔ_bd y) (norm_nonneg _))
          have h2 : ‖z_rep s y‖ ≤ 1 + ‖z_rep s y‖ ^ 2 := by nlinarith [sq_nonneg (‖z_rep s y‖ - 1)]
          have := mul_le_mul_of_nonneg_left h2 (le_max_right MΔ0 0); linarith
        · simp only [Set.indicator, hy, ↓reduceIte]
          rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hΔ_tsupp_R h)), inner_zero_right, abs_zero]
      calc _ ≤ ∫ y : Space3, |inner ℝ (z_rep s y) (laplacianVec η y)| := abs_integral_le_integral_abs
        _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R) (fun y => MΔ * (1 + ‖z_rep s y‖ ^ 2)) y :=
            integral_mono hi1.abs hdom hpt
        _ = MΔ * (volR + ∫ y in Metric.ball (0 : Space3) R, ‖z_rep s y‖ ^ 2) := by
            rw [integral_indicator measurableSet_ball, integral_const_mul,
              integral_add (integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top)
                ((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn, hconst1]
        _ ≤ MΔ * (volR + M ^ 2 * R ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left (add_le_add_right (hz_ball s (Set.Ioo_subset_Icc_self hs) R (by linarith)) volR) (le_max_right _ _)
    have h2_B : |∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
        Mgrad_sum * M ^ 2 * (R + 1) ^ (2 * d) := by
      have hint_B : ∀ i k : Fin 3, Integrable (fun y : Space3 => B_sc s y i k * partialDerivScalar k (fun z => η z i) y) volume := fun i k => by
        have hzi : MemLp (fun y : Space3 => z_rep s y i) 2 volume :=
          hz_s.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_s.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => PiLp.norm_apply_le _ i)
        have hmk : MemLp (fun y : Space3 => mollify ker h_sc (z_rep s) y k) 2 volume :=
          hm_s.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hm_s.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => PiLp.norm_apply_le _ k)
        have hprod := (hzi.integrable_mul hmk).const_mul (r ^ (2 * a))
        refine (hprod.abs.const_mul (max (Mgrad i k) 0)).mono'
          (hprod.aestronglyMeasurable.mul (hgrad_cont i k).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
        change |B_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
          max (Mgrad i k) 0 * |r ^ (2 * a) * (z_rep s y i * mollify ker h_sc (z_rep s) y k)|
        dsimp [B_sc, outerProd]; rw [abs_mul, mul_comm (max _ _)]
        exact mul_le_mul_of_nonneg_left (le_trans (hMgrad i k y) (le_max_left _ _)) (abs_nonneg _)
      have hterm_B : ∀ i k : Fin 3, |∫ y : Space3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
          max (Mgrad i k) 0 * (M ^ 2 * (R + 1) ^ (2 * d)) := fun i k => by
        have hr2a_le1 : r ^ (2 * a) ≤ 1 := Real.rpow_le_one hr.le hr1 (by linarith)
        have hdom_y : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) R)
            (fun y => max (Mgrad i k) 0 * ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ 2)) y) volume :=
          (integrable_indicator_iff measurableSet_ball).mpr
            ((((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn.const_mul _).add
              (((memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp hm_s).integrableOn.const_mul _) |>.const_mul _)
        have hpt : ∀ y : Space3, |B_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
            Set.indicator (Metric.ball (0 : Space3) R)
              (fun y => max (Mgrad i k) 0 * ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ 2)) y := fun y => by
          by_cases hy : y ∈ Metric.ball (0 : Space3) R
          · simp only [Set.indicator, hy, ↓reduceIte, B_sc, outerProd]
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
            have ha1' : |z_rep s y i| * |mollify ker h_sc (z_rep s) y k| ≤
                (1 / 2 : ℝ) * ‖z_rep s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ 2 := by
              have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_rep s y) i)
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mollify ker h_sc (z_rep s) y) k) (abs_nonneg _) (norm_nonneg _)
              nlinarith [sq_nonneg (‖z_rep s y‖ - ‖mollify ker h_sc (z_rep s) y‖)]
            have ha2' : r ^ (2 * a) * (|z_rep s y i| * |mollify ker h_sc (z_rep s) y k|) ≤
                (1 / 2 : ℝ) * ‖z_rep s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ 2 := by
              calc _ ≤ 1 * (|z_rep s y i| * |mollify ker h_sc (z_rep s) y k|) :=
                    mul_le_mul_of_nonneg_right hr2a_le1 (by positivity)
                _ = |z_rep s y i| * |mollify ker h_sc (z_rep s) y k| := one_mul _
                _ ≤ _ := ha1'
            calc _ ≤ ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ 2) * max (Mgrad i k) 0 :=
                  mul_le_mul ha2' (le_trans (hMgrad i k y) (le_max_left _ _)) (abs_nonneg _) (by positivity)
              _ = _ := mul_comm _ _
          · simp only [Set.indicator, hy, ↓reduceIte]
            rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hgrad_tsupp_R i k h)), mul_zero, abs_zero]
        have hm_ball : ∫ y in Metric.ball (0 : Space3) R, ‖mollify ker h_sc (z_rep s) y‖ ^ 2 ≤ M ^ 2 * (R + 1) ^ (2 * d) := by
          have h1 := integral_ball_mollify_sq_le ker hh_pos hR_pos (0 : Space3) hz_s
          have hsub : Metric.ball (0 : Space3) (R + h_sc) ⊆ Metric.ball (0 : Space3) (R + 1) := Metric.ball_subset_ball (by linarith)
          exact le_trans h1 (le_trans (setIntegral_mono_set
            ((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub))
            (hz_ball s (Set.Ioo_subset_Icc_self hs) (R + 1) (by linarith)))
        have hz_ball' : ∫ y in Metric.ball (0 : Space3) R, ‖z_rep s y‖ ^ 2 ≤ M ^ 2 * (R + 1) ^ (2 * d) := by
          have hsub : Metric.ball (0 : Space3) R ⊆ Metric.ball (0 : Space3) (R + 1) := Metric.ball_subset_ball (by linarith)
          exact le_trans (setIntegral_mono_set
            ((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub))
            (hz_ball s (Set.Ioo_subset_Icc_self hs) (R + 1) (by linarith))
        calc _ ≤ ∫ y : Space3, |B_sc s y i k * partialDerivScalar k (fun z => η z i) y| := abs_integral_le_integral_abs
          _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R)
                (fun y => max (Mgrad i k) 0 * ((1 / 2 : ℝ) * ‖z_rep s y‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker h_sc (z_rep s) y‖ ^ 2)) y :=
              integral_mono (hint_B i k).abs hdom_y hpt
          _ = max (Mgrad i k) 0 * ((1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖z_rep s y‖ ^ 2) +
                (1 / 2 : ℝ) * (∫ y in Metric.ball (0 : Space3) R, ‖mollify ker h_sc (z_rep s) y‖ ^ 2)) := by
              rw [integral_indicator measurableSet_ball, integral_const_mul,
                integral_add (((memLp_two_iff_integrable_sq_norm hz_s.aestronglyMeasurable).mp hz_s).integrableOn.const_mul _)
                  (((memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp hm_s).integrableOn.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ max (Mgrad i k) 0 * (M ^ 2 * (R + 1) ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint_B i k]
      calc _ ≤ ∑ i : Fin 3, |∫ y : Space3, ∑ k : Fin 3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, |∫ y : Space3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [integral_finsetSum _ fun k _ => hint_B i k]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, max (Mgrad i k) 0 * (M ^ 2 * (R + 1) ^ (2 * d)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm_B i k
        _ = Mgrad_sum * M ^ 2 * (R + 1) ^ (2 * d) := by
            dsimp [Mgrad_sum]; simp only [Fin.sum_univ_three]; ring
    have h3_G : |∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
        Mgrad_sum * Real.sqrt volR * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) := by
      have hint_G : ∀ i k : Fin 3, Integrable (fun y : Space3 => G_sc s y i k * partialDerivScalar k (fun z => η z i) y) volume := fun i k =>
        (hGs i k).integrable_mul (((hgrad_cont i k).memLp_of_hasCompactSupport (hgrad_supp i k)) : MemLp _ 2 volume)
      have hterm_G : ∀ i k : Fin 3, |∫ y : Space3, G_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
          max (Mgrad i k) 0 * Real.sqrt volR * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) := fun i k => by
        have hdom_y : IntegrableOn (fun y : Space3 => |G_sc s y i k| * 1) (Metric.ball (0 : Space3) R) := by
          have := (integral_mul_le_rpow_holder (μ := volume.restrict (Metric.ball (0 : Space3) R))
            (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num)
            (fun y => abs_nonneg (G_sc s y i k)) (fun _ => zero_le_one)
            (by simpa [IntegrableOn, Real.rpow_two, sq_abs] using ((memLp_two_iff_integrable_sq (hGs i k).aestronglyMeasurable).mp (hGs i k)).integrableOn)
            (by simpa [IntegrableOn, Real.rpow_two] using integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top)
            ((hGs i k).aestronglyMeasurable.norm.restrict.mul aestronglyMeasurable_const)).1
          exact this
        have hdom_y' : IntegrableOn (fun y : Space3 => |G_sc s y i k|) (Metric.ball (0 : Space3) R) := by
          simpa [mul_one] using hdom_y
        have hcs := (integral_mul_le_rpow_holder (μ := volume.restrict (Metric.ball (0 : Space3) R))
          (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num)
          (fun y => abs_nonneg (G_sc s y i k)) (fun _ => zero_le_one)
          (by simpa [IntegrableOn, Real.rpow_two, sq_abs] using ((memLp_two_iff_integrable_sq (hGs i k).aestronglyMeasurable).mp (hGs i k)).integrableOn)
          (by simpa [IntegrableOn, Real.rpow_two] using integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top)
          ((hGs i k).aestronglyMeasurable.norm.restrict.mul aestronglyMeasurable_const)).2
        simp only [mul_one, Real.rpow_two, sq_abs, one_pow, hconst1] at hcs
        rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
        have hG_ik_le : ∫ y in Metric.ball (0 : Space3) R, (G_sc s y i k) ^ 2 ≤ ∫ y : Space3, tensorNormSq (G_sc s y) := by
          have hts_int : Integrable (fun y : Space3 => tensorNormSq (G_sc s y)) volume :=
            integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
              (memLp_two_iff_integrable_sq (hGs p q).aestronglyMeasurable).mp (hGs p q)
          refine le_trans (setIntegral_le_integral ((memLp_two_iff_integrable_sq (hGs i k).aestronglyMeasurable).mp (hGs i k))
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (integral_mono ((memLp_two_iff_integrable_sq (hGs i k).aestronglyMeasurable).mp (hGs i k)) hts_int fun y => ?_)
          unfold tensorNormSq
          exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
            (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        have hpt : ∀ y : Space3, |G_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
            Set.indicator (Metric.ball (0 : Space3) R) (fun y => max (Mgrad i k) 0 * |G_sc s y i k|) y := fun y => by
          by_cases hy : y ∈ Metric.ball (0 : Space3) R
          · simp only [Set.indicator, hy, ↓reduceIte]; rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (le_trans (hMgrad i k y) (le_max_left _ _)) (abs_nonneg _)
          · simp only [Set.indicator, hy, ↓reduceIte]
            rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hgrad_tsupp_R i k h)), mul_zero, abs_zero]
        have hdom_G : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) R)
            (fun y => max (Mgrad i k) 0 * |G_sc s y i k|) y) volume :=
          (integrable_indicator_iff measurableSet_ball).mpr (hdom_y'.const_mul _)
        calc _ ≤ ∫ y : Space3, |G_sc s y i k * partialDerivScalar k (fun z => η z i) y| := abs_integral_le_integral_abs
          _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R) (fun y => max (Mgrad i k) 0 * |G_sc s y i k|) y :=
              integral_mono (hint_G i k).abs hdom_G hpt
          _ = max (Mgrad i k) 0 * ∫ y in Metric.ball (0 : Space3) R, |G_sc s y i k| := by
              rw [integral_indicator measurableSet_ball, integral_const_mul]
          _ ≤ max (Mgrad i k) 0 * (Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (G_sc s y i k) ^ 2) * Real.sqrt volR) :=
              mul_le_mul_of_nonneg_left hcs (le_max_right _ _)
          _ ≤ max (Mgrad i k) 0 * (Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) * Real.sqrt volR) := by
              gcongr
          _ = max (Mgrad i k) 0 * Real.sqrt volR * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) := by ring
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint_G i k]
      calc _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, |∫ y : Space3, G_sc s y i k * partialDerivScalar k (fun z => η z i) y| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            rw [integral_finsetSum _ fun k _ => hint_G i k]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, max (Mgrad i k) 0 * Real.sqrt volR * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm_G i k
        _ = Mgrad_sum * Real.sqrt volR * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) := by
            dsimp [Mgrad_sum]; simp_rw [mul_assoc, ← Finset.sum_mul]
    have h4_p : |∫ y : Space3, p_sc s y * divVec η y| ≤
        Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) +
        Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2 * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) +
        term_53 s := by
      have hp_eq : p_sc s =ᵐ[volume] fun y => ns.rieszPressure (B_in s) y + ns.rieszPressure (B_out s) y + ns.rieszPressure (G_sc s) y := by
        filter_upwards [hpr, hspl] with y hy1 hy2; rw [hy1, hy2]
      have hdiv2 : MemLp (divVec η) 2 volume := hdiv_cont.memLp_of_hasCompactSupport hdiv_supp
      have h1_G := (ns.rieszPressure_L2 (G_sc s) hGs)
      have h1_out := (ns.rieszPressure_L2 _ hBout_s.1).1
      have h1_in_53 : Integrable (fun y : Space3 => |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3)) volume := by
        have hm := hBin_s.2.1
        have hp_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
        have hp_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
        have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
        refine ⟨(Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 3)).comp_aestronglyMeasurable hm.aestronglyMeasurable.norm, ?_⟩
        rw [HasFiniteIntegral]
        have hlt := hm.eLpNorm_lt_top
        rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_neT hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm, htoReal] at hlt
        have hfin : ∫⁻ y : Space3, ‖ns.rieszPressure (B_in s) y‖ₑ ^ ((5 : ℝ) / 3) < ⊤ := by
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
        have heq : (fun y : Space3 => ‖|ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3)‖ₑ) =
            fun y => ‖ns.rieszPressure (B_in s) y‖ₑ ^ ((5 : ℝ) / 3) := by
          ext y; rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 3), ← Real.enorm_eq_ofReal_abs]
        rwa [heq]
      have hin_int_ball := integral_mul_le_rpow_holder (μ := volume.restrict (Metric.ball (0 : Space3) R))
        (p := (5 : ℝ) / 3) (q := (5 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
        (fun y => abs_nonneg (ns.rieszPressure (B_in s) y)) (fun _ => zero_le_one)
        h1_in_53.integrableOn (by simpa [IntegrableOn, Real.one_rpow] using integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top)
        (hBin_s.2.1.aestronglyMeasurable.norm.restrict.mul aestronglyMeasurable_const)
      have hin_int_ball1 : IntegrableOn (fun y : Space3 => |ns.rieszPressure (B_in s) y|) (Metric.ball (0 : Space3) R) := by
        simpa [IntegrableOn, mul_one] using hin_int_ball.1
      have hG_int_ball := integral_mul_le_rpow_holder (μ := volume.restrict (Metric.ball (0 : Space3) R))
        (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num)
        (fun y => abs_nonneg (ns.rieszPressure (G_sc s) y)) (fun _ => zero_le_one)
        (by simpa [IntegrableOn, Real.rpow_two, sq_abs] using ((memLp_two_iff_integrable_sq h1_G.1.aestronglyMeasurable).mp h1_G.1).integrableOn)
        (by simpa [IntegrableOn, Real.rpow_two] using integrableOn_const_lt_top (1 : ℝ) measure_ball_lt_top)
        (h1_G.1.aestronglyMeasurable.norm.restrict.mul aestronglyMeasurable_const)
      have hG_int_ball1 : IntegrableOn (fun y : Space3 => |ns.rieszPressure (G_sc s) y|) (Metric.ball (0 : Space3) R) := by
        simpa [IntegrableOn, mul_one] using hG_int_ball.1
      have hp_int_tot : Integrable (fun y : Space3 => p_sc s y * divVec η y) volume := hps.integrable_mul hdiv2
      have hdom_p : Integrable (fun y : Space3 => Set.indicator (Metric.ball (0 : Space3) R)
          (fun y => Mdiv * (|ns.rieszPressure (B_in s) y| + C_far * M ^ 2 * R ^ (2 * d - 3) + |ns.rieszPressure (G_sc s) y|)) y) volume :=
        (integrable_indicator_iff measurableSet_ball).mpr
          (((hin_int_ball1.add (integrableOn_const_lt_top _ measure_ball_lt_top)).add hG_int_ball1).const_mul Mdiv)
      have hae_pt_p : ∀ᵐ y : Space3, |p_sc s y * divVec η y| ≤
          Set.indicator (Metric.ball (0 : Space3) R)
            (fun y => Mdiv * (|ns.rieszPressure (B_in s) y| + C_far * M ^ 2 * R ^ (2 * d - 3) + |ns.rieszPressure (G_sc s) y|)) y := by
        have hfar_ae := (ae_restrict_iff' measurableSet_ball).mp hBout_s.2
        filter_upwards [hp_eq, hfar_ae] with y hyp hfar
        by_cases hy : y ∈ Metric.ball (0 : Space3) R
        · simp only [Set.indicator, hy, ↓reduceIte]
          rw [hyp, abs_mul, mul_comm]
          have htri : |ns.rieszPressure (B_in s) y + ns.rieszPressure (B_out s) y + ns.rieszPressure (G_sc s) y| ≤
              |ns.rieszPressure (B_in s) y| + |ns.rieszPressure (B_out s) y| + |ns.rieszPressure (G_sc s) y| := by
            linarith [abs_add_le (ns.rieszPressure (B_in s) y + ns.rieszPressure (B_out s) y) (ns.rieszPressure (G_sc s) y),
              abs_add_le (ns.rieszPressure (B_in s) y) (ns.rieszPressure (B_out s) y)]
          have hr2a_le1 : r ^ (2 * a) ≤ 1 := Real.rpow_le_one hr.le hr1 (by linarith)
          have hfar1 : |ns.rieszPressure (B_out s) y| ≤ C_far * M ^ 2 * R ^ (2 * d - 3) := by
            calc _ ≤ C_far * M ^ 2 * R ^ (2 * d - 3) * r ^ (2 * a) := hfar hy
              _ ≤ C_far * M ^ 2 * R ^ (2 * d - 3) * 1 := mul_le_mul_of_nonneg_left hr2a_le1
                    (mul_nonneg (mul_nonneg hC_far_pos.le (sq_nonneg M)) (Real.rpow_nonneg hR_pos.le _))
              _ = _ := mul_one _
          exact mul_le_mul (hMdiv_bd y) (by linarith) (abs_nonneg _) (le_max_right _ _)
        · simp only [Set.indicator, hy, ↓reduceIte]
          rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hdiv_tsupp_R h)), mul_zero, abs_zero]
      have h53_le : ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in s) y| ≤
          volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5) := by
        have h2 := hin_int_ball.2
        simp only [mul_one, Real.one_rpow, hconst1] at h2
        rw [show ((5 : ℝ) / 3)⁻¹ = (3 : ℝ) / 5 by norm_num, show ((5 : ℝ) / 2)⁻¹ = (2 : ℝ) / 5 by norm_num, mul_comm] at h2
        refine le_trans h2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by norm_num)) (Real.rpow_nonneg hvolR_nn _))
        have hr_pow : (r ^ (2 * a)) ^ ((5 : ℝ) / 3) ≤ 1 :=
          Real.rpow_le_one (Real.rpow_nonneg hr.le _) (Real.rpow_le_one hr.le hr1 (by linarith)) (by norm_num)
        calc ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3)
            ≤ ∫ y : Space3, |ns.rieszPressure (B_in s) y| ^ ((5 : ℝ) / 3) :=
              setIntegral_le_integral h1_in_53 (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          _ ≤ ns.C_CZ53 * (r ^ (2 * a)) ^ ((5 : ℝ) / 3) * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3) := hBin_s.2.2
          _ ≤ ns.C_CZ53 * 1 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_pow ns.C_CZ53_pos.le)
                (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          _ = ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3) := by ring
      have hG_p_le : ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (G_sc s) y| ≤
          Real.sqrt volR * Real.sqrt ns.C_CZ2 * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) := by
        have h2 := hG_int_ball.2
        simp only [mul_one, Real.rpow_two, sq_abs, one_pow, hconst1] at h2
        rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h2
        have h3 : ∫ y in Metric.ball (0 : Space3) R, (ns.rieszPressure (G_sc s) y) ^ 2 ≤
            ns.C_CZ2 * ∫ y : Space3, tensorNormSq (G_sc s y) :=
          le_trans (setIntegral_le_integral ((memLp_two_iff_integrable_sq h1_G.1.aestronglyMeasurable).mp h1_G.1)
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)) h1_G.2
        calc _ ≤ Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (ns.rieszPressure (G_sc s) y) ^ 2) * Real.sqrt volR := h2
          _ ≤ Real.sqrt (ns.C_CZ2 * ∫ y : Space3, tensorNormSq (G_sc s y)) * Real.sqrt volR := by gcongr
          _ = Real.sqrt volR * Real.sqrt ns.C_CZ2 * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) := by
              rw [Real.sqrt_mul ns.C_CZ2_pos.le]; ring
      have hconst_far : ∫ _ in Metric.ball (0 : Space3) R, (C_far * M ^ 2 * R ^ (2 * d - 3)) =
          volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) := by
        rw [setIntegral_const, Measure.real, smul_eq_mul]
      calc _ ≤ ∫ y : Space3, |p_sc s y * divVec η y| := abs_integral_le_integral_abs
        _ ≤ ∫ y : Space3, Set.indicator (Metric.ball (0 : Space3) R)
              (fun y => Mdiv * (|ns.rieszPressure (B_in s) y| + C_far * M ^ 2 * R ^ (2 * d - 3) + |ns.rieszPressure (G_sc s) y|)) y :=
            integral_mono_ae hp_int_tot.abs hdom_p hae_pt_p
        _ = Mdiv * ((∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (B_in s) y|) +
              volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) +
              ∫ y in Metric.ball (0 : Space3) R, |ns.rieszPressure (G_sc s) y|) := by
            have h12_p : IntegrableOn (fun y : Space3 => |ns.rieszPressure (B_in s) y| + C_far * M ^ 2 * R ^ (2 * d - 3))
                (Metric.ball (0 : Space3) R) := hin_int_ball1.add (integrableOn_const_lt_top _ measure_ball_lt_top)
            rw [integral_indicator measurableSet_ball, integral_const_mul,
              integral_add h12_p hG_int_ball1,
              integral_add hin_int_ball1 (integrableOn_const_lt_top _ measure_ball_lt_top), hconst_far]
        _ ≤ Mdiv * (volR ^ ((2 : ℝ) / 5) * (ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5) +
              volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) +
              Real.sqrt volR * Real.sqrt ns.C_CZ2 * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _); linarith
        _ = Mdiv * volR * (C_far * M ^ 2 * R ^ (2 * d - 3)) +
            Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2 * Real.sqrt (∫ y : Space3, tensorNormSq (G_sc s y)) +
            term_53 s := by dsimp [term_53]; ring
    -- Combine the 4 terms into `|h_fn s| ≤ C_lin1 + term_L2 s + term_53 s`.
    have hi_1 : Integrable (fun y : Space3 => inner ℝ (z_rep s y) (laplacianVec η y)) volume :=
      memLp_integrable_inner hz_s (hΔ_cont.memLp_of_hasCompactSupport hΔ_supp)
    have hi_2B : Integrable (fun y : Space3 => ∑ i : Fin 3, ∑ k : Fin 3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y) volume := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      have hzi : MemLp (fun y : Space3 => z_rep s y i) 2 volume :=
        hz_s.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_s.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => PiLp.norm_apply_le _ i)
      have hmk : MemLp (fun y : Space3 => mollify ker h_sc (z_rep s) y k) 2 volume :=
        hm_s.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hm_s.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => PiLp.norm_apply_le _ k)
      have hprod := (hzi.integrable_mul hmk).const_mul (r ^ (2 * a))
      refine (hprod.abs.const_mul (max (Mgrad i k) 0)).mono'
        (hprod.aestronglyMeasurable.mul (hgrad_cont i k).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      change |B_sc s y i k * partialDerivScalar k (fun z => η z i) y| ≤
        max (Mgrad i k) 0 * |r ^ (2 * a) * (z_rep s y i * mollify ker h_sc (z_rep s) y k)|
      dsimp [B_sc, outerProd]; rw [abs_mul, mul_comm (max _ _)]
      exact mul_le_mul_of_nonneg_left (le_trans (hMgrad i k y) (le_max_left _ _)) (abs_nonneg _)
    have hi_2G : Integrable (fun y : Space3 => ∑ i : Fin 3, ∑ k : Fin 3, G_sc s y i k * partialDerivScalar k (fun z => η z i) y) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (hGs i k).integrable_mul (((hgrad_cont i k).memLp_of_hasCompactSupport (hgrad_supp i k)) : MemLp _ 2 volume)
    have hi_3 : Integrable (fun y : Space3 => p_sc s y * divVec η y) volume :=
      hps.integrable_mul ((hdiv_cont.memLp_of_hasCompactSupport hdiv_supp) : MemLp _ 2 volume)
    have hh_split : h_fn s =
        (∫ y : Space3, inner ℝ (z_rep s y) (laplacianVec η y)) +
        (∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y) +
        (∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc s y i k * partialDerivScalar k (fun z => η z i) y) +
        (∫ y : Space3, p_sc s y * divVec η y) := by
      have hfun : (fun y : Space3 => inner ℝ (z_rep s y) (laplacianVec η y) +
          (∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η z i) y) +
          p_sc s y * divVec η y) =
          fun y => ((inner ℝ (z_rep s y) (laplacianVec η y) +
            ∑ i : Fin 3, ∑ k : Fin 3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y) +
            ∑ i : Fin 3, ∑ k : Fin 3, G_sc s y i k * partialDerivScalar k (fun z => η z i) y) +
            p_sc s y * divVec η y := by
        ext y; simp only [add_mul, Finset.sum_add_distrib]; ring
      change ∫ y : Space3, (inner ℝ (z_rep s y) (laplacianVec η y) +
          (∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η z i) y) +
          p_sc s y * divVec η y) = _
      rw [hfun]
      exact (integral_add ((hi_1.add hi_2B).add hi_2G) hi_3).trans
        (congrArg (· + _) ((integral_add (hi_1.add hi_2B) hi_2G).trans (congrArg (· + _) (integral_add hi_1 hi_2B))))
    rw [hh_split]
    have htri1 := abs_add_le
      (((∫ y : Space3, inner ℝ (z_rep s y) (laplacianVec η y)) +
        ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y) +
        ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc s y i k * partialDerivScalar k (fun z => η z i) y)
      (∫ y : Space3, p_sc s y * divVec η y)
    have htri2 := abs_add_le
      ((∫ y : Space3, inner ℝ (z_rep s y) (laplacianVec η y)) +
        ∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y)
      (∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G_sc s y i k * partialDerivScalar k (fun z => η z i) y)
    have htri3 := abs_add_le
      (∫ y : Space3, inner ℝ (z_rep s y) (laplacianVec η y))
      (∫ y : Space3, ∑ i : Fin 3, ∑ k : Fin 3, B_sc s y i k * partialDerivScalar k (fun z => η z i) y)
    dsimp [C_lin1, term_L2]
    linarith
  -- Measurability + integrability of `h_fn` on `(σ, S)`.
  have hh_int : IntegrableOn h_fn (Set.Ioo σ S) := by
    let μσS := (volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)
    let K : Space3 → ℝ := fun u => h_sc ^ (-(3 : ℝ)) * ker.j (h_sc⁻¹ • u)
    have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h_sc⁻¹))
    have hm_moll : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h_sc (z_rep tx.1) tx.2) μσS := by
      let e : (ℝ × Space3) × Space3 ≃ᵐ (ℝ × Space3) × Space3 :=
        { toFun := fun p => ((p.1.1, p.2), p.1.2)
          invFun := fun p => ((p.1.1, p.2), p.1.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          measurable_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable
          measurable_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable }
      have hmp : MeasurePreserving e (μσS.prod volume) (μσS.prod volume) := by
        dsimp [μσS, e]
        have h1 := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioo σ S)) (volume : Measure Space3) (volume : Measure Space3)
        have h2 := Measure.measurePreserving_swap (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
        exact (h1.symm.comp ((MeasurePreserving.id _).prod h2)).comp h1
      have hqmp : QuasiMeasurePreserving (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) (μσS.prod volume) μσS := by
        have hm_p : Measurable (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) :=
          (continuous_fst.comp continuous_fst).measurable.prodMk continuous_snd.measurable
        refine ⟨hm_p, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
        rw [Measure.map_apply hm_p hE]
        have hpre : (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) ⁻¹' E = e ⁻¹' (E ×ˢ Set.univ) := by ext; simp [e]
        rw [hpre, hmp.measure_preimage (hE.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, hE0, zero_mul]
      exact ((hK_c.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable.smul
        (hz_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)).integral_prod_right'
    have hm_integrand : AEStronglyMeasurable (fun tx : ℝ × Space3 =>
        inner ℝ (z_rep tx.1 tx.2) (laplacianVec η tx.2) +
        (∑ i : Fin 3, ∑ k : Fin 3, (B_sc tx.1 tx.2 i k + G_sc tx.1 tx.2 i k) * partialDerivScalar k (fun z => η z i) tx.2) +
        p_sc tx.1 tx.2 * divVec η tx.2) μσS := by
      have hm1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => inner ℝ (z_rep tx.1 tx.2) (laplacianVec η tx.2)) μσS :=
        hz_mem.aestronglyMeasurable.inner (hΔ_cont.comp continuous_snd).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3,
          (B_sc tx.1 tx.2 i k + G_sc tx.1 tx.2 i k) * partialDerivScalar k (fun z => η z i) tx.2) μσS :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ => by
          have hzi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_mem.aestronglyMeasurable
          have hmk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hm_moll
          exact ((aestronglyMeasurable_const.mul (hzi.mul hmk)).add (hG_mem i k).aestronglyMeasurable).mul
            ((hgrad_cont i k).comp continuous_snd).aestronglyMeasurable
      have hm3 := hp_mem.aestronglyMeasurable.mul (hdiv_cont.comp continuous_snd).aestronglyMeasurable
      exact (hm1.add hm2).add hm3
    refine hdom_int.mono' hm_integrand.integral_prod_right' ?_
    filter_upwards [hh_ae_bd] with s hs; rw [Real.norm_eq_abs]; exact hs
  -- Finally apply `abs_sub_le_integral_of_weak_deriv` and Hölder on `(s1, s2)`!
  intro s1 hs1 s2 hs2
  wlog h12 : s1 ≤ s2 generalizing s1 s2
  · push Not at h12
    rw [abs_sub_comm (∫ y : Space3, inner ℝ (z_rep s2 y) (η y)), abs_sub_comm s2 s1]
    exact this s2 hs2 s1 hs1 h12.le
  have habs := abs_sub_le_integral_of_weak_deriv hσS hf_cont hh_int hweak_fn s1 hs1 s2 hs2 h12
  have hsub : Set.Ioo s1 s2 ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo hs1.1 hs2.2
  have hconst_1 : ∫ _ in Set.Ioo s1 s2, (1 : ℝ) = s2 - s1 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h12), smul_eq_mul, mul_one]
  have hconst_C1 : ∫ _ in Set.Ioo s1 s2, C_lin1 = C_lin1 * (s2 - s1) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h12), smul_eq_mul, mul_comm]
  have hL2_bd : ∫ s in Set.Ioo s1 s2, term_L2 s ≤ C_L2_half * (s2 - s1) ^ ((1 : ℝ) / 2) := by
    have hcoeff_nn : 0 ≤ Mgrad_sum * Real.sqrt volR + Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2 :=
      add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hnn_L2 : ∀ s, 0 ≤ term_L2 s := fun s => mul_nonneg hcoeff_nn (Real.sqrt_nonneg _)
    have hcs := (integral_mul_le_rpow_holder (μ := volume.restrict (Set.Ioo s1 s2))
      (p := 2) (q := 2) one_lt_two one_lt_two (by norm_num) hnn_L2 (fun _ => zero_le_one)
      (by simpa [IntegrableOn, Real.rpow_two] using IntegrableOn.mono_set hL2_sq_int hsub)
      (by simp)
      ((aestronglyMeasurable_const.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hG_sp_t.aestronglyMeasurable)).mono_measure
        (Measure.restrict_mono hsub le_rfl) |>.mul aestronglyMeasurable_const)).2
    simp only [mul_one, Real.rpow_two, one_pow, hconst_1] at hcs
    have hsq_le : ∫ s in Set.Ioo s1 s2, (term_L2 s) ^ 2 ≤ C_L2_half ^ 2 := by
      have hpt : (fun s => (term_L2 s) ^ 2) = fun s =>
          (Mgrad_sum * Real.sqrt volR + Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2) ^ 2 *
            ∫ y : Space3, tensorNormSq (G_sc s y) := funext fun s => by
        dsimp [term_L2]; rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => (show 0 ≤ tensorNormSq _ from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      rw [hpt, integral_const_mul]
      have hmono : ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (G_sc s y) ≤ C_G * (M ^ 2 + 1) :=
        le_trans (setIntegral_mono_set hG_sp_t (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)) hG_bd
      calc _ ≤ (Mgrad_sum * Real.sqrt volR + Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2) ^ 2 * (C_G * (M ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
        _ = C_L2_half ^ 2 := by
            dsimp [C_L2_half]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hC2_nn : 0 ≤ C_L2_half := mul_nonneg hcoeff_nn (Real.sqrt_nonneg _)
    calc _ ≤ (∫ s in Set.Ioo s1 s2, (term_L2 s) ^ 2) ^ (2 : ℝ)⁻¹ * (s2 - s1) ^ (2 : ℝ)⁻¹ := hcs
      _ ≤ (C_L2_half ^ 2) ^ (2 : ℝ)⁻¹ * (s2 - s1) ^ ((1 : ℝ) / 2) := by
          rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hsq_le (by norm_num))
            (Real.rpow_nonneg (sub_nonneg.mpr h12) _)
      _ = C_L2_half * (s2 - s1) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast C_L2_half 2, ← Real.rpow_mul hC2_nn]; norm_num
  have h53_bd : ∫ s in Set.Ioo s1 s2, term_53 s ≤ C_53_twofifths * (s2 - s1) ^ ((2 : ℝ) / 5) := by
    have hnn_53 : ∀ s, 0 ≤ term_53 s := fun s => mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _))
      (Real.rpow_nonneg (mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)
    have hcs := (integral_mul_le_rpow_holder (μ := volume.restrict (Set.Ioo s1 s2))
      (p := (5 : ℝ) / 3) (q := (5 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num) hnn_53 (fun _ => zero_le_one)
      (IntegrableOn.mono_set h53_pow_int hsub)
      (by simp [Real.one_rpow])
      ((aestronglyMeasurable_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)).comp_aestronglyMeasurable (hZ10_sp_t.aestronglyMeasurable.const_mul _))).mono_measure
        (Measure.restrict_mono hsub le_rfl) |>.mul aestronglyMeasurable_const)).2
    simp only [mul_one, Real.one_rpow, hconst_1] at hcs
    have hpow_le : ∫ s in Set.Ioo s1 s2, (term_53 s) ^ ((5 : ℝ) / 3) ≤ C_53_twofifths ^ ((5 : ℝ) / 3) := by
      have hpt : (fun s => (term_53 s) ^ ((5 : ℝ) / 3)) = fun s =>
          (Mdiv * volR ^ ((2 : ℝ) / 5)) ^ ((5 : ℝ) / 3) * (ns.C_CZ53 *
            ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3)) := funext fun s => by
        have hnn1 : 0 ≤ Mdiv * volR ^ ((2 : ℝ) / 5) := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _)
        have hnn2 : 0 ≤ ns.C_CZ53 * ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3) :=
          mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        dsimp [term_53]; rw [Real.mul_rpow hnn1 (Real.rpow_nonneg hnn2 _), ← Real.rpow_mul hnn2]; norm_num
      rw [hpt, integral_const_mul, integral_const_mul]
      have hmono : ∫ s in Set.Ioo s1 s2, ∫ y in Metric.ball (0 : Space3) (2 * R + 1), ‖z_rep s y‖ ^ ((10 : ℝ) / 3) ≤ C_nl :=
        le_trans (setIntegral_mono_set hZ10_sp_t (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ =>
          Real.rpow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall hsub)) hGN_bd
      calc _ ≤ (Mdiv * volR ^ ((2 : ℝ) / 5)) ^ ((5 : ℝ) / 3) * (ns.C_CZ53 * C_nl) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono ns.C_CZ53_pos.le)
              (Real.rpow_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _)) _)
        _ = C_53_twofifths ^ ((5 : ℝ) / 3) := by
            dsimp [C_53_twofifths]
            rw [Real.mul_rpow (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _))
              (Real.rpow_nonneg (mul_nonneg ns.C_CZ53_pos.le hC_nl_pos.le) _),
              ← Real.rpow_mul (mul_nonneg ns.C_CZ53_pos.le hC_nl_pos.le),
              show ((3 : ℝ) / 5) * ((5 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
    have hC53_nn : 0 ≤ C_53_twofifths := mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _))
      (Real.rpow_nonneg (mul_nonneg ns.C_CZ53_pos.le hC_nl_pos.le) _)
    rw [show ((5 : ℝ) / 3)⁻¹ = (3 : ℝ) / 5 by norm_num, show ((5 : ℝ) / 2)⁻¹ = (2 : ℝ) / 5 by norm_num] at hcs
    calc _ ≤ (∫ s in Set.Ioo s1 s2, (term_53 s) ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) * (s2 - s1) ^ ((2 : ℝ) / 5) := hcs
      _ ≤ (C_53_twofifths ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) * (s2 - s1) ^ ((2 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (hnn_53 _) _) hpow_le (by norm_num))
            (Real.rpow_nonneg (sub_nonneg.mpr h12) _)
      _ = C_53_twofifths * (s2 - s1) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_mul hC53_nn]; norm_num
  have htL2_i : IntegrableOn term_L2 (Set.Ioo s1 s2) := by
    refine ((integrableOn_const_lt_top (1 : ℝ) measure_Ioo_lt_top).add (IntegrableOn.mono_set hL2_sq_int hsub)).mono'
      ((aestronglyMeasurable_const.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hG_sp_t.aestronglyMeasurable)).mono_measure
        (Measure.restrict_mono hsub le_rfl))
      (Filter.Eventually.of_forall fun s => ?_)
    have hcoeff_nn : 0 ≤ Mgrad_sum * Real.sqrt volR + Mdiv * Real.sqrt volR * Real.sqrt ns.C_CZ2 :=
      add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hnn : 0 ≤ term_L2 s := mul_nonneg hcoeff_nn (Real.sqrt_nonneg _)
    change ‖term_L2 s‖ ≤ 1 + (term_L2 s) ^ 2
    rw [Real.norm_of_nonneg hnn]; nlinarith [sq_nonneg (term_L2 s - 1)]
  have ht53_i : IntegrableOn term_53 (Set.Ioo s1 s2) := by
    refine ((integrableOn_const_lt_top (1 : ℝ) measure_Ioo_lt_top).add (IntegrableOn.mono_set h53_pow_int hsub)).mono'
      ((aestronglyMeasurable_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)).comp_aestronglyMeasurable (hZ10_sp_t.aestronglyMeasurable.const_mul _))).mono_measure
        (Measure.restrict_mono hsub le_rfl))
      (Filter.Eventually.of_forall fun s => ?_)
    have hnn : 0 ≤ term_53 s := mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hvolR_nn _))
      (Real.rpow_nonneg (mul_nonneg ns.C_CZ53_pos.le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)
    rw [Real.norm_of_nonneg hnn]
    simpa using rpow_le_one_add_rpow hnn zero_le_one (by norm_num : (1 : ℝ) ≤ 5 / 3)
  rw [abs_of_nonneg (sub_nonneg.mpr h12)]
  calc |(∫ y : Space3, inner ℝ (z_rep s2 y) (η y)) - (∫ y : Space3, inner ℝ (z_rep s1 y) (η y))|
      ≤ ∫ s in Set.Ioo s1 s2, |h_fn s| := habs
    _ ≤ ∫ s in Set.Ioo s1 s2, (C_lin1 + term_L2 s + term_53 s) :=
        integral_mono_ae (IntegrableOn.mono_set hh_int hsub).abs (IntegrableOn.mono_set hdom_int hsub)
          (ae_restrict_of_ae_restrict_of_subset hsub hh_ae_bd)
    _ = C_lin1 * (s2 - s1) + (∫ s in Set.Ioo s1 s2, term_L2 s) + (∫ s in Set.Ioo s1 s2, term_53 s) := by
        have h12_s : IntegrableOn (fun s => C_lin1 + term_L2 s) (Set.Ioo s1 s2) :=
          (integrableOn_const_lt_top C_lin1 measure_Ioo_lt_top).add htL2_i
        rw [integral_add h12_s ht53_i,
          integral_add (integrableOn_const_lt_top C_lin1 measure_Ioo_lt_top) htL2_i, hconst_C1]
    _ ≤ C_lin1 * (s2 - s1) + C_L2_half * (s2 - s1) ^ ((1 : ℝ) / 2) + C_53_twofifths * (s2 - s1) ^ ((2 : ℝ) / 5) := by
        linarith
    _ ≤ C_eq * ((s2 - s1) + (s2 - s1) ^ ((1 : ℝ) / 2) + (s2 - s1) ^ ((2 : ℝ) / 5)) := by
        have h1 : C_lin1 ≤ C_eq := by dsimp [C_eq]; linarith [le_max_left C_lin1 (max C_L2_half C_53_twofifths)]
        have h2 : C_L2_half ≤ C_eq := by dsimp [C_eq]; linarith [le_trans (le_max_left C_L2_half C_53_twofifths) (le_max_right C_lin1 _)]
        have h3 : C_53_twofifths ≤ C_eq := by dsimp [C_eq]; linarith [le_trans (le_max_right C_L2_half C_53_twofifths) (le_max_right C_lin1 _)]
        have hp0 : 0 ≤ s2 - s1 := sub_nonneg.mpr h12
        have hp1 : 0 ≤ (s2 - s1) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hp0 _
        have hp2 : 0 ≤ (s2 - s1) ^ ((2 : ℝ) / 5) := Real.rpow_nonneg hp0 _
        nlinarith

end NavierStokesPrevalence
