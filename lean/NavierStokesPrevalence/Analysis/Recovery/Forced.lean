-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.HeatTests
public import NavierStokesPrevalence.Analysis.ForcedHeat
public import NavierStokesPrevalence.Analysis.Separation
public import NavierStokesPrevalence.Analysis.Recovery.Linear
public import NavierStokesPrevalence.Analysis.Recovery.Scaling
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Recovery

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Identification of a solution of polynomial growth with the solution in the energy class -/

/-- The energy bound that follows from the energy identity by Young's inequality. -/
lemma energy_bound_of_identity {σ S : ℝ} {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
    (hG : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i k) 2 (stripMeasure σ S))
    {gradV : ℝ → Space3 → Fin 3 → Space3}
    (hV : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradV tx.1 tx.2 i) 2 (stripMeasure σ S))
    {t A B : ℝ} (ht : t ≤ S)
    (hen : (1 / 2 : ℝ) * A + ∫ q in Set.Ioo σ t, ∫ x : Space3, gradNormSq gradV q x =
      (1 / 2 : ℝ) * B + ∫ q in Set.Ioo σ t, ∫ x : Space3, ∑ i : Fin 3, ∑ k : Fin 3, G q x i k * (gradV q x k) i) :
    A + ∫ q in Set.Ioo σ t, ∫ x : Space3, gradNormSq gradV q x ≤
      B + ∫ q in Set.Ioo σ t, ∫ x : Space3, tensorNormSq (G q x) := by
  have hle : stripMeasure σ t ≤ stripMeasure σ S :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht) le_rfl) le_rfl
  have hG' := fun i k => (hG i k).mono_measure hle
  have hV' := fun i => (hV i).mono_measure hle
  have hVc : ∀ k i : Fin 3, MemLp (fun tx : ℝ × Space3 => (gradV tx.1 tx.2 k) i) 2 (stripMeasure σ t) := fun k i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp_memLp' (hV' k)
  have i1 : Integrable (fun tx : ℝ × Space3 => gradNormSq gradV tx.1 tx.2) (stripMeasure σ t) :=
    integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq_norm (hV' i).aestronglyMeasurable).1 (hV' i)
  have i2 : Integrable (fun tx : ℝ × Space3 => ∑ i : Fin 3, ∑ k : Fin 3, G tx.1 tx.2 i k * (gradV tx.1 tx.2 k) i)
      (stripMeasure σ t) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hG' i k).integrable_mul (hVc k i)
  have i3 : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G tx.1 tx.2)) (stripMeasure σ t) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hG' i k).integrable_sq
  have hpt : ∀ tx : ℝ × Space3, ∑ i : Fin 3, ∑ k : Fin 3, G tx.1 tx.2 i k * (gradV tx.1 tx.2 k) i ≤
      (1 / 2 : ℝ) * tensorNormSq (G tx.1 tx.2) + (1 / 2 : ℝ) * gradNormSq gradV tx.1 tx.2 := by
    intro tx
    have h1 : gradNormSq gradV tx.1 tx.2 = ∑ i : Fin 3, ∑ k : Fin 3, ((gradV tx.1 tx.2 k) i) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => EuclideanSpace.real_norm_sq_eq _
    rw [h1, tensorNormSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [sq_nonneg (G tx.1 tx.2 i k - (gradV tx.1 tx.2 k) i)]
  have hmono := integral_mono i2 ((i3.const_mul (1 / 2)).add (i1.const_mul (1 / 2))) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (i3.const_mul (1 / 2)) (i1.const_mul (1 / 2)), integral_const_mul, integral_const_mul,
    integral_prod _ i1, integral_prod _ i2, integral_prod _ i3] at hmono
  simp only at hmono
  linarith

lemma continuousOn_inner_curve {a b : ℝ} {V : ℝ → EnergySpace} (hV : ContinuousOn V (Set.Icc a b))
    {η : Space3 → Space3} (hη : Continuous η) (hcs : HasCompactSupport η) :
    ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ ((V s).1 y) (η y)) (Set.Icc a b) := by
  simpa using continuousOn_inner_dilate (c := fun _ => 1) continuousOn_const one_pos (fun _ _ => le_rfl) hV hη hcs

lemma setIntegral_ball_norm_sq_le {w : Space3 → Space3} (hw : MemLp w 2 volume) {M R d : ℝ} (hM : 0 ≤ M)
    (h : ∫ y : Space3, ‖w y‖ ^ 2 ≤ M ^ 2) (hR : 0 < R) :
    ∫ y in Metric.ball (0 : Space3) R, ‖w y‖ ^ 2 ≤ (M * (1 + R ^ d)) ^ 2 := by
  have hint := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  refine (setIntegral_le_integral hint (Eventually.of_forall fun y => sq_nonneg _)).trans (h.trans ?_)
  have : 0 ≤ R ^ d := Real.rpow_nonneg hR.le d
  exact pow_le_pow_left₀ hM (le_mul_of_one_le_right hM (by linarith)) 2

lemma setIntegral_norm_sq_congr {f g : Space3 → Space3} (h : f =ᵐ[volume] g) {A : Set Space3} :
    ∫ y in A, ‖f y‖ ^ 2 = ∫ y in A, ‖g y‖ ^ 2 := by
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with y hy
  rw [hy]

/-- Growth of a difference. -/
lemma growth_sub {w v : Space3 → Space3} {R A B P : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : MemLp w 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hv : MemLp v 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (h1 : ∫ y in Metric.ball (0 : Space3) R, ‖w y‖ ^ 2 ≤ (A * P) ^ 2)
    (h2 : ∫ y in Metric.ball (0 : Space3) R, ‖v y‖ ^ 2 ≤ (B * P) ^ 2) :
    ∫ y in Metric.ball (0 : Space3) R, ‖w y - v y‖ ^ 2 ≤ (2 * (A + B) * P) ^ 2 := by
  have iw := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have iv := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have hle : ∫ y in Metric.ball (0 : Space3) R, ‖w y - v y‖ ^ 2 ≤
      ∫ y in Metric.ball (0 : Space3) R, (2 * ‖w y‖ ^ 2 + 2 * ‖v y‖ ^ 2) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
      ((iw.const_mul 2).add (iv.const_mul 2)) (Eventually.of_forall fun y => ?_)
    have := norm_sub_le (w y) (v y)
    have h0 := norm_nonneg (w y - v y)
    change ‖w y - v y‖ ^ 2 ≤ 2 * ‖w y‖ ^ 2 + 2 * ‖v y‖ ^ 2
    nlinarith [sq_nonneg (‖w y‖ - ‖v y‖)]
  rw [integral_add (iw.const_mul 2) (iv.const_mul 2), integral_const_mul, integral_const_mul] at hle
  nlinarith [mul_nonneg (mul_nonneg hA hB) (sq_nonneg P), mul_nonneg hA hA, mul_nonneg hB hB, sq_nonneg (A * P),
    sq_nonneg (B * P)]

/-- A solution of the forced heat equation with growth `R^d`, `d < 1`, and with datum in `H` is the solution in the
energy class. -/
theorem forced_heat_recovery {σ S d C_poly : ℝ} {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {z : ℝ → Space3 → Space3}
    {z_init : EnergySpace} (hσ : 0 ≤ σ) (hσS : σ < S) (hd : 0 < d) (hd1 : d < 1) (hC : 0 ≤ C_poly)
    (hG : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i k) 2 (stripMeasure σ S))
    (hz : SatisfiesForcedHeatEq σ S G z)
    (hgrow : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
      ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2)
    (hcont : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S) ∧
        ∫ y : Space3, inner ℝ (z σ y) (η y) = ∫ y : Space3, inner ℝ (z_init.1 y) (η y)) :
    ∃ (zH : ℝ → EnergySpace) (gradZ : ℝ → Space3 → Fin 3 → Space3), ContinuousOn zH (Set.Icc σ S) ∧ zH σ = z_init ∧
      (∀ s ∈ Set.Icc σ S, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z s) ∧
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2 (stripMeasure σ S)) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (gradZ s y i) (η y) = -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) ∧
      (∀ s ∈ Set.Icc σ S, ‖zH s‖ ^ 2 + ∫ r in Set.Ioo σ s, ∫ y : Space3, gradNormSq gradZ r y ≤
        ‖z_init‖ ^ 2 + ∫ r in Set.Ioo σ s, ∫ y : Space3, tensorNormSq (G r y)) := by
  obtain ⟨v, gradV, p, hvc, hv0, hgrad, hweak, -, heqv, hen, -⟩ := forcedHeat_solution σ S hσS G hG z_init
  refine ⟨v, gradV, hvc, hv0, ?_, hgrad, hweak, fun s hs => energy_bound_of_identity hG hgrad hs.2 (hen s hs)⟩
  -- the solution in the energy class as a weak solution of the same equation
  have hvF : SatisfiesForcedHeatEq σ S G fun s => ((v s).1 : Space3 → Space3) := by
    refine ⟨fun s _ R _ => (Lp.memLp (v s).1).restrict _, fun s _ φ hφ => (v s).2 φ hφ, fun η hη hs hsub hdiv => ?_⟩
    have h3 := heqv η hη hs hsub
    simp_rw [hdiv, mul_zero, sub_zero] at h3
    exact h3
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM σ (Set.left_mem_Icc.2 hσS.le))
  have hvgrow : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
      ∫ y in Metric.ball (0 : Space3) R, ‖((v s).1 : Space3 → Space3) y‖ ^ 2 ≤ (M * (1 + R ^ d)) ^ 2 := by
    intro s hs R hR
    refine setIntegral_ball_norm_sq_le (Lp.memLp (v s).1) hM0 ?_ hR
    rw [← norm_sq_eq_integral]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM s hs) 2
  have hvcont : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ ((v s).1 y) (η y)) (Set.Icc σ S) := fun η hη =>
    continuousOn_inner_curve hvc hη.1.1.continuous hη.1.2
  -- jointly measurable versions
  obtain ⟨zm, hzm, hzme⟩ := weyl_liouville_joint_measurable_proved σ S d C_poly z hσ hσS hd hd1 hC hz.1 hz.2.1 hgrow
    fun η hη => (hcont η hη).1
  obtain ⟨vm, hvm, hvme⟩ := weyl_liouville_joint_measurable_proved σ S d M (fun s => ((v s).1 : Space3 → Space3))
    hσ hσS hd hd1 hM0 hvF.1 hvF.2.1 hvgrow hvcont
  have hzE : SatisfiesForcedHeatEq σ S G zm := hz.congrSlices (fun s hs => (hzme s hs).symm) fun _ _ => .rfl
  have hvE : SatisfiesForcedHeatEq σ S G vm := hvF.congrSlices (fun s hs => (hvme s hs).symm) fun _ _ => .rfl
  have hzg : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
      ∫ y in Metric.ball (0 : Space3) R, ‖zm s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2 := by
    intro s hs R hR
    rw [setIntegral_norm_sq_congr (hzme s hs)]
    exact hgrow s hs R hR
  have hvg : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
      ∫ y in Metric.ball (0 : Space3) R, ‖vm s y‖ ^ 2 ≤ (M * (1 + R ^ d)) ^ 2 := by
    intro s hs R hR
    rw [setIntegral_norm_sq_congr (hvme s hs)]
    exact hvgrow s hs R hR
  have hzL : LocStrip σ S zm := locStrip_of_slices hzm hzE.1 fun R hR => ⟨_, fun s hs => hzg s hs R hR⟩
  have hvL : LocStrip σ S vm := locStrip_of_slices hvm hvE.1 fun R hR => ⟨_, fun s hs => hvg s hs R hR⟩
  have hD := hzE.subJoint hvE hG hG hzL hvL
  -- pairings of the difference with solenoidal tests
  have hpair : ∀ s ∈ Set.Icc σ S, ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ∫ y : Space3, inner ℝ (zm s y - vm s y) (η y) =
        (∫ y : Space3, inner ℝ (z s y) (η y)) - ∫ y : Space3, inner ℝ ((v s).1 y) (η y) := by
    intro s hs η hη
    rw [← integral_sub (integrable_inner_test (hz.1 s hs) hη.1.1.continuous hη.1.2)
      (integrable_inner_test (hvF.1 s hs) hη.1.1.continuous hη.1.2)]
    refine integral_congr_ae ?_
    filter_upwards [hzme s hs, hvme s hs] with y h1 h2
    rw [h1, h2, inner_sub_left]
  have hzero := heat_uniqueness σ S d (2 * (C_poly + M)) hσS hd hd1 (by positivity) (fun s y => zm s y - vm s y)
    (fun s hs => ⟨hD.1 s hs, fun R hR =>
      growth_sub hC hM0 (hzE.1 s hs R hR) (hvE.1 s hs R hR) (hzg s hs R hR) (hvg s hs R hR)⟩)
    hD.2.1
    (fun η hη => (((hcont η hη).1.sub (hvcont η hη))).congr fun s hs => hpair s hs η hη)
    (fun η hη hs hsub hdiv => by
      have h3 := hD.2.2 η hη hs hsub hdiv
      simpa using h3)
    (fun η hη => by
      rw [hpair σ (Set.left_mem_Icc.2 hσS.le) η hη, (hcont η hη).2, hv0, sub_self])
  intro s hs
  filter_upwards [hzero s hs, hzme s hs, hvme s hs] with y h1 h2 h3
  rw [← h2, ← h3]
  exact (sub_eq_zero.1 h1).symm

end NavierStokesPrevalence.Recovery
