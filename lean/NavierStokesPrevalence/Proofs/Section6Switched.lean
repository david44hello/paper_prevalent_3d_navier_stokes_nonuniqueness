-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.TextbookInputs
public import NavierStokesPrevalence.Proofs.DyadicShells
public import NavierStokesPrevalence.Proofs.Section2Curl
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section6StrongTrace
import NavierStokesPrevalence.Proofs.Section6SwitchedSetup
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

open Section6SwitchedHelpers

/-! ## Section 3: Dyadic Energy Estimate and Sharp Remainder Bound -/

/-- From `supCenteredEnergy w gradW center a ε t ≤ M²`, extract the concrete ball `L²` bound
`∫_{B_r(center)} ‖w(t)‖² ≤ M² r^{2d}` for every `r ≥ √t`, proving `BddAbove` for both `sSup`s. -/
private lemma centeredEnergy_ball_le
    {a ε t M : ℝ} (ha_pos : 0 < a) (hε : 0 < ε) (hεt : ε ≤ t) (ht1 : t ≤ 1)
    (w : ℝ → EnergySpace) (hw_cont : ContinuousOn w (Set.Icc ε 1))
    (gradW : ℝ → Space3 → Fin 3 → Space3)
    (hgrad : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (center : Space3)
    (hsup : supCenteredEnergy w gradW center a ε t ≤ M ^ 2) :
    ∀ r : ℝ, Real.sqrt t ≤ r →
      ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2 ≤ M ^ 2 * r ^ (2 * ((1 : ℝ) / 2 + 2 * a)) := by
  intro r hr
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le hε hεt
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hr_pos : 0 < r := lt_of_lt_of_le hst_pos hr
  have hIcc_sub : Set.Icc ε t ⊆ Set.Icc ε 1 := Set.Icc_subset_Icc_right ht1
  rcases isCompact_Icc.exists_bound_of_continuousOn (hw_cont.mono hIcc_sub) with ⟨Mw0, hMw0⟩
  let Mw : ℝ := max Mw0 0
  have hMw_nn : 0 ≤ Mw := le_max_right Mw0 0
  have hw_bd : ∀ q ∈ Set.Icc ε t, ‖w q‖ ≤ Mw := fun q hq =>
    le_trans (hMw0 q hq) (le_max_left Mw0 0)
  have hinner_bd : ∀ r' : ℝ, ∀ q ∈ Set.Icc ε t,
      ∫ y in Metric.ball center r', ‖(w q).1 y‖ ^ 2 ≤ Mw ^ 2 := by
    intro r' q hq
    have hint : Integrable (fun y : Space3 => ‖(w q).1 y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (w q).1).aestronglyMeasurable).mp (Lp.memLp (w q).1)
    calc ∫ y in Metric.ball center r', ‖(w q).1 y‖ ^ 2
        ≤ ∫ y : Space3, ‖(w q).1 y‖ ^ 2 :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = ‖w q‖ ^ 2 := by rw [l2_norm_sq_eq (w q).1]; rfl
      _ ≤ Mw ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw_bd q hq) 2
  have hgrad_int_all : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hgrad i).aestronglyMeasurable).mp (hgrad i)
  have hgrad_int_t : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
      ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) :=
    hgrad_int_all.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) le_rfl)
  let G_t : ℝ := ∫ q in Set.Ioo ε t, ∫ y : Space3, gradNormSq gradW q y
  have hgrad_ball_le : ∀ r' : ℝ,
      ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r', gradNormSq gradW q y ≤ G_t := by
    intro r'
    have hprod_ball : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε t)).prod (volume.restrict (Metric.ball center r'))) :=
      hgrad_int_t.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hle_prod : ∫ tx : ℝ × Space3, gradNormSq gradW tx.1 tx.2
          ∂((volume.restrict (Set.Ioo ε t)).prod (volume.restrict (Metric.ball center r'))) ≤
        ∫ tx : ℝ × Space3, gradNormSq gradW tx.1 tx.2
          ∂((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) := by
      have hsub : Set.Ioo ε t ×ˢ Metric.ball center r' ⊆ Set.Ioo ε t ×ˢ (Set.univ : Set Space3) :=
        Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
      rw [Measure.prod_restrict, Measure.restrict_prod_eq_prod_univ]
      have hgrad_on : IntegrableOn (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
          (Set.Ioo ε t ×ˢ Set.univ) ((volume : Measure ℝ).prod volume) := by
        change Integrable _ (((volume : Measure ℝ).prod volume).restrict (Set.Ioo ε t ×ˢ Set.univ))
        rwa [← Measure.restrict_prod_eq_prod_univ]
      exact setIntegral_mono_set hgrad_on
        (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ h => hsub h)
    rwa [integral_prod _ hprod_ball, integral_prod _ hgrad_int_t] at hle_prod
  -- Outer set in `supCenteredEnergy` is `BddAbove`.
  have houter_bdd : BddAbove { val : ℝ | ∃ r' : ℝ, Real.sqrt t ≤ r' ∧
      val = centeredEnergy w gradW center a ε r' t } := by
    refine ⟨(Real.sqrt t) ^ (-(2 * d)) * (Mw ^ 2 + G_t), ?_⟩
    rintro val ⟨r', hr', rfl⟩
    unfold centeredEnergy
    have hr'_pos : 0 < r' := lt_of_lt_of_le hst_pos hr'
    have hpow_le : r' ^ (-(2 * d)) ≤ (Real.sqrt t) ^ (-(2 * d)) := by
      rw [Real.rpow_neg hr'_pos.le, Real.rpow_neg hst_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hst_pos _)
        (Real.rpow_le_rpow hst_pos.le hr' (by linarith))
    have hne : { val : ℝ | ∃ q ∈ Set.Icc ε t,
        val = ∫ y in Metric.ball center r', ‖(w q).1 y‖ ^ 2 }.Nonempty :=
      ⟨_, t, ⟨hεt, le_rfl⟩, rfl⟩
    have hsSup_le : sSup { val : ℝ | ∃ q ∈ Set.Icc ε t,
        val = ∫ y in Metric.ball center r', ‖(w q).1 y‖ ^ 2 } ≤ Mw ^ 2 := by
      refine csSup_le hne ?_
      rintro v ⟨q, hq, rfl⟩
      exact hinner_bd r' q hq
    have hsSup_nn : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t,
        val = ∫ y in Metric.ball center r', ‖(w q).1 y‖ ^ 2 } := by
      have hbdd_in : BddAbove { val : ℝ | ∃ q ∈ Set.Icc ε t,
          val = ∫ y in Metric.ball center r', ‖(w q).1 y‖ ^ 2 } :=
        ⟨Mw ^ 2, by rintro v ⟨q, hq, rfl⟩; exact hinner_bd r' q hq⟩
      exact le_trans (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
        (le_csSup hbdd_in ⟨t, ⟨hεt, le_rfl⟩, rfl⟩)
    have hgrad_nn : 0 ≤ ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r', gradNormSq gradW q y :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ =>
        setIntegral_nonneg measurableSet_ball fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_le : sSup { val : ℝ | ∃ q ∈ Set.Icc ε t,
        val = ∫ y in Metric.ball center r', ‖(w q).1 y‖ ^ 2 } +
        ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r', gradNormSq gradW q y ≤ Mw ^ 2 + G_t :=
      add_le_add hsSup_le (hgrad_ball_le r')
    exact mul_le_mul hpow_le hsum_le (add_nonneg hsSup_nn hgrad_nn) (Real.rpow_nonneg hst_pos.le _)
  have hce_le : centeredEnergy w gradW center a ε r t ≤ M ^ 2 :=
    le_trans (le_csSup houter_bdd ⟨r, hr, rfl⟩) hsup
  have hinner_bdd_r : BddAbove { val : ℝ | ∃ q ∈ Set.Icc ε t,
      val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } :=
    ⟨Mw ^ 2, by rintro v ⟨q, hq, rfl⟩; exact hinner_bd r q hq⟩
  have hball_le_sup : ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2 ≤
      sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } :=
    le_csSup hinner_bdd_r ⟨t, ⟨hεt, le_rfl⟩, rfl⟩
  have hgrad_nn : 0 ≤ ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ =>
      setIntegral_nonneg measurableSet_ball fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul_le : r ^ (-(2 * d)) * ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2 ≤ M ^ 2 := by
    calc r ^ (-(2 * d)) * ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2
        ≤ r ^ (-(2 * d)) * (sSup { val : ℝ | ∃ q ∈ Set.Icc ε t,
            val = ∫ y in Metric.ball center r, ‖(w q).1 y‖ ^ 2 } +
            ∫ q in Set.Ioo ε t, ∫ y in Metric.ball center r, gradNormSq gradW q y) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hr_pos.le _)
      _ = centeredEnergy w gradW center a ε r t := rfl
      _ ≤ M ^ 2 := hce_le
  have hpos_pow : 0 < r ^ (2 * d) := Real.rpow_pos_of_pos hr_pos _
  have h1 := mul_le_mul_of_nonneg_right hmul_le hpos_pow.le
  have hinv : r ^ (-(2 * d)) * r ^ (2 * d) = 1 := by
    rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
  have h2 : (r ^ (-(2 * d)) * ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2) * r ^ (2 * d) =
      ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2 := by
    calc (r ^ (-(2 * d)) * ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2) * r ^ (2 * d)
        = (r ^ (-(2 * d)) * r ^ (2 * d)) * ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2 := by ring
      _ = 1 * ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2 := by rw [hinv]
      _ = ∫ y in Metric.ball center r, ‖(w t).1 y‖ ^ 2 := one_mul _
  linarith

private lemma ennreal_tsum_zero_add (g : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, g k = g 0 + ∑' n : ℕ, g (n + 1) := by
  rw [ENNReal.tsum_eq_add_tsum_ite 0]
  congr 1
  refine tsum_eq_tsum_of_ne_zero_bij (fun n => (n : ℕ) + 1) ?_ ?_ ?_
  · intro a b h; exact Subtype.ext (Nat.succ.inj h)
  · intro k hk
    cases k with
    | zero => simp at hk
    | succ n => exact ⟨⟨n, by simpa using hk⟩, rfl⟩
  · intro n; simp

/-- Single-center dyadic annular bound on `∫ ((√q + ‖x - x0‖)⁻¹)² ‖w(x)‖² dx` using
`dyadic_annular_sum_eq` from `Section3Lyapunov.lean`. -/
private lemma dyadic_single_center_L2_bound
    {a q M : ℝ} (ha2 : a < (1 : ℝ) / 4) (hq : 0 < q) (x0 : Space3) (w : L2Field)
    (hball : ∀ r : ℝ, Real.sqrt q ≤ r →
      ∫ y in Metric.ball x0 r, ‖w y‖ ^ 2 ≤ M ^ 2 * r ^ (2 * ((1 : ℝ) / 2 + 2 * a))) :
    Integrable (fun x : Space3 => ((Real.sqrt q + ‖x - x0‖)⁻¹) ^ 2 * ‖w x‖ ^ 2) ∧
    ∫ x : Space3, ((Real.sqrt q + ‖x - x0‖)⁻¹) ^ 2 * ‖w x‖ ^ 2 ≤
      (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (((1 : ℝ) / 2 + 2 * a) - 1) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_lt1 : d < 1 := by dsimp [d]; linarith
  have hst_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have h2pow_lt : (2 : ℝ) ^ (4 * a - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (4 * a - 1) := by linarith
  let f : Space3 → ℝ := fun x => ((Real.sqrt q + ‖x - x0‖)⁻¹) ^ 2 * ‖w x‖ ^ 2
  have hf_nn : ∀ x : Space3, 0 ≤ f x := fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf_meas : AEStronglyMeasurable f volume := by
    have hc : Continuous (fun x : Space3 => ((Real.sqrt q + ‖x - x0‖)⁻¹) ^ 2) := by
      refine (Continuous.inv₀ ?_ ?_).pow 2
      · exact continuous_const.add ((continuous_id.sub continuous_const).norm)
      · intro x; exact (add_pos_of_pos_of_nonneg hst_pos (norm_nonneg _)).ne'
    exact hc.aestronglyMeasurable.mul ((Lp.memLp w).aestronglyMeasurable.norm.pow 2)
  have hw_sq_int : Integrable (fun x : Space3 => ‖w x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)
  let A : ℕ → Set Space3 := fun k =>
    match k with
    | 0 => Metric.ball x0 (Real.sqrt q)
    | n + 1 => Metric.ball x0 ((2 : ℝ) ^ (n + 1) * Real.sqrt q) \ Metric.ball x0 ((2 : ℝ) ^ n * Real.sqrt q)
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k => by
    cases k with
    | zero => exact measurableSet_ball
    | succ n => exact measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro x hxj hxk
    cases k with
    | zero => exact absurd hlt (Nat.not_lt_zero j)
    | succ n =>
      have hle : j ≤ n := Nat.lt_succ_iff.mp hlt
      have hpow_le : (2 : ℝ) ^ j * Real.sqrt q ≤ (2 : ℝ) ^ n * Real.sqrt q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hle) hst_pos.le
      have hmem_j : dist x x0 < (2 : ℝ) ^ j * Real.sqrt q := by
        cases j with
        | zero => simpa [A, Metric.mem_ball] using hxj
        | succ m => exact Metric.mem_ball.mp hxj.1
      exact hxk.2 (Metric.mem_ball.mpr (lt_of_lt_of_le hmem_j hpow_le))
  have hA_union : (⋃ k : ℕ, A k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : ∃ k : ℕ, x ∈ Metric.ball x0 ((2 : ℝ) ^ k * Real.sqrt q) := by
      rcases exists_nat_gt (dist x x0 / Real.sqrt q) with ⟨N, hN⟩
      refine ⟨N, Metric.mem_ball.mpr ?_⟩
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      have hlt1 : dist x x0 < (N : ℝ) * Real.sqrt q := (div_lt_iff₀ hst_pos).mp hN
      exact lt_of_lt_of_le hlt1 (mul_le_mul_of_nonneg_right hN_le hst_pos.le)
    classical
    let k0 := Nat.find hex
    have hk0 : x ∈ Metric.ball x0 ((2 : ℝ) ^ k0 * Real.sqrt q) := Nat.find_spec hex
    cases hk_eq : k0 with
    | zero => refine ⟨0, ?_⟩; simpa [A, hk_eq] using hk0
    | succ n => refine ⟨n + 1, ⟨by simpa [hk_eq] using hk0, Nat.find_min hex (by omega)⟩⟩
  have hA0_le : ∫⁻ x in A 0, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (M ^ 2 * q ^ (d - 1)) := by
    have hpt : ∀ x ∈ A 0, f x ≤ q⁻¹ * ‖w x‖ ^ 2 := fun x _ => by
      have h1 : (Real.sqrt q + ‖x - x0‖)⁻¹ ≤ (Real.sqrt q)⁻¹ :=
        inv_anti₀ hst_pos (by linarith [norm_nonneg (x - x0)])
      have h2 : ((Real.sqrt q + ‖x - x0‖)⁻¹) ^ 2 ≤ ((Real.sqrt q)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [norm_nonneg (x - x0)])) h1 2
      have h3 : ((Real.sqrt q)⁻¹) ^ 2 = q⁻¹ := by rw [inv_pow, Real.sq_sqrt hq.le]
      rw [h3] at h2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have hint0 : IntegrableOn f (A 0) :=
      ((hw_sq_int.const_mul q⁻¹).integrableOn).mono' hf_meas.restrict
        (by filter_upwards [ae_restrict_mem (hA_meas 0)] with x hx; rw [Real.norm_of_nonneg (hf_nn x)]; exact hpt x hx)
    rw [← ofReal_integral_eq_lintegral_ofReal hint0 (Filter.Eventually.of_forall hf_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ x in A 0, f x
        ≤ ∫ x in Metric.ball x0 (Real.sqrt q), q⁻¹ * ‖w x‖ ^ 2 :=
          setIntegral_mono_on hint0 (hw_sq_int.const_mul q⁻¹).integrableOn measurableSet_ball hpt
      _ = q⁻¹ * ∫ x in Metric.ball x0 (Real.sqrt q), ‖w x‖ ^ 2 := integral_const_mul _ _
      _ ≤ q⁻¹ * (M ^ 2 * (Real.sqrt q) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left (hball (Real.sqrt q) le_rfl) (inv_nonneg.mpr hq.le)
      _ = M ^ 2 * q ^ (d - 1) := by
          have hsqrt_pow : (Real.sqrt q) ^ (2 * d) = q ^ d := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]; congr 1; ring
          have hinv_q : q⁻¹ * q ^ d = q ^ (d - 1) := by
            rw [← Real.rpow_neg_one q, ← Real.rpow_add hq]; congr 1; ring
          rw [hsqrt_pow]; calc q⁻¹ * (M ^ 2 * q ^ d) = M ^ 2 * (q⁻¹ * q ^ d) := by ring
            _ = M ^ 2 * q ^ (d - 1) := by rw [hinv_q]
  have hAn_le : ∀ n : ℕ, ∫⁻ x in A (n + 1), ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (4 * M ^ 2 * ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) := by
    intro n
    let rn : ℝ := (2 : ℝ) ^ n * Real.sqrt q
    have hrn_pos : 0 < rn := mul_pos (pow_pos two_pos n) hst_pos
    have hrn1_ge : Real.sqrt q ≤ (2 : ℝ) ^ (n + 1) * Real.sqrt q := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ one_le_two
      nlinarith
    have hpt : ∀ x ∈ A (n + 1), f x ≤ rn ^ (-(2 : ℝ)) * ‖w x‖ ^ 2 := fun x hx => by
      have hge : rn ≤ ‖x - x0‖ := by
        have hnot := hx.2; rw [Metric.mem_ball, dist_eq_norm] at hnot; exact not_lt.mp hnot
      have h1 : (Real.sqrt q + ‖x - x0‖)⁻¹ ≤ rn⁻¹ := inv_anti₀ hrn_pos (by linarith)
      have h2 : ((Real.sqrt q + ‖x - x0‖)⁻¹) ^ 2 ≤ (rn⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [norm_nonneg (x - x0)])) h1 2
      have h3 : (rn⁻¹) ^ 2 = rn ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hrn_pos.le, Real.rpow_two, inv_pow]
      rw [h3] at h2; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have hint_n : IntegrableOn f (A (n + 1)) :=
      ((hw_sq_int.const_mul (rn ^ (-(2 : ℝ)))).integrableOn).mono' hf_meas.restrict
        (by filter_upwards [ae_restrict_mem (hA_meas (n + 1))] with x hx
            rw [Real.norm_of_nonneg (hf_nn x)]; exact hpt x hx)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall hf_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ x in A (n + 1), f x
        ≤ ∫ x in A (n + 1), rn ^ (-(2 : ℝ)) * ‖w x‖ ^ 2 :=
          setIntegral_mono_on hint_n (hw_sq_int.const_mul _).integrableOn (hA_meas (n + 1)) hpt
      _ = rn ^ (-(2 : ℝ)) * ∫ x in A (n + 1), ‖w x‖ ^ 2 := integral_const_mul _ _
      _ ≤ rn ^ (-(2 : ℝ)) * ∫ x in Metric.ball x0 ((2 : ℝ) ^ (n + 1) * Real.sqrt q), ‖w x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hw_sq_int.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall Set.sdiff_subset))
            (Real.rpow_nonneg hrn_pos.le _)
      _ ≤ rn ^ (-(2 : ℝ)) * (M ^ 2 * ((2 : ℝ) ^ (n + 1) * Real.sqrt q) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left (hball _ hrn1_ge) (Real.rpow_nonneg hrn_pos.le _)
      _ ≤ 4 * M ^ 2 * rn ^ (2 * d - 2) := by
          have hrn_eq : (2 : ℝ) ^ (n + 1) * Real.sqrt q = 2 * rn := by dsimp [rn]; rw [pow_succ]; ring
          rw [hrn_eq, Real.mul_rpow zero_le_two hrn_pos.le]
          have h2d_le : (2 : ℝ) ^ (2 * d) ≤ 4 := by
            calc (2 : ℝ) ^ (2 * d) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
              _ = 4 := by norm_num
          have hcomb : rn ^ (-(2 : ℝ)) * rn ^ (2 * d) = rn ^ (2 * d - 2) := by
            rw [← Real.rpow_add hrn_pos]; congr 1; ring
          calc rn ^ (-(2 : ℝ)) * (M ^ 2 * ((2 : ℝ) ^ (2 * d) * rn ^ (2 * d)))
              = (2 : ℝ) ^ (2 * d) * M ^ 2 * (rn ^ (-(2 : ℝ)) * rn ^ (2 * d)) := by ring
            _ = (2 : ℝ) ^ (2 * d) * M ^ 2 * rn ^ (2 * d - 2) := by rw [hcomb]
            _ ≤ 4 * M ^ 2 * rn ^ (2 * d - 2) := by
                have hnn : 0 ≤ M ^ 2 * rn ^ (2 * d - 2) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hrn_pos.le _)
                nlinarith
  have hsum_dyad : Summable (fun n : ℕ => ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) := by
    have hr_nn : 0 ≤ (2 : ℝ) ^ (4 * a - 1) := Real.rpow_nonneg zero_le_two _
    have hgeom : Summable (fun n : ℕ => ((2 : ℝ) ^ (4 * a - 1)) ^ n * q ^ (d - 1)) :=
      (summable_geometric_of_lt_one hr_nn h2pow_lt).mul_right (q ^ (d - 1))
    refine hgeom.congr fun n => ?_
    rw [Real.mul_rpow (pow_nonneg zero_le_two n) hst_pos.le]
    have h1 : ((2 : ℝ) ^ n) ^ (2 * d - 2) = ((2 : ℝ) ^ (4 * a - 1)) ^ n := by
      rw [show 2 * d - 2 = 4 * a - 1 by dsimp [d]; ring, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have h2 : (Real.sqrt q) ^ (2 * d - 2) = q ^ (d - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]; congr 1; ring
    rw [h1, h2]
  have hsum_val : ∑' n : ℕ, 4 * M ^ 2 * ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2) =
      4 * M ^ 2 * (q ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1))) := by
    rw [tsum_mul_left]; congr 1; exact dyadic_annular_sum_eq ha2 hq
  have htsum_eq : ∑' n : ℕ, ENNReal.ofReal (4 * M ^ 2 * ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) =
      ENNReal.ofReal (4 * M ^ 2 * (q ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1)))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (pow_nonneg zero_le_two n) hst_pos.le) _))
      (hsum_dyad.mul_left (4 * M ^ 2)), hsum_val]
  have hadd_val : M ^ 2 * q ^ (d - 1) + 4 * M ^ 2 * (q ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1))) =
      (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1) := by ring
  have hlint_le : ∫⁻ x : Space3, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal ((1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1)) := by
    have htsum_split : ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (f x) =
        (∫⁻ x in A 0, ENNReal.ofReal (f x)) + ∑' n : ℕ, ∫⁻ x in A (n + 1), ENNReal.ofReal (f x) :=
      ennreal_tsum_zero_add (fun k => ∫⁻ x in A k, ENNReal.ofReal (f x))
    have htsum_le : ∑' n : ℕ, ∫⁻ x in A (n + 1), ENNReal.ofReal (f x) ≤
        ∑' n : ℕ, ENNReal.ofReal (4 * M ^ 2 * ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) :=
      ENNReal.tsum_le_tsum hAn_le
    calc ∫⁻ x : Space3, ENNReal.ofReal (f x)
        = ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (f x) := by rw [hA_union, Measure.restrict_univ]
      _ = ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (f x) := lintegral_iUnion hA_meas hA_disj _
      _ = (∫⁻ x in A 0, ENNReal.ofReal (f x)) + ∑' n : ℕ, ∫⁻ x in A (n + 1), ENNReal.ofReal (f x) := htsum_split
      _ ≤ ENNReal.ofReal (M ^ 2 * q ^ (d - 1)) +
          ∑' n : ℕ, ENNReal.ofReal (4 * M ^ 2 * ((2 : ℝ) ^ n * Real.sqrt q) ^ (2 * d - 2)) :=
          add_le_add hA0_le htsum_le
      _ = ENNReal.ofReal (M ^ 2 * q ^ (d - 1)) +
          ENNReal.ofReal (4 * M ^ 2 * (q ^ (d - 1) / (1 - (2 : ℝ) ^ (4 * a - 1)))) := by rw [htsum_eq]
      _ = ENNReal.ofReal ((1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hq.le _))
            (mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hq.le _) hdenom_pos.le)), hadd_val]
  have hf_int : Integrable f := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn) hf_meas]
  calc (∫⁻ x : Space3, ENNReal.ofReal (f x)).toReal
      ≤ (ENNReal.ofReal ((1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1) :=
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Real.rpow_nonneg hq.le _))

/-- Dyadic annular bound on `∫ ‖V_b(q, x)‖² ‖w(x)‖² dx` using `dyadic_single_center_L2_bound`.
Applies to every `m : ℕ` (including `m = 0`), with constant depending on `m` and `CV`. -/
private lemma dyadic_V_mul_w_L2_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) {a CV q M : ℝ}
    (_ha_pos : 0 < a) (ha2 : a < (1 : ℝ) / 4) (hCV : 0 < CV)
    (hV_pt : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Space3,
      ‖multiApproxProfile c θ cfg b t x‖ ≤ CV * ∑ i : Fin m, (Real.sqrt t + ‖x - cfg.centers i‖)⁻¹)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (w : L2Field)
    (hball : ∀ i : Fin m, ∀ r : ℝ, Real.sqrt q ≤ r →
      ∫ y in Metric.ball (cfg.centers i) r, ‖w y‖ ^ 2 ≤ M ^ 2 * r ^ (2 * ((1 : ℝ) / 2 + 2 * a))) :
    Integrable (fun x : Space3 => ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w x‖ ^ 2) ∧
    ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w x‖ ^ 2 ≤
      CV ^ 2 * (m : ℝ) ^ 2 * (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) *
        M ^ 2 * q ^ (((1 : ℝ) / 2 + 2 * a) - 1) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hsingle := fun i : Fin m => dyadic_single_center_L2_bound ha2 hq (cfg.centers i) w (hball i)
  -- Step 2: Combine all `m` centers via Cauchy-Schwarz (`sq_sum_le_card_mul_sum_sq'`).
  have hpt_all : ∀ x : Space3,
      ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w x‖ ^ 2 ≤
        CV ^ 2 * (m : ℝ) * ∑ i : Fin m, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 * ‖w x‖ ^ 2 := by
    intro x
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hV_pt q hq hq1 x) 2
    have h2 := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin m))
      (fun i => (Real.sqrt q + ‖x - cfg.centers i‖)⁻¹)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : ‖multiApproxProfile c θ cfg b q x‖ ^ 2 ≤
        CV ^ 2 * (m : ℝ) * ∑ i : Fin m, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 := by
      calc ‖multiApproxProfile c θ cfg b q x‖ ^ 2
          ≤ (CV * ∑ i : Fin m, (Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 := h1
        _ = CV ^ 2 * (∑ i : Fin m, (Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 := by ring
        _ ≤ CV ^ 2 * ((m : ℝ) * ∑ i : Fin m, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = CV ^ 2 * (m : ℝ) * ∑ i : Fin m, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 := by ring
    calc ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w x‖ ^ 2
        ≤ (CV ^ 2 * (m : ℝ) * ∑ i : Fin m, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2) * ‖w x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = CV ^ 2 * (m : ℝ) * ∑ i : Fin m, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 * ‖w x‖ ^ 2 := by
          rw [mul_assoc, Finset.sum_mul]
  have hdom_int : Integrable (fun x : Space3 =>
      CV ^ 2 * (m : ℝ) * ∑ i : Fin m, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 * ‖w x‖ ^ 2) :=
    (integrable_finsetSum _ fun i _ => (hsingle i).1).const_mul _
  have hV_cont_q : Continuous (multiApproxProfile c θ cfg b q) := by
    have hpair : Continuous (fun x : Space3 => (q, x)) := continuous_const.prodMk continuous_id
    simpa [Function.comp_def] using
      (multiApproxProfile_contDiffOn_spacetime c θ cfg b).continuousOn.comp_continuous hpair fun x => ⟨hq, Set.mem_univ x⟩
  have hlhs_meas : AEStronglyMeasurable (fun x : Space3 => ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w x‖ ^ 2) volume :=
    (hV_cont_q.norm.pow 2).aestronglyMeasurable.mul ((Lp.memLp w).aestronglyMeasurable.norm.pow 2)
  have hlhs_int : Integrable (fun x : Space3 => ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w x‖ ^ 2) :=
    hdom_int.mono' hlhs_meas (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hpt_all x)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w x‖ ^ 2
      ≤ ∫ x : Space3, CV ^ 2 * (m : ℝ) * ∑ i : Fin m, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 * ‖w x‖ ^ 2 :=
        integral_mono hlhs_int hdom_int hpt_all
    _ = CV ^ 2 * (m : ℝ) * ∑ i : Fin m, ∫ x : Space3, ((Real.sqrt q + ‖x - cfg.centers i‖)⁻¹) ^ 2 * ‖w x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (hsingle i).1]
    _ ≤ CV ^ 2 * (m : ℝ) * ∑ _i : Fin m, ((1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hsingle i).2) (by positivity)
    _ = CV ^ 2 * (m : ℝ) ^ 2 * (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1))) * M ^ 2 * q ^ (d - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Sharp Section 6 energy bound for regularized solutions of Eq. (8) under the bootstrap
hypothesis `supCenteredEnergy ≤ M²`:
`‖w(t)‖² + ∫_ε^t ∫ |∇w|² ≤ ‖w0‖² + C_E (M² t^d + t)` with `C_E` independent of `(M, ε, h, T0, w0, w)`. -/
private lemma regularized_energy_sharp_bound
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ (ker : MollifierKernel) (M ε h T0 : ℝ) (w0 : EnergySpace)
        (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        0 < M → 0 < ε → ε < T0 → T0 < 1 →
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
          w0 ε h w gradW p →
        (∀ i : Fin m, ∀ t ∈ Set.Icc ε T0,
          supCenteredEnergy w gradW (cfg.centers i) a ε t ≤ M ^ 2) →
        ∀ t ∈ Set.Icc ε T0,
          ‖w t‖ ^ 2 + ∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq gradW q x ≤
            ‖w0‖ ^ 2 + C_E * (M ^ 2 * t ^ ((1 : ℝ) / 2 + 2 * a) + t) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have ha_pos : 0 < a := lt_of_le_of_lt (by linarith [c.lam_bounds.1] : (0 : ℝ) ≤ c.lam) ha1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have h2pow_lt : (2 : ℝ) ^ (4 * a - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (4 * a - 1) := by linarith
  rcases multiApproxProfile_pointwise_bound c θ cfg b with ⟨CV, hCV, _, hV_pt⟩
  rcases multiDefectTensor_L2_bound c θ cfg b with ⟨CD, hCD, hD_slice, hD_st⟩
  let C_dyad : ℝ := CV ^ 2 * (m : ℝ) ^ 2 * (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1)))
  have hC_dyad_nn : 0 ≤ C_dyad := by positivity
  let C_E : ℝ := max (6 * C_dyad / d) (3 * CD) + 1
  have hC_E_pos : 0 < C_E := by
    have : 0 ≤ max (6 * C_dyad / d) (3 * CD) := le_trans (by positivity) (le_max_right _ _)
    dsimp [C_E]; linarith
  refine ⟨C_E, hC_E_pos, ?_⟩
  intro ker M ε h T0 w0 w gradW p hM hε hεT0 hT01 hreg hboot t ht
  have ht1 : t ≤ 1 := le_trans ht.2 hT01.le
  have ht_Icc1 : t ∈ Set.Icc ε 1 := ⟨ht.1, ht1⟩
  have hid := hreg.energy_identity t ht_Icc1
  let μ_t : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)
  let μ_1 : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)
  -- Joint measurable representative `w_rep` of `w` on `(ε, 1) × ℝ³`
  rcases energySpace_joint_rep hf hε.le (lt_trans hεT0 hT01) w hreg.continuous_H with ⟨w_rep, hw_rep_meas, hw_rep_ae⟩
  have hgrad_sq_int1 : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2) μ_1 :=
    integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq_norm (hreg.grad_memLp2 k).aestronglyMeasurable).mp (hreg.grad_memLp2 k)
  have hgrad_sq_int : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2) μ_t :=
    hgrad_sq_int1.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) le_rfl)
  have hD_sq_int1 : Integrable (fun tx : ℝ × Space3 => tensorNormSq (multiDefectTensor c θ cfg b tx.1 tx.2)) μ_1 :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq (hD_st ε hε (lt_trans hεT0 hT01) i k).aestronglyMeasurable).mp
        (hD_st ε hε (lt_trans hεT0 hT01) i k)
  have hD_sq_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (multiDefectTensor c θ cfg b tx.1 tx.2)) μ_t :=
    hD_sq_int1.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) le_rfl)
  -- `V` is bounded on `[ε, 1] × ℝ³` and `w_rep` is `MemLp 2` on `μ_t`
  have hV_st_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2) μ_t := by
    have hsub : Set.Ioo ε t ×ˢ (Set.univ : Set Space3) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      Set.prod_mono (fun q hq => lt_trans hε hq.1) Set.Subset.rfl
    have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2)
        (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε t ×ˢ Set.univ)) :=
      ((multiApproxProfile_contDiffOn_spacetime c θ cfg b).continuousOn.mono hsub).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [← Measure.restrict_prod_eq_prod_univ] at h1
  let BV : ℝ := CV * (m : ℝ) * (Real.sqrt ε)⁻¹
  have hV_unif : ∀ q ∈ Set.Ioo ε t, ∀ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ≤ BV := by
    intro q hq x
    have h1 := hV_pt q (lt_trans hε hq.1) (le_trans hq.2.le ht1) x
    have hsum : ∑ i : Fin m, (Real.sqrt q + ‖x - cfg.centers i‖)⁻¹ ≤ (m : ℝ) * (Real.sqrt ε)⁻¹ := by
      calc ∑ i : Fin m, (Real.sqrt q + ‖x - cfg.centers i‖)⁻¹
          ≤ ∑ _i : Fin m, (Real.sqrt ε)⁻¹ := Finset.sum_le_sum fun i _ =>
            inv_anti₀ (Real.sqrt_pos.mpr hε) (by linarith [Real.sqrt_le_sqrt hq.1.le, norm_nonneg (x - cfg.centers i)])
        _ = (m : ℝ) * (Real.sqrt ε)⁻¹ := by simp
    exact le_trans h1 (by dsimp [BV]; nlinarith)
  -- Show `‖V‖² * ‖w_rep‖²` is jointly `Integrable` on `μ_t`
  have hw_rep_sq_int : Integrable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μ_t := by
    have hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μ_t :=
      (hw_rep_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) le_rfl)).norm.pow 2
    rw [integrable_prod_iff hm]
    rcases isCompact_Icc.exists_bound_of_continuousOn hreg.continuous_H with ⟨Mw0, hMw0⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have hq1 : q ∈ Set.Icc ε 1 := ⟨hq.1.le, le_trans hq.2.le ht1⟩
      have h1 : Integrable (fun x : Space3 => ‖(w q).1 x‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp (w q).1).aestronglyMeasurable).mp (Lp.memLp (w q).1)
      exact h1.congr (by filter_upwards [hw_rep_ae q hq1] with x hx; rw [hx])
    · refine (integrableOn_const (C := (max Mw0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono'
        hm.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have hq1 : q ∈ Set.Icc ε 1 := ⟨hq.1.le, le_trans hq.2.le ht1⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnn : ∫ x : Space3, ‖‖w_rep q x‖ ^ 2‖ = ‖w q‖ ^ 2 := by
        have h1 : (fun x : Space3 => ‖‖w_rep q x‖ ^ 2‖) =ᵐ[volume] fun x => ‖(w q).1 x‖ ^ 2 := by
          filter_upwards [hw_rep_ae q hq1] with x hx; rw [Real.norm_of_nonneg (sq_nonneg _), hx]
        rw [integral_congr_ae h1, l2_norm_sq_eq (w q).1]; rfl
      rw [hnn]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMw0 q hq1) (le_max_left _ _)) 2
  have hVw_sq_int : Integrable (fun tx : ℝ × Space3 =>
      ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 * ‖w_rep tx.1 tx.2‖ ^ 2) μ_t := by
    refine (hw_rep_sq_int.const_mul (BV ^ 2)).mono'
      ((hV_st_meas.norm.pow 2).mul ((hw_rep_meas.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) le_rfl)).norm.pow 2)) ?_
    dsimp only [μ_t]; rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hV_unif tx.1 htx.1 tx.2) 2) (sq_nonneg _)
  -- Pointwise Young's inequality on the RHS forcing integrand
  have hpt_young : ∀ (q : ℝ) (x : Space3) (wv : Space3),
      ∑ i : Fin 3, ∑ k : Fin 3,
        (outerProd wv (multiApproxProfile c θ cfg b q x) i k
          + outerProd (multiApproxProfile c θ cfg b q x) wv i k
          + multiDefectTensor c θ cfg b q x i k) * (gradW q x k) i ≤
      (1 / 2 : ℝ) * gradNormSq gradW q x +
        3 * (‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖wv‖ ^ 2) +
        (3 / 2 : ℝ) * tensorNormSq (multiDefectTensor c θ cfg b q x) := by
    intro q x wv
    have hgrad_eq : gradNormSq gradW q x = ∑ i : Fin 3, ∑ k : Fin 3, ((gradW q x k) i) ^ 2 := by
      unfold gradNormSq; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
    have hout1 : ∑ i : Fin 3, ∑ k : Fin 3, (outerProd wv (multiApproxProfile c θ cfg b q x) i k) ^ 2 =
        ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖wv‖ ^ 2 := by
      simp only [outerProd, mul_pow]
      have hfactor : ∑ i : Fin 3, ∑ k : Fin 3, (wv i) ^ 2 * (multiApproxProfile c θ cfg b q x k) ^ 2 =
          (∑ i : Fin 3, (wv i) ^ 2) * (∑ k : Fin 3, (multiApproxProfile c θ cfg b q x k) ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hfactor, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have hout2 : ∑ i : Fin 3, ∑ k : Fin 3, (outerProd (multiApproxProfile c θ cfg b q x) wv i k) ^ 2 =
        ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖wv‖ ^ 2 := by
      simp only [outerProd, mul_pow]
      have hfactor : ∑ i : Fin 3, ∑ k : Fin 3, (multiApproxProfile c θ cfg b q x i) ^ 2 * (wv k) ^ 2 =
          (∑ i : Fin 3, (multiApproxProfile c θ cfg b q x i) ^ 2) * (∑ k : Fin 3, (wv k) ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hfactor, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hstep : ∑ i : Fin 3, ∑ k : Fin 3,
        (outerProd wv (multiApproxProfile c θ cfg b q x) i k
          + outerProd (multiApproxProfile c θ cfg b q x) wv i k
          + multiDefectTensor c θ cfg b q x i k) * (gradW q x k) i ≤
        ∑ i : Fin 3, ∑ k : Fin 3,
          ((1 / 2 : ℝ) * ((gradW q x k) i) ^ 2 +
            (3 / 2 : ℝ) * (outerProd wv (multiApproxProfile c θ cfg b q x) i k) ^ 2 +
            (3 / 2 : ℝ) * (outerProd (multiApproxProfile c θ cfg b q x) wv i k) ^ 2 +
            (3 / 2 : ℝ) * (multiDefectTensor c θ cfg b q x i k) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      set A := outerProd wv (multiApproxProfile c θ cfg b q x) i k
      set B := outerProd (multiApproxProfile c θ cfg b q x) wv i k
      set D := multiDefectTensor c θ cfg b q x i k
      set G := (gradW q x k) i
      nlinarith [sq_nonneg (A + B + D - G), sq_nonneg (A - B), sq_nonneg (B - D), sq_nonneg (D - A)]
    refine le_trans hstep ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hgrad_eq, hout1, hout2, ← tensorNormSq]
    ring_nf; linarith
  -- Integrate the Young bound on `μ_t` using `w_rep` and then pass back to `(w q).1`
  have hlhs_prod_int : Integrable (fun tx : ℝ × Space3 =>
      ∑ i : Fin 3, ∑ k : Fin 3,
        (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
          + outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
          + multiDefectTensor c θ cfg b tx.1 tx.2 i k) * (gradW tx.1 tx.2 k) i) μ_t := by
    have hdom : Integrable (fun tx : ℝ × Space3 =>
        (1 / 2 : ℝ) * gradNormSq gradW tx.1 tx.2 +
        3 * (‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 * ‖w_rep tx.1 tx.2‖ ^ 2) +
        (3 / 2 : ℝ) * tensorNormSq (multiDefectTensor c θ cfg b tx.1 tx.2)) μ_t :=
      ((hgrad_sq_int.const_mul _).add (hVw_sq_int.const_mul _)).add (hD_sq_int.const_mul _)
    have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space3 =>
        ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
            + outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
            + multiDefectTensor c θ cfg b tx.1 tx.2 i k) * (gradW tx.1 tx.2 k) i) μ_t := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      have hwm := hw_rep_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) le_rfl)
      have hgm := (hreg.grad_memLp2 k).aestronglyMeasurable.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) le_rfl)
      have hdm := (hD_st ε hε (lt_trans hεT0 hT01) i k).aestronglyMeasurable.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) le_rfl)
      have hm1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hwm).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hV_st_meas)
      have hm2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hV_st_meas).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hwm)
      exact ((hm1.add hm2).add hdm).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hgm)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun tx => ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hpt_young tx.1 tx.2 (w_rep tx.1 tx.2)⟩
    have hneg := hpt_young tx.1 tx.2 (-(w_rep tx.1 tx.2))
    -- Use `|∑ a*g| ≤ (1/2)|g|² + 3|V|²|w|² + (3/2)|D|²` directly via `abs_le` on each term
    have hgrad_eq : gradNormSq gradW tx.1 tx.2 = ∑ i : Fin 3, ∑ k : Fin 3, ((gradW tx.1 tx.2 k) i) ^ 2 := by
      unfold gradNormSq; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
    have hout1 : ∑ i : Fin 3, ∑ k : Fin 3, (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k) ^ 2 =
        ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 * ‖w_rep tx.1 tx.2‖ ^ 2 := by
      simp only [outerProd, mul_pow]
      have hf1 : ∑ i : Fin 3, ∑ k : Fin 3, (w_rep tx.1 tx.2 i) ^ 2 * (multiApproxProfile c θ cfg b tx.1 tx.2 k) ^ 2 =
          (∑ i : Fin 3, (w_rep tx.1 tx.2 i) ^ 2) * (∑ k : Fin 3, (multiApproxProfile c θ cfg b tx.1 tx.2 k) ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hf1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; ring
    have hout2 : ∑ i : Fin 3, ∑ k : Fin 3, (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k) ^ 2 =
        ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 * ‖w_rep tx.1 tx.2‖ ^ 2 := by
      simp only [outerProd, mul_pow]
      have hf1 : ∑ i : Fin 3, ∑ k : Fin 3, (multiApproxProfile c θ cfg b tx.1 tx.2 i) ^ 2 * (w_rep tx.1 tx.2 k) ^ 2 =
          (∑ i : Fin 3, (multiApproxProfile c θ cfg b tx.1 tx.2 i) ^ 2) * (∑ k : Fin 3, (w_rep tx.1 tx.2 k) ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hf1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    have hlow : ∑ i : Fin 3, ∑ k : Fin 3,
        -((1 / 2 : ℝ) * ((gradW tx.1 tx.2 k) i) ^ 2 +
          (3 / 2 : ℝ) * (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k) ^ 2 +
          (3 / 2 : ℝ) * (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k) ^ 2 +
          (3 / 2 : ℝ) * (multiDefectTensor c θ cfg b tx.1 tx.2 i k) ^ 2) ≤
        ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
            + outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
            + multiDefectTensor c θ cfg b tx.1 tx.2 i k) * (gradW tx.1 tx.2 k) i := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      set A := outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
      set B := outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
      set D := multiDefectTensor c θ cfg b tx.1 tx.2 i k
      set G := (gradW tx.1 tx.2 k) i
      nlinarith [sq_nonneg (A + B + D + G), sq_nonneg (A - B), sq_nonneg (B - D), sq_nonneg (D - A)]
    refine le_trans ?_ hlow
    simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hgrad_eq, hout1, hout2, ← tensorNormSq]
    ring_nf; linarith
  have hdom_int : Integrable (fun tx : ℝ × Space3 =>
      (1 / 2 : ℝ) * gradNormSq gradW tx.1 tx.2 +
      3 * (‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 * ‖w_rep tx.1 tx.2‖ ^ 2) +
      (3 / 2 : ℝ) * tensorNormSq (multiDefectTensor c θ cfg b tx.1 tx.2)) μ_t :=
    ((hgrad_sq_int.const_mul _).add (hVw_sq_int.const_mul _)).add (hD_sq_int.const_mul _)
  have hle_prod := integral_mono hlhs_prod_int hdom_int fun tx => hpt_young tx.1 tx.2 (w_rep tx.1 tx.2)
  rw [integral_prod _ hlhs_prod_int] at hle_prod
  have hdom_split : ∫ tx : ℝ × Space3,
      ((1 / 2 : ℝ) * gradNormSq gradW tx.1 tx.2 +
        3 * (‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 * ‖w_rep tx.1 tx.2‖ ^ 2) +
        (3 / 2 : ℝ) * tensorNormSq (multiDefectTensor c θ cfg b tx.1 tx.2)) ∂μ_t =
      (1 / 2 : ℝ) * (∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq gradW q x) +
      3 * (∫ q in Set.Ioo ε t, ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w_rep q x‖ ^ 2) +
      (3 / 2 : ℝ) * (∫ q in Set.Ioo ε t, ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b q x)) := by
    have h12 : Integrable (fun tx : ℝ × Space3 =>
        (1 / 2 : ℝ) * gradNormSq gradW tx.1 tx.2 +
        3 * (‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 * ‖w_rep tx.1 tx.2‖ ^ 2)) μ_t :=
      (hgrad_sq_int.const_mul _).add (hVw_sq_int.const_mul _)
    rw [integral_add h12 (hD_sq_int.const_mul _),
      integral_add (hgrad_sq_int.const_mul _) (hVw_sq_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod _ hgrad_sq_int, integral_prod _ hVw_sq_int, integral_prod _ hD_sq_int]
  rw [hdom_split] at hle_prod
  -- Replace `w_rep q` by `(w q).1` inside the spatial integrals for all `q ∈ Set.Ioo ε t`
  have hlhs_congr : ∫ q in Set.Ioo ε t, ∫ x : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd ((w q).1 x) (multiApproxProfile c θ cfg b q x) i k
            + outerProd (multiApproxProfile c θ cfg b q x) ((w q).1 x) i k
            + multiDefectTensor c θ cfg b q x i k) * (gradW q x k) i =
      ∫ q in Set.Ioo ε t, ∫ x : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (w_rep q x) (multiApproxProfile c θ cfg b q x) i k
            + outerProd (multiApproxProfile c θ cfg b q x) (w_rep q x) i k
            + multiDefectTensor c θ cfg b q x i k) * (gradW q x k) i := by
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
    filter_upwards [hw_rep_ae q ⟨hq.1.le, le_trans hq.2.le ht1⟩] with x hx; rw [hx]
  have hVw_congr : ∫ q in Set.Ioo ε t, ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖w_rep q x‖ ^ 2 =
      ∫ q in Set.Ioo ε t, ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(w q).1 x‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
    filter_upwards [hw_rep_ae q ⟨hq.1.le, le_trans hq.2.le ht1⟩] with x hx; rw [hx]
  rw [← hlhs_congr, hVw_congr] at hle_prod
  -- Bound the `‖V‖² ‖w‖²` integral via `dyadic_V_mul_w_L2_bound` and `∫_ε^t q^{d-1} dq ≤ t^d / d`
  have hVw_time_le : ∫ q in Set.Ioo ε t, ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(w q).1 x‖ ^ 2 ≤
      (C_dyad / d) * M ^ 2 * t ^ d := by
    have hpow_int : IntegrableOn (fun q : ℝ => C_dyad * M ^ 2 * q ^ (d - 1)) (Set.Ioo ε t) := by
      have h1 : IntervalIntegrable (fun q : ℝ => q ^ (d - 1)) volume ε t :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp h1).const_mul _
    have hle1 : ∫ q in Set.Ioo ε t, ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(w q).1 x‖ ^ 2 ≤
        ∫ q in Set.Ioo ε t, C_dyad * M ^ 2 * q ^ (d - 1) := by
      have hleft_int : IntegrableOn (fun q : ℝ => ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(w q).1 x‖ ^ 2)
          (Set.Ioo ε t) := by
        refine (hVw_sq_int.integral_prod_left).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
        exact integral_congr_ae (by filter_upwards [hw_rep_ae q ⟨hq.1.le, le_trans hq.2.le ht1⟩] with x hx; rw [hx])
      refine setIntegral_mono_on hleft_int hpow_int measurableSet_Ioo fun q hq => ?_
      have hq_pos : 0 < q := lt_trans hε hq.1
      have hq_T0 : q ∈ Set.Icc ε T0 := ⟨hq.1.le, le_trans hq.2.le ht.2⟩
      have hq1 : q ≤ 1 := le_trans hq_T0.2 hT01.le
      have hball : ∀ i : Fin m, ∀ r : ℝ, Real.sqrt q ≤ r →
          ∫ y in Metric.ball (cfg.centers i) r, ‖(w q).1 y‖ ^ 2 ≤ M ^ 2 * r ^ (2 * d) := fun i =>
        centeredEnergy_ball_le ha_pos hε hq.1.le hq1 w hreg.continuous_H gradW hreg.grad_memLp2
          (cfg.centers i) (hboot i q hq_T0)
      exact (dyadic_V_mul_w_L2_bound c θ cfg b ha_pos ha2 hCV hV_pt hq_pos hq1 (w q).1 hball).2
    have hpow_eval : ∫ q in Set.Ioo ε t, q ^ (d - 1) ≤ t ^ d / d := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < d - 1))]
      have h1 : d - 1 + 1 = d := by ring
      rw [h1]
      have hε_nn : 0 ≤ ε ^ d := Real.rpow_nonneg hε.le d
      exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
    calc ∫ q in Set.Ioo ε t, ∫ x : Space3, ‖multiApproxProfile c θ cfg b q x‖ ^ 2 * ‖(w q).1 x‖ ^ 2
        ≤ ∫ q in Set.Ioo ε t, C_dyad * M ^ 2 * q ^ (d - 1) := hle1
      _ = C_dyad * M ^ 2 * ∫ q in Set.Ioo ε t, q ^ (d - 1) := integral_const_mul _ _
      _ ≤ C_dyad * M ^ 2 * (t ^ d / d) := mul_le_mul_of_nonneg_left hpow_eval (by positivity)
      _ = (C_dyad / d) * M ^ 2 * t ^ d := by ring
  -- Bound the defect integral by `CD * t`
  have hD_time_le : ∫ q in Set.Ioo ε t, ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b q x) ≤ CD * t := by
    have hle1 : ∫ q in Set.Ioo ε t, ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b q x) ≤
        ∫ _q in Set.Ioo ε t, CD :=
      setIntegral_mono_on hD_sq_int.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo fun q hq => (hD_slice q (lt_trans hε hq.1) (le_trans hq.2.le ht1)).2
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1), smul_eq_mul] at hle1
    nlinarith
  have h1 : (6 * C_dyad / d) ≤ C_E := le_trans (le_max_left _ _) (by dsimp [C_E]; linarith)
  have h2 : (3 * CD) ≤ C_E := le_trans (le_max_right _ _) (by dsimp [C_E]; linarith)
  have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
  have htd_nn : 0 ≤ M ^ 2 * t ^ d := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht_pos.le _)
  have hcomb1 : 6 * (C_dyad / d) * M ^ 2 * t ^ d ≤ C_E * (M ^ 2 * t ^ d) := by
    have : 6 * (C_dyad / d) * M ^ 2 * t ^ d = (6 * C_dyad / d) * (M ^ 2 * t ^ d) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h1 htd_nn
  have hcomb2 : 3 * CD * t ≤ C_E * t := mul_le_mul_of_nonneg_right h2 ht_pos.le
  change ‖w t‖ ^ 2 + ∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq gradW q x ≤
    ‖w0‖ ^ 2 + C_E * (M ^ 2 * t ^ d + t)
  linarith


/-! ## Section 4A: 1D Smooth Cutoffs, Gluing at `T0`, Time-Window Pairing, `L³` Interpolation, and Hilbert Space Tools -/

/-- Explicit 1D smooth nonnegative bump supported in `[1/4, 3/4]` with unit integral. -/
private noncomputable def smoothBump1D : ℝ → ℝ :=
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  fun s => (∫ x : ℝ, b x)⁻¹ * b (s - 1 / 2)

private lemma smoothBump1D_props :
    ContDiff ℝ ∞ smoothBump1D ∧
    (∀ s : ℝ, 0 ≤ smoothBump1D s) ∧
    (∀ s : ℝ, s ≤ (1 / 4 : ℝ) → smoothBump1D s = 0) ∧
    (∀ s : ℝ, (3 / 4 : ℝ) ≤ s → smoothBump1D s = 0) ∧
    (∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s = 1) ∧
    (∫ s : ℝ, smoothBump1D s = 1) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hb_int : Integrable (b : ℝ → ℝ) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hb_pos : 0 < ∫ x : ℝ, b x := by
    have hball_pos : 0 < (volume (Metric.ball (0 : ℝ) (1 / 8))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
    have hle : ∫ x in Metric.ball (0 : ℝ) (1 / 8), (1 : ℝ) ≤ ∫ x : ℝ, b x := by
      have h1 : ∫ x in Metric.ball (0 : ℝ) (1 / 8), (1 : ℝ) =
          ∫ x in Metric.ball (0 : ℝ) (1 / 8), b x := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        exact (b.one_of_mem_closedBall (Metric.ball_subset_closedBall (by simpa [b] using hx))).symm
      rw [h1]
      exact setIntegral_le_integral hb_int (Filter.Eventually.of_forall b.nonneg')
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hle
    linarith
  have hdef : smoothBump1D = fun s => (∫ x : ℝ, b x)⁻¹ * b (s - 1 / 2) := rfl
  have hsm : ContDiff ℝ ∞ smoothBump1D := by
    rw [hdef]; exact contDiff_const.mul (b.contDiff.comp (contDiff_id.sub contDiff_const))
  have hnn : ∀ s : ℝ, 0 ≤ smoothBump1D s := fun s => by
    rw [hdef]; exact mul_nonneg (inv_nonneg.mpr hb_pos.le) (b.nonneg' _)
  have hzero_le : ∀ s : ℝ, s ≤ (1 / 4 : ℝ) → smoothBump1D s = 0 := fun s hs => by
    rw [hdef]; dsimp only
    have hdist : b.rOut ≤ dist (s - 1 / 2) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos (by linarith)]; dsimp [b]; linarith
    rw [b.zero_of_le_dist hdist, mul_zero]
  have hzero_ge : ∀ s : ℝ, (3 / 4 : ℝ) ≤ s → smoothBump1D s = 0 := fun s hs => by
    rw [hdef]; dsimp only
    have hdist : b.rOut ≤ dist (s - 1 / 2) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; dsimp [b]; linarith
    rw [b.zero_of_le_dist hdist, mul_zero]
  have hint_full : ∫ s : ℝ, smoothBump1D s = 1 := by
    rw [hdef, integral_const_mul, integral_sub_right_eq_self]
    exact inv_mul_cancel₀ hb_pos.ne'
  have hint_Ioo : ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s = 1 := by
    rw [← hint_full]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs
      rcases hs with h1 | h2
      · exact hzero_le s (by linarith)
      · exact hzero_ge s (by linarith)
  exact ⟨hsm, hnn, hzero_le, hzero_ge, hint_Ioo, hint_full⟩

/-- Smooth 1D step function: `0` on `(-∞, 1/4]`, `1` on `[3/4, ∞)`, values in `[0, 1]`,
with derivative `smoothBump1D`. -/
private noncomputable def smoothStep (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, smoothBump1D s

private lemma smoothStep_props :
    ContDiff ℝ ∞ smoothStep ∧
    (∀ t : ℝ, HasDerivAt smoothStep (smoothBump1D t) t) ∧
    (∀ t : ℝ, t ≤ (1 / 4 : ℝ) → smoothStep t = 0) ∧
    (∀ t : ℝ, (3 / 4 : ℝ) ≤ t → smoothStep t = 1) ∧
    (∀ t : ℝ, 0 ≤ smoothStep t ∧ smoothStep t ≤ 1) := by
  rcases smoothBump1D_props with ⟨hsm, hnn, hzl, hzg, hIoo, _⟩
  have hderiv : ∀ t : ℝ, HasDerivAt smoothStep (smoothBump1D t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hsm.continuous.intervalIntegrable 0 t)
      (hsm.continuous.stronglyMeasurableAtFilter _ _) hsm.continuous.continuousAt
  have hcontDiff : ContDiff ℝ ∞ smoothStep := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    have heq : deriv smoothStep = smoothBump1D := funext fun t => (hderiv t).deriv
    rwa [heq]
  have hzero : ∀ t : ℝ, t ≤ (1 / 4 : ℝ) → smoothStep t = 0 := fun t ht => by
    unfold smoothStep
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      have hs_le : s ≤ 1 / 4 := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hs; linarith [hs.2]
        · rw [Set.uIcc_of_ge ht0] at hs; linarith [hs.2]
      exact hzl s hs_le]
    exact intervalIntegral.integral_zero
  have hone : ∀ t : ℝ, (3 / 4 : ℝ) ≤ t → smoothStep t = 1 := fun t ht => by
    unfold smoothStep
    have hsplit : ∫ s in (0 : ℝ)..t, smoothBump1D s =
        (∫ s in (0 : ℝ)..1, smoothBump1D s) + (∫ s in (1 : ℝ)..t, smoothBump1D s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hsm.continuous.intervalIntegrable 0 1) (hsm.continuous.intervalIntegrable 1 t)).symm
    rw [hsplit, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hIoo]
    have hrem : ∫ s in (1 : ℝ)..t, smoothBump1D s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
        have hs_ge : 3 / 4 ≤ s := by
          rcases le_total 1 t with h1t | ht1
          · rw [Set.uIcc_of_le h1t] at hs; linarith [hs.1]
          · rw [Set.uIcc_of_ge ht1] at hs; linarith [hs.1]
        exact hzg s hs_ge]
      exact intervalIntegral.integral_zero
    rw [hrem, add_zero]
  have hbd : ∀ t : ℝ, 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := fun t => by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hzero t (by linarith)]; norm_num
    · have h1 : 0 ≤ smoothStep t := by
        unfold smoothStep
        rw [intervalIntegral.integral_of_le ht0.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s _ => hnn s
      have h2 : smoothStep t ≤ 1 := by
        rcases le_or_gt t 1 with ht1 | ht1
        · unfold smoothStep
          rw [intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo, ← hIoo]
          exact setIntegral_mono_set (hsm.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
            (Filter.Eventually.of_forall hnn)
            (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_right ht1))
        · rw [hone t (by linarith)]
      exact ⟨h1, h2⟩
  exact ⟨hcontDiff, hderiv, hzero, hone, hbd⟩

/-- Right-sided 1D bump approximation of evaluation at `t0`:
`∫_{t0}^{t0 + δ} δ⁻¹ smoothBump1D ((t - t0) / δ) * f t → f t0` as `δ ↓ 0`. -/
private lemma bump1D_eval_right_tendsto {f : ℝ → ℝ} {t0 r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Set.Icc t0 (t0 + r))) :
    Filter.Tendsto (fun δ : ℝ =>
      ∫ t in Set.Ioo t0 (t0 + δ), δ⁻¹ * smoothBump1D ((t - t0) / δ) * f t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f t0)) := by
  rcases smoothBump1D_props with ⟨hsm, hnn, _, _, hIoo, _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_at : ContinuousWithinAt f (Set.Ici t0) t0 :=
    (hf t0 ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith : t0 < t0 + r))
  rw [Metric.continuousWithinAt_iff] at hcont_at
  rcases hcont_at (ε / 2) (half_pos hε) with ⟨η, hη, hη_bd⟩
  have hmin_pos : 0 < min r η := lt_min hr hη
  filter_upwards [Ioo_mem_nhdsGT hmin_pos] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_r : δ < r := lt_of_lt_of_le hδ.2 (min_le_left r η)
  have hδ_η : δ < η := lt_of_lt_of_le hδ.2 (min_le_right r η)
  have hcov : ∫ t in Set.Ioo t0 (t0 + δ), δ⁻¹ * smoothBump1D ((t - t0) / δ) * f t =
      ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * f (t0 + δ * s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : t0 ≤ t0 + δ),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have htr := intervalIntegral.integral_comp_add_left (fun t : ℝ => δ⁻¹ * smoothBump1D ((t - t0) / δ) * f t) t0 (a := 0) (b := δ)
    simp only [add_zero, add_sub_cancel_left] at htr
    rw [← htr]
    have hassoc : ∫ x in (0 : ℝ)..δ, δ⁻¹ * smoothBump1D (x / δ) * f (t0 + x) =
        δ⁻¹ * ∫ x in (0 : ℝ)..δ, smoothBump1D (x / δ) * f (t0 + x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => mul_assoc _ _ _
    rw [hassoc]
    have hsc := intervalIntegral.integral_comp_mul_left (fun u : ℝ => smoothBump1D (u / δ) * f (t0 + u)) hδ_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsc
    rw [← hsc]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [mul_div_cancel_left₀ s hδ_pos.ne']
  rw [hcov, Real.dist_eq]
  have hf0_eq : f t0 = ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * f t0 := by
    rw [integral_mul_const, hIoo, one_mul]
  have hint1 : IntegrableOn (fun s : ℝ => smoothBump1D s * f (t0 + δ * s)) (Set.Ioo 0 1) := by
    have hc : ContinuousOn (fun s : ℝ => smoothBump1D s * f (t0 + δ * s)) (Set.Icc 0 1) :=
      hsm.continuous.continuousOn.mul (hf.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hbump_Ioo : IntegrableOn smoothBump1D (Set.Ioo 0 1) :=
    hsm.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun s : ℝ => smoothBump1D s * f t0) (Set.Ioo 0 1) :=
    hbump_Ioo.mul_const (f t0)
  rw [hf0_eq, ← integral_sub hint1 hint2]
  have hle : |∫ s in Set.Ioo (0 : ℝ) 1, (smoothBump1D s * f (t0 + δ * s) - smoothBump1D s * f t0)| ≤
      ε / 2 := by
    calc |∫ s in Set.Ioo (0 : ℝ) 1, (smoothBump1D s * f (t0 + δ * s) - smoothBump1D s * f t0)|
        ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |smoothBump1D s * f (t0 + δ * s) - smoothBump1D s * f t0| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * (ε / 2) := by
          refine setIntegral_mono_on (hint1.sub hint2).abs (hbump_Ioo.mul_const _)
            measurableSet_Ioo fun s hs => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hnn s)]
          refine mul_le_mul_of_nonneg_left ?_ (hnn s)
          have hmem : t0 + δ * s ∈ Set.Ici t0 := Set.mem_Ici.mpr (by nlinarith [hs.1, hδ_pos])
          have hdist : dist (t0 + δ * s) t0 < η := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos hδ_pos hs.1)]
            nlinarith [hs.2]
          have := hη_bd hmem hdist
          rw [Real.dist_eq] at this; exact this.le
      _ = ε / 2 := by rw [integral_mul_const, hIoo, one_mul]
  linarith

/-- Left-sided 1D bump approximation of evaluation at `t0`:
`∫_{t0 - δ}^{t0} δ⁻¹ smoothBump1D ((t - (t0 - δ)) / δ) * f t → f t0` as `δ ↓ 0`. -/
private lemma bump1D_eval_left_tendsto {f : ℝ → ℝ} {t0 r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Set.Icc (t0 - r) t0)) :
    Filter.Tendsto (fun δ : ℝ =>
      ∫ t in Set.Ioo (t0 - δ) t0, δ⁻¹ * smoothBump1D ((t - (t0 - δ)) / δ) * f t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f t0)) := by
  rcases smoothBump1D_props with ⟨hsm, hnn, _, _, hIoo, _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_at : ContinuousWithinAt f (Set.Iic t0) t0 :=
    (hf t0 ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith : t0 - r < t0))
  rw [Metric.continuousWithinAt_iff] at hcont_at
  rcases hcont_at (ε / 2) (half_pos hε) with ⟨η, hη, hη_bd⟩
  have hmin_pos : 0 < min r η := lt_min hr hη
  filter_upwards [Ioo_mem_nhdsGT hmin_pos] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_r : δ < r := lt_of_lt_of_le hδ.2 (min_le_left r η)
  have hδ_η : δ < η := lt_of_lt_of_le hδ.2 (min_le_right r η)
  have hcov : ∫ t in Set.Ioo (t0 - δ) t0, δ⁻¹ * smoothBump1D ((t - (t0 - δ)) / δ) * f t =
      ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * f (t0 - δ + δ * s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : t0 - δ ≤ t0),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have htr := intervalIntegral.integral_comp_add_left
      (fun t : ℝ => δ⁻¹ * smoothBump1D ((t - (t0 - δ)) / δ) * f t) (t0 - δ) (a := 0) (b := δ)
    simp only [add_zero, sub_add_cancel, add_sub_cancel_left] at htr
    rw [← htr]
    have hassoc : ∫ x in (0 : ℝ)..δ, δ⁻¹ * smoothBump1D (x / δ) * f (t0 - δ + x) =
        δ⁻¹ * ∫ x in (0 : ℝ)..δ, smoothBump1D (x / δ) * f (t0 - δ + x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => mul_assoc _ _ _
    rw [hassoc]
    have hsc := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => smoothBump1D (u / δ) * f (t0 - δ + u)) hδ_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsc
    rw [← hsc]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [mul_div_cancel_left₀ s hδ_pos.ne']
  rw [hcov, Real.dist_eq]
  have hf0_eq : f t0 = ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * f t0 := by
    rw [integral_mul_const, hIoo, one_mul]
  have hint1 : IntegrableOn (fun s : ℝ => smoothBump1D s * f (t0 - δ + δ * s)) (Set.Ioo 0 1) := by
    have hc : ContinuousOn (fun s : ℝ => smoothBump1D s * f (t0 - δ + δ * s)) (Set.Icc 0 1) :=
      hsm.continuous.continuousOn.mul (hf.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hbump_Ioo : IntegrableOn smoothBump1D (Set.Ioo 0 1) :=
    hsm.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun s : ℝ => smoothBump1D s * f t0) (Set.Ioo 0 1) :=
    hbump_Ioo.mul_const (f t0)
  rw [hf0_eq, ← integral_sub hint1 hint2]
  have hle : |∫ s in Set.Ioo (0 : ℝ) 1, (smoothBump1D s * f (t0 - δ + δ * s) - smoothBump1D s * f t0)| ≤
      ε / 2 := by
    calc |∫ s in Set.Ioo (0 : ℝ) 1, (smoothBump1D s * f (t0 - δ + δ * s) - smoothBump1D s * f t0)|
        ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |smoothBump1D s * f (t0 - δ + δ * s) - smoothBump1D s * f t0| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * (ε / 2) := by
          refine setIntegral_mono_on (hint1.sub hint2).abs (hbump_Ioo.mul_const _)
            measurableSet_Ioo fun s hs => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hnn s)]
          refine mul_le_mul_of_nonneg_left ?_ (hnn s)
          have hmem : t0 - δ + δ * s ∈ Set.Iic t0 := Set.mem_Iic.mpr (by nlinarith [hs.2, hδ_pos])
          have hdist : dist (t0 - δ + δ * s) t0 < η := by
            rw [Real.dist_eq]
            have hneg : t0 - δ + δ * s - t0 < 0 := by nlinarith [hs.2, hδ_pos]
            rw [abs_of_neg hneg]; nlinarith [hs.1]
          have := hη_bd hmem hdist
          rw [Real.dist_eq] at this; exact this.le
      _ = ε / 2 := by rw [integral_mul_const, hIoo, one_mul]
  linarith

/-- `EnergySpace` is a complete Hilbert space (closed subspace of `L2Field`). -/
private lemma completeSpace_energySpace : CompleteSpace EnergySpace := by
  have hclosed : IsClosed (SolenoidalSubmodule : Set L2Field) := by
    have heq : (SolenoidalSubmodule : Set L2Field) =
        ⋂ (φ : {φ : Space3 → ℝ // IsSmoothCompactScalar φ}),
          { u : L2Field | inner ℝ u
            (((continuous_gradScalar_of_smooth φ.2.1).memLp_of_hasCompactSupport
              (μ := (volume : Measure Space3)) (hasCompactSupport_gradScalar φ.2)).toLp (gradScalar φ.1)) = 0 } := by
      ext u
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
      constructor
      · intro hu φ hφ
        have hg : MemLp (gradScalar φ) 2 (volume : Measure Space3) :=
          (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
        rw [L2.inner_def]
        have hae : (fun x : Space3 => inner ℝ (u x) ((hg.toLp (gradScalar φ)) x)) =ᵐ[volume]
            fun x => inner ℝ (u x) (gradScalar φ x) := by
          filter_upwards [hg.coeFn_toLp] with x hx; rw [hx]
        rw [integral_congr_ae hae]
        exact hu φ hφ
      · intro h φ hφ
        have hg : MemLp (gradScalar φ) 2 (volume : Measure Space3) :=
          (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
        have h1 := h φ hφ
        rw [L2.inner_def] at h1
        have hae : (fun x : Space3 => inner ℝ (u x) ((hg.toLp (gradScalar φ)) x)) =ᵐ[volume]
            fun x => inner ℝ (u x) (gradScalar φ x) := by
          filter_upwards [hg.coeFn_toLp] with x hx; rw [hx]
        rwa [integral_congr_ae hae] at h1
    rw [heq]
    exact isClosed_iInter fun φ => isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact hclosed.completeSpace_coe

/-- Density of smooth compactly supported solenoidal tests in `EnergySpace`,
deduced from `hf.solenoidal_tests_separate`. -/
private lemma solenoidal_tests_dense_in_energySpace (hf : GeneralHeatAndFredholmInputs) :
    let S : Submodule ℝ EnergySpace :=
      Submodule.span ℝ { φ : EnergySpace | ∃ η : Space3 → Space3,
        IsSmoothCompactSolenoidal η ∧ (φ.1 : Space3 → Space3) =ᵐ[volume] η }
    S.topologicalClosure = ⊤ := by
  dsimp only
  have : CompleteSpace EnergySpace := completeSpace_energySpace
  let S : Submodule ℝ EnergySpace :=
    Submodule.span ℝ { φ : EnergySpace | ∃ η : Space3 → Space3,
      IsSmoothCompactSolenoidal η ∧ (φ.1 : Space3 → Space3) =ᵐ[volume] η }
  have horth : S.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    refine hf.solenoidal_tests_separate u fun η hη => ?_
    rcases solenoidal_test_to_energySpace hη with ⟨φ, hφ_ae, hφ_eq⟩
    rw [hφ_eq u, real_inner_comm]
    have hmem : φ ∈ S.topologicalClosure :=
      S.le_topologicalClosure (Submodule.subset_span ⟨η, hη, hφ_ae⟩)
    exact (Submodule.mem_orthogonal _ _).mp hu φ hmem
  have : S.topologicalClosure.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace S.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal S.topologicalClosure, horth, Submodule.bot_orthogonal_eq_top]

/-- Weak lower semicontinuity of the `L²(B)` seminorm on any measurable ball `B = Metric.ball center r`
in `EnergySpace`: if `z_k ⇀ z` weakly in `EnergySpace` and `∫_B ‖z_k‖² ≤ C` for all `k`,
then `∫_B ‖z‖² ≤ C`. -/
private lemma weak_lsc_ball_energySpace
    {z_seq : ℕ → EnergySpace} {z : EnergySpace} {center : Space3} {r C : ℝ} (hC : 0 ≤ C)
    (hweak : ∀ φ : EnergySpace, Filter.Tendsto (fun k => inner ℝ (z_seq k) φ) Filter.atTop (nhds (inner ℝ z φ)))
    (hbd : ∀ k : ℕ, ∫ y in Metric.ball center r, ‖(z_seq k).1 y‖ ^ 2 ≤ C) :
    ∫ y in Metric.ball center r, ‖z.1 y‖ ^ 2 ≤ C := by
  have : CompleteSpace EnergySpace := completeSpace_energySpace
  let B : Set Space3 := Metric.ball center r
  let zB_fun : Space3 → Space3 := B.indicator z.1
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hzB_memLp : MemLp zB_fun 2 volume := (Lp.memLp z.1).indicator hB_meas.nullMeasurableSet
  let zB_Lp : L2Field := hzB_memLp.toLp zB_fun
  have hpair_eq : ∀ v : EnergySpace,
      inner ℝ v.1 zB_Lp = ∫ y in B, inner ℝ (v.1 y) (z.1 y) := by
    intro v
    rw [L2.inner_def]
    have hae : (fun y : Space3 => inner ℝ (v.1 y) (zB_Lp y)) =ᵐ[volume]
        B.indicator (fun y => inner ℝ (v.1 y) (z.1 y)) := by
      filter_upwards [hzB_memLp.coeFn_toLp] with y hy
      rw [hy]
      by_cases hyB : y ∈ B
      · simp [zB_fun, Set.indicator_of_mem hyB]
      · simp [zB_fun, Set.indicator_of_notMem hyB]
    rw [integral_congr_ae hae, integral_indicator hB_meas]
  -- Riesz representation on `EnergySpace` for `v ↦ inner ℝ v.1 zB_Lp`
  let L : EnergySpace →L[ℝ] ℝ :=
    (innerSL ℝ zB_Lp).comp (Submodule.subtypeL SolenoidalSubmodule)
  let φB : EnergySpace := (InnerProductSpace.toDual ℝ EnergySpace).symm L
  have hφB_eq : ∀ v : EnergySpace, inner ℝ v φB = ∫ y in B, inner ℝ (v.1 y) (z.1 y) := fun v => by
    have h1 : inner ℝ φB v = L v := by
      have := (InnerProductSpace.toDual ℝ EnergySpace).apply_symm_apply L
      exact congrArg (fun f : EnergySpace →L[ℝ] ℝ => f v) this
    rw [real_inner_comm, h1]
    change inner ℝ zB_Lp v.1 = _
    rw [real_inner_comm, hpair_eq v]
  -- Cauchy-Schwarz bound on `B` for each `z_seq k`
  have hz_ball_nn : 0 ≤ ∫ y in B, ‖z.1 y‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hcs_k : ∀ k : ℕ, inner ℝ (z_seq k) φB ≤ Real.sqrt C * Real.sqrt (∫ y in B, ‖z.1 y‖ ^ 2) := by
    intro k
    rw [hφB_eq (z_seq k)]
    have hv : MemLp (z_seq k).1 2 (volume.restrict B) := (Lp.memLp (z_seq k).1).restrict B
    have hz : MemLp z.1 2 (volume.restrict B) := (Lp.memLp z.1).restrict B
    have hin : ∫ y in B, inner ℝ ((z_seq k).1 y) (z.1 y) = inner ℝ (hv.toLp _) (hz.toLp _) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hv.coeFn_toLp, hz.coeFn_toLp] with y h1 h2; rw [h1, h2, real_inner_comm]
    rw [hin]
    have h1 : inner ℝ (hv.toLp _) (hz.toLp _) ≤ ‖hv.toLp _‖ * ‖hz.toLp _‖ :=
      le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
    have hnv : ‖hv.toLp _‖ ≤ Real.sqrt C := by
      have hsq : ‖hv.toLp _‖ ^ 2 ≤ C := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae : (fun y : Space3 => inner ℝ ((hv.toLp _) y) ((hv.toLp _) y)) =ᵐ[volume.restrict B]
            fun y => ‖(z_seq k).1 y‖ ^ 2 := by
          filter_upwards [hv.coeFn_toLp] with y hy; rw [hy, real_inner_self_eq_norm_sq]
        rw [integral_congr_ae hae]; exact hbd k
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at h2
    have hnz : ‖hz.toLp _‖ = Real.sqrt (∫ y in B, ‖z.1 y‖ ^ 2) := by
      have hsq : ‖hz.toLp _‖ ^ 2 = ∫ y in B, ‖z.1 y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hz.coeFn_toLp] with y hy; rw [hy, real_inner_self_eq_norm_sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnz] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hnv (Real.sqrt_nonneg _))
  have hlim_le : inner ℝ z φB ≤ Real.sqrt C * Real.sqrt (∫ y in B, ‖z.1 y‖ ^ 2) :=
    le_of_tendsto (hweak φB) (Filter.Eventually.of_forall hcs_k)
  rw [hφB_eq z] at hlim_le
  have hz_eq : ∫ y in B, inner ℝ (z.1 y) (z.1 y) = ∫ y in B, ‖z.1 y‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun y _ => real_inner_self_eq_norm_sq _
  rw [hz_eq] at hlim_le
  set I := ∫ y in B, ‖z.1 y‖ ^ 2
  have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hz_ball_nn
  have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  nlinarith [Real.sqrt_nonneg I, Real.sqrt_nonneg C, sq_nonneg (Real.sqrt I - Real.sqrt C)]

/-- `L² ∩ L^{10/3}` interpolation for `∫ ‖f‖² ‖g‖`:
`∫ ‖f‖² ‖g‖ ≤ (∫ ‖f‖²)^{1/6} (∫ ‖f‖^{10/3})^{1/2} (∫ ‖g‖²)^{1/12} (∫ ‖g‖^{10/3})^{1/4}`. -/
private lemma integral_sq_mul_le_L2_L103 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Space3}
    (hf2 : MemLp f 2 μ) (hf10 : MemLp f ((10 : ℝ≥0∞) / 3) μ)
    (hg2 : MemLp g 2 μ) (hg10 : MemLp g ((10 : ℝ≥0∞) / 3) μ) :
    Integrable (fun x => ‖f x‖ ^ 2 * ‖g x‖) μ ∧
    ∫ x, ‖f x‖ ^ 2 * ‖g x‖ ∂μ ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) ^ ((1 : ℝ) / 6) *
      (∫ x, ‖f x‖ ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 2) *
      (∫ x, ‖g x‖ ^ 2 ∂μ) ^ ((1 : ℝ) / 12) *
      (∫ x, ‖g x‖ ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 4) := by
  have hL3 : ∀ h : α → Space3, MemLp h 2 μ → MemLp h ((10 : ℝ≥0∞) / 3) μ →
      ∫⁻ x, (‖h x‖ₑ) ^ (3 : ℝ) ∂μ ≤
        (∫⁻ x, (‖h x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) *
        (∫⁻ x, (‖h x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 4) := by
    intro h hh2 hh10
    have hconj : Real.HolderConjugate (4 : ℝ) ((4 : ℝ) / 3) := by
      constructor <;> norm_num
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (f := fun x => (‖h x‖ₑ) ^ ((1 : ℝ) / 2)) (g := fun x => (‖h x‖ₑ) ^ ((5 : ℝ) / 2))
      (hh2.aestronglyMeasurable.enorm.pow_const _) (hh2.aestronglyMeasurable.enorm.pow_const _)
    have hmul_eq : (fun x => ((fun x => (‖h x‖ₑ) ^ ((1 : ℝ) / 2)) * fun x => (‖h x‖ₑ) ^ ((5 : ℝ) / 2)) x) =
        fun x => (‖h x‖ₑ) ^ (3 : ℝ) := funext fun x => by
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.rpow_add_of_nonneg (x := ‖h x‖ₑ) (y := (1 : ℝ) / 2) (z := (5 : ℝ) / 2) (by norm_num) (by norm_num)]; norm_num
    have hp1 : (fun x => ((‖h x‖ₑ) ^ ((1 : ℝ) / 2)) ^ (4 : ℝ)) = fun x => (‖h x‖ₑ) ^ (2 : ℝ) :=
      funext fun x => by rw [← ENNReal.rpow_mul]; norm_num
    have hp2 : (fun x => ((‖h x‖ₑ) ^ ((5 : ℝ) / 2)) ^ ((4 : ℝ) / 3)) = fun x => (‖h x‖ₑ) ^ ((10 : ℝ) / 3) :=
      funext fun x => by rw [← ENNReal.rpow_mul]; norm_num
    rw [hmul_eq, hp1, hp2] at h1
    simpa [one_div_div] using h1
  have hconj2 : Real.HolderConjugate ((3 : ℝ) / 2) (3 : ℝ) := by constructor <;> norm_num
  have hfg_l := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj2
    (f := fun x => (‖f x‖ₑ) ^ (2 : ℝ)) (g := fun x => ‖g x‖ₑ)
    (hf2.aestronglyMeasurable.enorm.pow_const _) hg2.aestronglyMeasurable.enorm
  have hp_f : (fun x => ((‖f x‖ₑ) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2)) = fun x => (‖f x‖ₑ) ^ (3 : ℝ) :=
    funext fun x => by rw [← ENNReal.rpow_mul]; norm_num
  rw [hp_f] at hfg_l
  have hL3f := hL3 f hf2 hf10
  have hL3g := hL3 g hg2 hg10
  have hstep1 : ∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) * ‖g x‖ₑ ∂μ ≤
      (∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 6) *
      (∫⁻ x, (‖f x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 2) *
      (∫⁻ x, (‖g x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 12) *
      (∫⁻ x, (‖g x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 4) := by
    have h1 : (∫⁻ x, (‖f x‖ₑ) ^ (3 : ℝ) ∂μ) ^ ((2 : ℝ) / 3) ≤
        (∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 6) *
        (∫⁻ x, (‖f x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 2) := by
      calc (∫⁻ x, (‖f x‖ₑ) ^ (3 : ℝ) ∂μ) ^ ((2 : ℝ) / 3)
          ≤ ((∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) *
             (∫⁻ x, (‖f x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 4)) ^ ((2 : ℝ) / 3) :=
            ENNReal.rpow_le_rpow hL3f (by norm_num)
        _ = (∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 6) *
            (∫⁻ x, (‖f x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 2) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
    have h2 : (∫⁻ x, (‖g x‖ₑ) ^ (3 : ℝ) ∂μ) ^ ((1 : ℝ) / 3) ≤
        (∫⁻ x, (‖g x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 12) *
        (∫⁻ x, (‖g x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 4) := by
      calc (∫⁻ x, (‖g x‖ₑ) ^ (3 : ℝ) ∂μ) ^ ((1 : ℝ) / 3)
          ≤ ((∫⁻ x, (‖g x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) *
             (∫⁻ x, (‖g x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) :=
            ENNReal.rpow_le_rpow hL3g (by norm_num)
        _ = (∫⁻ x, (‖g x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 12) *
            (∫⁻ x, (‖g x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 4) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
    calc ∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) * ‖g x‖ₑ ∂μ
        ≤ (∫⁻ x, (‖f x‖ₑ) ^ (3 : ℝ) ∂μ) ^ ((2 : ℝ) / 3) * (∫⁻ x, (‖g x‖ₑ) ^ (3 : ℝ) ∂μ) ^ ((1 : ℝ) / 3) := by
          simpa [one_div_div] using hfg_l
      _ ≤ ((∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 6) *
           (∫⁻ x, (‖f x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 2)) *
          ((∫⁻ x, (‖g x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 12) *
           (∫⁻ x, (‖g x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ) ^ ((1 : ℝ) / 4)) := mul_le_mul' h1 h2
      _ = _ := by ring
  -- Convert ENNReal lintegrals to real integrals
  have htoReal_pow : ∀ (h : α → Space3) (p : ℝ), 0 < p → MemLp h (ENNReal.ofReal p) μ →
      ∫⁻ x, (‖h x‖ₑ) ^ p ∂μ = ENNReal.ofReal (∫ x, ‖h x‖ ^ p ∂μ) := by
    intro h p hp hmem
    have hint : Integrable (fun x => ‖h x‖ ^ p) μ := by
      have h1 := (integrable_norm_rpow_iff hmem.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mpr hmem
      simpa [ENNReal.toReal_ofReal hp.le] using h1
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; ext x
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  have h10_eq : ((10 : ℝ≥0∞) / 3) = ENNReal.ofReal ((10 : ℝ) / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hrf2 : ∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    have h := htoReal_pow f 2 (by norm_num) (h2_eq ▸ hf2)
    simpa only [Real.rpow_two] using h
  have hrf10 : ∫⁻ x, (‖f x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ ((10 : ℝ) / 3) ∂μ) :=
    htoReal_pow f ((10 : ℝ) / 3) (by norm_num) (h10_eq ▸ hf10)
  have hrg2 : ∫⁻ x, (‖g x‖ₑ) ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have h := htoReal_pow g 2 (by norm_num) (h2_eq ▸ hg2)
    simpa only [Real.rpow_two] using h
  have hrg10 : ∫⁻ x, (‖g x‖ₑ) ^ ((10 : ℝ) / 3) ∂μ = ENNReal.ofReal (∫ x, ‖g x‖ ^ ((10 : ℝ) / 3) ∂μ) :=
    htoReal_pow g ((10 : ℝ) / 3) (by norm_num) (h10_eq ▸ hg10)
  rw [hrf2, hrf10, hrg2, hrg10] at hstep1
  have hnn1 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hnn2 : 0 ≤ ∫ x, ‖f x‖ ^ ((10 : ℝ) / 3) ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hnn3 : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hnn4 : 0 ≤ ∫ x, ‖g x‖ ^ ((10 : ℝ) / 3) ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.ofReal_rpow_of_nonneg hnn1 (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hnn2 (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hnn3 (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hnn4 (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn1 _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hnn1 _) (Real.rpow_nonneg hnn2 _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hnn1 _) (Real.rpow_nonneg hnn2 _)) (Real.rpow_nonneg hnn3 _))] at hstep1
  have hlhs_eq : (fun x => ENNReal.ofReal (‖f x‖ ^ 2 * ‖g x‖)) = fun x => (‖f x‖ₑ) ^ (2 : ℝ) * ‖g x‖ₑ :=
    funext fun x => by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm, ← Real.rpow_two,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm]
  have hmeas : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2 * ‖g x‖) μ :=
    (hf2.aestronglyMeasurable.norm.pow 2).mul hg2.aestronglyMeasurable.norm
  have hint : Integrable (fun x => ‖f x‖ ^ 2 * ‖g x‖) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)), hlhs_eq]
    exact lt_of_le_of_lt hstep1 ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) hmeas, hlhs_eq]
  calc (∫⁻ x, (‖f x‖ₑ) ^ (2 : ℝ) * ‖g x‖ₑ ∂μ).toReal
      ≤ (ENNReal.ofReal _).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hstep1
    _ = _ := ENNReal.toReal_ofReal (by positivity)

/-- Scaling a space-time vector test `η` by a smooth function of time `χ : ℝ → ℝ`:
exact formulas for `timeDerivVec`, `laplacianVec`, `partialDerivScalar`, `divVec`. -/
private lemma test_smul_time_derivs {χ : ℝ → ℝ} {η : ℝ × Space3 → Space3}
    (hχ : ContDiff ℝ ∞ χ) (hη : ContDiff ℝ ∞ η) (q : ℝ) (x : Space3) :
    timeDerivVec (fun tx : ℝ × Space3 => χ tx.1 • η tx) q x =
      deriv χ q • η (q, x) + χ q • timeDerivVec η q x ∧
    laplacianVec (fun y => χ q • η (q, y)) x = χ q • laplacianVec (fun y => η (q, y)) x ∧
    (∀ i k : Fin 3, partialDerivScalar k (fun y => (χ q • η (q, y)) i) x =
      χ q * partialDerivScalar k (fun y => η (q, y) i) x) ∧
    divVec (fun y => χ q • η (q, y)) x = χ q * divVec (fun y => η (q, y)) x := by
  have h1 : timeDerivVec (fun tx : ℝ × Space3 => χ tx.1 • η tx) q x =
      deriv χ q • η (q, x) + χ q • timeDerivVec η q x := by
    unfold timeDerivVec
    have hd1 : HasDerivAt χ (deriv χ q) q := (hχ.differentiable (by simp) q).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => η (s, x)) (deriv (fun s : ℝ => η (s, x)) q) q :=
      ((hη.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q).hasDerivAt
    rw [add_comm]
    exact (hd1.smul hd2).deriv
  have hpd_const : ∀ (f : Space3 → ℝ) (k : Fin 3) (y : Space3), ContDiff ℝ ∞ f →
      partialDerivScalar k (fun z => χ q * f z) y = χ q * partialDerivScalar k f y := by
    intro f k y hf
    unfold partialDerivScalar
    have hfd := ((hf.differentiable (by simp) y).hasFDerivAt.const_mul (χ q)).fderiv
    rw [hfd]; rfl
  have h3 : ∀ i k : Fin 3, partialDerivScalar k (fun y => (χ q • η (q, y)) i) x =
      χ q * partialDerivScalar k (fun y => η (q, y) i) x := fun i k => by
    have hηi : ContDiff ℝ ∞ (fun y : Space3 => η (q, y) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη.comp (contDiff_const.prodMk contDiff_id))
    simpa [PiLp.smul_apply, smul_eq_mul] using hpd_const (fun y => η (q, y) i) k x hηi
  have h2 : laplacianVec (fun y => χ q • η (q, y)) x = χ q • laplacianVec (fun y => η (q, y)) x := by
    ext i
    change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => (χ q • η (q, y)) i) z) x =
      χ q * ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (q, y) i) z) x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hηi : ContDiff ℝ ∞ (fun y : Space3 => η (q, y) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη.comp (contDiff_const.prodMk contDiff_id))
    have hinner : (fun z : Space3 => partialDerivScalar k (fun y => (χ q • η (q, y)) i) z) =
        fun z => χ q * partialDerivScalar k (fun y => η (q, y) i) z := funext fun z => by
      simpa [PiLp.smul_apply, smul_eq_mul] using hpd_const (fun y => η (q, y) i) k z hηi
    rw [hinner]
    have hdk : ContDiff ℝ ∞ (fun z : Space3 => partialDerivScalar k (fun y => η (q, y) i) z) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hηi.fderiv_right (by simp))
    exact hpd_const _ k x hdk
  have h4 : divVec (fun y => χ q • η (q, y)) x = χ q * divVec (fun y => η (q, y)) x := by
    unfold divVec; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h3 i i
  exact ⟨h1, h2, h3, h4⟩

/-- Time-window distributional pairing identity: on `[a, b]`, for any `C([a, b]; H)` weak
solution `(u, F, p)` of `∂_t u - Δu + div F + ∇p = 0` (`F, p ∈ L²((a, b) × ℝ³)`) and any
smooth compact spatial test `η`, for all `s ≤ t` in `[a, b]`:
`⟨u(t), η⟩ - ⟨u(s), η⟩ = ∫_s^t ∫ (⟨u, Δ η⟩ + ∑ F_{ik} ∂_k η_i + p div η)`. -/
private lemma time_window_pairing_identity (hf : GeneralHeatAndFredholmInputs)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u : ℝ → EnergySpace) (hu_cont : ContinuousOn u (Set.Icc a b))
    (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (hF_mem : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (p : ℝ → Space3 → ℝ)
    (hp_mem : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hdist : ∀ Ψ : ℝ × Space3 → Space3,
      ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      tsupport Ψ ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) →
      ∫ q in Set.Ioo a b, ∫ x : Space3,
        (-inner ℝ ((u q).1 x) (timeDerivVec Ψ q x + laplacianVec (fun y => Ψ (q, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => Ψ (q, y) i) x
          - p q x * divVec (fun y => Ψ (q, y)) x) = 0)
    (η : Space3 → Space3) (hη : IsSmoothCompactVec η)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    (∫ x : Space3, inner ℝ ((u t).1 x) (η x)) - (∫ x : Space3, inner ℝ ((u s).1 x) (η x)) =
      ∫ q in Set.Ioo s t, ∫ x : Space3,
        (inner ℝ ((u q).1 x) (laplacianVec η x)
          + ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x
          + p q x * divVec η x) := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  rcases energySpace_joint_rep hf ha hab u hu_cont with ⟨u_rep, hu_rep_meas, hu_rep_ae⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hu_cont with ⟨Mu0, hMu0⟩
  have hu_memLp : MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) 2 μ_st := by
    refine (memLp_two_iff_integrable_sq_norm hu_rep_meas).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2) μ_st :=
      hu_rep_meas.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u q).1).aestronglyMeasurable).mp
                 (Lp.memLp (u q).1)).congr (by filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := (max Mu0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖u_rep q x‖ ^ 2‖) = fun x => ‖u_rep q x‖ ^ 2 := by
      ext x; exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖u_rep q x‖ ^ 2 = ‖(u q).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (u q).1]
      exact integral_congr_ae (by filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx])
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMu0 q (Set.Ioo_subset_Icc_self hq)) (le_max_left _ _)) 2
  have hη_L2 : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
  have hpd_sm : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hf_s =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf_s.fderiv_right (by simp))
  have hpd_supp : ∀ (f : Space3 → ℝ) (k : Fin 3), HasCompactSupport f →
      HasCompactSupport (fun y => partialDerivScalar k f y) := fun f k hf_s => by
    refine HasCompactSupport.of_support_subset_isCompact hf_s.isCompact fun x hx => ?_
    by_contra hnot
    have h0 : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (by simp [partialDerivScalar, h0.fderiv_eq])
  have hη_pd_mem : ∀ i k : Fin 3, MemLp (fun x : Space3 => partialDerivScalar k (fun y => η y i) x) 2 volume := by
    intro i k
    have hi_sm : ContDiff ℝ ∞ (fun y : Space3 => η y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1
    have hi_supp : HasCompactSupport (fun y : Space3 => η y i) := hη.2.comp_left (g := fun v : Space3 => v i) (by simp)
    exact (hpd_sm _ k hi_sm).continuous.memLp_of_hasCompactSupport (hpd_supp _ k hi_supp)
  have hη_div_mem : MemLp (divVec η) 2 volume := memLp_finsetSum Finset.univ fun i _ => hη_pd_mem i i
  have hη_lap_mem : MemLp (laplacianVec η) 2 volume := by
    have hsm_lap : ContDiff ℝ ∞ (laplacianVec η) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      have hi_sm : ContDiff ℝ ∞ (fun y : Space3 => η y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1
      change ContDiff ℝ ∞ (fun x => ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η y i) z) x)
      exact ContDiff.sum fun k _ => hpd_sm _ k (hpd_sm _ k hi_sm)
    have hsupp : HasCompactSupport (laplacianVec η) := by
      refine HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => ?_
      by_contra hnot
      have h0 : η =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply hx; ext i
      change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η y i) z) x = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η y i) z) =ᶠ[𝓝 x] 0 := by
        filter_upwards [h0.eventually_nhds] with z hz
        have hc : (fun y : Space3 => η y i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
          simpa using congrArg (fun v : Space3 => v i) hy
        simp [partialDerivScalar, hc.fderiv_eq]
      rw [partialDerivScalar, hz1.fderiv_eq]; simp
    exact hsm_lap.continuous.memLp_of_hasCompactSupport hsupp
  have hlift_vec : ∀ (v : Space3 → Space3), MemLp v 2 volume → MemLp (fun tx : ℝ × Space3 => v tx.2) 2 μ_st := by
    intro v hv
    refine (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable.comp_snd).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖v tx.2‖ ^ 2) μ_st :=
      (hv.aestronglyMeasurable.comp_snd).norm.pow 2
    rw [integrable_prod_iff hms]
    have hv_sq : Integrable (fun x : Space3 => ‖v x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    exact ⟨Filter.Eventually.of_forall fun _ => hv_sq,
      integrableOn_const (C := ∫ x : Space3, ‖‖v x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
  have hlift_real : ∀ (v : Space3 → ℝ), MemLp v 2 volume → MemLp (fun tx : ℝ × Space3 => v tx.2) 2 μ_st := by
    intro v hv
    refine (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable.comp_snd).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖v tx.2‖ ^ 2) μ_st :=
      (hv.aestronglyMeasurable.comp_snd).norm.pow 2
    rw [integrable_prod_iff hms]
    have hv_sq : Integrable (fun x : Space3 => ‖v x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    exact ⟨Filter.Eventually.of_forall fun _ => hv_sq,
      integrableOn_const (C := ∫ x : Space3, ‖‖v x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
  let f : ℝ → ℝ := fun q => ∫ x : Space3, inner ℝ ((u q).1 x) (η x)
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    have heq : f = fun q => inner ℝ (u q).1 (hη_L2.toLp η) := funext fun q => by
      dsimp [f]; rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hη_L2.coeFn_toLp] with x hx; rw [hx, real_inner_comm]
    rw [heq]
    exact (continuous_subtype_val.comp_continuousOn hu_cont).inner continuousOn_const
  let g : ℝ → ℝ := fun q => ∫ x : Space3,
    (inner ℝ ((u q).1 x) (laplacianVec η x)
      + ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x
      + p q x * divVec η x)
  have hg_prod_int : Integrable (fun tx : ℝ × Space3 =>
      inner ℝ (u_rep tx.1 tx.2) (laplacianVec η tx.2)
        + ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2
        + p tx.1 tx.2 * divVec η tx.2) μ_st := by
    have h1 : Integrable (fun tx : ℝ × Space3 => inner ℝ (u_rep tx.1 tx.2) (laplacianVec η tx.2)) μ_st :=
      (L2.integrable_inner (hu_memLp.toLp _) ((hlift_vec _ hη_lap_mem).toLp _)).congr (by
        filter_upwards [hu_memLp.coeFn_toLp, (hlift_vec _ hη_lap_mem).coeFn_toLp] with tx h1 h2
        rw [h1, h2, real_inner_comm])
    have h2 : Integrable (fun tx : ℝ × Space3 =>
        ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2) μ_st :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (hF_mem i k).integrable_mul (hlift_real _ (hη_pd_mem i k))
    have h3 : Integrable (fun tx : ℝ × Space3 => p tx.1 tx.2 * divVec η tx.2) μ_st :=
      hp_mem.integrable_mul (hlift_real _ hη_div_mem)
    exact (h1.add h2).add h3
  have hg_slice_int : ∀ᵐ q ∂(volume.restrict (Set.Ioo a b)),
      Integrable (fun x : Space3 =>
        inner ℝ ((u q).1 x) (laplacianVec η x)
          + ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x
          + p q x * divVec η x) volume := by
    filter_upwards [hg_prod_int.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with q hqi hq
    exact hqi.congr (by filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx])
  have hg_int : IntegrableOn g (Set.Ioo a b) := by
    refine hg_prod_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    refine integral_congr_ae ?_
    filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx]
  have hg_int_st : IntegrableOn g (Set.Ioo s t) :=
    hg_int.mono_set (Set.Ioo_subset_Ioo hs.1 ht.2)
  rcases smoothStep_props with ⟨hstep_sm, hstep_d, hstep_0, hstep_1, hstep_bd⟩
  rcases smoothBump1D_props with ⟨hbump_sm, hbump_nn, hbump_zl, hbump_zg, _, _⟩
  let δ : ℕ → ℝ := fun n => (t - s) / (2 * ((n : ℝ) + 2))
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ_lt : ∀ n : ℕ, 2 * δ n < t - s := fun n => by
    dsimp [δ]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 2 * ((t - s) / (2 * ((n : ℝ) + 2))) = (t - s) / ((n : ℝ) + 2) := by field_simp [hpos.ne']
    rw [h1, div_lt_iff₀ hpos]; nlinarith
  let χ : ℕ → ℝ → ℝ := fun n q =>
    smoothStep ((q - s) / δ n) * (1 - smoothStep ((q - (t - δ n)) / δ n))
  have hχ_eq : ∀ n : ℕ,
      (∫ q in Set.Ioo s (s + δ n), (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q) -
      (∫ q in Set.Ioo (t - δ n) t, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) +
      (∫ q in Set.Ioo s t, χ n q * g q) = 0 := by
    intro n
    have hχ_sm : ContDiff ℝ ∞ (χ n) :=
      (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
        (contDiff_const.sub (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
    have hχ_deriv : ∀ q : ℝ, deriv (χ n) q =
        (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) - (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) := by
      intro q
      have hd1 : HasDerivAt (fun r : ℝ => smoothStep ((r - s) / δ n))
          (smoothBump1D ((q - s) / δ n) * (1 / δ n)) q := by
        have hlin : HasDerivAt (fun r : ℝ => (r - s) / δ n) (1 / δ n) q :=
          ((hasDerivAt_id q).sub_const s).div_const (δ n)
        exact (hstep_d ((q - s) / δ n)).comp q hlin
      have hd2 : HasDerivAt (fun r : ℝ => 1 - smoothStep ((r - (t - δ n)) / δ n))
          (-(smoothBump1D ((q - (t - δ n)) / δ n) * (δ n)⁻¹)) q := by
        have hlin : HasDerivAt (fun r : ℝ => (r - (t - δ n)) / δ n) (1 / δ n) q :=
          ((hasDerivAt_id q).sub_const (t - δ n)).div_const (δ n)
        have hsub := (hasDerivAt_const q (1 : ℝ)).sub ((hstep_d ((q - (t - δ n)) / δ n)).comp q hlin)
        have hfun : ((fun _ : ℝ => (1 : ℝ)) - smoothStep ∘ fun r : ℝ => (r - (t - δ n)) / δ n) =
            fun r : ℝ => 1 - smoothStep ((r - (t - δ n)) / δ n) := rfl
        rw [hfun] at hsub
        exact hsub.congr_deriv (by ring)
      have hprod := (hd1.mul hd2).deriv
      change deriv (χ n) q = _
      have hprod' : deriv (χ n) q =
          smoothBump1D ((q - s) / δ n) * (1 / δ n) * (1 - smoothStep ((q - (t - δ n)) / δ n)) +
          smoothStep ((q - s) / δ n) * -(smoothBump1D ((q - (t - δ n)) / δ n) * (δ n)⁻¹) := hprod
      rw [hprod']
      have hterm1 : smoothBump1D ((q - s) / δ n) * (1 / δ n) * (1 - smoothStep ((q - (t - δ n)) / δ n)) =
          (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) := by
        by_cases hge : (3 / 4 : ℝ) ≤ (q - s) / δ n
        · rw [hbump_zg _ hge]; ring
        · push Not at hge
          have hq_lt : q < s + (3 / 4 : ℝ) * δ n := by
            have := (div_lt_iff₀ (hδ_pos n)).mp hge; linarith
          have hle2 : (q - (t - δ n)) / δ n ≤ 1 / 4 := by
            rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_lt n, hδ_pos n]
          rw [hstep_0 _ hle2]; ring
      have hterm2 : smoothStep ((q - s) / δ n) * -(smoothBump1D ((q - (t - δ n)) / δ n) * (δ n)⁻¹) =
          -((δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n)) := by
        by_cases hle : (q - (t - δ n)) / δ n ≤ (1 / 4 : ℝ)
        · rw [hbump_zl _ hle]; ring
        · push Not at hle
          have hq_gt : t - (3 / 4 : ℝ) * δ n < q := by
            have := (lt_div_iff₀ (hδ_pos n)).mp hle; linarith
          have hge1 : (3 / 4 : ℝ) ≤ (q - s) / δ n := by
            rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_lt n, hδ_pos n]
          rw [hstep_1 _ hge1]; ring
      rw [hterm1, hterm2]; ring
    have hχ_zero_out : ∀ q : ℝ, q ∉ Set.Icc (s + δ n / 4) (t - δ n / 4) → χ n q = 0 := by
      intro q hq
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq
      dsimp [χ]
      rcases hq with h1 | h2
      · have : (q - s) / δ n ≤ 1 / 4 := by rw [div_le_iff₀ (hδ_pos n)]; linarith
        rw [hstep_0 _ this, zero_mul]
      · have : 3 / 4 ≤ (q - (t - δ n)) / δ n := by rw [le_div_iff₀ (hδ_pos n)]; linarith
        rw [hstep_1 _ this, sub_self, mul_zero]
    let Ψ : ℝ × Space3 → Space3 := fun tx => χ n tx.1 • η tx.2
    have hΨ_sm : ContDiff ℝ ∞ Ψ := (hχ_sm.comp contDiff_fst).smul (hη.1.comp contDiff_snd)
    have hΨ_tsupp : tsupport Ψ ⊆ Set.Icc (s + δ n / 4) (t - δ n / 4) ×ˢ tsupport η := by
      refine closure_minimal ?_ (isClosed_Icc.prod (isClosed_tsupport η))
      rintro ⟨q, x⟩ hqx
      refine ⟨?_, subset_tsupport η ?_⟩
      · by_contra hnot; exact hqx (by simp [Ψ, hχ_zero_out q hnot])
      · intro hx0; exact hqx (by simp [Ψ, hx0])
    have hΨ_supp : HasCompactSupport Ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hη.2.isCompact)
        (Set.Subset.trans (subset_tsupport Ψ) hΨ_tsupp)
    have hΨ_in_ab : tsupport Ψ ⊆ Set.Ioo a b ×ˢ Set.univ := fun tx htx => by
      have hm := (hΨ_tsupp htx).1
      exact ⟨⟨by linarith [hs.1, hδ_pos n, hm.1], by linarith [ht.2, hδ_pos n, hm.2]⟩, Set.mem_univ _⟩
    have h0 := hdist Ψ hΨ_sm hΨ_supp hΨ_in_ab
    have hrew_ae : ∀ᵐ q ∂(volume.restrict (Set.Ioo a b)),
        (∫ x : Space3,
          (-inner ℝ ((u q).1 x) (timeDerivVec Ψ q x + laplacianVec (fun y => Ψ (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => Ψ (q, y) i) x
            - p q x * divVec (fun y => Ψ (q, y)) x)) =
        -(deriv (χ n) q * f q + χ n q * g q) := by
      filter_upwards [hg_slice_int] with q hgq
      have hf_int_q : Integrable (fun x : Space3 => inner ℝ ((u q).1 x) (η x)) volume :=
        (L2.integrable_inner (u q).1 (hη_L2.toLp η)).congr (by
          filter_upwards [hη_L2.coeFn_toLp] with x hx; rw [hx, real_inner_comm])
      have hpt : ∀ x : Space3,
          -inner ℝ ((u q).1 x) (timeDerivVec Ψ q x + laplacianVec (fun y => Ψ (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => Ψ (q, y) i) x
            - p q x * divVec (fun y => Ψ (q, y)) x =
          -(deriv (χ n) q * inner ℝ ((u q).1 x) (η x) +
            χ n q * (inner ℝ ((u q).1 x) (laplacianVec η x)
              + ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x
              + p q x * divVec η x)) := fun x => by
        have hη_st : ContDiff ℝ ∞ (fun tx : ℝ × Space3 => η tx.2) := hη.1.comp contDiff_snd
        have h := test_smul_time_derivs hχ_sm hη_st q x
        have htd0 : timeDerivVec (fun tx : ℝ × Space3 => η tx.2) q x = 0 := by
          unfold timeDerivVec; exact deriv_const q (η x)
        rcases h with ⟨h1, h2, h3, h4⟩
        rw [htd0, smul_zero, add_zero] at h1
        change -inner ℝ ((u q).1 x) (timeDerivVec (fun tx : ℝ × Space3 => χ n tx.1 • η tx.2) q x +
            laplacianVec (fun y => χ n q • η y) x) - _ - _ = _
        rw [h1, h2, inner_add_right, real_inner_smul_right, real_inner_smul_right, h4]
        have hsum : ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => (χ n q • η y) i) x =
            χ n q * ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [h3 i k]; ring
        rw [hsum]; ring
      simp_rw [hpt, integral_neg]
      rw [integral_add (hf_int_q.const_mul _) (hgq.const_mul _), integral_const_mul, integral_const_mul]
    rw [integral_congr_ae hrew_ae, integral_neg, neg_eq_zero] at h0
    have hfa : IntegrableOn (fun q : ℝ => (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q) (Set.Ioo a b) := by
      have hc : ContinuousOn (fun q : ℝ => (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q) (Set.Icc a b) :=
        (continuousOn_const.mul (hbump_sm.continuous.continuousOn.comp
          ((continuousOn_id.sub continuousOn_const).div_const _) fun _ _ => Set.mem_univ _)).mul hf_cont
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hfb : IntegrableOn (fun q : ℝ => (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) (Set.Ioo a b) := by
      have hc : ContinuousOn (fun q : ℝ => (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) (Set.Icc a b) :=
        (continuousOn_const.mul (hbump_sm.continuous.continuousOn.comp
          ((continuousOn_id.sub continuousOn_const).div_const _) fun _ _ => Set.mem_univ _)).mul hf_cont
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hcg : IntegrableOn (fun q : ℝ => χ n q * g q) (Set.Ioo a b) := by
      refine hg_int.norm.mono' ((hχ_sm.continuous.aestronglyMeasurable.restrict).mul hg_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      have hb1 := hstep_bd ((q - s) / δ n)
      have hb2 := hstep_bd ((q - (t - δ n)) / δ n)
      have hχ_bd : 0 ≤ χ n q ∧ χ n q ≤ 1 := ⟨mul_nonneg hb1.1 (by linarith), by nlinarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ_bd.1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hχ_bd.2
    have hfab : IntegrableOn (fun q : ℝ =>
        (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q -
        (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) (Set.Ioo a b) := hfa.sub hfb
    have hsplit : ∀ q : ℝ, deriv (χ n) q * f q + χ n q * g q =
        ((δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q -
          (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) + χ n q * g q := fun q => by
      rw [hχ_deriv q]; ring
    simp_rw [hsplit] at h0
    rw [integral_add hfab hcg, integral_sub hfa hfb] at h0
    -- Restrict each of the 3 integrals from `Ioo a b` to its support subinterval!
    have hr1 : ∫ q in Set.Ioo a b, (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q =
        ∫ q in Set.Ioo s (s + δ n), (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo hs.1 (by linarith [ht.2, hδ_lt n, hδ_pos n]))
        (Filter.Eventually.of_forall fun q hq => ?_)
      simp only [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt] at hq
      rcases hq.2 with h1 | h2
      · rw [hbump_zl _ (by rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_pos n])]; ring
      · rw [hbump_zg _ (by rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_pos n])]; ring
    have hr2 : ∫ q in Set.Ioo a b, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q =
        ∫ q in Set.Ioo (t - δ n) t, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo (by linarith [hs.1, hδ_lt n, hδ_pos n]) ht.2)
        (Filter.Eventually.of_forall fun q hq => ?_)
      simp only [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt] at hq
      rcases hq.2 with h1 | h2
      · rw [hbump_zl _ (by rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_pos n])]; ring
      · rw [hbump_zg _ (by rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_pos n])]; ring
    have hr3 : ∫ q in Set.Ioo a b, χ n q * g q = ∫ q in Set.Ioo s t, χ n q * g q := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo hs.1 ht.2)
        (Filter.Eventually.of_forall fun q hq => ?_)
      have hnot : q ∉ Set.Icc (s + δ n / 4) (t - δ n / 4) := fun hm =>
        hq.2 ⟨by linarith [hm.1, hδ_pos n], by linarith [hm.2, hδ_pos n]⟩
      rw [hχ_zero_out q hnot, zero_mul]
    rw [hr1, hr2, hr3] at h0
    exact h0
  -- Pass `n → ∞`!
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hδ_pos⟩
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, one_div, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using this
    have heq : δ = fun (n : ℕ) => ((t - s) / 2) * ((n : ℝ) + 2)⁻¹ := funext fun n => by
      dsimp [δ]; field_simp
    rw [heq]; simpa using h1.const_mul ((t - s) / 2)
  have hlim1 : Filter.Tendsto (fun n : ℕ =>
      ∫ q in Set.Ioo s (s + δ n), (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q)
      Filter.atTop (nhds (f s)) := by
    have hr : 0 < t - s := sub_pos.mpr hst_lt
    have hf_r : ContinuousOn f (Set.Icc s (s + (t - s))) := by
      rw [add_sub_cancel]; exact hf_cont.mono (Set.Icc_subset_Icc hs.1 ht.2)
    exact (bump1D_eval_right_tendsto hr hf_r).comp hδ_tendsto
  have hlim2 : Filter.Tendsto (fun n : ℕ =>
      ∫ q in Set.Ioo (t - δ n) t, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q)
      Filter.atTop (nhds (f t)) := by
    have hr : 0 < t - s := sub_pos.mpr hst_lt
    have hf_l : ContinuousOn f (Set.Icc (t - (t - s)) t) := by
      rw [sub_sub_cancel]; exact hf_cont.mono (Set.Icc_subset_Icc hs.1 ht.2)
    exact (bump1D_eval_left_tendsto hr hf_l).comp hδ_tendsto
  have hlim3 : Filter.Tendsto (fun n : ℕ => ∫ q in Set.Ioo s t, χ n q * g q)
      Filter.atTop (nhds (∫ q in Set.Ioo s t, g q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ‖g q‖) ?_ hg_int_st.norm ?_ ?_
    · intro n
      have hχ_sm : ContDiff ℝ ∞ (χ n) :=
        (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
          (contDiff_const.sub (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
      exact (hχ_sm.continuous.aestronglyMeasurable.restrict).mul hg_int_st.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      have hb1 := hstep_bd ((q - s) / δ n)
      have hb2 := hstep_bd ((q - (t - δ n)) / δ n)
      have hχ_bd : 0 ≤ χ n q ∧ χ n q ≤ 1 := ⟨mul_nonneg hb1.1 (by linarith), by nlinarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ_bd.1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hχ_bd.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have hmin : 0 < min (q - s) (t - q) := lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2)
      have hev := (tendsto_nhdsWithin_iff.mp hδ_tendsto).1.eventually (Iio_mem_nhds hmin)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have h1 : δ n < q - s := lt_of_lt_of_le hn (min_le_left _ _)
      have h2 : δ n < t - q := lt_of_lt_of_le hn (min_le_right _ _)
      have ha1 : (3 / 4 : ℝ) ≤ (q - s) / δ n := by rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_pos n]
      have ha2 : (q - (t - δ n)) / δ n ≤ 1 / 4 := by rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_pos n]
      dsimp [χ]; rw [hstep_1 _ ha1, hstep_0 _ ha2]; ring
  have hlim_all := (hlim1.sub hlim2).add hlim3
  have hzero_lim : Filter.Tendsto (fun n : ℕ =>
      (∫ q in Set.Ioo s (s + δ n), (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q) -
      (∫ q in Set.Ioo (t - δ n) t, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) +
      (∫ q in Set.Ioo s t, χ n q * g q)) Filter.atTop (nhds 0) := by
    simp_rw [hχ_eq]; exact tendsto_const_nhds
  have heq0 : f s - f t + ∫ q in Set.Ioo s t, g q = 0 := tendsto_nhds_unique hlim_all hzero_lim
  change f t - f s = ∫ q in Set.Ioo s t, g q
  linarith

/-- Gluing two distributional equations across `T0`: if `u` is continuous in `H` on `[a, ∞)`
(`0 ≤ a < T0`), with `F, p ∈ L²` separately on `(a, T0)` and `(T0, T)` for all `T > T0`, and
`(u, F, p)` obeys the distributional equation on `(a, T0)` and `(T0, ∞)`, then it obeys the
distributional equation on all of `(a, ∞)`. -/
private lemma distributional_glue_at_T0 (hf : GeneralHeatAndFredholmInputs)
    {a T0 : ℝ} (ha : 0 ≤ a) (haT0 : a < T0)
    (u : ℝ → EnergySpace) (hu_cont : ContinuousOn u (Set.Ici a))
    (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (hF_left : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo a T0)).prod (volume : Measure Space3)))
    (hF_right : ∀ T : ℝ, T0 < T → ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)))
    (p : ℝ → Space3 → ℝ)
    (hp_left : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo a T0)).prod (volume : Measure Space3)))
    (hp_right : ∀ T : ℝ, T0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)))
    (hdist_left : ∀ η : ℝ × Space3 → Space3,
      ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo a T0 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo a T0, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0)
    (hdist_right : ∀ η : ℝ × Space3 → Space3,
      ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioi T0, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0) :
    ∀ η : ℝ × Space3 → Space3,
      ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi a ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioi a, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0 := by
  intro η hη_sm hη_supp hη_tsupp
  -- Find `T > T0` such that `tsupport η ⊆ Set.Ioo a T ×ˢ Set.univ`
  have hcomp_fst : IsCompact (Prod.fst '' tsupport η) := hη_supp.isCompact.image continuous_fst
  rcases hcomp_fst.isBounded.subset_closedBall (0 : ℝ) with ⟨R_t, hRt⟩
  let T : ℝ := max (T0 + 1) (|R_t| + 1)
  have hT0T : T0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have haT : a < T := lt_trans haT0 hT0T
  have hη_in_aT : tsupport η ⊆ Set.Ioo a T ×ˢ Set.univ := fun tx htx => by
    have hgt_a : a < tx.1 := (hη_tsupp htx).1
    have hmem_ball : tx.1 ∈ Metric.closedBall (0 : ℝ) R_t := hRt ⟨tx, htx, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem_ball
    have hlt_T : tx.1 < T := lt_of_le_of_lt (le_trans (le_abs_self tx.1) (le_trans hmem_ball (le_abs_self R_t)))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    exact ⟨⟨hgt_a, hlt_T⟩, Set.mem_univ _⟩
  let μ_L : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a T0)).prod (volume : Measure Space3)
  let μ_R : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)
  rcases energySpace_joint_rep hf ha haT u (hu_cont.mono fun q hq => hq.1) with ⟨u_rep, hu_rep_meas, hu_rep_ae⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn (hu_cont.mono fun q (hq : q ∈ Set.Icc a T) => hq.1) with ⟨Mu0, hMu0⟩
  have hu_mem_sub : ∀ {s₁ s₂ : ℝ}, a ≤ s₁ → s₂ ≤ T →
      MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo s₁ s₂)).prod (volume : Measure Space3)) := by
    intro s₁ s₂ hs₁ hs₂
    have hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => u_rep tx.1 tx.2)
        ((volume.restrict (Set.Ioo s₁ s₂)).prod (volume : Measure Space3)) :=
      hu_rep_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hs₁ hs₂) le_rfl) le_rfl)
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2)
        ((volume.restrict (Set.Ioo s₁ s₂)).prod (volume : Measure Space3)) := hm.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
               have hqI : q ∈ Set.Icc a T := ⟨le_trans hs₁ hq.1.le, le_trans hq.2.le hs₂⟩
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u q).1).aestronglyMeasurable).mp
                 (Lp.memLp (u q).1)).congr (by filter_upwards [hu_rep_ae q hqI] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := (max Mu0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    have hqI : q ∈ Set.Icc a T := ⟨le_trans hs₁ hq.1.le, le_trans hq.2.le hs₂⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖u_rep q x‖ ^ 2‖) = fun x => ‖u_rep q x‖ ^ 2 := by
      ext x; exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖u_rep q x‖ ^ 2 = ‖(u q).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (u q).1]
      exact integral_congr_ae (by filter_upwards [hu_rep_ae q hqI] with x hx; rw [hx])
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMu0 q hqI) (le_max_left _ _)) 2
  -- Define `f q := ∫ x, inner ℝ ((u q).1 x) (η (q, x))` (continuous on `[a, T]`)
  let f : ℝ → ℝ := fun q => ∫ x : Space3, inner ℝ ((u q).1 x) (η (q, x))
  have hη_slice_L2 : ∀ q : ℝ, MemLp (fun x : Space3 => η (q, x)) 2 volume := fun q => by
    have hcomp_x : IsCompact (Prod.snd '' tsupport η) := hη_supp.isCompact.image continuous_snd
    have hsupp_q : HasCompactSupport (fun x : Space3 => η (q, x)) :=
      HasCompactSupport.of_support_subset_isCompact hcomp_x fun x hx =>
        ⟨(q, x), subset_tsupport η hx, rfl⟩
    exact (hη_sm.continuous.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport hsupp_q
  have hf_cont : ContinuousOn f (Set.Icc a T) := by
    -- `q ↦ (hη_slice_L2 q).toLp _` is continuous into `L2Field` by uniform continuity of `η` on compact `K_x`!
    let ηL2 : ℝ → L2Field := fun q => (hη_slice_L2 q).toLp (fun x => η (q, x))
    have hηL2_cont : Continuous ηL2 := by
      rw [Metric.continuous_iff]
      intro q₀ ε hε
      have hcomp_x : IsCompact (Prod.snd '' tsupport η) := hη_supp.isCompact.image continuous_snd
      rcases hcomp_x.isBounded.subset_closedBall (0 : Space3) with ⟨R_x, hRx⟩
      let K_x : Set Space3 := Metric.closedBall (0 : Space3) (max R_x 1)
      have hKx_fin : volume K_x < ⊤ := measure_closedBall_lt_top
      let vol_K : ℝ := (volume K_x).toReal + 1
      have hvol_pos : 0 < vol_K := by dsimp [vol_K]; positivity
      have huc : UniformContinuousOn η (Metric.closedBall q₀ 1 ×ˢ K_x) :=
        ((isCompact_closedBall q₀ 1).prod (isCompact_closedBall (0 : Space3) (max R_x 1))).uniformContinuousOn_of_continuous hη_sm.continuous.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      rcases huc (ε / Real.sqrt vol_K) (by positivity) with ⟨δ_u, hδ_u, hδ_bd⟩
      refine ⟨min 1 δ_u, lt_min zero_lt_one hδ_u, fun q hq => ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖ηL2 q - ηL2 q₀‖ ^ 2 < ε ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae : (fun x : Space3 => inner ℝ ((ηL2 q - ηL2 q₀) x) ((ηL2 q - ηL2 q₀) x)) =ᵐ[volume]
            fun x => ‖η (q, x) - η (q₀, x)‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub (ηL2 q) (ηL2 q₀), (hη_slice_L2 q).coeFn_toLp,
            (hη_slice_L2 q₀).coeFn_toLp] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]
        rw [integral_congr_ae hae]
        have hzero_out : ∀ x ∉ K_x, ‖η (q, x) - η (q₀, x)‖ ^ 2 = 0 := fun x hx => by
          have h1 : (q, x) ∉ tsupport η := fun hm => hx (by
            have hm2 := hRx ⟨(q, x), hm, rfl⟩
            exact Metric.closedBall_subset_closedBall (le_max_left R_x 1) hm2)
          have h2 : (q₀, x) ∉ tsupport η := fun hm => hx (by
            have hm2 := hRx ⟨(q₀, x), hm, rfl⟩
            exact Metric.closedBall_subset_closedBall (le_max_left R_x 1) hm2)
          rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_self, norm_zero, zero_pow two_ne_zero]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
        have hint : IntegrableOn (fun x : Space3 => ‖η (q, x) - η (q₀, x)‖ ^ 2) K_x :=
          (((hη_sm.continuous.comp (continuous_const.prodMk continuous_id)).sub
            (hη_sm.continuous.comp (continuous_const.prodMk continuous_id))).norm.pow 2).continuousOn.integrableOn_compact
            (isCompact_closedBall (0 : Space3) (max R_x 1))
        have hpt : ∀ x ∈ K_x, ‖η (q, x) - η (q₀, x)‖ ^ 2 ≤ (ε / Real.sqrt vol_K) ^ 2 := fun x hx => by
          have hd : dist (q, x) (q₀, x) < δ_u := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact lt_of_lt_of_le hq (min_le_right 1 δ_u)
          have hq1 : q ∈ Metric.closedBall q₀ 1 := Metric.mem_closedBall.mpr (le_trans hq.le (min_le_left 1 δ_u))
          have hbd := hδ_bd (q, x) ⟨hq1, hx⟩ (q₀, x) ⟨Metric.mem_closedBall_self zero_le_one, hx⟩ hd
          rw [dist_eq_norm] at hbd
          exact pow_le_pow_left₀ (norm_nonneg _) hbd.le 2
        calc ∫ x in K_x, ‖η (q, x) - η (q₀, x)‖ ^ 2
            ≤ ∫ _x in K_x, (ε / Real.sqrt vol_K) ^ 2 :=
              setIntegral_mono_on hint (integrableOn_const (hs := hKx_fin.ne)) measurableSet_closedBall hpt
          _ = (volume K_x).toReal * (ε ^ 2 / vol_K) := by
              rw [setIntegral_const, Measure.real, smul_eq_mul, div_pow, Real.sq_sqrt hvol_pos.le]
          _ < vol_K * (ε ^ 2 / vol_K) := by
              have hlt : (volume K_x).toReal < vol_K := by dsimp [vol_K]; linarith
              exact mul_lt_mul_of_pos_right hlt (by positivity)
          _ = ε ^ 2 := mul_div_cancel₀ _ hvol_pos.ne'
      nlinarith [norm_nonneg (ηL2 q - ηL2 q₀)]
    have heq : f = fun q => inner ℝ (u q).1 (ηL2 q) := funext fun q => by
      dsimp [f, ηL2]; rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hη_slice_L2 q).coeFn_toLp] with x hx; rw [hx, real_inner_comm]
    rw [heq]
    exact (continuous_subtype_val.comp_continuousOn (hu_cont.mono fun q hq => hq.1)).inner hηL2_cont.continuousOn
  -- Define the full spatial integrand `g q`
  let g : ℝ → ℝ := fun q => ∫ x : Space3,
    (-inner ℝ ((u q).1 x) (timeDerivVec η q x + laplacianVec (fun y => η (q, y)) x)
      - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η (q, y) i) x
      - p q x * divVec (fun y => η (q, y)) x)
  have hg_prod_on : ∀ (s₁ s₂ : ℝ), a ≤ s₁ → s₂ ≤ T →
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo s₁ s₂)).prod (volume : Measure Space3))) →
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo s₁ s₂)).prod (volume : Measure Space3)) →
      Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (u_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2)
        ((volume.restrict (Set.Ioo s₁ s₂)).prod (volume : Measure Space3)) := by
    intro s₁ s₂ hs₁ hs₂ hFm hpm
    have huM := hu_mem_sub hs₁ hs₂
    have htl := spacetime_test_lin_memLp2 (a := s₁) (b := s₂) hη_sm hη_supp
    have htpd := fun i k => spacetime_test_pd_memLp2 (a := s₁) (b := s₂) hη_sm hη_supp i k
    have htdiv := spacetime_test_div_memLp2 (a := s₁) (b := s₂) hη_sm hη_supp
    exact (((L2.integrable_inner (huM.toLp _) (htl.toLp _)).congr (by
      filter_upwards [huM.coeFn_toLp, htl.coeFn_toLp] with tx h1 h2; rw [h1, h2, real_inner_comm])).neg.sub
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hFm i k).integrable_mul (htpd i k))).sub
      (hpm.integrable_mul htdiv)
  have hgL_prod := hg_prod_on a T0 le_rfl hT0T.le hF_left hp_left
  have hgR_prod := hg_prod_on T0 T haT0.le le_rfl (hF_right T hT0T) (hp_right T hT0T)
  have hgL_int : IntegrableOn g (Set.Ioo a T0) := by
    refine hgL_prod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    refine integral_congr_ae ?_
    filter_upwards [hu_rep_ae q ⟨hq.1.le, le_trans hq.2.le hT0T.le⟩] with x hx; rw [hx]
  have hgR_int : IntegrableOn g (Set.Ioo T0 T) := by
    refine hgR_prod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    refine integral_congr_ae ?_
    filter_upwards [hu_rep_ae q ⟨le_trans haT0.le hq.1.le, hq.2.le⟩] with x hx; rw [hx]
  -- Left and right smooth cutoffs near `T0` with `δ n ↓ 0`
  rcases smoothStep_props with ⟨hstep_sm, hstep_d, hstep_0, hstep_1, hstep_bd⟩
  rcases smoothBump1D_props with ⟨hbump_sm, hbump_nn, hbump_zl, hbump_zg, _, _⟩
  let r0 : ℝ := min (T0 - a) (T - T0)
  have hr0_pos : 0 < r0 := lt_min (sub_pos.mpr haT0) (sub_pos.mpr hT0T)
  let δ : ℕ → ℝ := fun n => r0 / ((n : ℝ) + 2)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ_lt_L : ∀ n : ℕ, δ n < T0 - a := fun n => by
    have h1 : δ n < r0 := by dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hδ_lt_R : ∀ n : ℕ, δ n < T - T0 := fun n => by
    have h1 : δ n < r0 := by dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  let χL : ℕ → ℝ → ℝ := fun n q => 1 - smoothStep ((q - (T0 - δ n)) / δ n)
  let χR : ℕ → ℝ → ℝ := fun n q => smoothStep ((q - T0) / δ n)
  -- Left identity for each `n`
  have hL_eq : ∀ n : ℕ,
      (∫ q in Set.Ioo (T0 - δ n) T0, (δ n)⁻¹ * smoothBump1D ((q - (T0 - δ n)) / δ n) * f q) +
      (∫ q in Set.Ioo a T0, χL n q * g q) = 0 := by
    intro n
    have hχ_sm : ContDiff ℝ ∞ (χL n) :=
      contDiff_const.sub (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _))
    have hχ_d : ∀ q : ℝ, deriv (χL n) q = -((δ n)⁻¹ * smoothBump1D ((q - (T0 - δ n)) / δ n)) := fun q => by
      have hlin : HasDerivAt (fun r : ℝ => (r - (T0 - δ n)) / δ n) (1 / δ n) q :=
        ((hasDerivAt_id q).sub_const _).div_const (δ n)
      have hd : HasDerivAt (χL n) (0 - smoothBump1D ((q - (T0 - δ n)) / δ n) * (1 / δ n)) q :=
        (hasDerivAt_const q (1 : ℝ)).sub ((hstep_d _).comp q hlin)
      rw [hd.deriv]; ring
    let ηL : ℝ × Space3 → Space3 := fun tx => χL n tx.1 • η tx
    have hηL_sm : ContDiff ℝ ∞ ηL := (hχ_sm.comp contDiff_fst).smul hη_sm
    have hηL_tsupp : tsupport ηL ⊆ tsupport η ∩ (Set.Iic (T0 - δ n / 4) ×ˢ Set.univ) := by
      refine closure_minimal ?_ ((isClosed_tsupport η).inter (isClosed_Iic.prod isClosed_univ))
      rintro ⟨q, x⟩ hqx
      refine ⟨subset_tsupport η fun hx0 => hqx (by simp [ηL, hx0]), ?_, Set.mem_univ _⟩
      by_contra hnot; rw [Set.mem_Iic, not_le] at hnot
      have hge : (3 / 4 : ℝ) ≤ (q - (T0 - δ n)) / δ n := by rw [le_div_iff₀ (hδ_pos n)]; linarith
      exact hqx (by simp [ηL, χL, hstep_1 _ hge])
    have hηL_supp : HasCompactSupport ηL :=
      HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact
        (Set.Subset.trans (subset_tsupport ηL) (Set.Subset.trans hηL_tsupp Set.inter_subset_left))
    have hηL_in : tsupport ηL ⊆ Set.Ioo a T0 ×ˢ Set.univ := fun tx htx =>
      ⟨⟨(hη_tsupp (hηL_tsupp htx).1).1, by linarith [Set.mem_Iic.mp (hηL_tsupp htx).2.1, hδ_pos n]⟩, Set.mem_univ _⟩
    have h0 := hdist_left ηL hηL_sm hηL_supp hηL_in
    have hrew_ae : ∀ᵐ q ∂(volume.restrict (Set.Ioo a T0)),
        (∫ x : Space3,
          (-inner ℝ ((u q).1 x) (timeDerivVec ηL q x + laplacianVec (fun y => ηL (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => ηL (q, y) i) x
            - p q x * divVec (fun y => ηL (q, y)) x)) =
        -(deriv (χL n) q * f q) + χL n q * g q := by
      filter_upwards [hgL_prod.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with q hgi hq
      have hgq : Integrable (fun x : Space3 =>
          -inner ℝ ((u q).1 x) (timeDerivVec η q x + laplacianVec (fun y => η (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η (q, y) i) x
            - p q x * divVec (fun y => η (q, y)) x) volume :=
        hgi.congr (by filter_upwards [hu_rep_ae q ⟨hq.1.le, le_trans hq.2.le hT0T.le⟩] with x hx; rw [hx])
      have hfq : Integrable (fun x : Space3 => inner ℝ ((u q).1 x) (η (q, x))) volume :=
        (L2.integrable_inner (u q).1 ((hη_slice_L2 q).toLp _)).congr (by
          filter_upwards [(hη_slice_L2 q).coeFn_toLp] with x hx; rw [hx, real_inner_comm])
      have hpt : ∀ x : Space3,
          -inner ℝ ((u q).1 x) (timeDerivVec ηL q x + laplacianVec (fun y => ηL (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => ηL (q, y) i) x
            - p q x * divVec (fun y => ηL (q, y)) x =
          (-(deriv (χL n) q)) * inner ℝ ((u q).1 x) (η (q, x)) +
            χL n q * (-inner ℝ ((u q).1 x) (timeDerivVec η q x + laplacianVec (fun y => η (q, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η (q, y) i) x
              - p q x * divVec (fun y => η (q, y)) x) := fun x => by
        rcases test_smul_time_derivs hχ_sm hη_sm q x with ⟨h1, h2, h3, h4⟩
        change -inner ℝ ((u q).1 x) (timeDerivVec (fun tx => χL n tx.1 • η tx) q x +
            laplacianVec (fun y => χL n q • η (q, y)) x) - _ - _ = _
        rw [h1, h2, add_assoc, inner_add_right, real_inner_smul_right, ← smul_add, real_inner_smul_right, h4]
        have hsum : ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => (χL n q • η (q, y)) i) x =
            χL n q * ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η (q, y) i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [h3 i k]; ring
        rw [hsum]; ring
      simp_rw [hpt]
      rw [integral_add (hfq.const_mul _) (hgq.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [integral_congr_ae hrew_ae] at h0
    have h1i : IntegrableOn (fun q : ℝ => -(deriv (χL n) q * f q)) (Set.Ioo a T0) := by
      have hc : ContinuousOn (fun q : ℝ => -(deriv (χL n) q * f q)) (Set.Icc a T0) := by
        have heq : (fun q : ℝ => -(deriv (χL n) q * f q)) =
            fun q => (δ n)⁻¹ * smoothBump1D ((q - (T0 - δ n)) / δ n) * f q := funext fun q => by rw [hχ_d q]; ring
        rw [heq]
        exact (continuousOn_const.mul (hbump_sm.continuous.continuousOn.comp
          ((continuousOn_id.sub continuousOn_const).div_const _) fun _ _ => Set.mem_univ _)).mul
          (hf_cont.mono (Set.Icc_subset_Icc_right hT0T.le))
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have h2i : IntegrableOn (fun q : ℝ => χL n q * g q) (Set.Ioo a T0) := by
      refine hgL_int.norm.mono' ((hχ_sm.continuous.aestronglyMeasurable.restrict).mul hgL_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      have hb := hstep_bd ((q - (T0 - δ n)) / δ n)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [χL]; linarith), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (by dsimp [χL]; linarith)
    rw [integral_add h1i h2i] at h0
    have hrew1 : ∫ q in Set.Ioo a T0, -(deriv (χL n) q * f q) =
        ∫ q in Set.Ioo (T0 - δ n) T0, (δ n)⁻¹ * smoothBump1D ((q - (T0 - δ n)) / δ n) * f q := by
      have heq : (fun q : ℝ => -(deriv (χL n) q * f q)) =
          fun q => (δ n)⁻¹ * smoothBump1D ((q - (T0 - δ n)) / δ n) * f q := funext fun q => by rw [hχ_d q]; ring
      rw [heq]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo_left (by linarith [hδ_lt_L n]))
        (Filter.Eventually.of_forall fun q hq => ?_)
      simp only [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt] at hq
      rcases hq.2 with h1 | h2
      · rw [hbump_zl _ (by rw [div_le_iff₀ (hδ_pos n)]; linarith)]; ring
      · exact absurd hq.1.2 (not_lt.mpr h2)
    rwa [hrew1] at h0
  -- Right identity for each `n`
  have hR_eq : ∀ n : ℕ,
      -(∫ q in Set.Ioo T0 (T0 + δ n), (δ n)⁻¹ * smoothBump1D ((q - T0) / δ n) * f q) +
      (∫ q in Set.Ioo T0 T, χR n q * g q) = 0 := by
    intro n
    have hχ_sm : ContDiff ℝ ∞ (χR n) := hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hχ_d : ∀ q : ℝ, deriv (χR n) q = (δ n)⁻¹ * smoothBump1D ((q - T0) / δ n) := fun q => by
      have hlin : HasDerivAt (fun r : ℝ => (r - T0) / δ n) (1 / δ n) q :=
        ((hasDerivAt_id q).sub_const _).div_const (δ n)
      have hd : HasDerivAt (χR n) (smoothBump1D ((q - T0) / δ n) * (1 / δ n)) q :=
        (hstep_d _).comp q hlin
      rw [hd.deriv]; ring
    let ηR : ℝ × Space3 → Space3 := fun tx => χR n tx.1 • η tx
    have hηR_sm : ContDiff ℝ ∞ ηR := (hχ_sm.comp contDiff_fst).smul hη_sm
    have hηR_tsupp : tsupport ηR ⊆ tsupport η ∩ (Set.Ici (T0 + δ n / 4) ×ˢ Set.univ) := by
      refine closure_minimal ?_ ((isClosed_tsupport η).inter (isClosed_Ici.prod isClosed_univ))
      rintro ⟨q, x⟩ hqx
      refine ⟨subset_tsupport η fun hx0 => hqx (by simp [ηR, hx0]), ?_, Set.mem_univ _⟩
      by_contra hnot; rw [Set.mem_Ici, not_le] at hnot
      have hle : (q - T0) / δ n ≤ 1 / 4 := by rw [div_le_iff₀ (hδ_pos n)]; linarith
      exact hqx (by simp [ηR, χR, hstep_0 _ hle])
    have hηR_supp : HasCompactSupport ηR :=
      HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact
        (Set.Subset.trans (subset_tsupport ηR) (Set.Subset.trans hηR_tsupp Set.inter_subset_left))
    have hηR_in : tsupport ηR ⊆ Set.Ioi T0 ×ˢ Set.univ := fun tx htx => by
      have hq_ge : T0 + δ n / 4 ≤ tx.1 := Set.mem_Ici.mp (hηR_tsupp htx).2.1
      exact ⟨Set.mem_Ioi.mpr (by linarith [hδ_pos n]), Set.mem_univ _⟩
    have h0 := hdist_right ηR hηR_sm hηR_supp hηR_in
    -- Restrict `Ioi T0` to `Ioo T0 T` since `tsupport ηR ⊆ Ioo a T ×ˢ univ`!
    have hres_T : ∫ q in Set.Ioi T0, (∫ x : Space3,
          (-inner ℝ ((u q).1 x) (timeDerivVec ηR q x + laplacianVec (fun y => ηR (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => ηR (q, y) i) x
            - p q x * divVec (fun y => ηR (q, y)) x)) =
        ∫ q in Set.Ioo T0 T, (∫ x : Space3,
          (-inner ℝ ((u q).1 x) (timeDerivVec ηR q x + laplacianVec (fun y => ηR (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => ηR (q, y) i) x
            - p q x * divVec (fun y => ηR (q, y)) x)) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet Set.Ioo_subset_Ioi_self
        (Filter.Eventually.of_forall fun q hq => ?_)
      have hq_ge : T ≤ q := by
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioo, not_and_or, not_lt] at hq
        exact hq.2.resolve_left (not_le.mpr hq.1)
      have hzero_x : ∀ x : Space3,
          (-inner ℝ ((u q).1 x) (timeDerivVec ηR q x + laplacianVec (fun y => ηR (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => ηR (q, y) i) x
            - p q x * divVec (fun y => ηR (q, y)) x) = 0 := fun x => by
        have hnot : (q, x) ∉ tsupport ηR := fun hm =>
          not_lt.mpr hq_ge (hη_in_aT (hηR_tsupp hm).1).1.2
        have hloc : ηR =ᶠ[𝓝 (q, x)] 0 := by
          filter_upwards [(isClosed_tsupport ηR).isOpen_compl.mem_nhds hnot] with r hr
          exact image_eq_zero_of_notMem_tsupport hr
        have ht0 : timeDerivVec ηR q x = 0 := by
          unfold timeDerivVec
          have hl : (fun s : ℝ => ηR (s, x)) =ᶠ[𝓝 q] 0 :=
            (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
          rw [hl.deriv_eq]; simp
        have hsp : (fun y : Space3 => ηR (q, y)) =ᶠ[𝓝 x] 0 :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
        have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => ηR (q, y) i) x = 0 := fun i k => by
          have hc : (fun y : Space3 => ηR (q, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
            simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hc.fderiv_eq]
        have hlap0 : laplacianVec (fun y => ηR (q, y)) x = 0 := by
          ext i; change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => ηR (q, y) i) z) x = 0
          refine Finset.sum_eq_zero fun k _ => ?_
          have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => ηR (q, y) i) z) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hsp.eventually_nhds] with z hz
            have hc : (fun y : Space3 => ηR (q, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
              simpa using congrArg (fun v : Space3 => v i) hy
            simp [partialDerivScalar, hc.fderiv_eq]
          rw [partialDerivScalar, hz1.fderiv_eq]; simp
        have hdiv0 : divVec (fun y => ηR (q, y)) x = 0 := Finset.sum_eq_zero fun i _ => hpd0 i i
        simp [ht0, hlap0, hpd0, hdiv0]
      simp_rw [hzero_x, integral_zero]
    rw [hres_T] at h0
    have hrew_ae : ∀ᵐ q ∂(volume.restrict (Set.Ioo T0 T)),
        (∫ x : Space3,
          (-inner ℝ ((u q).1 x) (timeDerivVec ηR q x + laplacianVec (fun y => ηR (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => ηR (q, y) i) x
            - p q x * divVec (fun y => ηR (q, y)) x)) =
        -(deriv (χR n) q * f q) + χR n q * g q := by
      filter_upwards [hgR_prod.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with q hgi hq
      have hgq : Integrable (fun x : Space3 =>
          -inner ℝ ((u q).1 x) (timeDerivVec η q x + laplacianVec (fun y => η (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η (q, y) i) x
            - p q x * divVec (fun y => η (q, y)) x) volume :=
        hgi.congr (by filter_upwards [hu_rep_ae q ⟨le_trans haT0.le hq.1.le, hq.2.le⟩] with x hx; rw [hx])
      have hfq : Integrable (fun x : Space3 => inner ℝ ((u q).1 x) (η (q, x))) volume :=
        (L2.integrable_inner (u q).1 ((hη_slice_L2 q).toLp _)).congr (by
          filter_upwards [(hη_slice_L2 q).coeFn_toLp] with x hx; rw [hx, real_inner_comm])
      have hpt : ∀ x : Space3,
          -inner ℝ ((u q).1 x) (timeDerivVec ηR q x + laplacianVec (fun y => ηR (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => ηR (q, y) i) x
            - p q x * divVec (fun y => ηR (q, y)) x =
          (-(deriv (χR n) q)) * inner ℝ ((u q).1 x) (η (q, x)) +
            χR n q * (-inner ℝ ((u q).1 x) (timeDerivVec η q x + laplacianVec (fun y => η (q, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η (q, y) i) x
              - p q x * divVec (fun y => η (q, y)) x) := fun x => by
        rcases test_smul_time_derivs hχ_sm hη_sm q x with ⟨h1, h2, h3, h4⟩
        change -inner ℝ ((u q).1 x) (timeDerivVec (fun tx => χR n tx.1 • η tx) q x +
            laplacianVec (fun y => χR n q • η (q, y)) x) - _ - _ = _
        rw [h1, h2, add_assoc, inner_add_right, real_inner_smul_right, ← smul_add, real_inner_smul_right, h4]
        have hsum : ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => (χR n q • η (q, y)) i) x =
            χR n q * ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η (q, y) i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [h3 i k]; ring
        rw [hsum]; ring
      simp_rw [hpt]
      rw [integral_add (hfq.const_mul _) (hgq.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [integral_congr_ae hrew_ae] at h0
    have h1i : IntegrableOn (fun q : ℝ => -(deriv (χR n) q * f q)) (Set.Ioo T0 T) := by
      have hc : ContinuousOn (fun q : ℝ => -(deriv (χR n) q * f q)) (Set.Icc T0 T) := by
        have heq : (fun q : ℝ => -(deriv (χR n) q * f q)) =
            fun q => -((δ n)⁻¹ * smoothBump1D ((q - T0) / δ n) * f q) := funext fun q => by rw [hχ_d q]
        rw [heq]
        exact ((continuousOn_const.mul (hbump_sm.continuous.continuousOn.comp
          ((continuousOn_id.sub continuousOn_const).div_const _) fun _ _ => Set.mem_univ _)).mul
          (hf_cont.mono (Set.Icc_subset_Icc_left haT0.le))).neg
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have h2i : IntegrableOn (fun q : ℝ => χR n q * g q) (Set.Ioo T0 T) := by
      refine hgR_int.norm.mono' ((hχ_sm.continuous.aestronglyMeasurable.restrict).mul hgR_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      have hb := hstep_bd ((q - T0) / δ n)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hb.2
    rw [integral_add h1i h2i] at h0
    have hrew1 : ∫ q in Set.Ioo T0 T, -(deriv (χR n) q * f q) =
        -(∫ q in Set.Ioo T0 (T0 + δ n), (δ n)⁻¹ * smoothBump1D ((q - T0) / δ n) * f q) := by
      have heq : (fun q : ℝ => -(deriv (χR n) q * f q)) =
          fun q => -((δ n)⁻¹ * smoothBump1D ((q - T0) / δ n) * f q) := funext fun q => by rw [hχ_d q]
      rw [heq, integral_neg]; congr 1
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo_right (by linarith [hδ_lt_R n]))
        (Filter.Eventually.of_forall fun q hq => ?_)
      simp only [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt] at hq
      rcases hq.2 with h1 | h2
      · exact absurd hq.1.1 (not_lt.mpr h1)
      · rw [hbump_zg _ (by rw [le_div_iff₀ (hδ_pos n)]; linarith)]; ring
    rwa [hrew1] at h0
  -- Pass `n → ∞` on both sides and add!
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hδ_pos⟩
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, one_div, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using this
    have heq : δ = fun (n : ℕ) => r0 * ((n : ℝ) + 2)⁻¹ := funext fun n => by dsimp [δ]; ring
    rw [heq]; simpa using h1.const_mul r0
  have hlimL1 : Filter.Tendsto (fun n : ℕ =>
      ∫ q in Set.Ioo (T0 - δ n) T0, (δ n)⁻¹ * smoothBump1D ((q - (T0 - δ n)) / δ n) * f q)
      Filter.atTop (nhds (f T0)) := by
    have hf_l : ContinuousOn f (Set.Icc (T0 - (T0 - a)) T0) := by
      rw [sub_sub_cancel]; exact hf_cont.mono (Set.Icc_subset_Icc_right hT0T.le)
    exact (bump1D_eval_left_tendsto (sub_pos.mpr haT0) hf_l).comp hδ_tendsto
  have hlimR1 : Filter.Tendsto (fun n : ℕ =>
      ∫ q in Set.Ioo T0 (T0 + δ n), (δ n)⁻¹ * smoothBump1D ((q - T0) / δ n) * f q)
      Filter.atTop (nhds (f T0)) := by
    have hf_r : ContinuousOn f (Set.Icc T0 (T0 + (T - T0))) := by
      rw [add_sub_cancel]; exact hf_cont.mono (Set.Icc_subset_Icc_left haT0.le)
    exact (bump1D_eval_right_tendsto (sub_pos.mpr hT0T) hf_r).comp hδ_tendsto
  have hlimL2 : Filter.Tendsto (fun n : ℕ => ∫ q in Set.Ioo a T0, χL n q * g q)
      Filter.atTop (nhds (∫ q in Set.Ioo a T0, g q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ‖g q‖) ?_ hgL_int.norm ?_ ?_
    · intro n
      have hχ_sm : ContDiff ℝ ∞ (χL n) := contDiff_const.sub (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _))
      exact (hχ_sm.continuous.aestronglyMeasurable.restrict).mul hgL_int.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      have hb := hstep_bd ((q - (T0 - δ n)) / δ n)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [χL]; linarith), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (by dsimp [χL]; linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have hev := (tendsto_nhdsWithin_iff.mp hδ_tendsto).1.eventually (Iio_mem_nhds (sub_pos.mpr hq.2))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hle : (q - (T0 - δ n)) / δ n ≤ 1 / 4 := by rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_pos n]
      dsimp [χL]; rw [hstep_0 _ hle]; ring
  have hlimR2 : Filter.Tendsto (fun n : ℕ => ∫ q in Set.Ioo T0 T, χR n q * g q)
      Filter.atTop (nhds (∫ q in Set.Ioo T0 T, g q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ‖g q‖) ?_ hgR_int.norm ?_ ?_
    · intro n
      have hχ_sm : ContDiff ℝ ∞ (χR n) := hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)
      exact (hχ_sm.continuous.aestronglyMeasurable.restrict).mul hgR_int.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      have hb := hstep_bd ((q - T0) / δ n)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hb.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have hev := (tendsto_nhdsWithin_iff.mp hδ_tendsto).1.eventually (Iio_mem_nhds (sub_pos.mpr hq.1))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hge : (3 / 4 : ℝ) ≤ (q - T0) / δ n := by rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_pos n]
      dsimp [χR]; rw [hstep_1 _ hge]; ring
  have hsumL : f T0 + ∫ q in Set.Ioo a T0, g q = 0 :=
    tendsto_nhds_unique (hlimL1.add hlimL2) (by simp_rw [hL_eq]; exact tendsto_const_nhds)
  have hsumR : -f T0 + ∫ q in Set.Ioo T0 T, g q = 0 :=
    tendsto_nhds_unique (hlimR1.neg.add hlimR2) (by simp_rw [hR_eq]; exact tendsto_const_nhds)
  -- Combine `∫_{a}^{T0} g + ∫_{T0}^T g = ∫_{Ioi a} g`
  have hcombine : ∫ q in Set.Ioi a, g q = (∫ q in Set.Ioo a T0, g q) + (∫ q in Set.Ioo T0 T, g q) := by
    have hres : ∫ q in Set.Ioi a, g q = ∫ q in Set.Ioo a T, g q := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet Set.Ioo_subset_Ioi_self
        (Filter.Eventually.of_forall fun q hq => ?_)
      have hq_ge : T ≤ q := by
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioo, not_and_or, not_lt] at hq
        exact hq.2.resolve_left (not_le.mpr hq.1)
      have hzero_x : ∀ x : Space3,
          (-inner ℝ ((u q).1 x) (timeDerivVec η q x + laplacianVec (fun y => η (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η (q, y) i) x
            - p q x * divVec (fun y => η (q, y)) x) = 0 := fun x => by
        have hnot : (q, x) ∉ tsupport η := fun hm => not_lt.mpr hq_ge (hη_in_aT hm).1.2
        have hloc : η =ᶠ[𝓝 (q, x)] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with r hr
          exact image_eq_zero_of_notMem_tsupport hr
        have ht0 : timeDerivVec η q x = 0 := by
          unfold timeDerivVec
          have hl : (fun s : ℝ => η (s, x)) =ᶠ[𝓝 q] 0 :=
            (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
          rw [hl.deriv_eq]; simp
        have hsp : (fun y : Space3 => η (q, y)) =ᶠ[𝓝 x] 0 :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
        have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => η (q, y) i) x = 0 := fun i k => by
          have hc : (fun y : Space3 => η (q, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
            simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hc.fderiv_eq]
        have hlap0 : laplacianVec (fun y => η (q, y)) x = 0 := by
          ext i; change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (q, y) i) z) x = 0
          refine Finset.sum_eq_zero fun k _ => ?_
          have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η (q, y) i) z) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hsp.eventually_nhds] with z hz
            have hc : (fun y : Space3 => η (q, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
              simpa using congrArg (fun v : Space3 => v i) hy
            simp [partialDerivScalar, hc.fderiv_eq]
          rw [partialDerivScalar, hz1.fderiv_eq]; simp
        have hdiv0 : divVec (fun y => η (q, y)) x = 0 := Finset.sum_eq_zero fun i _ => hpd0 i i
        simp [ht0, hlap0, hpd0, hdiv0]
      dsimp [g]; simp_rw [hzero_x, integral_zero]
    rw [hres]
    have hdisj : Disjoint (Set.Ioo a T0) (Set.Ioo T0 T) := Set.disjoint_left.mpr fun q h1 h2 => not_lt.mpr h1.2.le h2.1
    have hunion : Set.Ioo a T0 ∪ Set.Ioo T0 T ⊆ Set.Ioo a T :=
      Set.union_subset (Set.Ioo_subset_Ioo_right hT0T.le) (Set.Ioo_subset_Ioo_left haT0.le)
    have hdiff_null : volume (Set.Ioo a T \ (Set.Ioo a T0 ∪ Set.Ioo T0 T)) = 0 := by
      have hsub : Set.Ioo a T \ (Set.Ioo a T0 ∪ Set.Ioo T0 T) ⊆ {T0} := fun q hq => by
        rw [Set.mem_sdiff, Set.mem_union, not_or] at hq
        rw [Set.mem_singleton_iff]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hq.2.1 ⟨hq.1.1, hlt⟩
        · exact hq.2.2 ⟨hgt, hq.1.2⟩
      exact measure_mono_null hsub (measure_singleton T0)
    have hset_eq : ∫ q in Set.Ioo a T, g q = ∫ q in Set.Ioo a T0 ∪ Set.Ioo T0 T, g q := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hunion ?_
      have h0 : (Set.Ioo a T \ (Set.Ioo a T0 ∪ Set.Ioo T0 T))ᶜ ∈ ae volume :=
        mem_ae_iff.mpr (by rwa [compl_compl])
      filter_upwards [h0] with q hq hmem; exact absurd hmem hq
    rw [hset_eq, setIntegral_union hdisj measurableSet_Ioo hgL_int hgR_int]
  change ∫ q in Set.Ioi a, g q = 0
  rw [hcombine]; linarith


/-! ## Section 4C: Initial Data Convergence, `L^{5/3}` Pressure & Equicontinuity, Glued Local Energy Identity -/

private lemma scale_shift_memLp2 (v : Space3 → Space3) (hv : MemLp v 2 volume)
    {r : ℝ} (hr : 0 < r) (x0 : Space3) :
    MemLp (fun x : Space3 => v (r • (x - x0))) 2 volume := by
  have h1 : MemLp (fun y : Space3 => v (r • y)) 2 volume := scale_memLp2' hr hv
  simpa [Function.comp_def] using h1.comp_measurePreserving (measurePreserving_sub_right volume x0)

private lemma scaled_shift_L2_integral (v : Space3 → Space3) (hv : MemLp v 2 volume)
    {ε a : ℝ} (hε : 0 < ε) (x0 : Space3) :
    Integrable (fun x : Space3 =>
      ‖ε ^ (a - (1 / 2 : ℝ)) • v ((Real.sqrt ε)⁻¹ • (x - x0))‖ ^ 2) ∧
    ∫ x : Space3, ‖ε ^ (a - (1 / 2 : ℝ)) • v ((Real.sqrt ε)⁻¹ • (x - x0))‖ ^ 2 =
      ε ^ ((1 : ℝ) / 2 + 2 * a) * ∫ y : Space3, ‖v y‖ ^ 2 := by
  have hsk : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hfi_mem : MemLp (fun x : Space3 => v ((Real.sqrt ε)⁻¹ • (x - x0))) 2 volume :=
    scale_shift_memLp2 v hv (inv_pos.mpr hsk) x0
  have hfi_int : Integrable (fun x : Space3 => ‖v ((Real.sqrt ε)⁻¹ • (x - x0))‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hfi_mem.aestronglyMeasurable).mp hfi_mem
  have hpt : ∀ x : Space3, ‖ε ^ (a - (1 / 2 : ℝ)) • v ((Real.sqrt ε)⁻¹ • (x - x0))‖ ^ 2 =
      (ε ^ (a - (1 / 2 : ℝ))) ^ 2 * ‖v ((Real.sqrt ε)⁻¹ • (x - x0))‖ ^ 2 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _), mul_pow]
  refine ⟨(hfi_int.const_mul _).congr (Filter.Eventually.of_forall fun x => (hpt x).symm), ?_⟩
  simp_rw [hpt, integral_const_mul]
  rw [integral_sub_right_eq_self (f := fun y : Space3 => ‖v ((Real.sqrt ε)⁻¹ • y)‖ ^ 2) x0,
      space3_smul_integral_eq' (Real.sqrt ε)⁻¹ (inv_pos.mpr hsk) (fun y => ‖v y‖ ^ 2),
      smul_eq_mul, Real.inv_rpow hsk.le, Real.rpow_neg hsk.le, inv_inv]
  have hpow_eq : (ε ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt ε) ^ (3 : ℝ) = ε ^ ((1 : ℝ) / 2 + 2 * a) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ε ^ (a - (1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1; push_cast; ring
  calc (ε ^ (a - (1 / 2 : ℝ))) ^ 2 * ((Real.sqrt ε) ^ (3 : ℝ) * ∫ y : Space3, ‖v y‖ ^ 2)
      = ((ε ^ (a - (1 / 2 : ℝ))) ^ 2 * (Real.sqrt ε) ^ (3 : ℝ)) * ∫ y : Space3, ‖v y‖ ^ 2 := by ring
    _ = ε ^ ((1 : ℝ) / 2 + 2 * a) * ∫ y : Space3, ‖v y‖ ^ 2 := by rw [hpow_eq]

/-- Strong `H`-convergence `w0_k → g` of the Proposition 5.1 initial data as `ε_k ↓ 0`. -/
private lemma initial_correction_tendsto_g
    {c : CIJPProfileData} {a : ℝ} (ha1 : c.lam < a) (sp : SpectralSplitAt c a)
    (ker : MollifierKernel) {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (ε_seq : ℕ → ℝ) (hε_pos : ∀ k, 0 < ε_seq k)
    (hε_zero : Filter.Tendsto ε_seq Filter.atTop (nhds 0))
    (f_seq : ℕ → Fin m → sp.F) (hf_bd : ∀ k i, sp.lyapNorm (f_seq k i) ≤ 2)
    (w0_seq : ℕ → EnergySpace)
    (hw0_ae : ∀ k, ((w0_seq k).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε_seq k) g.1 x +
        ∑ i : Fin m, (ε_seq k) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))) :
    Filter.Tendsto w0_seq Filter.atTop (nhds g) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have ha_pos : 0 < a := lt_of_le_of_lt (by linarith [c.lam_bounds.1] : (0 : ℝ) ≤ c.lam) ha1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  rcases lyapNorm_equiv sp with ⟨c1, _, hc1_pos, _, hlyap_eq⟩
  have hf_norm : ∀ k i, ‖f_seq k i‖ ≤ 2 / c1 := fun k i => by
    have h1 := (hlyap_eq (f_seq k i)).1
    have h2 := hf_bd k i
    rw [le_div_iff₀ hc1_pos]; linarith
  -- Bound `‖w0_seq k - g‖² ≤ (m + 1) * (∫ ‖J_{ε_k} g - g‖² + ∑_i ε_k^d * (2 / c1)²)`
  have hnorm_sq_le : ∀ k : ℕ, ‖w0_seq k - g‖ ^ 2 ≤
      ((m : ℝ) + 1) * ((∫ x : Space3, ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2) +
        (m : ℝ) * (2 / c1) ^ 2 * (ε_seq k) ^ d) := by
    intro k
    have hεk : 0 < ε_seq k := hε_pos k
    -- `L²` norm of each scaled translated `f_seq k i`
    have hterm_int : ∀ i : Fin m,
        Integrable (fun x : Space3 =>
          ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) • (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ ^ 2) ∧
        ∫ x : Space3,
          ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) • (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ ^ 2 ≤
          (2 / c1) ^ 2 * (ε_seq k) ^ d := by
      intro i
      have hss := scaled_shift_L2_integral (sp.embed (f_seq k i)).1 (Lp.memLp (sp.embed (f_seq k i)).1) (a := a) hεk (cfg.centers i)
      refine ⟨hss.1, ?_⟩
      rw [hss.2, l2_norm_sq_eq (sp.embed (f_seq k i)).1]
      have hnorm_fi : ‖(sp.embed (f_seq k i)).1‖ = ‖f_seq k i‖ := sp.embed.norm_map (f_seq k i)
      rw [hnorm_fi]
      have hnorm_sq : ‖f_seq k i‖ ^ 2 ≤ (2 / c1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf_norm k i) 2
      calc (ε_seq k) ^ d * ‖f_seq k i‖ ^ 2
          ≤ (ε_seq k) ^ d * (2 / c1) ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq (Real.rpow_nonneg hεk.le _)
        _ = (2 / c1) ^ 2 * (ε_seq k) ^ d := by ring
    have hmoll_int : Integrable (fun x : Space3 => ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2) := by
      have hm1 : MemLp (mollify ker (ε_seq k) g.1) 2 volume := by
        have h := (mollify_Lp_norm_le ker hεk (by norm_num : (1 : ℝ) ≤ 2) g.1
          (by simpa using Lp.memLp g.1)).1
        simpa using h
      exact (memLp_two_iff_integrable_sq_norm (hm1.sub (Lp.memLp g.1)).aestronglyMeasurable).mp
        (hm1.sub (Lp.memLp g.1))
    change ‖(w0_seq k - g).1‖ ^ 2 ≤ _
    rw [← l2_norm_sq_eq (w0_seq k - g).1]
    have hdiff_int : Integrable (fun x : Space3 => ‖(w0_seq k - g).1 x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (w0_seq k - g).1).aestronglyMeasurable).mp (Lp.memLp (w0_seq k - g).1)
    have hdom_int : Integrable (fun x : Space3 =>
        ((m : ℝ) + 1) * (‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2 +
          ∑ i : Fin m, ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ ^ 2)) :=
      (hmoll_int.add (integrable_finsetSum _ fun i _ => (hterm_int i).1)).const_mul _
    have hae_le : ∀ᵐ x : Space3, ‖(w0_seq k - g).1 x‖ ^ 2 ≤
        ((m : ℝ) + 1) * (‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2 +
          ∑ i : Fin m, ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub (w0_seq k).1 g.1, hw0_ae k] with x hsub hw0
      change ‖((w0_seq k).1 - g.1) x‖ ^ 2 ≤ _
      rw [hsub, Pi.sub_apply, hw0, add_sub_right_comm]
      have htri : ‖(mollify ker (ε_seq k) g.1 x - g.1 x) +
          ∑ i : Fin m, (ε_seq k) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ ≤
          ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ +
          ∑ i : Fin m, ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ :=
        le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_sum_le _ _))
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      -- Cauchy-Schwarz on `Option (Fin m)` of cardinality `m + 1`!
      let fn : Option (Fin m) → ℝ := fun o =>
        match o with
        | none => ‖mollify ker (ε_seq k) g.1 x - g.1 x‖
        | some i => ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖
      have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Option (Fin m))) fn
      have hcard : ((Finset.univ : Finset (Option (Fin m))).card : ℝ) = (m : ℝ) + 1 := by
        simp [Fintype.card_option]
      have hsum1 : ∑ o : Option (Fin m), fn o =
          ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ +
          ∑ i : Fin m, ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ := by
        rw [Fintype.sum_option]
      have hsum2 : ∑ o : Option (Fin m), (fn o) ^ 2 =
          ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2 +
          ∑ i : Fin m, ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ ^ 2 := by
        rw [Fintype.sum_option]
      rw [hcard, hsum1, hsum2] at hcs
      exact le_trans hsq1 hcs
    calc ∫ x : Space3, ‖(w0_seq k - g).1 x‖ ^ 2
        ≤ ∫ x : Space3, ((m : ℝ) + 1) * (‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2 +
            ∑ i : Fin m, ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ ^ 2) :=
          integral_mono_ae hdiff_int hdom_int hae_le
      _ = ((m : ℝ) + 1) * ((∫ x : Space3, ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2) +
            ∑ i : Fin m, ∫ x : Space3, ‖(ε_seq k) ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f_seq k i)).1 ((Real.sqrt (ε_seq k))⁻¹ • (x - cfg.centers i))‖ ^ 2) := by
          rw [integral_const_mul, integral_add hmoll_int (integrable_finsetSum _ fun i _ => (hterm_int i).1),
              integral_finsetSum _ fun i _ => (hterm_int i).1]
      _ ≤ ((m : ℝ) + 1) * ((∫ x : Space3, ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2) +
            ∑ _i : Fin m, (2 / c1) ^ 2 * (ε_seq k) ^ d) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => (hterm_int i).2)) (by positivity)
      _ = ((m : ℝ) + 1) * ((∫ x : Space3, ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2) +
            (m : ℝ) * (2 / c1) ^ 2 * (ε_seq k) ^ d) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Pass `k → ∞` via squeeze theorem!
  have hε_within : Filter.Tendsto ε_seq Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_zero, Filter.Eventually.of_forall hε_pos⟩
  have hlim1 : Filter.Tendsto (fun k : ℕ => ∫ x : Space3, ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2)
      Filter.atTop (nhds 0) :=
    (mollify_tendsto_L2 ker g.1).comp hε_within
  have hlim2 : Filter.Tendsto (fun k : ℕ => (m : ℝ) * (2 / c1) ^ 2 * (ε_seq k) ^ d) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun r : ℝ => r ^ d) (nhds 0) (nhds 0) := by
      have hc := (Real.continuousAt_rpow_const 0 d (Or.inr hd_pos.le)).tendsto
      rwa [Real.zero_rpow hd_pos.ne'] at hc
    simpa using (hpow.comp hε_zero).const_mul ((m : ℝ) * (2 / c1) ^ 2)
  have hlim_rhs : Filter.Tendsto (fun k : ℕ =>
      ((m : ℝ) + 1) * ((∫ x : Space3, ‖mollify ker (ε_seq k) g.1 x - g.1 x‖ ^ 2) +
        (m : ℝ) * (2 / c1) ^ 2 * (ε_seq k) ^ d)) Filter.atTop (nhds 0) := by
    simpa using (hlim1.add hlim2).const_mul ((m : ℝ) + 1)
  have hsq0 : Filter.Tendsto (fun k : ℕ => ‖w0_seq k - g‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs (fun _ => sq_nonneg _) hnorm_sq_le
  have hnorm0 : Filter.Tendsto (fun k : ℕ => ‖w0_seq k - g‖) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hsq0
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

/-- Pointwise and `L^{5/3}` bound for `outerProd u v` from `u, v ∈ L^{10/3}`:
`MemLp (outerProd u v i k) (5/3) μ` and `∫ (tensorNormSq (outerProd u v))^{5/6} ≤ (1/2) ∫ ‖u‖^{10/3} + (1/2) ∫ ‖v‖^{10/3}`. -/
private lemma outerProd_L53_of_L103 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → Space3}
    (hu : MemLp u ((10 : ℝ≥0∞) / 3) μ) (hv : MemLp v ((10 : ℝ≥0∞) / 3) μ) :
    (∀ i k : Fin 3, MemLp (fun x => outerProd (u x) (v x) i k) ((5 : ℝ≥0∞) / 3) μ) ∧
    Integrable (fun x => (tensorNormSq (outerProd (u x) (v x))) ^ ((5 : ℝ) / 6)) μ ∧
    ∫ x, (tensorNormSq (outerProd (u x) (v x))) ^ ((5 : ℝ) / 6) ∂μ ≤
      (1 / 2 : ℝ) * (∫ x, ‖u x‖ ^ ((10 : ℝ) / 3) ∂μ) + (1 / 2 : ℝ) * (∫ x, ‖v x‖ ^ ((10 : ℝ) / 3) ∂μ) := by
  have h10_ne0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h10_neT : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h10_toReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by
    rw [ENNReal.toReal_div]; norm_num
  have h53_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h53_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h53_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by
    rw [ENNReal.toReal_div]; norm_num
  have hu_int : Integrable (fun x => ‖u x‖ ^ ((10 : ℝ) / 3)) μ := by
    have h := (integrable_norm_rpow_iff hu.aestronglyMeasurable h10_ne0 h10_neT).mpr hu
    rwa [h10_toReal] at h
  have hv_int : Integrable (fun x => ‖v x‖ ^ ((10 : ℝ) / 3)) μ := by
    have h := (integrable_norm_rpow_iff hv.aestronglyMeasurable h10_ne0 h10_neT).mpr hv
    rwa [h10_toReal] at h
  have htn_eq : ∀ x : α, tensorNormSq (outerProd (u x) (v x)) = ‖u x‖ ^ 2 * ‖v x‖ ^ 2 := fun x => by
    unfold tensorNormSq outerProd
    simp_rw [mul_pow]
    have hf : ∑ i : Fin 3, ∑ k : Fin 3, (u x i) ^ 2 * (v x k) ^ 2 =
        (∑ i : Fin 3, (u x i) ^ 2) * (∑ k : Fin 3, (v x k) ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hf, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hamgm : ∀ x : α, (tensorNormSq (outerProd (u x) (v x))) ^ ((5 : ℝ) / 6) ≤
      (1 / 2 : ℝ) * ‖u x‖ ^ ((10 : ℝ) / 3) + (1 / 2 : ℝ) * ‖v x‖ ^ ((10 : ℝ) / 3) := fun x => by
    rw [htn_eq x, Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
    have h1 : (‖u x‖ ^ 2) ^ ((5 : ℝ) / 6) = ‖u x‖ ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ‖u x‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have h2 : (‖v x‖ ^ 2) ^ ((5 : ℝ) / 6) = ‖v x‖ ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ‖v x‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have h3 : (‖u x‖ ^ ((5 : ℝ) / 3)) ^ 2 = ‖u x‖ ^ ((10 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (‖u x‖ ^ ((5 : ℝ) / 3)) 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have h4 : (‖v x‖ ^ ((5 : ℝ) / 3)) ^ 2 = ‖v x‖ ^ ((10 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (‖v x‖ ^ ((5 : ℝ) / 3)) 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [h1, h2]
    nlinarith [sq_nonneg (‖u x‖ ^ ((5 : ℝ) / 3) - ‖v x‖ ^ ((5 : ℝ) / 3)), h3, h4]
  have hdom : Integrable (fun x => (1 / 2 : ℝ) * ‖u x‖ ^ ((10 : ℝ) / 3) + (1 / 2 : ℝ) * ‖v x‖ ^ ((10 : ℝ) / 3)) μ :=
    (hu_int.const_mul _).add (hv_int.const_mul _)
  have htn_meas : AEStronglyMeasurable (fun x => (tensorNormSq (outerProd (u x) (v x))) ^ ((5 : ℝ) / 6)) μ := by
    have heq : (fun x => (tensorNormSq (outerProd (u x) (v x))) ^ ((5 : ℝ) / 6)) =
        fun x => (‖u x‖ ^ 2 * ‖v x‖ ^ 2) ^ ((5 : ℝ) / 6) := funext fun x => by rw [htn_eq x]
    rw [heq]
    exact (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).comp_aestronglyMeasurable
      ((hu.aestronglyMeasurable.norm.pow 2).mul (hv.aestronglyMeasurable.norm.pow 2))
  have htn_int : Integrable (fun x => (tensorNormSq (outerProd (u x) (v x))) ^ ((5 : ℝ) / 6)) μ :=
    hdom.mono' htn_meas (Filter.Eventually.of_forall fun x => by
      have htn_nn : 0 ≤ tensorNormSq (outerProd (u x) (v x)) := by rw [htn_eq x]; positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg htn_nn _)]
      exact hamgm x)
  refine ⟨fun i k => ?_, htn_int, ?_⟩
  · have hm : AEStronglyMeasurable (fun x => outerProd (u x) (v x) i k) μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    refine (integrable_norm_rpow_iff hm h53_ne0 h53_neT).mp ?_
    rw [h53_toReal]
    refine htn_int.mono' ((continuous_id.rpow_const fun _ => Or.inr (by norm_num)).comp_aestronglyMeasurable hm.norm)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 : ‖outerProd (u x) (v x) i k‖ ^ 2 ≤ tensorNormSq (outerProd (u x) (v x)) := by
      rw [Real.norm_eq_abs, sq_abs, htn_eq x]
      exact outerProd_sq_le (u x) (v x) i k
    have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 6)
    have h3 : (‖outerProd (u x) (v x) i k‖ ^ 2) ^ ((5 : ℝ) / 6) = ‖outerProd (u x) (v x) i k‖ ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rwa [h3] at h2
  · calc ∫ x, (tensorNormSq (outerProd (u x) (v x))) ^ ((5 : ℝ) / 6) ∂μ
        ≤ ∫ x, ((1 / 2 : ℝ) * ‖u x‖ ^ ((10 : ℝ) / 3) + (1 / 2 : ℝ) * ‖v x‖ ^ ((10 : ℝ) / 3)) ∂μ :=
          integral_mono htn_int hdom hamgm
      _ = (1 / 2 : ℝ) * (∫ x, ‖u x‖ ^ ((10 : ℝ) / 3) ∂μ) + (1 / 2 : ℝ) * (∫ x, ‖v x‖ ^ ((10 : ℝ) / 3) ∂μ) := by
          rw [integral_add (hu_int.const_mul _) (hv_int.const_mul _), integral_const_mul, integral_const_mul]

/-- `L^{5/3}` space-time pairing bound for equicontinuity:
if `f` is `MemLp (5/3)` on `(δ, T) × ℝ³` with `∫_{δ}^T ∫ |f|^{5/3} ≤ B`, and `ψ : Space3 → ℝ` is
continuous with compact support, then for all `s, t ∈ [δ, T]` with `s ≤ t`:
`|∫_s^t ∫ f(q, x) ψ(x) dx dq| ≤ B^{3/5} * (∫ |ψ|^{5/2})^{2/5} * (t - s)^{2/5}`. -/
private lemma integral_L53_time_window_bound {δ T B : ℝ} (_hδT : δ < T) (hB : 0 ≤ B)
    {f : ℝ → Space3 → ℝ}
    (hf : MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) ((5 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)))
    (hf_bd : ∫ tx : ℝ × Space3, |f tx.1 tx.2| ^ ((5 : ℝ) / 3)
      ∂((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ≤ B)
    {ψ : Space3 → ℝ} (hψ_c : Continuous ψ) (hψ_s : HasCompactSupport ψ)
    {s t : ℝ} (hs : s ∈ Set.Icc δ T) (ht : t ∈ Set.Icc δ T) (hst : s ≤ t) :
    |∫ q in Set.Ioo s t, ∫ x : Space3, f q x * ψ x| ≤
      B ^ ((3 : ℝ) / 5) * (∫ x : Space3, |ψ x| ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) * (t - s) ^ ((2 : ℝ) / 5) := by
  let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo s t)).prod (volume : Measure Space3)
  let μ_dT : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)
  have hf_sub : MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μ_st :=
    hf.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hs.1 ht.2) le_rfl) le_rfl)
  have hconj : Real.HolderConjugate ((5 : ℝ) / 3) ((5 : ℝ) / 2) := by constructor <;> norm_num
  have hψ_int : Integrable (fun x : Space3 => |ψ x| ^ ((5 : ℝ) / 2)) volume :=
    ((hψ_c.abs.rpow_const (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 5 / 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ_s.isCompact fun x hx =>
        subset_tsupport ψ fun h0 => hx (by simp [h0, Real.zero_rpow (by norm_num : ((5 : ℝ) / 2) ≠ 0)])))
  have h53_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h53_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h53_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have hf_rpow_int : Integrable (fun tx : ℝ × Space3 => |f tx.1 tx.2| ^ ((5 : ℝ) / 3)) μ_dT := by
    have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable h53_ne0 h53_neT).mpr hf
    simpa only [h53_toReal, Real.norm_eq_abs] using h
  have hf_rpow_sub : Integrable (fun tx : ℝ × Space3 => |f tx.1 tx.2| ^ ((5 : ℝ) / 3)) μ_st :=
    hf_rpow_int.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hs.1 ht.2) le_rfl) le_rfl)
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ_st hconj
    (f := fun tx => ‖f tx.1 tx.2‖ₑ) (g := fun tx => ‖ψ tx.2‖ₑ)
    hf_sub.aestronglyMeasurable.enorm (hψ_c.aestronglyMeasurable.comp_snd).enorm
  have h1_eq : ∫⁻ tx : ℝ × Space3, (‖f tx.1 tx.2‖ₑ) ^ ((5 : ℝ) / 3) ∂μ_st =
      ENNReal.ofReal (∫ tx : ℝ × Space3, |f tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μ_st) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_rpow_sub (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1; ext tx; rw [← Real.norm_eq_abs, ← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have h2_eq : ∫⁻ tx : ℝ × Space3, (‖ψ tx.2‖ₑ) ^ ((5 : ℝ) / 2) ∂μ_st =
      ENNReal.ofReal ((t - s) * ∫ x : Space3, |ψ x| ^ ((5 : ℝ) / 2)) := by
    have hprod_int : Integrable (fun tx : ℝ × Space3 => |ψ tx.2| ^ ((5 : ℝ) / 2)) μ_st := by
      have hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => |ψ tx.2| ^ ((5 : ℝ) / 2)) μ_st :=
        hψ_int.aestronglyMeasurable.comp_snd
      rw [integrable_prod_iff hm]
      exact ⟨Filter.Eventually.of_forall fun _ => hψ_int,
        integrableOn_const (C := ∫ x : Space3, ‖|ψ x| ^ ((5 : ℝ) / 2)‖) (hs := measure_Ioo_lt_top.ne)⟩
    have hval : ∫ tx : ℝ × Space3, |ψ tx.2| ^ ((5 : ℝ) / 2) ∂μ_st = (t - s) * ∫ x : Space3, |ψ x| ^ ((5 : ℝ) / 2) := by
      rw [integral_prod _ hprod_int]
      dsimp only
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hprod_int (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1; ext tx; rw [← Real.norm_eq_abs, ← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have hf_sub_le_B : ∫ tx : ℝ × Space3, |f tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μ_st ≤ B := by
    refine le_trans ?_ hf_bd
    dsimp only [μ_st, μ_dT]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
    have hon : IntegrableOn (fun tx : ℝ × Space3 => |f tx.1 tx.2| ^ ((5 : ℝ) / 3))
        (Set.Ioo δ T ×ˢ Set.univ) ((volume : Measure ℝ).prod volume) := by
      change Integrable _ (((volume : Measure ℝ).prod volume).restrict (Set.Ioo δ T ×ˢ Set.univ))
      rwa [← Measure.restrict_prod_eq_prod_univ]
    exact setIntegral_mono_set hon (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Filter.Eventually.of_forall (Set.prod_mono (Set.Ioo_subset_Ioo hs.1 ht.2) Set.Subset.rfl))
  have hψ_nn : 0 ≤ ∫ x : Space3, |ψ x| ^ ((5 : ℝ) / 2) := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hst
  have hlint_le : ∫⁻ tx : ℝ × Space3, ‖f tx.1 tx.2 * ψ tx.2‖ₑ ∂μ_st ≤
      ENNReal.ofReal (B ^ ((3 : ℝ) / 5) * (∫ x : Space3, |ψ x| ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) * (t - s) ^ ((2 : ℝ) / 5)) := by
    have hmul_en : (fun tx : ℝ × Space3 => ‖f tx.1 tx.2 * ψ tx.2‖ₑ) =
        fun tx : ℝ × Space3 => ((fun tx : ℝ × Space3 => ‖f tx.1 tx.2‖ₑ) * fun tx : ℝ × Space3 => ‖ψ tx.2‖ₑ) tx :=
      funext fun tx => by simp [enorm_mul]
    rw [hmul_en]
    calc ∫⁻ tx : ℝ × Space3, ((fun tx : ℝ × Space3 => ‖f tx.1 tx.2‖ₑ) * fun tx : ℝ × Space3 => ‖ψ tx.2‖ₑ) tx ∂μ_st
        ≤ (∫⁻ tx : ℝ × Space3, (‖f tx.1 tx.2‖ₑ) ^ ((5 : ℝ) / 3) ∂μ_st) ^ (1 / ((5 : ℝ) / 3)) *
          (∫⁻ tx : ℝ × Space3, (‖ψ tx.2‖ₑ) ^ ((5 : ℝ) / 2) ∂μ_st) ^ (1 / ((5 : ℝ) / 2)) := hhol
      _ = (ENNReal.ofReal (∫ tx : ℝ × Space3, |f tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μ_st)) ^ ((3 : ℝ) / 5) *
          (ENNReal.ofReal ((t - s) * ∫ x : Space3, |ψ x| ^ ((5 : ℝ) / 2))) ^ ((2 : ℝ) / 5) := by
          rw [h1_eq, h2_eq]; norm_num
      _ ≤ (ENNReal.ofReal B) ^ ((3 : ℝ) / 5) *
          (ENNReal.ofReal ((t - s) * ∫ x : Space3, |ψ x| ^ ((5 : ℝ) / 2))) ^ ((2 : ℝ) / 5) := by
          gcongr
      _ = ENNReal.ofReal (B ^ ((3 : ℝ) / 5) * (∫ x : Space3, |ψ x| ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) * (t - s) ^ ((2 : ℝ) / 5)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hB (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hts_nn hψ_nn) (by norm_num),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _),
              Real.mul_rpow hts_nn hψ_nn]
          congr 1; ring
  have hprod_int : Integrable (fun tx : ℝ × Space3 => f tx.1 tx.2 * ψ tx.2) μ_st :=
    ⟨hf_sub.aestronglyMeasurable.mul (hψ_c.aestronglyMeasurable.comp_snd),
      lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  rw [← integral_prod _ hprod_int]
  calc |∫ tx : ℝ × Space3, f tx.1 tx.2 * ψ tx.2 ∂μ_st|
      ≤ ∫ tx : ℝ × Space3, |f tx.1 tx.2 * ψ tx.2| ∂μ_st := abs_integral_le_integral_abs
    _ = (∫⁻ tx : ℝ × Space3, ‖f tx.1 tx.2 * ψ tx.2‖ₑ ∂μ_st).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          hprod_int.abs.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun tx => ?_; rw [← Real.norm_eq_abs, ofReal_norm]
    _ ≤ (ENNReal.ofReal _).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = _ := ENNReal.toReal_ofReal (by positivity)


/-! ## Section 4D: Measure Splitting at `T0`, Space-Time Mollifier `L^{10/3}` & Commutator,
Glued Local Energy Identity, and Single-Index Switched Bounds -/

/-- Splitting `volume.restrict (Set.Ioo a T)` at an interior point `T0 ∈ (a, T)`. -/
private lemma measure_Ioo_split_at {a T0 T : ℝ} (haT0 : a < T0) (hT0T : T0 < T) :
    (volume : Measure ℝ).restrict (Set.Ioo a T) =
      (volume : Measure ℝ).restrict (Set.Ioo a T0) + (volume : Measure ℝ).restrict (Set.Ioo T0 T) := by
  have hdisj : Disjoint (Set.Ioo a T0) (Set.Ioo T0 T) :=
    Set.disjoint_left.mpr fun q h1 h2 => not_lt.mpr h1.2.le h2.1
  have hae : (Set.Ioo a T0 ∪ Set.Ioo T0 T : Set ℝ) =ᵐ[volume] Set.Ioo a T := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : (Set.Ioo a T0 ∪ Set.Ioo T0 T) \ Set.Ioo a T = ∅ := by
        ext q; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) hnot
        · exact hnot h1 (lt_trans h2 hT0T)
        · exact hnot (lt_trans haT0 h1) h2
      rw [hsub, measure_empty]
    · have hsub : Set.Ioo a T \ (Set.Ioo a T0 ∪ Set.Ioo T0 T) ⊆ {T0} := fun q hq => by
        rw [Set.mem_sdiff, Set.mem_union, not_or] at hq
        rw [Set.mem_singleton_iff]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hq.2.1 ⟨hq.1.1, hlt⟩
        · exact hq.2.2 ⟨hgt, hq.1.2⟩
      exact measure_mono_null hsub (measure_singleton T0)
  rw [← Measure.restrict_congr_set hae, Measure.restrict_union hdisj measurableSet_Ioo]

/-- Product-measure splitting at `T0 ∈ (a, T)`. -/
private lemma prod_measure_Ioo_split_at {a T0 T : ℝ} (haT0 : a < T0) (hT0T : T0 < T) :
    ((volume : Measure ℝ).restrict (Set.Ioo a T)).prod (volume : Measure Space3) =
      ((volume : Measure ℝ).restrict (Set.Ioo a T0)).prod (volume : Measure Space3) +
      ((volume : Measure ℝ).restrict (Set.Ioo T0 T)).prod (volume : Measure Space3) := by
  rw [measure_Ioo_split_at haT0 hT0T, Measure.add_prod]

/-- Space-time `L^{10/3}` contraction and `L²` commutator bound `≤ h² G0` for spatial mollification
of a `C([a, b]; H) ∩ L²([a, b]; H¹)` field `u`. -/
private lemma mollify_spacetime_L103_and_commutator (ker : MollifierKernel)
    {a b h U10 G0 : ℝ} (_hab : a < b) (hh : 0 < h) (_hU10 : 0 ≤ U10) (_hG0 : 0 ≤ G0)
    (u : ℝ → EnergySpace) (u_rep : ℝ → Space3 → Space3)
    (gradU : ℝ → Space3 → Fin 3 → Space3)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_ae : ∀ t ∈ Set.Icc a b, u_rep t =ᵐ[volume] (u t).1)
    (hu_L10 : MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hu_L10_bd : ∫ t in Set.Ioo a b, ∫ x : Space3, ‖u_rep t x‖ ^ ((10 : ℝ) / 3) ≤ U10)
    (hgrad_mem : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hweak : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradU t x i) (η x) =
          -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x)))
    (hgrad_bd : ∫ t in Set.Ioo a b, ∫ x : Space3, gradNormSq gradU t x ≤ G0) :
    let μ := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
    MemLp (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2) ((10 : ℝ≥0∞) / 3) μ ∧
    (∫ t in Set.Ioo a b, ∫ x : Space3, ‖mollify ker h (u t).1 x‖ ^ ((10 : ℝ) / 3) ≤ U10) ∧
    MemLp (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2) 2 μ ∧
    (∫ tx : ℝ × Space3, ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ 2 ∂μ ≤ h ^ 2 * G0) ∧
    MemLp (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3) μ ∧
    (∫ tx : ℝ × Space3, ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μ ≤
      (2 : ℝ) ^ ((10 : ℝ) / 3) * U10) := by
  dsimp only
  let μ : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  have h10_eq : ((10 : ℝ≥0∞) / 3) = ENNReal.ofReal ((10 : ℝ) / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num
  have h10_ne0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h10_neT : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h10_toReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have hmoll_c := mollify_continuousOn_spacetime ker hh hu_cont
  have hmoll_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2) μ := by
    have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2)
        (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo a b ×ˢ Set.univ)) :=
      (hmoll_c.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [← Measure.restrict_prod_eq_prod_univ] at h1
  -- 1. `J_h u` is `MemLp (10/3)` with integral `≤ U10`
  have hu_rpow_int : Integrable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3)) μ := by
    have h1 := (integrable_norm_rpow_iff hu_L10.aestronglyMeasurable h10_ne0 h10_neT).mpr hu_L10
    rwa [h10_toReal] at h1
  have hmoll_slice_L10 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      Integrable (fun x : Space3 => ‖mollify ker h (u t).1 x‖ ^ ((10 : ℝ) / 3)) volume ∧
      ∫ x : Space3, ‖mollify ker h (u t).1 x‖ ^ ((10 : ℝ) / 3) ≤ ∫ x : Space3, ‖u_rep t x‖ ^ ((10 : ℝ) / 3) := by
    filter_upwards [hu_rpow_int.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with t ht_int ht_mem
    have ht_Icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht_mem
    have hu_t_m : AEStronglyMeasurable (u_rep t) volume :=
      (Lp.memLp (u t).1).aestronglyMeasurable.congr (hu_ae t ht_Icc).symm
    have hu_t_L10 : MemLp (u_rep t) (ENNReal.ofReal ((10 : ℝ) / 3)) volume := by
      rw [← h10_eq]
      exact (integrable_norm_rpow_iff hu_t_m h10_ne0 h10_neT).mp (by rwa [h10_toReal])
    have hm := mollify_Lp_norm_le ker hh (by norm_num : (1 : ℝ) ≤ (10 : ℝ) / 3) (u_rep t) hu_t_L10
    have hcongr : mollify ker h (u_rep t) = mollify ker h (u t).1 := funext fun x => by
      unfold mollify; refine integral_congr_ae ?_
      filter_upwards [hu_ae t ht_Icc] with y hy; rw [hy]
    rw [hcongr] at hm
    have hint_m : Integrable (fun x : Space3 => ‖mollify ker h (u t).1 x‖ ^ ((10 : ℝ) / 3)) volume := by
      have h1 := (integrable_norm_rpow_iff hm.1.aestronglyMeasurable h10_ne0 h10_neT).mpr (h10_eq ▸ hm.1)
      rwa [h10_toReal] at h1
    exact ⟨hint_m, hm.2⟩
  have hmoll_rpow_int : Integrable (fun tx : ℝ × Space3 => ‖mollify ker h (u tx.1).1 tx.2‖ ^ ((10 : ℝ) / 3)) μ := by
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖mollify ker h (u tx.1).1 tx.2‖ ^ ((10 : ℝ) / 3)) μ :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).comp_aestronglyMeasurable hmoll_meas.norm
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [hmoll_slice_L10] with t ht; exact ht.1, ?_⟩
    refine (hu_rpow_int.integral_prod_left).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [hmoll_slice_L10] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖mollify ker h (u t).1 x‖ ^ ((10 : ℝ) / 3)‖) =
        fun x => ‖mollify ker h (u t).1 x‖ ^ ((10 : ℝ) / 3) := funext fun x =>
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    rw [hnn]; exact ht.2
  have hmoll_L10 : MemLp (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2) ((10 : ℝ≥0∞) / 3) μ :=
    (integrable_norm_rpow_iff hmoll_meas h10_ne0 h10_neT).mp (by rwa [h10_toReal])
  have hmoll_L10_bd : ∫ t in Set.Ioo a b, ∫ x : Space3, ‖mollify ker h (u t).1 x‖ ^ ((10 : ℝ) / 3) ≤ U10 :=
    le_trans (integral_mono_ae hmoll_rpow_int.integral_prod_left hu_rpow_int.integral_prod_left
      (by filter_upwards [hmoll_slice_L10] with t ht; exact ht.2)) hu_L10_bd
  -- 2. `J_h u - u_rep` is `MemLp 2` with `∫ ‖J_h u - u_rep‖² ≤ h² * G0`
  have hgrad_sq_int : Integrable (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2) μ :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hgrad_mem i).aestronglyMeasurable).mp (hgrad_mem i)
  have hgrad_slice_mem : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      ∀ i : Fin 3, MemLp (fun x : Space3 => gradU t x i) 2 volume := by
    rw [ae_all_iff]; intro i
    have hint := (memLp_two_iff_integrable_sq_norm (hgrad_mem i).aestronglyMeasurable).mp (hgrad_mem i)
    -- Use `(hgrad_mem i).toLp` which is `StronglyMeasurable`!
    have hLp_ae := (hgrad_mem i).coeFn_toLp
    have hsm_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
        AEStronglyMeasurable (fun x : Space3 => gradU t x i) volume := by
      have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
          ∀ᵐ x : Space3, ((hgrad_mem i).toLp (fun tx => gradU tx.1 tx.2 i)) (t, x) = gradU t x i :=
        Measure.ae_ae_of_ae_prod hLp_ae
      filter_upwards [h1] with t ht
      have hsm : StronglyMeasurable (fun x : Space3 => ((hgrad_mem i).toLp (fun tx => gradU tx.1 tx.2 i)) (t, x)) :=
        (Lp.stronglyMeasurable _).comp_measurable (measurable_const.prodMk measurable_id)
      exact hsm.aestronglyMeasurable.congr ht
    filter_upwards [hint.prod_right_ae, hsm_ae] with t ht_int ht_m
    exact (memLp_two_iff_integrable_sq_norm ht_m).mpr ht_int
  have hcomm_slice : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      Integrable (fun x : Space3 => ‖mollify ker h (u t).1 x - u_rep t x‖ ^ 2) volume ∧
      ∫ x : Space3, ‖mollify ker h (u t).1 x - u_rep t x‖ ^ 2 ≤ h ^ 2 * ∫ x : Space3, gradNormSq gradU t x := by
    filter_upwards [hgrad_slice_mem, hweak, ae_restrict_mem measurableSet_Ioo] with t ht_g ht_w ht_mem
    have ht_Icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht_mem
    have hm2 : MemLp (mollify ker h (u t).1) 2 volume := by
      have h1 := (mollify_Lp_norm_le ker hh (by norm_num : (1 : ℝ) ≤ 2) (u t).1
        (by simpa using Lp.memLp (u t).1)).1
      simpa using h1
    have hdiff_m : MemLp (fun x : Space3 => mollify ker h (u t).1 x - (u t).1 x) 2 volume :=
      hm2.sub (Lp.memLp (u t).1)
    have hint1 : Integrable (fun x : Space3 => ‖mollify ker h (u t).1 x - (u t).1 x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hdiff_m.aestronglyMeasurable).mp hdiff_m
    have hint2 : Integrable (fun x : Space3 => ‖mollify ker h (u t).1 x - u_rep t x‖ ^ 2) volume :=
      hint1.congr (by filter_upwards [hu_ae t ht_Icc] with x hx; rw [hx])
    refine ⟨hint2, ?_⟩
    have heq : ∫ x : Space3, ‖mollify ker h (u t).1 x - u_rep t x‖ ^ 2 =
        ∫ x : Space3, ‖mollify ker h (u t).1 x - (u t).1 x‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hu_ae t ht_Icc] with x hx; rw [hx])
    rw [heq]
    exact mollify_sub_L2_le_grad ker hh (u t).1 (gradU t) ht_g ht_w
  have hdiff_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2) μ :=
    hmoll_meas.sub hu_L10.aestronglyMeasurable
  have hdiff_sq_int : Integrable (fun tx : ℝ × Space3 => ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ 2) μ := by
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ 2) μ :=
      hdiff_meas.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [hcomm_slice] with t ht; exact ht.1, ?_⟩
    refine (hgrad_sq_int.integral_prod_left.const_mul (h ^ 2)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [hcomm_slice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖mollify ker h (u t).1 x - u_rep t x‖ ^ 2‖) =
        fun x => ‖mollify ker h (u t).1 x - u_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]; exact ht.2
  have hdiff_L2 : MemLp (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hdiff_meas).mpr hdiff_sq_int
  have hdiff_L2_bd : ∫ tx : ℝ × Space3, ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ 2 ∂μ ≤ h ^ 2 * G0 := by
    rw [integral_prod _ hdiff_sq_int]
    calc ∫ t in Set.Ioo a b, ∫ x : Space3, ‖mollify ker h (u t).1 x - u_rep t x‖ ^ 2
        ≤ ∫ t in Set.Ioo a b, h ^ 2 * ∫ x : Space3, gradNormSq gradU t x :=
          integral_mono_ae hdiff_sq_int.integral_prod_left (hgrad_sq_int.integral_prod_left.const_mul _)
            (by filter_upwards [hcomm_slice] with t ht; exact ht.2)
      _ = h ^ 2 * ∫ t in Set.Ioo a b, ∫ x : Space3, gradNormSq gradU t x := integral_const_mul _ _
      _ ≤ h ^ 2 * G0 := mul_le_mul_of_nonneg_left hgrad_bd (sq_nonneg _)
  -- 3. `J_h u - u_rep` is `MemLp (10/3)` with `∫ ‖J_h u - u_rep‖^{10/3} ≤ 2^{10/3} * U10`
  have hdiff_L10 : MemLp (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3) μ :=
    hmoll_L10.sub hu_L10
  have hdiff_L10_int : Integrable (fun tx : ℝ × Space3 => ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3)) μ := by
    have h1 := (integrable_norm_rpow_iff hdiff_L10.aestronglyMeasurable h10_ne0 h10_neT).mpr hdiff_L10
    rwa [h10_toReal] at h1
  have hdiff_L10_bd : ∫ tx : ℝ × Space3, ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μ ≤
      (2 : ℝ) ^ ((10 : ℝ) / 3) * U10 := by
    have hpt : ∀ tx : ℝ × Space3, ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ≤
        (2 : ℝ) ^ ((7 : ℝ) / 3) * (‖mollify ker h (u tx.1).1 tx.2‖ ^ ((10 : ℝ) / 3) + ‖u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3)) := by
      intro tx
      set A := ‖mollify ker h (u tx.1).1 tx.2‖
      set B := ‖u_rep tx.1 tx.2‖
      have htri : ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ≤ A + B := norm_sub_le _ _
      have h1 : (A + B) ^ ((10 : ℝ) / 3) ≤ (2 * max A B) ^ ((10 : ℝ) / 3) :=
        Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by linarith [le_max_left A B, le_max_right A B]) (by norm_num)
      rw [Real.mul_rpow zero_le_two (le_trans (norm_nonneg _) (le_max_left A B))] at h1
      have hmax : (max A B) ^ ((10 : ℝ) / 3) ≤ A ^ ((10 : ℝ) / 3) + B ^ ((10 : ℝ) / 3) := by
        rcases le_total A B with hAB | hBA
        · rw [max_eq_right hAB]; linarith [Real.rpow_nonneg (norm_nonneg (mollify ker h (u tx.1).1 tx.2)) ((10 : ℝ) / 3)]
        · rw [max_eq_left hBA]; linarith [Real.rpow_nonneg (norm_nonneg (u_rep tx.1 tx.2)) ((10 : ℝ) / 3)]
      have h2le : (2 : ℝ) ^ ((10 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((7 : ℝ) / 3) := by
        rw [show (10 : ℝ) / 3 = 1 + (7 : ℝ) / 3 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
      have h1' : ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ≤
          (2 : ℝ) ^ ((10 : ℝ) / 3) * (A ^ ((10 : ℝ) / 3) + B ^ ((10 : ℝ) / 3)) :=
        le_trans (Real.rpow_le_rpow (norm_nonneg _) htri (by norm_num))
          (le_trans h1 (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two _)))
      -- Actually `(2 : ℝ) ^ (7 / 3)` is even tighter by convexity, or we can just use `(2 : ℝ) ^ (10 / 3) / 2`!
      have hhalf : (2 : ℝ) ^ ((7 : ℝ) / 3) * (A ^ ((10 : ℝ) / 3) + B ^ ((10 : ℝ) / 3)) =
          (2 : ℝ) ^ ((10 : ℝ) / 3) * ((1 / 2 : ℝ) * A ^ ((10 : ℝ) / 3) + (1 / 2 : ℝ) * B ^ ((10 : ℝ) / 3)) := by
        rw [h2le]; ring
      -- Wait: by convexity of `x ↦ x^(10/3)`: `((A + B)/2)^(10/3) ≤ (A^(10/3) + B^(10/3))/2`,
      -- so `(A + B)^(10/3) ≤ 2^(7/3) * (A^(10/3) + B^(10/3))`!
      have hconv := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ (10 : ℝ) / 3)).2
        (Set.mem_Ici.mpr (norm_nonneg (mollify ker h (u tx.1).1 tx.2)))
        (Set.mem_Ici.mpr (norm_nonneg (u_rep tx.1 tx.2)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hAB2 : (1 / 2 : ℝ) * A + (1 / 2 : ℝ) * B = (A + B) / 2 := by ring
      rw [hAB2, Real.div_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two] at hconv
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((10 : ℝ) / 3) := Real.rpow_pos_of_pos two_pos _
      have hmul := (div_le_iff₀ hpos2).mp hconv
      calc ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3)
          ≤ (A + B) ^ ((10 : ℝ) / 3) := Real.rpow_le_rpow (norm_nonneg _) htri (by norm_num)
        _ ≤ ((1 / 2 : ℝ) * A ^ ((10 : ℝ) / 3) + (1 / 2 : ℝ) * B ^ ((10 : ℝ) / 3)) * (2 : ℝ) ^ ((10 : ℝ) / 3) := hmul
        _ = (2 : ℝ) ^ ((7 : ℝ) / 3) * (A ^ ((10 : ℝ) / 3) + B ^ ((10 : ℝ) / 3)) := by rw [h2le]; ring
    have hdom_int : Integrable (fun tx : ℝ × Space3 =>
        (2 : ℝ) ^ ((7 : ℝ) / 3) * (‖mollify ker h (u tx.1).1 tx.2‖ ^ ((10 : ℝ) / 3) + ‖u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3))) μ :=
      (hmoll_rpow_int.add hu_rpow_int).const_mul _
    calc ∫ tx : ℝ × Space3, ‖mollify ker h (u tx.1).1 tx.2 - u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μ
        ≤ ∫ tx : ℝ × Space3, (2 : ℝ) ^ ((7 : ℝ) / 3) *
            (‖mollify ker h (u tx.1).1 tx.2‖ ^ ((10 : ℝ) / 3) + ‖u_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3)) ∂μ :=
          integral_mono hdiff_L10_int hdom_int hpt
      _ = (2 : ℝ) ^ ((7 : ℝ) / 3) *
            ((∫ t in Set.Ioo a b, ∫ x : Space3, ‖mollify ker h (u t).1 x‖ ^ ((10 : ℝ) / 3)) +
             (∫ t in Set.Ioo a b, ∫ x : Space3, ‖u_rep t x‖ ^ ((10 : ℝ) / 3))) := by
          rw [integral_const_mul, integral_add hmoll_rpow_int hu_rpow_int,
              integral_prod _ hmoll_rpow_int, integral_prod _ hu_rpow_int]
      _ ≤ (2 : ℝ) ^ ((7 : ℝ) / 3) * (U10 + U10) :=
          mul_le_mul_of_nonneg_left (add_le_add hmoll_L10_bd hu_L10_bd) (Real.rpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ ((10 : ℝ) / 3) * U10 := by
          have h2le : (2 : ℝ) ^ ((10 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((7 : ℝ) / 3) := by
            rw [show (10 : ℝ) / 3 = 1 + (7 : ℝ) / 3 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
          rw [h2le]; ring
  exact ⟨hmoll_L10, hmoll_L10_bd, hdiff_L2, hdiff_L2_bd, hdiff_L10, hdiff_L10_bd⟩


/-! ## Section 4E: Local Energy Identity Gluing and Single-Solution `L^{10/3}`/`L^{5/3}` Bounds -/

/-- Helper: smoothness & boundedness of scalar test `φ` and its derivatives `∂_t φ + Δφ`, `∇φ`, `∂_k φ`. -/
private lemma scalar_test_bounds {φ : ℝ × Space3 → ℝ}
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    ∃ C_φ : ℝ, 0 < C_φ ∧
      (∀ t x, |φ (t, x)| ≤ C_φ) ∧
      (∀ t x, |timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x| ≤ C_φ) ∧
      (∀ t x, ‖gradScalar (fun y => φ (t, y)) x‖ ≤ C_φ) ∧
      (∀ t x k, |partialDerivScalar k (fun y => φ (t, y)) x| ≤ C_φ) ∧
      Continuous (fun tx : ℝ × Space3 => timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2) ∧
      Continuous (fun tx : ℝ × Space3 => gradScalar (fun y => φ (tx.1, y)) tx.2) ∧
      (∀ k : Fin 3, Continuous (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) := by
  have hpd_st : ∀ (f : ℝ × Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => f (tx.1, y)) tx.2) := by
    intro f k hf
    have heq : (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => f (tx.1, y)) tx.2) =
        fun tx => fderiv ℝ f tx ((0 : ℝ), basis3 k) := funext fun ⟨s, x⟩ => by
      unfold partialDerivScalar
      have hcomp := (hf.differentiable (by simp) (s, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
      have h1 : fderiv ℝ (fun y : Space3 => f (s, y)) x =
          (fderiv ℝ f (s, x)).comp ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) := hcomp.fderiv
      rw [h1]; rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).contDiff.comp (hf.fderiv_right (by simp))
  have hc_dt : Continuous (fun tx : ℝ × Space3 => timeDerivScalar φ tx.1 tx.2) := by
    have heq : (fun tx : ℝ × Space3 => timeDerivScalar φ tx.1 tx.2) =
        fun tx => fderiv ℝ φ tx ((1 : ℝ), (0 : Space3)) := funext fun ⟨s, x⟩ => by
      unfold timeDerivScalar
      have hpair : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : Space3)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      exact ((hφ_sm.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s hpair).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space3))).continuous.comp (hφ_sm.continuous_fderiv (by simp))
  have hc_pd : ∀ k : Fin 3, Continuous (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) :=
    fun k => (hpd_st φ k hφ_sm).continuous
  have hc_lap : Continuous (fun tx : ℝ × Space3 => laplacianScalar (fun y => φ (tx.1, y)) tx.2) := by
    have hsm : ContDiff ℝ ∞ (fun tx : ℝ × Space3 => laplacianScalar (fun y => φ (tx.1, y)) tx.2) := by
      change ContDiff ℝ ∞ (fun tx : ℝ × Space3 => ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => φ (tx.1, y)) z) tx.2)
      exact ContDiff.sum fun k _ => hpd_st _ k (hpd_st φ k hφ_sm)
    exact hsm.continuous
  have hc_grad : Continuous (fun tx : ℝ × Space3 => gradScalar (fun y => φ (tx.1, y)) tx.2) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi hc_pd)
  have hc_lin : Continuous (fun tx : ℝ × Space3 => timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2) :=
    hc_dt.add hc_lap
  have hsupp_zero : ∀ tx : ℝ × Space3, tx ∉ tsupport φ →
      φ tx = 0 ∧ timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2 = 0 ∧
      gradScalar (fun y => φ (tx.1, y)) tx.2 = 0 ∧
      (∀ k : Fin 3, partialDerivScalar k (fun y => φ (tx.1, y)) tx.2 = 0) := fun tx hnot => by
    have hloc : φ =ᶠ[𝓝 tx] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with r hr
      exact image_eq_zero_of_notMem_tsupport hr
    have h0 : φ tx = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hdt0 : timeDerivScalar φ tx.1 tx.2 = 0 := by
      unfold timeDerivScalar
      have hl : (fun s : ℝ => φ (s, tx.2)) =ᶠ[𝓝 tx.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
      rw [hl.deriv_eq]; simp
    have hsp : (fun y : Space3 => φ (tx.1, y)) =ᶠ[𝓝 tx.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
    have hpd0 : ∀ k : Fin 3, partialDerivScalar k (fun y => φ (tx.1, y)) tx.2 = 0 := fun k => by
      simp [partialDerivScalar, hsp.fderiv_eq]
    have hgr0 : gradScalar (fun y => φ (tx.1, y)) tx.2 = 0 := by ext k; exact hpd0 k
    have hlap0 : laplacianScalar (fun y => φ (tx.1, y)) tx.2 = 0 := by
      change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => φ (tx.1, y)) z) tx.2 = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => φ (tx.1, y)) z) =ᶠ[𝓝 tx.2] 0 := by
        filter_upwards [hsp.eventually_nhds] with z hz
        have hz' : (fun y : Space3 => φ (tx.1, y)) =ᶠ[𝓝 z] 0 := hz
        simp [partialDerivScalar, hz'.fderiv_eq]
      rw [partialDerivScalar, hz1.fderiv_eq]; simp
    exact ⟨h0, by simp [hdt0, hlap0], hgr0, hpd0⟩
  -- Bound each continuous function on compact `tsupport φ` (and it vanishes outside!)
  rcases hφ_supp.isCompact.exists_bound_of_continuousOn hφ_sm.continuous.continuousOn with ⟨B1, hB1⟩
  rcases hφ_supp.isCompact.exists_bound_of_continuousOn hc_lin.continuousOn with ⟨B2, hB2⟩
  rcases hφ_supp.isCompact.exists_bound_of_continuousOn hc_grad.continuousOn with ⟨B3, hB3⟩
  let C_φ : ℝ := max (max B1 B2) (max B3 0) + 1
  have hC_pos : 0 < C_φ := by
    have : 0 ≤ max (max B1 B2) (max B3 0) := le_trans (le_max_right B3 0) (le_max_right _ _)
    dsimp [C_φ]; linarith
  refine ⟨C_φ, hC_pos, fun t x => ?_, fun t x => ?_, fun t x => ?_, fun t x k => ?_, hc_lin, hc_grad, hc_pd⟩
  · by_cases hm : (t, x) ∈ tsupport φ
    · have h := hB1 (t, x) hm; rw [Real.norm_eq_abs] at h
      exact le_trans h (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (by dsimp [C_φ]; linarith)))
    · rw [(hsupp_zero (t, x) hm).1, abs_zero]; exact hC_pos.le
  · by_cases hm : (t, x) ∈ tsupport φ
    · have h := hB2 (t, x) hm; rw [Real.norm_eq_abs] at h
      exact le_trans h (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (by dsimp [C_φ]; linarith)))
    · rw [(hsupp_zero (t, x) hm).2.1, abs_zero]; exact hC_pos.le
  · by_cases hm : (t, x) ∈ tsupport φ
    · exact le_trans (hB3 (t, x) hm) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (by dsimp [C_φ]; linarith)))
    · rw [(hsupp_zero (t, x) hm).2.2.1, norm_zero]; exact hC_pos.le
  · have hle : |partialDerivScalar k (fun y => φ (t, y)) x| ≤ ‖gradScalar (fun y => φ (t, y)) x‖ := by
      simpa [Real.norm_eq_abs, gradScalar] using PiLp.norm_apply_le (gradScalar (fun y => φ (t, y)) x) k
    refine le_trans hle ?_
    by_cases hm : (t, x) ∈ tsupport φ
    · exact le_trans (hB3 (t, x) hm) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (by dsimp [C_φ]; linarith)))
    · rw [(hsupp_zero (t, x) hm).2.2.1, norm_zero]; exact hC_pos.le

/-- Rearranging a `parabolic_local_energy_identity` on `[a, b]` when `u ∈ L² ∩ L^{10/3}`,
`gradU ∈ L²`, `B` is bounded, `F ∈ L²`, `p ∈ L²`: moves `(1/2)|u|²(∂_t φ + Δφ)` and
`((1/2)|u|² + p)⟨u, ∇φ⟩` to the LHS! -/
private lemma rearrange_parabolic_local_energy
    (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
    (B : ℝ → Space3 → Space3) (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (p : ℝ → Space3 → ℝ)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hgrad_mem : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hgrad_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradU t x i) (η x) = -(∫ x : Space3, inner ℝ ((u t).1 x) (partialDerivVec i η x)))
    (hB_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => B tx.1 tx.2)
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hB_bd : ∃ C_B : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : Space3, ‖B t x‖ ≤ C_B)
    (hF_mem : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hp_mem : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (φ : ℝ × Space3 → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hid : ((1 / 2 : ℝ) * ∫ x : Space3, φ (b, x) * ‖(u b).1 x‖ ^ 2) +
        (∫ t in Set.Ioo a b, ∫ x : Space3, φ (t, x) * gradNormSq gradU t x) =
      ((1 / 2 : ℝ) * ∫ x : Space3, φ (a, x) * ‖(u a).1 x‖ ^ 2) +
        (∫ t in Set.Ioo a b, ∫ x : Space3,
          ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
              (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x
                + inner ℝ (B t x) (gradScalar (fun y => φ (t, y)) x))
            + ∑ i : Fin 3, ∑ k : Fin 3,
                F t x i k * (φ (t, x) * (gradU t x k) i +
                  ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)
            + p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)))) :
    ((1 / 2 : ℝ) * ∫ x : Space3, φ (b, x) * ‖(u b).1 x‖ ^ 2) -
    ((1 / 2 : ℝ) * ∫ x : Space3, φ (a, x) * ‖(u a).1 x‖ ^ 2) +
    (∫ t in Set.Ioo a b, ∫ x : Space3,
      (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
          (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq gradU t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
            inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x))) =
    ∫ t in Set.Ioo a b, ∫ x : Space3,
      ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
          inner ℝ (B t x - (u t).1 x) (gradScalar (fun y => φ (t, y)) x)
        + ∑ i : Fin 3, ∑ k : Fin 3,
            F t x i k * (φ (t, x) * (gradU t x k) i +
              ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) := by
  let μ : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  rcases scalar_test_bounds hφ_sm hφ_supp with ⟨C_φ, hCφ, hφ_bd, hlin_bd, hgr_bd, hpd_bd, hc_lin, hc_gr, hc_pd⟩
  rcases hB_bd with ⟨C_B0, hCB0⟩
  let C_B : ℝ := max C_B0 0
  rcases energySpace_joint_rep hf ha hab u hu_cont with ⟨u_rep, hu_rep_meas, hu_rep_ae⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hu_cont with ⟨Mu0, hMu0⟩
  let E0 : ℝ := (max Mu0 0) ^ 2
  have hu_L2 : MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm hu_rep_meas).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2) μ := hu_rep_meas.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u t).1).aestronglyMeasurable).mp
                 (Lp.memLp (u t).1)).congr (by filter_upwards [hu_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := E0) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖u_rep t x‖ ^ 2‖) = fun x => ‖u_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖u_rep t x‖ ^ 2 = ‖(u t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (u t).1]
      exact integral_congr_ae (by filter_upwards [hu_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMu0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
  have hu_sq_int : Integrable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu_rep_meas).mp hu_L2
  have hgrad_sq_int : Integrable (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2) μ :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hgrad_mem i).aestronglyMeasurable).mp (hgrad_mem i)
  let G0 : ℝ := max (∫ t in Set.Ioo a b, ∫ x : Space3, gradNormSq gradU t x) 0
  have hu_L10 : MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3) μ :=
    (ns.gagliardo_nirenberg_3d_global a b E0 G0 u u_rep gradU hab (sq_nonneg _) (le_max_right _ _)
      hu_cont hu_rep_meas hu_rep_ae hgrad_mem hgrad_weak
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMu0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2)
      (le_max_left _ _)).1
  have hu_cube_int : Integrable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2 * ‖u_rep tx.1 tx.2‖) μ :=
    (integral_sq_mul_le_L2_L103 hu_L2 hu_L10 hu_L2 hu_L10).1
  -- Show all 5 integrand pieces are `Integrable` on `μ`!
  have hI_grad : Integrable (fun tx : ℝ × Space3 => φ tx * gradNormSq gradU tx.1 tx.2) μ :=
    (hgrad_sq_int.const_mul C_φ).mono' (hφ_sm.continuous.aestronglyMeasurable.mul hgrad_sq_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun tx => by
        have hgnn : 0 ≤ gradNormSq gradU tx.1 tx.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgnn]
        exact mul_le_mul_of_nonneg_right (hφ_bd tx.1 tx.2) hgnn)
  have hI_lin : Integrable (fun tx : ℝ × Space3 =>
      (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2)) μ :=
    (hu_sq_int.const_mul ((1 / 2 : ℝ) * C_φ)).mono'
      (((hu_rep_meas.norm.pow 2).const_mul _).mul hc_lin.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun tx => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
        have := mul_le_mul_of_nonneg_left (hlin_bd tx.1 tx.2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖u_rep tx.1 tx.2‖))
        linarith)
  have hI_Bu : Integrable (fun tx : ℝ × Space3 =>
      (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ := by
    refine (hu_sq_int.const_mul ((1 / 2 : ℝ) * C_B * C_φ)).mono'
      (((hu_rep_meas.norm.pow 2).const_mul _).mul (hB_meas.inner hc_gr.aestronglyMeasurable)) ?_
    dsimp only [μ]; rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
    have hin : |inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)| ≤ C_B * C_φ :=
      le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul (le_trans (hCB0 tx.1 (Set.Ioo_subset_Icc_self htx.1) tx.2) (le_max_left _ _))
          (hgr_bd tx.1 tx.2) (norm_nonneg _) (le_max_right _ _))
    have := mul_le_mul_of_nonneg_left hin (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖u_rep tx.1 tx.2‖))
    linarith
  have hI_uu : Integrable (fun tx : ℝ × Space3 =>
      (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ :=
    (hu_cube_int.const_mul ((1 / 2 : ℝ) * C_φ)).mono'
      (((hu_rep_meas.norm.pow 2).const_mul _).mul (hu_rep_meas.inner hc_gr.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun tx => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
        have hin : |inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)| ≤ ‖u_rep tx.1 tx.2‖ * C_φ :=
          le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hgr_bd tx.1 tx.2) (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left hin (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖u_rep tx.1 tx.2‖))
        linarith)
  have hI_pu : Integrable (fun tx : ℝ × Space3 =>
      p tx.1 tx.2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ := by
    have hugr : MemLp (fun tx : ℝ × Space3 => inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) 2 μ :=
      (hu_L2.norm.const_mul C_φ).mono' (hu_rep_meas.inner hc_gr.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => by
          rw [Real.norm_eq_abs]
          have h1 := le_trans (abs_real_inner_le_norm (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2))
            (mul_le_mul_of_nonneg_left (hgr_bd tx.1 tx.2) (norm_nonneg (u_rep tx.1 tx.2)))
          linarith)
    exact hp_mem.integrable_mul hugr
  have hI_F : Integrable (fun tx : ℝ × Space3 =>
      ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
        (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) μ := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
    have hm1 : MemLp (fun tx : ℝ × Space3 => φ tx * (gradU tx.1 tx.2 k) i) 2 μ :=
      ((hgrad_mem k).norm.const_mul C_φ).mono'
        (hφ_sm.continuous.aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hgrad_mem k).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun tx => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hφ_bd tx.1 tx.2) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradU tx.1 tx.2 k) i)
            (abs_nonneg _) hCφ.le)
    have hm2 : MemLp (fun tx : ℝ × Space3 => (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) 2 μ :=
      (hu_L2.norm.const_mul C_φ).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hu_rep_meas).mul (hc_pd k).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u_rep tx.1 tx.2) i)
            (hpd_bd tx.1 tx.2 k) (abs_nonneg _) (norm_nonneg _)
          linarith)
    exact (hF_mem i k).integrable_mul (hm1.add hm2)
  -- Convert `hid` and the target identity to product integrals over `μ` using `hu_rep_ae` and close by `linarith`!
  have hL_prod : ∫ t in Set.Ioo a b, ∫ x : Space3, φ (t, x) * gradNormSq gradU t x =
      ∫ tx : ℝ × Space3, φ tx * gradNormSq gradU tx.1 tx.2 ∂μ := (integral_prod _ hI_grad).symm
  have hR_int : Integrable (fun tx : ℝ × Space3 =>
      (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2 +
          inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) +
      (∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
        (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) +
      p tx.1 tx.2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ := by
    have h12 : Integrable (fun tx : ℝ × Space3 =>
        (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2 +
          inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2))) μ :=
      (hI_lin.add hI_Bu).congr (Filter.Eventually.of_forall fun tx => by simp only [Pi.add_apply]; ring)
    exact (h12.add hI_F).add hI_pu
  have hR_eq : ∫ t in Set.Ioo a b, ∫ x : Space3,
        ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
            (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x
              + inner ℝ (B t x) (gradScalar (fun y => φ (t, y)) x))
          + ∑ i : Fin 3, ∑ k : Fin 3,
              F t x i k * (φ (t, x) * (gradU t x k) i +
                ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)
          + p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
      (∫ tx, (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2) ∂μ) +
      (∫ tx, (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ∂μ) +
      (∫ tx, ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
        (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ∂μ) +
      (∫ tx, p tx.1 tx.2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ∂μ) := by
    have hcongr : ∫ t in Set.Ioo a b, ∫ x : Space3,
          ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
              (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x
                + inner ℝ (B t x) (gradScalar (fun y => φ (t, y)) x))
            + ∑ i : Fin 3, ∑ k : Fin 3,
                F t x i k * (φ (t, x) * (gradU t x k) i +
                  ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)
            + p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
        ∫ tx : ℝ × Space3,
          ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2)
            + (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)
            + ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
                (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)
            + p tx.1 tx.2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) ∂μ := by
      have hR_int' : Integrable (fun tx : ℝ × Space3 =>
          (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2)
            + (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)
            + ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
                (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)
            + p tx.1 tx.2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ :=
        ((hI_lin.add hI_Bu).add hI_F).add hI_pu
      rw [integral_prod _ hR_int']
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hu_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]; ring
    rw [hcongr]
    have h12 : Integrable (fun tx : ℝ × Space3 =>
        (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2) +
        (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ :=
      hI_lin.add hI_Bu
    have h123 : Integrable (fun tx : ℝ × Space3 =>
        ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2) +
        (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) +
        ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
          (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) μ :=
      h12.add hI_F
    rw [integral_add h123 hI_pu, integral_add h12 hI_F, integral_add hI_lin hI_Bu]
  have hLHS_int : Integrable (fun tx : ℝ × Space3 =>
      -(1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2) +
      gradNormSq gradU tx.1 tx.2 * φ tx -
      ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 + p tx.1 tx.2) *
        inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ :=
    (((hI_lin.neg.add hI_grad).sub hI_uu).sub hI_pu).congr
      (Filter.Eventually.of_forall fun tx => by simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring)
  have hLHS_eq : ∫ t in Set.Ioo a b, ∫ x : Space3,
        (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
            (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
          + gradNormSq gradU t x * φ (t, x)
          - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
              inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
      -(∫ tx, (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2) ∂μ) +
      (∫ tx, φ tx * gradNormSq gradU tx.1 tx.2 ∂μ) -
      (∫ tx, (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ∂μ) -
      (∫ tx, p tx.1 tx.2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ∂μ) := by
    have hcongr : ∫ t in Set.Ioo a b, ∫ x : Space3,
          (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
              (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
            + gradNormSq gradU t x * φ (t, x)
            - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
                inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
        ∫ tx : ℝ × Space3,
          (-(1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2)
            + gradNormSq gradU tx.1 tx.2 * φ tx
            - ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 + p tx.1 tx.2) *
                inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) ∂μ := by
      rw [integral_prod _ hLHS_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hu_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]
    rw [hcongr]
    have hI_lin_neg : Integrable (fun tx : ℝ × Space3 =>
        -((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2))) μ :=
      hI_lin.neg
    have h1 : Integrable (fun tx : ℝ × Space3 =>
        -((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2)) +
        φ tx * gradNormSq gradU tx.1 tx.2) μ := hI_lin_neg.add hI_grad
    have h2 : Integrable (fun tx : ℝ × Space3 =>
        (-((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2)) +
        φ tx * gradNormSq gradU tx.1 tx.2) -
        (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ := h1.sub hI_uu
    have hrew : (fun tx : ℝ × Space3 =>
        -(1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2) +
        gradNormSq gradU tx.1 tx.2 * φ tx -
        ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 + p tx.1 tx.2) *
          inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) =
      fun tx =>
        ((-((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2)) +
          φ tx * gradNormSq gradU tx.1 tx.2) -
          (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) -
        p tx.1 tx.2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) := funext fun tx => by ring
    rw [hrew, integral_sub h2 hI_pu, integral_sub h1 hI_uu, integral_add hI_lin_neg hI_grad, integral_neg]
  have hRHS_int : Integrable (fun tx : ℝ × Space3 =>
      (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2 - u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) +
      ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
        (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) μ :=
    ((hI_Bu.sub hI_uu).add hI_F).congr
      (Filter.Eventually.of_forall fun tx => by simp only [Pi.add_apply, Pi.sub_apply]; rw [inner_sub_left]; ring)
  have hRHS_eq : ∫ t in Set.Ioo a b, ∫ x : Space3,
        ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ (B t x - (u t).1 x) (gradScalar (fun y => φ (t, y)) x) +
          ∑ i : Fin 3, ∑ k : Fin 3, F t x i k *
            (φ (t, x) * (gradU t x k) i + ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) =
      (∫ tx, (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ∂μ) -
      (∫ tx, (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ∂μ) +
      (∫ tx, ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
        (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ∂μ) := by
    have hcongr : ∫ t in Set.Ioo a b, ∫ x : Space3,
          ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ (B t x - (u t).1 x) (gradScalar (fun y => φ (t, y)) x) +
            ∑ i : Fin 3, ∑ k : Fin 3, F t x i k *
              (φ (t, x) * (gradU t x k) i + ((u t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) =
        ∫ tx : ℝ × Space3,
          ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2 - u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) +
            ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
              (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) ∂μ := by
      rw [integral_prod _ hRHS_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hu_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]
    rw [hcongr]
    have h1 : Integrable (fun tx : ℝ × Space3 =>
        (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) -
        (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ :=
      hI_Bu.sub hI_uu
    have hrew : (fun tx : ℝ × Space3 =>
        (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2 - u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) +
        ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
          (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) =
      fun tx =>
        ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (B tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) -
         (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 * inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) +
        ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k *
          (φ tx * (gradU tx.1 tx.2 k) i + (u_rep tx.1 tx.2 i) * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) :=
      funext fun tx => by rw [inner_sub_left]; ring
    rw [hrew, integral_add h1 hI_F, integral_sub hI_Bu hI_uu]
  rw [hL_prod, hR_eq] at hid
  rw [hLHS_eq, hRHS_eq]
  linarith

/-- Left piece `[ε, T0]` local energy identity for `uL = w + V_H`, `gradL = gradW + multiGradV`,
`pL = p_w + p_V`, rearranged via `rearrange_parabolic_local_energy`. -/
private lemma left_piece_local_energy_id
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {ε T0 h : ℝ} (hε : 0 < ε) (hεT0 : ε < T0) (hT01 : T0 < 1) (hh : 0 < h)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (p_V : ℝ → Space3 → ℝ)
    (hpV_mem : MemLp (fun tx : ℝ × Space3 => p_V tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (hpV_dist : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo ε 1, ∫ x : Space3,
        (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p_V t x * divVec (fun y => η (t, y)) x) = 0)
    (φ : ℝ × Space3 → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_eps : ∀ x : Space3, φ (ε, x) = 0) :
    ((1 / 2 : ℝ) * ∫ x : Space3, φ (T0, x) * ‖(w T0 + V_H T0).1 x‖ ^ 2) +
    (∫ t in Set.Ioo ε T0, ∫ x : Space3,
      (-(1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 + (p_w t x + p_V t x)) *
            inner ℝ ((w t + V_H t).1 x) (gradScalar (fun y => φ (t, y)) x))) =
    ∫ t in Set.Ioo ε T0, ∫ x : Space3,
      ((1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
              (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
                ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) := by
  let uL : ℝ → EnergySpace := fun t => w t + V_H t
  let gradL : ℝ → Space3 → Fin 3 → Space3 := fun t x k => gradW t x k + multiGradV c θ cfg b t x k
  let pL : ℝ → Space3 → ℝ := fun t x => p_w t x + p_V t x
  let μL : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
  have hε1 : ε < 1 := lt_trans hεT0 hT01
  have hsubM : μL ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
  have hV_Icc : ContinuousOn V_H (Set.Icc ε T0) := hV_cont.mono fun t ht => lt_of_lt_of_le hε ht.1
  have hw_Icc : ContinuousOn w (Set.Icc ε T0) := hreg.continuous_H.mono (Set.Icc_subset_Icc_right hT01.le)
  have huL_cont : ContinuousOn uL (Set.Icc ε T0) := hw_Icc.add hV_Icc
  rcases multiGradV_L2_and_weakGrad c θ cfg b V_H hV_ae with ⟨hgradV_mem, _, hgradV_weak⟩
  rcases multiApproxFlux_memLp2 c θ cfg b V_H hV_ae hV_cont hε hε1 with ⟨_, BV, _, hBV_nn, _, hV_unif, hV_m1, hFV_m1, _⟩
  rcases multiDefectTensor_L2_bound c θ cfg b with ⟨_, _, _, hD_st⟩
  rcases energySpace_joint_rep hf hε.le hεT0 w hw_Icc with ⟨w_rep, hw_rep_meas, hw_rep_ae⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hw_Icc with ⟨Mw0, hMw0⟩
  let BL : ℝ → Space3 → Space3 := fun t x => mollify ker h (w t).1 x + multiApproxProfile c θ cfg b t x
  let FL : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i k =>
    -(outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - w_rep t x) i k)
  have hgradL_mem : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradL tx.1 tx.2 i) 2 μL := fun i =>
    ((hreg.grad_memLp2 i).mono_measure hsubM).add
      ((hgradV_mem i).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hε.le hT01.le) le_rfl) le_rfl))
  have hgradL_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradL t x i) (η x) = -(∫ x : Space3, inner ℝ ((uL t).1 x) (partialDerivVec i η x)) := by
    have hw_sub := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) hreg.weak_grad
    have hgw_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), ∀ i : Fin 3, MemLp (fun x => gradW t x i) 2 volume := by
      rw [ae_all_iff]; intro i
      have hm := (hreg.grad_memLp2 i).mono_measure hsubM
      have hint := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hsm_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), AEStronglyMeasurable (fun x => gradW t x i) volume := by
        filter_upwards [Measure.ae_ae_of_ae_prod hm.coeFn_toLp] with t ht
        exact ((Lp.stronglyMeasurable _).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
      filter_upwards [hint.prod_right_ae, hsm_ae] with t h1 h2; exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
    have hgv_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), ∀ i : Fin 3, MemLp (fun x => multiGradV c θ cfg b t x i) 2 volume := by
      rw [ae_all_iff]; intro i
      have hm := (hgradV_mem i).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hε.le hT01.le) le_rfl) le_rfl)
      have hint := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hsm_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), AEStronglyMeasurable (fun x => multiGradV c θ cfg b t x i) volume := by
        filter_upwards [Measure.ae_ae_of_ae_prod hm.coeFn_toLp] with t ht
        exact ((Lp.stronglyMeasurable _).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
      filter_upwards [hint.prod_right_ae, hsm_ae] with t h1 h2; exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
    filter_upwards [hw_sub, hgw_sl, hgv_sl, ae_restrict_mem measurableSet_Ioo] with t htw hgw hgv ht i η hη
    have hη_L2 : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
    have hpd_L2 : MemLp (partialDerivVec i η) 2 volume := by
      have hc : Continuous (partialDerivVec i η) :=
        (ContinuousLinearMap.apply ℝ Space3 (basis3 i)).continuous.comp (hη.1.continuous_fderiv (by simp))
      have hs : HasCompactSupport (partialDerivVec i η) :=
        HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => by
          by_contra hnot
          have h0 : η =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hx (by simp [partialDerivVec, h0.fderiv_eq])
      exact hc.memLp_of_hasCompactSupport hs
    have hi1 : Integrable (fun x => inner ℝ (gradW t x i) (η x)) :=
      (L2.integrable_inner ((hgw i).toLp _) (hη_L2.toLp _)).congr (by
        filter_upwards [(hgw i).coeFn_toLp, hη_L2.coeFn_toLp] with x h1 h2; rw [h1, h2])
    have hi2 : Integrable (fun x => inner ℝ (multiGradV c θ cfg b t x i) (η x)) :=
      (L2.integrable_inner ((hgv i).toLp _) (hη_L2.toLp _)).congr (by
        filter_upwards [(hgv i).coeFn_toLp, hη_L2.coeFn_toLp] with x h1 h2; rw [h1, h2])
    have hi3 : Integrable (fun x => inner ℝ ((w t).1 x) (partialDerivVec i η x)) :=
      (L2.integrable_inner (w t).1 (hpd_L2.toLp _)).congr (by filter_upwards [hpd_L2.coeFn_toLp] with x hx; rw [hx])
    have hi4 : Integrable (fun x => inner ℝ ((V_H t).1 x) (partialDerivVec i η x)) :=
      (L2.integrable_inner (V_H t).1 (hpd_L2.toLp _)).congr (by filter_upwards [hpd_L2.coeFn_toLp] with x hx; rw [hx])
    have hadd_r : ∫ x : Space3, inner ℝ ((uL t).1 x) (partialDerivVec i η x) =
        (∫ x : Space3, inner ℝ ((w t).1 x) (partialDerivVec i η x)) +
        (∫ x : Space3, inner ℝ ((V_H t).1 x) (partialDerivVec i η x)) := by
      rw [← integral_add hi3 hi4]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (w t).1 (V_H t).1] with x hx
      change inner ℝ (((w t).1 + (V_H t).1) x) _ = _; rw [hx, Pi.add_apply, inner_add_left]
    simp_rw [gradL, inner_add_left]
    rw [integral_add hi1 hi2, htw i η hη, hgradV_weak t (lt_trans hε ht.1) i η hη, hadd_r]; ring
  have hV_m := hV_m1.mono_measure hsubM
  have hFV_m := fun i k => (hFV_m1 i k).mono_measure hsubM
  have hmoll_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2) μL := by
    have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2)
        (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε T0 ×ˢ Set.univ)) :=
      ((mollify_continuousOn_spacetime ker hh hw_Icc).mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [← Measure.restrict_prod_eq_prod_univ] at h1
  have hBL_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => BL tx.1 tx.2) μL :=
    hmoll_m.add hV_m.aestronglyMeasurable
  let C_ker : ℝ := (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2)
  have hCk : 0 ≤ C_ker := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (Real.rpow_nonneg hh.le _)
  have hBL_bd : ∃ C_B : ℝ, ∀ t ∈ Set.Icc ε T0, ∀ x : Space3, ‖BL t x‖ ≤ C_B :=
    ⟨C_ker * max Mw0 0 + BV, fun t ht x => le_trans (norm_add_le _ _) (add_le_add
      (le_trans (mollify_norm_le_L2 ker hh (w t).1 x)
        (mul_le_mul_of_nonneg_left (le_trans (hMw0 t ht) (le_max_left _ _)) hCk))
      (hV_unif t ⟨ht.1, le_trans ht.2 hT01.le⟩ x))⟩
  have hBL_div : ∀ t ∈ Set.Icc ε T0, ∀ ψ : Space3 → ℝ, IsSmoothCompactScalar ψ →
      ∫ x : Space3, inner ℝ (BL t x) (gradScalar ψ x) = 0 := by
    intro t ht ψ hψ
    have hg_L2 : MemLp (gradScalar ψ) 2 volume :=
      (continuous_gradScalar_of_smooth hψ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hψ)
    have hm_L2 : MemLp (mollify ker h (w t).1) 2 volume := by
      simpa using (mollify_Lp_norm_le ker hh (by norm_num : (1 : ℝ) ≤ 2) (w t).1 (by simpa using Lp.memLp (w t).1)).1
    have hV_L2 : MemLp (multiApproxProfile c θ cfg b t) 2 volume :=
      (Lp.memLp (V_H t).1).ae_eq (hV_ae t (lt_of_lt_of_le hε ht.1))
    have hi1 : Integrable (fun x => inner ℝ (mollify ker h (w t).1 x) (gradScalar ψ x)) :=
      (L2.integrable_inner (hm_L2.toLp _) (hg_L2.toLp _)).congr (by
        filter_upwards [hm_L2.coeFn_toLp, hg_L2.coeFn_toLp] with x h1 h2; rw [h1, h2])
    have hi2 : Integrable (fun x => inner ℝ (multiApproxProfile c θ cfg b t x) (gradScalar ψ x)) :=
      (L2.integrable_inner (hV_L2.toLp _) (hg_L2.toLp _)).congr (by
        filter_upwards [hV_L2.coeFn_toLp, hg_L2.coeFn_toLp] with x h1 h2; rw [h1, h2])
    simp_rw [BL, inner_add_left]
    rw [integral_add hi1 hi2, mollify_weakDivFree ker hh (w t) ψ hψ, zero_add]
    have hcongr : ∫ x : Space3, inner ℝ (multiApproxProfile c θ cfg b t x) (gradScalar ψ x) =
        ∫ x : Space3, inner ℝ ((V_H t).1 x) (gradScalar ψ x) :=
      integral_congr_ae (by filter_upwards [hV_ae t (lt_of_lt_of_le hε ht.1)] with x hx; rw [hx])
    rw [hcongr]; exact (V_H t).2 ψ hψ
  have hw_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) 2 μL := by
    refine (memLp_two_iff_integrable_sq_norm hw_rep_meas).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μL := hw_rep_meas.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w t).1).aestronglyMeasurable).mp
                 (Lp.memLp (w t).1)).congr (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := (max Mw0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖w_rep t x‖ ^ 2‖) = fun x => ‖w_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖w_rep t x‖ ^ 2 = ‖(w t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (w t).1]
      exact integral_congr_ae (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMw0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
  have hmoll_L2 : MemLp (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2) 2 μL := by
    refine (memLp_two_iff_integrable_sq_norm hmoll_m).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖mollify ker h (w tx.1).1 tx.2‖ ^ 2) μL := hmoll_m.norm.pow 2
    rw [integrable_prod_iff hms]
    have hsl : ∀ t ∈ Set.Ioo ε T0, Integrable (fun x => ‖mollify ker h (w t).1 x‖ ^ 2) volume ∧
        ∫ x : Space3, ‖mollify ker h (w t).1 x‖ ^ 2 ≤ (max Mw0 0) ^ 2 := fun t ht => by
      have h2 := mollify_Lp_norm_le ker hh (by norm_num : (1 : ℝ) ≤ 2) (w t).1 (by simpa using Lp.memLp (w t).1)
      have hmem2 : MemLp (mollify ker h (w t).1) 2 volume := by simpa using h2.1
      refine ⟨(memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2, ?_⟩
      have hr2 : ∫ x : Space3, ‖mollify ker h (w t).1 x‖ ^ 2 ≤ ∫ x : Space3, ‖(w t).1 x‖ ^ 2 := by
        simpa only [Real.rpow_two] using h2.2
      rw [l2_norm_sq_eq (w t).1] at hr2
      exact le_trans hr2 (pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMw0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2)
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact (hsl t ht).1, ?_⟩
    refine (integrableOn_const (C := (max Mw0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖mollify ker h (w t).1 x‖ ^ 2‖) = fun x => ‖mollify ker h (w t).1 x‖ ^ 2 :=
      funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]; exact (hsl t ht).2
  have hFL_mem : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => FL tx.1 tx.2 i k) 2 μL := by
    intro i k
    have hdiff_L2 : MemLp (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) 2 μL :=
      hmoll_L2.sub hw_L2
    have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space3 => FL tx.1 tx.2 i k) μL :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hV_m.aestronglyMeasurable).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hdiff_L2.aestronglyMeasurable)).neg
    refine (hdiff_L2.norm.const_mul BV).mono' hmeas ?_
    dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k
    have h2 : ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ≤ BV := hV_unif tx.1 ⟨htx.1.1.le, le_trans htx.1.2.le hT01.le⟩ tx.2
    have hsq : ‖FL tx.1 tx.2 i k‖ ^ 2 ≤ (BV * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖) ^ 2 := by
      dsimp only [FL]; rw [norm_neg, Real.norm_eq_abs, sq_abs, mul_pow]
      exact le_trans h1 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _))
    nlinarith [norm_nonneg (FL tx.1 tx.2 i k), mul_nonneg hBV_nn (norm_nonneg (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2))]
  have hpL_mem : MemLp (fun tx : ℝ × Space3 => pL tx.1 tx.2) 2 μL :=
    (hreg.pressure_memLp2.mono_measure hsubM).add (hpV_mem.mono_measure hsubM)
  have huL_dist : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo ε T0 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((uL t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, (outerProd ((uL t).1 x) (BL t x) i k + FL t x i k) *
              partialDerivScalar k (fun y => η (t, y) i) x
          - pL t x * divVec (fun y => η (t, y)) x) = 0 := by
    intro η hη_sm hη_supp hη_tsupp
    have hη_in1 : tsupport η ⊆ Set.Ioo ε 1 ×ˢ Set.univ :=
      Set.Subset.trans hη_tsupp (Set.prod_mono (Set.Ioo_subset_Ioo_right hT01.le) Set.Subset.rfl)
    have h1 := hreg.distributional_eq η hη_sm hη_supp hη_in1
    have h2 := hpV_dist η hη_sm hη_supp hη_in1
    have hvanish : ∀ (t : ℝ), t ∈ Set.Ioo ε 1 \ Set.Ioo ε T0 → ∀ x : Space3,
        timeDerivVec η t x = 0 ∧ laplacianVec (fun y => η (t, y)) x = 0 ∧
        (∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0) ∧
        divVec (fun y => η (t, y)) x = 0 := fun t ht x => by
      have hnot : (t, x) ∉ tsupport η := fun hm => ht.2 (hη_tsupp hm).1
      have hloc : η =ᶠ[𝓝 (t, x)] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with r hr
        exact image_eq_zero_of_notMem_tsupport hr
      have ht0 : timeDerivVec η t x = 0 := by
        unfold timeDerivVec
        have hl : (fun s : ℝ => η (s, x)) =ᶠ[𝓝 t] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
        rw [hl.deriv_eq]; simp
      have hsp : (fun y : Space3 => η (t, y)) =ᶠ[𝓝 x] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
      have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0 := fun i k => by
        have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
          simpa using congrArg (fun v : Space3 => v i) hy
        simp [partialDerivScalar, hc.fderiv_eq]
      have hlap0 : laplacianVec (fun y => η (t, y)) x = 0 := by
        ext i; change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (t, y) i) z) x = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η (t, y) i) z) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hsp.eventually_nhds] with z hz
          have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
            simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hc.fderiv_eq]
        rw [partialDerivScalar, hz1.fderiv_eq]; simp
      exact ⟨ht0, hlap0, hpd0, Finset.sum_eq_zero fun i _ => hpd0 i i⟩
    have h1' : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                + outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k
                + outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k
                + multiDefectTensor c θ cfg b t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
          - p_w t x * divVec (fun y => η (t, y)) x) = 0 := by
      rw [← h1]
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo_right hT01.le) (Filter.Eventually.of_forall fun t ht => by
          have hz : ∀ x : Space3,
              (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
                - ∑ i : Fin 3, ∑ k : Fin 3,
                    (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                      + outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k
                      + outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k
                      + multiDefectTensor c θ cfg b t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
                - p_w t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
            rcases hvanish t ht x with ⟨a1, a2, a3, a4⟩; simp [a1, a2, a3, a4]
          simp_rw [hz, integral_zero])).symm
    have h2' : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p_V t x * divVec (fun y => η (t, y)) x) = 0 := by
      rw [← h2]
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo_right hT01.le) (Filter.Eventually.of_forall fun t ht => by
          have hz : ∀ x : Space3,
              (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
                - ∑ i : Fin 3, ∑ k : Fin 3,
                    multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x
                - p_V t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
            rcases hvanish t ht x with ⟨a1, a2, a3, a4⟩; simp [a1, a2, a3, a4]
          simp_rw [hz, integral_zero])).symm
    have htl := spacetime_test_lin_memLp2 (a := ε) (b := T0) hη_sm hη_supp
    have htpd := fun i k => spacetime_test_pd_memLp2 (a := ε) (b := T0) hη_sm hη_supp i k
    have htdiv := spacetime_test_div_memLp2 (a := ε) (b := T0) hη_sm hη_supp
    have hflux1_m : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 =>
        outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k
          + outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
          + outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
          + multiDefectTensor c θ cfg b tx.1 tx.2 i k) 2 μL := by
      intro i k
      have ht1 : MemLp (fun tx : ℝ × Space3 => outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k) 2 μL := by
        refine (hw_L2.norm.const_mul (C_ker * max Mw0 0)).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_rep_meas).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hmoll_m)) ?_
        dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k
        have h2 : ‖mollify ker h (w tx.1).1 tx.2‖ ≤ C_ker * max Mw0 0 :=
          le_trans (mollify_norm_le_L2 ker hh (w tx.1).1 tx.2)
            (mul_le_mul_of_nonneg_left (le_trans (hMw0 tx.1 (Set.Ioo_subset_Icc_self htx.1)) (le_max_left _ _)) hCk)
        have hsq : ‖outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k‖ ^ 2 ≤
            (C_ker * max Mw0 0 * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k),
          mul_nonneg (mul_nonneg hCk (le_max_right Mw0 0)) (norm_nonneg (w_rep tx.1 tx.2))]
      have ht2 : MemLp (fun tx : ℝ × Space3 => outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k) 2 μL := by
        refine (hw_L2.norm.const_mul BV).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_rep_meas).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hV_m.aestronglyMeasurable)) ?_
        dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
        have h2 : ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ≤ BV := hV_unif tx.1 ⟨htx.1.1.le, le_trans htx.1.2.le hT01.le⟩ tx.2
        have hsq : ‖outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k‖ ^ 2 ≤
            (BV * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k),
          mul_nonneg hBV_nn (norm_nonneg (w_rep tx.1 tx.2))]
      have ht3 : MemLp (fun tx : ℝ × Space3 => outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k) 2 μL := by
        refine (hw_L2.norm.const_mul BV).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hV_m.aestronglyMeasurable).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hw_rep_meas)) ?_
        dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
        have h2 : ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ≤ BV := hV_unif tx.1 ⟨htx.1.1.le, le_trans htx.1.2.le hT01.le⟩ tx.2
        have hsq : ‖outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k‖ ^ 2 ≤
            (BV * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k),
          mul_nonneg hBV_nn (norm_nonneg (w_rep tx.1 tx.2))]
      exact ((ht1.add ht2).add ht3).add ((hD_st ε hε hε1 i k).mono_measure hsubM)
    have hprod1 : Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (w_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k
                + outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
                + outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
                + multiDefectTensor c θ cfg b tx.1 tx.2 i k) * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_w tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) μL :=
      (((L2.integrable_inner (hw_L2.toLp _) (htl.toLp _)).congr (by
        filter_upwards [hw_L2.coeFn_toLp, htl.coeFn_toLp] with tx h1 h2; rw [h1, h2])).neg.sub
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hflux1_m i k).integrable_mul (htpd i k))).sub
        ((hreg.pressure_memLp2.mono_measure hsubM).integrable_mul htdiv)
    have hprod2 : Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_V tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) μL :=
      (((L2.integrable_inner (hV_m.toLp _) (htl.toLp _)).congr (by
        filter_upwards [hV_m.coeFn_toLp, htl.coeFn_toLp] with tx h1 h2; rw [h1, h2])).neg.sub
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hFV_m i k).integrable_mul (htpd i k))).sub
        ((hpV_mem.mono_measure hsubM).integrable_mul htdiv)
    have hp1_eq : ∫ tx : ℝ × Space3,
        (-inner ℝ (w_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k
                + outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
                + outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
                + multiDefectTensor c θ cfg b tx.1 tx.2 i k) * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_w tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) ∂μL = 0 := by
      rw [integral_prod _ hprod1, ← h1']
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]
    have hp2_eq : ∫ tx : ℝ × Space3,
        (-inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_V tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) ∂μL = 0 := by
      rw [integral_prod _ hprod2, ← h2']
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hV_ae t (lt_trans hε ht.1)] with x hx; rw [hx]
    have hsum_p := integral_add hprod1 hprod2
    rw [hp1_eq, hp2_eq, add_zero] at hsum_p
    have hprod12 : Integrable (fun tx : ℝ × Space3 =>
        (-inner ℝ (w_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k
                + outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
                + outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
                + multiDefectTensor c θ cfg b tx.1 tx.2 i k) * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_w tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) +
        (-inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_V tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2)) μL := hprod1.add hprod2
    rw [integral_prod _ hprod12] at hsum_p
    rw [← hsum_p]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
    filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), hV_ae t (lt_trans hε ht.1),
      Lp.coeFn_add (w t).1 (V_H t).1] with x hwx hVx hadd
    have huL_x : (uL t).1 x = w_rep t x + multiApproxProfile c θ cfg b t x := by
      change ((w t).1 + (V_H t).1) x = _; rw [hadd, Pi.add_apply, hwx, hVx]
    rw [huL_x, inner_add_left]
    have hsum_eq : ∑ i : Fin 3, ∑ k : Fin 3,
        (outerProd (w_rep t x + multiApproxProfile c θ cfg b t x) (BL t x) i k + FL t x i k) *
          partialDerivScalar k (fun y => η (t, y) i) x =
        (∑ i : Fin 3, ∑ k : Fin 3,
          (outerProd (w_rep t x) (mollify ker h (w t).1 x) i k
            + outerProd (w_rep t x) (multiApproxProfile c θ cfg b t x) i k
            + outerProd (multiApproxProfile c θ cfg b t x) (w_rep t x) i k
            + multiDefectTensor c θ cfg b t x i k) * partialDerivScalar k (fun y => η (t, y) i) x) +
        (∑ i : Fin 3, ∑ k : Fin 3,
          multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [BL, FL, multiApproxFlux, outerProd]
      simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    rw [hsum_eq]; dsimp only [pL]; ring
  have hidL := ns.parabolic_local_energy_identity ε T0 uL gradL BL FL pL hεT0 huL_cont hgradL_mem
    hgradL_weak hBL_meas hBL_bd hBL_div hFL_mem hpL_mem huL_dist φ hφ_sm hφ_supp T0 ⟨hεT0.le, le_rfl⟩
  have hrearr := rearrange_parabolic_local_energy hf ns hε.le hεT0 uL gradL BL FL pL huL_cont
    hgradL_mem hgradL_weak hBL_meas hBL_bd hFL_mem hpL_mem φ hφ_sm hφ_supp hidL
  simp_rw [hφ_eps, zero_mul, integral_zero, mul_zero, sub_zero] at hrearr
  rw [hrearr]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
  filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), hV_ae t (lt_trans hε ht.1),
    Lp.coeFn_add (w t).1 (V_H t).1] with x hwx hVx hadd
  have huL_x : (uL t).1 x = (w t).1 x + multiApproxProfile c θ cfg b t x := by
    change ((w t).1 + (V_H t).1) x = _; rw [hadd, Pi.add_apply, hVx]
  have hBsub : BL t x - (uL t).1 x = mollify ker h (w t).1 x - (w t).1 x := by
    dsimp only [BL]; rw [huL_x]; abel
  rw [hBsub]
  have hFsum : ∑ i : Fin 3, ∑ k : Fin 3,
      FL t x i k * (φ (t, x) * (gradL t x k) i + ((uL t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x) =
      -(∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
          (φ (t, x) * (gradL t x k) i + ((uL t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [FL]; rw [hwx]; ring
  rw [hFsum]; ring

/-- Right piece `[T0, T]` local energy identity for pure mollified continuation `(uR, gradR, pR)`. -/
private lemma right_piece_local_energy_id
    (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs) (ker : MollifierKernel)
    {T0 T h : ℝ} (hT0 : 0 < T0) (hT0T : T0 < T) (hh : 0 < h)
    (uR : ℝ → EnergySpace) (gradR : ℝ → Space3 → Fin 3 → Space3) (pR : ℝ → Space3 → ℝ)
    (huR_cont : ContinuousOn uR (Set.Ici T0))
    (hgradR_mem : ∀ T' : ℝ, T0 < T' → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradR tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (hgradR_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioi T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR t x i) (η x) =
          -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η x)))
    (hpR_mem : ∀ T' : ℝ, T0 < T' →
      MemLp (fun tx : ℝ × Space3 => pR tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (huR_dist : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioi T0, ∫ x : Space3,
        (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k *
                partialDerivScalar k (fun y => η (t, y) i) x
          - pR t x * divVec (fun y => η (t, y)) x) = 0)
    (φ : ℝ × Space3 → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_T : ∀ x : Space3, φ (T, x) = 0) :
    -((1 / 2 : ℝ) * ∫ x : Space3, φ (T0, x) * ‖(uR T0).1 x‖ ^ 2) +
    (∫ t in Set.Ioo T0 T, ∫ x : Space3,
      (-(1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 *
          (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq gradR t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 + pR t x) *
            inner ℝ ((uR t).1 x) (gradScalar (fun y => φ (t, y)) x))) =
    ∫ t in Set.Ioo T0 T, ∫ x : Space3,
      (1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 *
        inner ℝ (mollify ker h (uR t).1 x - (uR t).1 x) (gradScalar (fun y => φ (t, y)) x) := by
  let μR : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)
  have huR_Icc : ContinuousOn uR (Set.Icc T0 T) := huR_cont.mono fun t ht => ht.1
  have hgradR_weak_T : ∀ᵐ t ∂(volume.restrict (Set.Ioo T0 T)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η x)) :=
    ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl) hgradR_weak
  let BR : ℝ → Space3 → Space3 := fun t x => mollify ker h (uR t).1 x
  have hBR_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => BR tx.1 tx.2) μR := by
    have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => BR tx.1 tx.2)
        (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo T0 T ×ˢ Set.univ)) :=
      ((mollify_continuousOn_spacetime ker hh huR_Icc).mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [← Measure.restrict_prod_eq_prod_univ] at h1
  have hBR_bd : ∃ C_B : ℝ, ∀ t ∈ Set.Icc T0 T, ∀ x : Space3, ‖BR t x‖ ≤ C_B := by
    rcases isCompact_Icc.exists_bound_of_continuousOn huR_Icc with ⟨Mr0, hMr0⟩
    let C_ker : ℝ := (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2)
    have hCk : 0 ≤ C_ker := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (Real.rpow_nonneg hh.le _)
    exact ⟨C_ker * max Mr0 0, fun t ht x =>
      le_trans (mollify_norm_le_L2 ker hh (uR t).1 x) (mul_le_mul_of_nonneg_left (le_trans (hMr0 t ht) (le_max_left _ _)) hCk)⟩
  have hBR_div : ∀ t ∈ Set.Icc T0 T, ∀ ψ : Space3 → ℝ, IsSmoothCompactScalar ψ →
      ∫ x : Space3, inner ℝ (BR t x) (gradScalar ψ x) = 0 := fun t _ ψ hψ =>
    mollify_weakDivFree ker hh (uR t) ψ hψ
  have huR_dist_T : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo T0 T ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo T0 T, ∫ x : Space3,
        (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, (outerProd ((uR t).1 x) (BR t x) i k + 0) *
              partialDerivScalar k (fun y => η (t, y) i) x
          - pR t x * divVec (fun y => η (t, y)) x) = 0 := by
    intro η h1 h2 h3
    simp_rw [add_zero]
    have h_oi := huR_dist η h1 h2 (Set.Subset.trans h3 (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl))
    rw [← h_oi]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet Set.Ioo_subset_Ioi_self
      (Filter.Eventually.of_forall fun t ht => ?_)).symm
    have hz : ∀ x : Space3,
        (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, outerProd ((uR t).1 x) (BR t x) i k * partialDerivScalar k (fun y => η (t, y) i) x
          - pR t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
      have hnot : (t, x) ∉ tsupport η := fun hm => ht.2 (h3 hm).1
      have hloc : η =ᶠ[𝓝 (t, x)] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with r hr
        exact image_eq_zero_of_notMem_tsupport hr
      have ht0 : timeDerivVec η t x = 0 := by
        unfold timeDerivVec
        have hl : (fun s : ℝ => η (s, x)) =ᶠ[𝓝 t] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
        rw [hl.deriv_eq]; simp
      have hsp : (fun y : Space3 => η (t, y)) =ᶠ[𝓝 x] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
      have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0 := fun i k => by
        have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
          simpa using congrArg (fun v : Space3 => v i) hy
        simp [partialDerivScalar, hc.fderiv_eq]
      have hlap0 : laplacianVec (fun y => η (t, y)) x = 0 := by
        ext i; change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (t, y) i) z) x = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η (t, y) i) z) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hsp.eventually_nhds] with z hz
          have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
            simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hc.fderiv_eq]
        rw [partialDerivScalar, hz1.fderiv_eq]; simp
      have hdiv0 : divVec (fun y => η (t, y)) x = 0 := Finset.sum_eq_zero fun i _ => hpd0 i i
      simp [ht0, hlap0, hpd0, hdiv0]
    simp_rw [hz, integral_zero]
  have hidR := ns.parabolic_local_energy_identity T0 T uR gradR BR (fun _ _ _ _ => (0 : ℝ)) pR hT0T
    huR_Icc (hgradR_mem T hT0T) hgradR_weak_T hBR_meas hBR_bd hBR_div (fun _ _ => MemLp.zero)
    (hpR_mem T hT0T) huR_dist_T φ hφ_sm hφ_supp T ⟨hT0T.le, le_rfl⟩
  have hrearr := rearrange_parabolic_local_energy hf ns hT0.le hT0T uR gradR BR (fun _ _ _ _ => (0 : ℝ)) pR
    huR_Icc (hgradR_mem T hT0T) hgradR_weak_T hBR_meas hBR_bd (fun _ _ => MemLp.zero) (hpR_mem T hT0T)
    φ hφ_sm hφ_supp hidR
  simp_rw [hφ_T, zero_mul, integral_zero, mul_zero, zero_sub, Finset.sum_const_zero, add_zero] at hrearr
  exact hrearr


/-! ## Section 4G: Uniform `L^{10/3}` Velocity and `L^{5/3}` Pressure/Flux Bounds on Left and Right Pieces -/

/-- Subadditivity-type inequality for `(tensorNormSq (A + B + C + D))^{5/6}`:
`(tensorNormSq (A + B + C + D))^{5/6} ≤ 16 * ((tensorNormSq A)^{5/6} + (tensorNormSq B)^{5/6} + (tensorNormSq C)^{5/6} + (tensorNormSq D)^{5/6})`. -/
private lemma tensorNormSq_add4_rpow56 (A B C D : Fin 3 → Fin 3 → ℝ) :
    (tensorNormSq (fun i k => A i k + B i k + C i k + D i k)) ^ ((5 : ℝ) / 6) ≤
      16 * ((tensorNormSq A) ^ ((5 : ℝ) / 6) + (tensorNormSq B) ^ ((5 : ℝ) / 6) +
            (tensorNormSq C) ^ ((5 : ℝ) / 6) + (tensorNormSq D) ^ ((5 : ℝ) / 6)) := by
  have htn_nn : ∀ T : Fin 3 → Fin 3 → ℝ, 0 ≤ tensorNormSq T := fun T =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : tensorNormSq (fun i k => A i k + B i k + C i k + D i k) ≤
      4 * (tensorNormSq A + tensorNormSq B + tensorNormSq C + tensorNormSq D) := by
    unfold tensorNormSq
    rw [mul_add, mul_add, mul_add]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    nlinarith [sq_nonneg (A i k - B i k), sq_nonneg (A i k - C i k), sq_nonneg (A i k - D i k),
      sq_nonneg (B i k - C i k), sq_nonneg (B i k - D i k), sq_nonneg (C i k - D i k)]
  set a := tensorNormSq A
  set b := tensorNormSq B
  set c := tensorNormSq C
  set d := tensorNormSq D
  set m := max (max a b) (max c d)
  have hm_nn : 0 ≤ m := le_trans (htn_nn A) (le_trans (le_max_left a b) (le_max_left _ _))
  have hle16m : tensorNormSq (fun i k => A i k + B i k + C i k + D i k) ≤ 16 * m := by
    have ha : a ≤ m := le_trans (le_max_left a b) (le_max_left _ _)
    have hb : b ≤ m := le_trans (le_max_right a b) (le_max_left _ _)
    have hc : c ≤ m := le_trans (le_max_left c d) (le_max_right _ _)
    have hd : d ≤ m := le_trans (le_max_right c d) (le_max_right _ _)
    linarith
  have hpow : (tensorNormSq (fun i k => A i k + B i k + C i k + D i k)) ^ ((5 : ℝ) / 6) ≤
      (16 : ℝ) ^ ((5 : ℝ) / 6) * m ^ ((5 : ℝ) / 6) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hm_nn]
    exact Real.rpow_le_rpow (htn_nn _) hle16m (by norm_num)
  have h16_le : (16 : ℝ) ^ ((5 : ℝ) / 6) ≤ 16 := by
    calc (16 : ℝ) ^ ((5 : ℝ) / 6) ≤ (16 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16 := Real.rpow_one _
  have hm_pow : m ^ ((5 : ℝ) / 6) ≤ a ^ ((5 : ℝ) / 6) + b ^ ((5 : ℝ) / 6) + c ^ ((5 : ℝ) / 6) + d ^ ((5 : ℝ) / 6) := by
    have hnn1 : 0 ≤ a ^ ((5 : ℝ) / 6) := Real.rpow_nonneg (htn_nn A) _
    have hnn2 : 0 ≤ b ^ ((5 : ℝ) / 6) := Real.rpow_nonneg (htn_nn B) _
    have hnn3 : 0 ≤ c ^ ((5 : ℝ) / 6) := Real.rpow_nonneg (htn_nn C) _
    have hnn4 : 0 ≤ d ^ ((5 : ℝ) / 6) := Real.rpow_nonneg (htn_nn D) _
    rcases le_total (max a b) (max c d) with h1 | h1
    · rw [show m = max c d from max_eq_right h1]
      rcases le_total c d with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; linarith
    · rw [show m = max a b from max_eq_left h1]
      rcases le_total a b with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; linarith
  exact le_trans hpow (le_trans (mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg hm_nn _))
    (mul_le_mul_of_nonneg_left hm_pow (by norm_num)))

/-- Left-piece `(ε, T0)` uniform-in-`(ε, h)` `L^{10/3}` velocity and `L^{5/3}` flux bounds
for `uL = w + V_H` and `F_L = w ⊗ J_h w + w ⊗ V + V ⊗ w + V ⊗ V`. -/
private lemma left_piece_L103_vel_and_flux
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {E_V G_V : ℝ} (hEV_nn : 0 ≤ E_V) (hGV_nn : 0 ≤ G_V)
    (hV_bd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖V_H t‖ ^ 2 ≤ E_V)
    (hgradV_bd : ∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x ≤ G_V)
    {ε T0 h E_w G_w : ℝ} (hε : 0 < ε) (hεT0 : ε < T0) (hT01 : T0 < 1) (hh : 0 < h)
    (hEw_nn : 0 ≤ E_w) (hGw_nn : 0 ≤ G_w)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (hw_E : ∀ t ∈ Set.Icc ε T0, ‖w t‖ ^ 2 ≤ E_w)
    (hw_G : ∫ t in Set.Ioo ε T0, ∫ x : Space3, gradNormSq gradW t x ≤ G_w) :
    let μL := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
    let W10 : ℝ := ns.C_GN * E_w ^ ((2 : ℝ) / 3) * G_w
    let V10 : ℝ := ns.C_GN * E_V ^ ((2 : ℝ) / 3) * G_V
    let UL10 : ℝ := ns.C_GN * (2 * E_w + 2 * E_V) ^ ((2 : ℝ) / 3) * (2 * G_w + 2 * G_V)
    ∃ w_rep : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) μL ∧
      (∀ t ∈ Set.Icc ε T0, w_rep t =ᵐ[volume] (w t).1) ∧
      MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3) μL ∧
      (∫ t in Set.Ioo ε T0, ∫ x : Space3, ‖w_rep t x‖ ^ ((10 : ℝ) / 3) ≤ W10) ∧
      MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) ((10 : ℝ≥0∞) / 3) μL ∧
      (∫ t in Set.Ioo ε T0, ∫ x : Space3, ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ ((10 : ℝ) / 3) ≤ UL10) ∧
      (∀ i k : Fin 3,
        MemLp (fun tx : ℝ × Space3 =>
          outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
          outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k)
          ((5 : ℝ≥0∞) / 3) μL ∧
        ∫ tx : ℝ × Space3,
          |outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
           outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
           outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
           outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k| ^ ((5 : ℝ) / 3) ∂μL ≤
          32 * (W10 + V10)) ∧
      Integrable (fun tx : ℝ × Space3 =>
        (tensorNormSq (fun i k =>
          outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
          outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k)) ^ ((5 : ℝ) / 6)) μL ∧
      ∫ tx : ℝ × Space3,
        (tensorNormSq (fun i k =>
          outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
          outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k)) ^ ((5 : ℝ) / 6) ∂μL ≤
        32 * (W10 + V10) := by
  dsimp only
  let μL : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
  let W10 : ℝ := ns.C_GN * E_w ^ ((2 : ℝ) / 3) * G_w
  let V10 : ℝ := ns.C_GN * E_V ^ ((2 : ℝ) / 3) * G_V
  let UL10 : ℝ := ns.C_GN * (2 * E_w + 2 * E_V) ^ ((2 : ℝ) / 3) * (2 * G_w + 2 * G_V)
  have hε1 : ε < 1 := lt_trans hεT0 hT01
  have hsubM : μL ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
  have hw_Icc : ContinuousOn w (Set.Icc ε T0) := hreg.continuous_H.mono (Set.Icc_subset_Icc_right hT01.le)
  have hV_Icc : ContinuousOn V_H (Set.Icc ε T0) := hV_cont.mono fun t ht => lt_of_lt_of_le hε ht.1
  rcases energySpace_joint_rep hf hε.le hεT0 w hw_Icc with ⟨w_rep, hw_rep_meas, hw_rep_ae⟩
  rcases multiGradV_L2_and_weakGrad c θ cfg b V_H hV_ae with ⟨hgradV_mem, _, hgradV_weak⟩
  rcases multiApproxFlux_memLp2 c θ cfg b V_H hV_ae hV_cont hε hε1 with ⟨_, _, _, _, _, _, hV_m1, _, _⟩
  have hgradW_sub : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2 μL :=
    fun i => (hreg.grad_memLp2 i).mono_measure hsubM
  have hgradW_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradW t x i) (η x) = -(∫ x : Space3, inner ℝ ((w t).1 x) (partialDerivVec i η x)) :=
    ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) hreg.weak_grad
  -- 1. `w_rep` in `L^{10/3}(μL)` via `gagliardo_nirenberg_3d_global`
  have hw_GN := ns.gagliardo_nirenberg_3d_global ε T0 E_w G_w w w_rep gradW hεT0 hEw_nn hGw_nn
    hw_Icc hw_rep_meas hw_rep_ae hgradW_sub hgradW_weak (fun t ht => hw_E t (Set.Ioo_subset_Icc_self ht)) hw_G
  -- 2. `V` in `L^{10/3}(μL)` via `gagliardo_nirenberg_3d_global`
  have hgradV_sub : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => multiGradV c θ cfg b tx.1 tx.2 i) 2 μL :=
    fun i => (hgradV_mem i).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hε.le hT01.le) le_rfl) le_rfl)
  have hgradV_bd_sub : ∫ t in Set.Ioo ε T0, ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x ≤ G_V := by
    have hint1 : Integrable (fun tx : ℝ × Space3 => gradNormSq (multiGradV c θ cfg b) tx.1 tx.2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) :=
      integrable_finsetSum _ fun i _ =>
        (memLp_two_iff_integrable_sq_norm (hgradV_mem i).aestronglyMeasurable).mp (hgradV_mem i)
    refine le_trans ?_ hgradV_bd
    exact setIntegral_mono_set hint1.integral_prod_left
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo hε.le hT01.le))
  have hV_GN := ns.gagliardo_nirenberg_3d_global ε T0 E_V G_V V_H (multiApproxProfile c θ cfg b)
    (multiGradV c θ cfg b) hεT0 hEV_nn hGV_nn hV_Icc (hV_m1.mono_measure hsubM).aestronglyMeasurable
    (fun t ht => (hV_ae t (lt_of_lt_of_le hε ht.1)).symm) hgradV_sub
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hgradV_weak t (lt_trans hε ht.1))
    (fun t ht => hV_bd t ⟨lt_trans hε ht.1, lt_trans ht.2 hT01⟩) hgradV_bd_sub
  -- 3. `uL_rep = w_rep + V` in `L^{10/3}(μL)` via `gagliardo_nirenberg_3d_global`
  have huL_ae : ∀ t ∈ Set.Icc ε T0, (fun x => w_rep t x + multiApproxProfile c θ cfg b t x) =ᵐ[volume] (w t + V_H t).1 := by
    intro t ht
    filter_upwards [hw_rep_ae t ht, hV_ae t (lt_of_lt_of_le hε ht.1), Lp.coeFn_add (w t).1 (V_H t).1] with x h1 h2 h3
    change w_rep t x + multiApproxProfile c θ cfg b t x = ((w t).1 + (V_H t).1) x
    rw [h3, Pi.add_apply, h1, h2]
  have hgradL_sub : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i + multiGradV c θ cfg b tx.1 tx.2 i) 2 μL :=
    fun i => (hgradW_sub i).add (hgradV_sub i)
  have hgradL_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradW t x i + multiGradV c θ cfg b t x i) (η x) =
          -(∫ x : Space3, inner ℝ ((w t + V_H t).1 x) (partialDerivVec i η x)) := by
    have hgw_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), ∀ i : Fin 3, MemLp (fun x => gradW t x i) 2 volume := by
      rw [ae_all_iff]; intro i
      have hint := (memLp_two_iff_integrable_sq_norm (hgradW_sub i).aestronglyMeasurable).mp (hgradW_sub i)
      have hsm_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), AEStronglyMeasurable (fun x => gradW t x i) volume := by
        filter_upwards [Measure.ae_ae_of_ae_prod (hgradW_sub i).coeFn_toLp] with t ht
        exact ((Lp.stronglyMeasurable ((hgradW_sub i).toLp _)).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
      filter_upwards [hint.prod_right_ae, hsm_ae] with t h1 h2; exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
    have hgv_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), ∀ i : Fin 3, MemLp (fun x => multiGradV c θ cfg b t x i) 2 volume := by
      rw [ae_all_iff]; intro i
      have hint := (memLp_two_iff_integrable_sq_norm (hgradV_sub i).aestronglyMeasurable).mp (hgradV_sub i)
      have hsm_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), AEStronglyMeasurable (fun x => multiGradV c θ cfg b t x i) volume := by
        filter_upwards [Measure.ae_ae_of_ae_prod (hgradV_sub i).coeFn_toLp] with t ht
        exact ((Lp.stronglyMeasurable ((hgradV_sub i).toLp _)).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
      filter_upwards [hint.prod_right_ae, hsm_ae] with t h1 h2; exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
    filter_upwards [hgradW_weak, hgw_sl, hgv_sl, ae_restrict_mem measurableSet_Ioo] with t htw hgw hgv ht i η hη
    have hη_L2 : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
    have hpd_L2 : MemLp (partialDerivVec i η) 2 volume := by
      have hc : Continuous (partialDerivVec i η) :=
        (ContinuousLinearMap.apply ℝ Space3 (basis3 i)).continuous.comp (hη.1.continuous_fderiv (by simp))
      have hs : HasCompactSupport (partialDerivVec i η) :=
        HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => by
          by_contra hnot
          have h0 : η =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hx (by simp [partialDerivVec, h0.fderiv_eq])
      exact hc.memLp_of_hasCompactSupport hs
    have hi1 : Integrable (fun x : Space3 => inner ℝ (gradW t x i) (η x)) :=
      (L2.integrable_inner ((hgw i).toLp _) (hη_L2.toLp _)).congr (by
        filter_upwards [(hgw i).coeFn_toLp, hη_L2.coeFn_toLp] with x h1 h2; rw [h1, h2])
    have hi2 : Integrable (fun x : Space3 => inner ℝ (multiGradV c θ cfg b t x i) (η x)) :=
      (L2.integrable_inner ((hgv i).toLp _) (hη_L2.toLp _)).congr (by
        filter_upwards [(hgv i).coeFn_toLp, hη_L2.coeFn_toLp] with x h1 h2; rw [h1, h2])
    have hi3 : Integrable (fun x : Space3 => inner ℝ ((w t).1 x) (partialDerivVec i η x)) :=
      (L2.integrable_inner (w t).1 (hpd_L2.toLp _)).congr (by filter_upwards [hpd_L2.coeFn_toLp] with x hx; rw [hx])
    have hi4 : Integrable (fun x : Space3 => inner ℝ ((V_H t).1 x) (partialDerivVec i η x)) :=
      (L2.integrable_inner (V_H t).1 (hpd_L2.toLp _)).congr (by filter_upwards [hpd_L2.coeFn_toLp] with x hx; rw [hx])
    have hadd_r : ∫ x : Space3, inner ℝ ((w t + V_H t).1 x) (partialDerivVec i η x) =
        (∫ x : Space3, inner ℝ ((w t).1 x) (partialDerivVec i η x)) +
        (∫ x : Space3, inner ℝ ((V_H t).1 x) (partialDerivVec i η x)) := by
      rw [← integral_add hi3 hi4]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (w t).1 (V_H t).1] with x hx
      change inner ℝ (((w t).1 + (V_H t).1) x) _ = _; rw [hx, Pi.add_apply, inner_add_left]
    simp_rw [inner_add_left]
    rw [integral_add hi1 hi2, htw i η hη, hgradV_weak t (lt_trans hε ht.1) i η hη, hadd_r]; ring
  have hgradL_bd : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
      gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) t x ≤ 2 * G_w + 2 * G_V := by
    have hiW : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2) μL :=
      integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq_norm (hgradW_sub i).aestronglyMeasurable).mp (hgradW_sub i)
    have hiV : Integrable (fun tx : ℝ × Space3 => gradNormSq (multiGradV c θ cfg b) tx.1 tx.2) μL :=
      integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq_norm (hgradV_sub i).aestronglyMeasurable).mp (hgradV_sub i)
    have hiL : Integrable (fun tx : ℝ × Space3 => gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2) μL :=
      integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq_norm (hgradL_sub i).aestronglyMeasurable).mp (hgradL_sub i)
    have hpt : ∀ tx : ℝ × Space3, gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2 ≤
        2 * gradNormSq gradW tx.1 tx.2 + 2 * gradNormSq (multiGradV c θ cfg b) tx.1 tx.2 := fun tx => by
      unfold gradNormSq; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (gradW tx.1 tx.2 k) (multiGradV c θ cfg b tx.1 tx.2 k)) 2
      nlinarith [sq_nonneg (‖gradW tx.1 tx.2 k‖ - ‖multiGradV c θ cfg b tx.1 tx.2 k‖)]
    rw [← integral_prod _ hiL]
    have hdom : Integrable (fun tx : ℝ × Space3 => 2 * gradNormSq gradW tx.1 tx.2 + 2 * gradNormSq (multiGradV c θ cfg b) tx.1 tx.2) μL :=
      (hiW.const_mul 2).add (hiV.const_mul 2)
    calc ∫ tx, gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2 ∂μL
        ≤ ∫ tx, (2 * gradNormSq gradW tx.1 tx.2 + 2 * gradNormSq (multiGradV c θ cfg b) tx.1 tx.2) ∂μL :=
          integral_mono hiL hdom hpt
      _ = 2 * (∫ t in Set.Ioo ε T0, ∫ x : Space3, gradNormSq gradW t x) +
          2 * (∫ t in Set.Ioo ε T0, ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x) := by
          rw [integral_add (hiW.const_mul 2) (hiV.const_mul 2), integral_const_mul, integral_const_mul,
            integral_prod _ hiW, integral_prod _ hiV]
      _ ≤ 2 * G_w + 2 * G_V := by linarith
  have huL_E : ∀ t ∈ Set.Ioo ε T0, ‖w t + V_H t‖ ^ 2 ≤ 2 * E_w + 2 * E_V := fun t ht => by
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (w t) (V_H t)) 2
    have h1 := hw_E t (Set.Ioo_subset_Icc_self ht)
    have h2 := hV_bd t ⟨lt_trans hε ht.1, lt_trans ht.2 hT01⟩
    nlinarith [sq_nonneg (‖w t‖ - ‖V_H t‖)]
  have huL_GN := ns.gagliardo_nirenberg_3d_global ε T0 (2 * E_w + 2 * E_V) (2 * G_w + 2 * G_V)
    (fun t => w t + V_H t) (fun t x => w_rep t x + multiApproxProfile c θ cfg b t x)
    (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) hεT0 (by linarith) (by linarith)
    (hw_Icc.add hV_Icc) (hw_rep_meas.add (hV_m1.mono_measure hsubM).aestronglyMeasurable) huL_ae
    hgradL_sub hgradL_weak huL_E hgradL_bd
  -- 4. `J_h w` in `L^{10/3}(μL)` via `mollify_spacetime_L103_and_commutator`
  have hmoll_w := mollify_spacetime_L103_and_commutator ker hεT0 hh (by have := ns.C_GN_pos; positivity) hGw_nn
    w w_rep gradW hw_Icc hw_rep_ae hw_GN.1 hw_GN.2 hgradW_sub hgradW_weak hw_G
  -- 5. Flux `F_L = w ⊗ J_h w + w ⊗ V + V ⊗ w + V ⊗ V` in `L^{5/3}(μL)`
  have h10_ne0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h10_neT : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h10_toReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have h53_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h53_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h53_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have hO1 := outerProd_L53_of_L103 hw_GN.1 hmoll_w.1
  have hO2 := outerProd_L53_of_L103 hw_GN.1 hV_GN.1
  have hO3 := outerProd_L53_of_L103 hV_GN.1 hw_GN.1
  have hO4 := outerProd_L53_of_L103 hV_GN.1 hV_GN.1
  let F_L : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i k =>
    outerProd (w_rep t x) (mollify ker h (w t).1 x) i k +
    outerProd (w_rep t x) (multiApproxProfile c θ cfg b t x) i k +
    outerProd (multiApproxProfile c θ cfg b t x) (w_rep t x) i k +
    outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k
  have hFL_mem53 : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_L tx.1 tx.2 i k) ((5 : ℝ≥0∞) / 3) μL :=
    fun i k => (((hO1.1 i k).add (hO2.1 i k)).add (hO3.1 i k)).add (hO4.1 i k)
  have hFL_tn_int : Integrable (fun tx : ℝ × Space3 => (tensorNormSq (F_L tx.1 tx.2)) ^ ((5 : ℝ) / 6)) μL := by
    have hdom := (((hO1.2.1.add hO2.2.1).add hO3.2.1).add hO4.2.1).const_mul (16 : ℝ)
    have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space3 => (tensorNormSq (F_L tx.1 tx.2)) ^ ((5 : ℝ) / 6)) μL :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
          (hFL_mem53 i k).aestronglyMeasurable.pow 2)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun tx => ?_)
    have hnn : 0 ≤ tensorNormSq (F_L tx.1 tx.2) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
    exact tensorNormSq_add4_rpow56 _ _ _ _
  have hFL_tn_le : ∫ tx : ℝ × Space3, (tensorNormSq (F_L tx.1 tx.2)) ^ ((5 : ℝ) / 6) ∂μL ≤ 32 * (W10 + V10) := by
    have hdom : Integrable (fun tx : ℝ × Space3 =>
        16 * ((tensorNormSq (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2))) ^ ((5 : ℝ) / 6) +
              (tensorNormSq (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2))) ^ ((5 : ℝ) / 6) +
              (tensorNormSq (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2))) ^ ((5 : ℝ) / 6) +
              (tensorNormSq (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2))) ^ ((5 : ℝ) / 6))) μL :=
      (((hO1.2.1.add hO2.2.1).add hO3.2.1).add hO4.2.1).const_mul (16 : ℝ)
    have hi_w : ∫ tx : ℝ × Space3, ‖w_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μL ≤ W10 := by
      have hi := (integrable_norm_rpow_iff hw_GN.1.aestronglyMeasurable h10_ne0 h10_neT).mpr hw_GN.1
      rw [h10_toReal] at hi; rw [integral_prod _ hi]; exact hw_GN.2
    have hi_m : ∫ tx : ℝ × Space3, ‖mollify ker h (w tx.1).1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μL ≤ W10 := by
      have hi := (integrable_norm_rpow_iff hmoll_w.1.aestronglyMeasurable h10_ne0 h10_neT).mpr hmoll_w.1
      rw [h10_toReal] at hi; rw [integral_prod _ hi]; exact hmoll_w.2.1
    have hi_V : ∫ tx : ℝ × Space3, ‖multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μL ≤ V10 := by
      have hi := (integrable_norm_rpow_iff hV_GN.1.aestronglyMeasurable h10_ne0 h10_neT).mpr hV_GN.1
      rw [h10_toReal] at hi; rw [integral_prod _ hi]; exact hV_GN.2
    have h12 : Integrable (fun tx : ℝ × Space3 =>
        (tensorNormSq (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2))) ^ ((5 : ℝ) / 6) +
        (tensorNormSq (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2))) ^ ((5 : ℝ) / 6)) μL :=
      hO1.2.1.add hO2.2.1
    have h123 : Integrable (fun tx : ℝ × Space3 =>
        ((tensorNormSq (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2))) ^ ((5 : ℝ) / 6) +
        (tensorNormSq (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2))) ^ ((5 : ℝ) / 6)) +
        (tensorNormSq (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2))) ^ ((5 : ℝ) / 6)) μL :=
      h12.add hO3.2.1
    calc ∫ tx, (tensorNormSq (F_L tx.1 tx.2)) ^ ((5 : ℝ) / 6) ∂μL
        ≤ ∫ tx, 16 * _ ∂μL := integral_mono hFL_tn_int hdom fun tx => tensorNormSq_add4_rpow56 _ _ _ _
      _ = 16 * ((∫ tx, (tensorNormSq (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2))) ^ ((5 : ℝ) / 6) ∂μL) +
                (∫ tx, (tensorNormSq (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2))) ^ ((5 : ℝ) / 6) ∂μL) +
                (∫ tx, (tensorNormSq (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2))) ^ ((5 : ℝ) / 6) ∂μL) +
                (∫ tx, (tensorNormSq (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2))) ^ ((5 : ℝ) / 6) ∂μL)) := by
          rw [integral_const_mul, integral_add h123 hO4.2.1, integral_add h12 hO3.2.1, integral_add hO1.2.1 hO2.2.1]
      _ ≤ 16 * (2 * (W10 + V10)) := by
          have h1 := hO1.2.2; have h2 := hO2.2.2; have h3 := hO3.2.2; have h4 := hO4.2.2; linarith
      _ = 32 * (W10 + V10) := by ring
  have hFL_comp_le : ∀ i k : Fin 3, ∫ tx : ℝ × Space3, |F_L tx.1 tx.2 i k| ^ ((5 : ℝ) / 3) ∂μL ≤ 32 * (W10 + V10) := by
    intro i k
    have hi : Integrable (fun tx : ℝ × Space3 => |F_L tx.1 tx.2 i k| ^ ((5 : ℝ) / 3)) μL := by
      have h := (integrable_norm_rpow_iff (hFL_mem53 i k).aestronglyMeasurable h53_ne0 h53_neT).mpr (hFL_mem53 i k)
      simpa only [h53_toReal, Real.norm_eq_abs] using h
    refine le_trans (integral_mono hi hFL_tn_int fun tx => ?_) hFL_tn_le
    have h1 : |F_L tx.1 tx.2 i k| ^ 2 ≤ tensorNormSq (F_L tx.1 tx.2) := by
      rw [sq_abs]
      exact le_trans (Finset.single_le_sum (f := fun r : Fin 3 => (F_L tx.1 tx.2 i r) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
        (Finset.single_le_sum (f := fun r : Fin 3 => ∑ s : Fin 3, (F_L tx.1 tx.2 r s) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 6)
    have h3 : (|F_L tx.1 tx.2 i k| ^ 2) ^ ((5 : ℝ) / 6) = |F_L tx.1 tx.2 i k| ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_natCast |F_L tx.1 tx.2 i k| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    rwa [h3] at h2
  exact ⟨w_rep, hw_rep_meas, hw_rep_ae, hw_GN.1, hw_GN.2, huL_GN.1, huL_GN.2,
    fun i k => ⟨hFL_mem53 i k, hFL_comp_le i k⟩, hFL_tn_int, hFL_tn_le⟩

/-- Left-piece `(ε, T0)` uniform-in-`(ε, h)` `L^{5/3}` pressure bound for `p_w + p_V`:
identifies `p_w + p_V =ᵐ rieszPressure (F_L t)` (cancelling `D`) and applies `ns.rieszPressure_L53`. -/
private lemma left_piece_L53_pressure
    (c : CIJPProfileData) (ns : GeneralMollifiedNSInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {ε T0 h E_w B_F : ℝ} (hε : 0 < ε) (hεT0 : ε < T0) (hT01 : T0 < 1) (hh : 0 < h)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (hw_E : ∀ t ∈ Set.Icc ε T0, ‖w t‖ ^ 2 ≤ E_w)
    (p_V : ℝ → Space3 → ℝ)
    (hpV_mem : MemLp (fun tx : ℝ × Space3 => p_V tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (hpV_riesz : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
      p_V t =ᵐ[volume] ns.rieszPressure (multiApproxFlux c θ cfg b t))
    (w_rep : ℝ → Space3 → Space3)
    (hw_rep_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => w_rep tx.1 tx.2)
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (hw_rep_ae : ∀ t ∈ Set.Icc ε T0, w_rep t =ᵐ[volume] (w t).1)
    (hFL_mem53 : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 =>
      outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
      outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
      outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
      outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k)
      ((5 : ℝ≥0∞) / 3) ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (hFL_tn_int : Integrable (fun tx : ℝ × Space3 =>
      (tensorNormSq (fun i k =>
        outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
        outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k)) ^ ((5 : ℝ) / 6))
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (hFL_tn_le : ∫ tx : ℝ × Space3,
      (tensorNormSq (fun i k =>
        outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
        outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k)) ^ ((5 : ℝ) / 6)
      ∂((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)) ≤ B_F) :
    let μL := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
    MemLp (fun tx : ℝ × Space3 => p_w tx.1 tx.2 + p_V tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μL ∧
    ∫ tx : ℝ × Space3, |p_w tx.1 tx.2 + p_V tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μL ≤ ns.C_CZ53 * B_F := by
  dsimp only
  let μL : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
  let F_L : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i k =>
    outerProd (w_rep t x) (mollify ker h (w t).1 x) i k +
    outerProd (w_rep t x) (multiApproxProfile c θ cfg b t x) i k +
    outerProd (multiApproxProfile c θ cfg b t x) (w_rep t x) i k +
    outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k
  have hε1 : ε < 1 := lt_trans hεT0 hT01
  have hsubM : μL ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
  have hw_Icc : ContinuousOn w (Set.Icc ε T0) := hreg.continuous_H.mono (Set.Icc_subset_Icc_right hT01.le)
  rcases multiApproxFlux_memLp2 c θ cfg b V_H hV_ae hV_cont hε hε1 with ⟨_, BV, _, hBV_nn, _, hV_unif, hV_m1, _, hFV_sl⟩
  rcases multiDefectTensor_L2_bound c θ cfg b with ⟨_, _, _, hD_st⟩
  have h53_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h53_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h53_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  -- Identify `p_w + p_V =ᵐ rieszPressure (F_L t)` for a.e. `t ∈ (ε, T0)`!
  have hp_riesz_L : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)),
      (fun x : Space3 => p_w t x + p_V t x) =ᵐ[volume] ns.rieszPressure (F_L t) := by
    let F_w : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i k =>
      outerProd (w_rep t x) (mollify ker h (w t).1 x) i k +
      outerProd (w_rep t x) (multiApproxProfile c θ cfg b t x) i k +
      outerProd (multiApproxProfile c θ cfg b t x) (w_rep t x) i k +
      multiDefectTensor c θ cfg b t x i k
    have hFw_mem2 : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_w tx.1 tx.2 i k) 2 μL := by
      intro i k
      rcases isCompact_Icc.exists_bound_of_continuousOn hw_Icc with ⟨Mw0, hMw0⟩
      let C_ker : ℝ := (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2)
      have hCk : 0 ≤ C_ker := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (Real.rpow_nonneg hh.le _)
      have hw_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) 2 μL := by
        refine (memLp_two_iff_integrable_sq_norm hw_rep_meas).mpr ?_
        have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μL := hw_rep_meas.norm.pow 2
        rw [integrable_prod_iff hms]
        refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                   exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w t).1).aestronglyMeasurable).mp
                     (Lp.memLp (w t).1)).congr (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
        refine (integrableOn_const (C := E_w) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hnn : (fun x : Space3 => ‖‖w_rep t x‖ ^ 2‖) = fun x => ‖w_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
        rw [hnn]
        have heq : ∫ x : Space3, ‖w_rep t x‖ ^ 2 = ‖(w t).1‖ ^ 2 := by
          rw [← l2_norm_sq_eq (w t).1]
          exact integral_congr_ae (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
        rw [heq]; exact hw_E t (Set.Ioo_subset_Icc_self ht)
      have hmoll_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2) μL := by
        have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2)
            (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε T0 ×ˢ Set.univ)) :=
          ((mollify_continuousOn_spacetime ker hh hw_Icc).mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
            (measurableSet_Ioo.prod MeasurableSet.univ)
        rwa [← Measure.restrict_prod_eq_prod_univ] at h1
      have hVm := (hV_m1.mono_measure hsubM).aestronglyMeasurable
      have ht1 : MemLp (fun tx : ℝ × Space3 => outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k) 2 μL := by
        refine (hw_L2.norm.const_mul (C_ker * max Mw0 0)).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_rep_meas).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hmoll_m)) ?_
        dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k
        have h2 : ‖mollify ker h (w tx.1).1 tx.2‖ ≤ C_ker * max Mw0 0 :=
          le_trans (mollify_norm_le_L2 ker hh (w tx.1).1 tx.2)
            (mul_le_mul_of_nonneg_left (le_trans (hMw0 tx.1 (Set.Ioo_subset_Icc_self htx.1)) (le_max_left _ _)) hCk)
        have hsq : ‖outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k‖ ^ 2 ≤
            (C_ker * max Mw0 0 * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k),
          mul_nonneg (mul_nonneg hCk (le_max_right Mw0 0)) (norm_nonneg (w_rep tx.1 tx.2))]
      have ht2 : MemLp (fun tx : ℝ × Space3 => outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k) 2 μL := by
        refine (hw_L2.norm.const_mul BV).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_rep_meas).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hVm)) ?_
        dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
        have h2 := hV_unif tx.1 ⟨htx.1.1.le, le_trans htx.1.2.le hT01.le⟩ tx.2
        have hsq : ‖outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k‖ ^ 2 ≤
            (BV * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k),
          mul_nonneg hBV_nn (norm_nonneg (w_rep tx.1 tx.2))]
      have ht3 : MemLp (fun tx : ℝ × Space3 => outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k) 2 μL := by
        refine (hw_L2.norm.const_mul BV).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hVm).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hw_rep_meas)) ?_
        dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
        have h2 := hV_unif tx.1 ⟨htx.1.1.le, le_trans htx.1.2.le hT01.le⟩ tx.2
        have hsq : ‖outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k‖ ^ 2 ≤
            (BV * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k),
          mul_nonneg hBV_nn (norm_nonneg (w_rep tx.1 tx.2))]
      exact ((ht1.add ht2).add ht3).add ((hD_st ε hε hε1 i k).mono_measure hsubM)
    have hw_dist_T0 : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo ε T0 ×ˢ Set.univ →
        ∫ t in Set.Ioo ε T0, ∫ x : Space3,
          (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F_w t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - p_w t x * divVec (fun y => η (t, y)) x) = 0 := by
      intro η h1 h2 h3
      have h_eq := hreg.distributional_eq η h1 h2
        (Set.Subset.trans h3 (Set.prod_mono (Set.Ioo_subset_Ioo_right hT01.le) Set.Subset.rfl))
      have hres : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
          (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k +
                 outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k +
                 outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k +
                 multiDefectTensor c θ cfg b t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
            - p_w t x * divVec (fun y => η (t, y)) x) = 0 := by
        rw [← h_eq]
        refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
          (Set.Ioo_subset_Ioo_right hT01.le) (Filter.Eventually.of_forall fun t ht => ?_)).symm
        have hz : ∀ x : Space3,
            (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k +
                   outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k +
                   outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k +
                   multiDefectTensor c θ cfg b t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
              - p_w t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
          have hnot : (t, x) ∉ tsupport η := fun hm => ht.2 (h3 hm).1
          have hloc : η =ᶠ[𝓝 (t, x)] 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with r hr
            exact image_eq_zero_of_notMem_tsupport hr
          have ht0 : timeDerivVec η t x = 0 := by
            unfold timeDerivVec
            have hl : (fun s : ℝ => η (s, x)) =ᶠ[𝓝 t] 0 :=
              (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
            rw [hl.deriv_eq]; simp
          have hsp : (fun y : Space3 => η (t, y)) =ᶠ[𝓝 x] 0 :=
            (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
          have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0 := fun i k => by
            have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
              simpa using congrArg (fun v : Space3 => v i) hy
            simp [partialDerivScalar, hc.fderiv_eq]
          have hlap0 : laplacianVec (fun y => η (t, y)) x = 0 := by
            ext i; change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (t, y) i) z) x = 0
            refine Finset.sum_eq_zero fun k _ => ?_
            have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η (t, y) i) z) =ᶠ[𝓝 x] 0 := by
              filter_upwards [hsp.eventually_nhds] with z hz
              have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
                simpa using congrArg (fun v : Space3 => v i) hy
              simp [partialDerivScalar, hc.fderiv_eq]
            rw [partialDerivScalar, hz1.fderiv_eq]; simp
          have hdiv0 : divVec (fun y => η (t, y)) x = 0 := Finset.sum_eq_zero fun i _ => hpd0 i i
          simp [ht0, hlap0, hpd0, hdiv0]
        simp_rw [hz, integral_zero]
      rw [← hres]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; simp [F_w, hx]
    have hpw_r := ns.pressure_eq_riesz ε T0 w F_w p_w hεT0 hFw_mem2 (hreg.pressure_memLp2.mono_measure hsubM) hw_dist_T0
    have hpV_r := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) hpV_riesz
    have hFw_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), ∀ i k : Fin 3, MemLp (fun x => F_w t x i k) 2 volume := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
      have hint := (memLp_two_iff_integrable_sq (hFw_mem2 i k).aestronglyMeasurable).mp (hFw_mem2 i k)
      have hsm_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), AEStronglyMeasurable (fun x => F_w t x i k) volume := by
        filter_upwards [Measure.ae_ae_of_ae_prod (hFw_mem2 i k).coeFn_toLp] with t ht
        exact ((Lp.stronglyMeasurable _).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
      filter_upwards [hint.prod_right_ae, hsm_ae] with t h1 h2; exact (memLp_two_iff_integrable_sq h2).mpr h1
    filter_upwards [hpw_r, hpV_r, hFw_sl, ae_restrict_mem measurableSet_Ioo] with t h1 h2 hFwt ht
    have hadd := ns.rieszPressure_add (F_w t) (multiApproxFlux c θ cfg b t)
      (fun i k => Or.inl (hFwt i k)) (fun i k => Or.inl (hFV_sl t ⟨ht.1, lt_trans ht.2 hT01⟩ i k))
    have hsum_eq : (fun x i k => F_w t x i k + multiApproxFlux c θ cfg b t x i k) = F_L t := by
      funext x i k; dsimp only [F_w, multiApproxFlux, F_L]; ring
    rw [hsum_eq] at hadd
    filter_upwards [h1, h2, hadd] with x hx1 hx2 hx3; rw [hx1, hx2, ← hx3]
  -- Slicewise `L^{5/3}` bound via `ns.rieszPressure_L53`!
  have hFL_sl53 : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)),
      ∀ i k : Fin 3, MemLp (fun x : Space3 => F_L t x i k) ((5 : ℝ≥0∞) / 3) volume := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
    have hi := (integrable_norm_rpow_iff (hFL_mem53 i k).aestronglyMeasurable h53_ne0 h53_neT).mpr (hFL_mem53 i k)
    have hsm_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)), AEStronglyMeasurable (fun x => F_L t x i k) volume := by
      filter_upwards [Measure.ae_ae_of_ae_prod (hFL_mem53 i k).coeFn_toLp] with t ht
      exact ((Lp.stronglyMeasurable _).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
    filter_upwards [hi.prod_right_ae, hsm_ae] with t h1 h2
    exact (integrable_norm_rpow_iff h2 h53_ne0 h53_neT).mp h1
  have hpL_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => p_w tx.1 tx.2 + p_V tx.1 tx.2) μL :=
    ((hreg.pressure_memLp2.mono_measure hsubM).add (hpV_mem.mono_measure hsubM)).aestronglyMeasurable
  have hpL_slice53 : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)),
      Integrable (fun x : Space3 => |p_w t x + p_V t x| ^ ((5 : ℝ) / 3)) volume ∧
      ∫ x : Space3, |p_w t x + p_V t x| ^ ((5 : ℝ) / 3) ≤
        ns.C_CZ53 * ∫ x : Space3, (tensorNormSq (F_L t x)) ^ ((5 : ℝ) / 6) := by
    filter_upwards [hp_riesz_L, hFL_sl53] with t hpr hFLt
    have hr := ns.rieszPressure_L53 (F_L t) hFLt
    have hiR : Integrable (fun x : Space3 => |ns.rieszPressure (F_L t) x| ^ ((5 : ℝ) / 3)) volume := by
      have h := (integrable_norm_rpow_iff hr.1.aestronglyMeasurable h53_ne0 h53_neT).mpr hr.1
      simpa only [h53_toReal, Real.norm_eq_abs] using h
    have hae : (fun x : Space3 => |p_w t x + p_V t x| ^ ((5 : ℝ) / 3)) =ᵐ[volume]
        fun x => |ns.rieszPressure (F_L t) x| ^ ((5 : ℝ) / 3) := by
      filter_upwards [hpr] with x hx; rw [hx]
    refine ⟨hiR.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]; exact hr.2
  have hpL_rpow_int : Integrable (fun tx : ℝ × Space3 => |p_w tx.1 tx.2 + p_V tx.1 tx.2| ^ ((5 : ℝ) / 3)) μL := by
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => |p_w tx.1 tx.2 + p_V tx.1 tx.2| ^ ((5 : ℝ) / 3)) μL :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable hpL_meas)
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [hpL_slice53] with t ht; exact ht.1, ?_⟩
    refine (hFL_tn_int.integral_prod_left.const_mul ns.C_CZ53).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [hpL_slice53] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖|p_w t x + p_V t x| ^ ((5 : ℝ) / 3)‖) = fun x => |p_w t x + p_V t x| ^ ((5 : ℝ) / 3) :=
      funext fun x => Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [hnn]; exact ht.2
  have hpL_mem53 : MemLp (fun tx : ℝ × Space3 => p_w tx.1 tx.2 + p_V tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μL :=
    (integrable_norm_rpow_iff hpL_meas h53_ne0 h53_neT).mp (by simpa only [h53_toReal, Real.norm_eq_abs] using hpL_rpow_int)
  have hpL_bd53 : ∫ tx : ℝ × Space3, |p_w tx.1 tx.2 + p_V tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μL ≤
      ns.C_CZ53 * B_F := by
    rw [integral_prod _ hpL_rpow_int]
    calc ∫ t in Set.Ioo ε T0, ∫ x : Space3, |p_w t x + p_V t x| ^ ((5 : ℝ) / 3)
        ≤ ∫ t in Set.Ioo ε T0, ns.C_CZ53 * ∫ x : Space3, (tensorNormSq (F_L t x)) ^ ((5 : ℝ) / 6) :=
          integral_mono_ae hpL_rpow_int.integral_prod_left (hFL_tn_int.integral_prod_left.const_mul _)
            (by filter_upwards [hpL_slice53] with t ht; exact ht.2)
      _ = ns.C_CZ53 * ∫ tx : ℝ × Space3, (tensorNormSq (F_L tx.1 tx.2)) ^ ((5 : ℝ) / 6) ∂μL := by
          rw [integral_const_mul, integral_prod _ hFL_tn_int]
      _ ≤ ns.C_CZ53 * B_F := mul_le_mul_of_nonneg_left hFL_tn_le ns.C_CZ53_pos.le
  exact ⟨hpL_mem53, hpL_bd53⟩

/-- Left-piece `(ε, T0)` uniform-in-`(ε, h)` `L^{10/3}` velocity and `L^{5/3}` pressure & flux
bounds for `uL = w + V_H`, `pL = p_w + p_V`. -/
private lemma left_piece_L103_and_L53_bounds
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {E_V G_V : ℝ} (hEV_nn : 0 ≤ E_V) (hGV_nn : 0 ≤ G_V)
    (hV_bd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖V_H t‖ ^ 2 ≤ E_V)
    (hgradV_bd : ∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x ≤ G_V)
    {ε T0 h E_w G_w : ℝ} (hε : 0 < ε) (hεT0 : ε < T0) (hT01 : T0 < 1) (hh : 0 < h)
    (hEw_nn : 0 ≤ E_w) (hGw_nn : 0 ≤ G_w)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (hw_E : ∀ t ∈ Set.Icc ε T0, ‖w t‖ ^ 2 ≤ E_w)
    (hw_G : ∫ t in Set.Ioo ε T0, ∫ x : Space3, gradNormSq gradW t x ≤ G_w)
    (p_V : ℝ → Space3 → ℝ)
    (hpV_mem : MemLp (fun tx : ℝ × Space3 => p_V tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (hpV_riesz : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε 1)),
      p_V t =ᵐ[volume] ns.rieszPressure (multiApproxFlux c θ cfg b t)) :
    let μL := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
    let W10 : ℝ := ns.C_GN * E_w ^ ((2 : ℝ) / 3) * G_w
    let V10 : ℝ := ns.C_GN * E_V ^ ((2 : ℝ) / 3) * G_V
    let UL10 : ℝ := ns.C_GN * (2 * E_w + 2 * E_V) ^ ((2 : ℝ) / 3) * (2 * G_w + 2 * G_V)
    ∃ w_rep : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) μL ∧
      (∀ t ∈ Set.Icc ε T0, w_rep t =ᵐ[volume] (w t).1) ∧
      MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3) μL ∧
      (∫ t in Set.Ioo ε T0, ∫ x : Space3, ‖w_rep t x‖ ^ ((10 : ℝ) / 3) ≤ W10) ∧
      MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) ((10 : ℝ≥0∞) / 3) μL ∧
      (∫ t in Set.Ioo ε T0, ∫ x : Space3, ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ ((10 : ℝ) / 3) ≤ UL10) ∧
      (∀ i k : Fin 3,
        MemLp (fun tx : ℝ × Space3 =>
          outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
          outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k)
          ((5 : ℝ≥0∞) / 3) μL ∧
        ∫ tx : ℝ × Space3,
          |outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k +
           outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k +
           outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k +
           outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k| ^ ((5 : ℝ) / 3) ∂μL ≤
          32 * (W10 + V10)) ∧
      MemLp (fun tx : ℝ × Space3 => p_w tx.1 tx.2 + p_V tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μL ∧
      (∫ tx : ℝ × Space3, |p_w tx.1 tx.2 + p_V tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μL ≤
        32 * ns.C_CZ53 * (W10 + V10)) := by
  dsimp only
  rcases left_piece_L103_vel_and_flux c hf ns θ ker cfg b V_H hV_ae hV_cont hEV_nn hGV_nn hV_bd hgradV_bd
    hε hεT0 hT01 hh hEw_nn hGw_nn w0 w gradW p_w hreg hw_E hw_G with
    ⟨w_rep, hw_meas, hw_ae, hw_L10, hw_bd, hu_L10, hu_bd, hFL, hFL_tn_int, hFL_tn_le⟩
  rcases left_piece_L53_pressure c ns θ ker cfg b V_H hV_ae hV_cont hε hεT0 hT01 hh w0 w gradW p_w hreg
    hw_E p_V hpV_mem hpV_riesz w_rep hw_meas hw_ae (fun i k => (hFL i k).1) hFL_tn_int hFL_tn_le with
    ⟨hpL_mem, hpL_bd⟩
  refine ⟨w_rep, hw_meas, hw_ae, hw_L10, hw_bd, hu_L10, hu_bd, hFL, hpL_mem, ?_⟩
  linarith

/-- Right-piece `(T0, T)` uniform-in-`(ε, h, T)` `L^{10/3}` velocity and `L^{5/3}` pressure & flux
bounds for pure mollified continuation `(uR, gradR, pR)`. -/
private lemma right_piece_L103_and_L53_bounds
    (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs) (ker : MollifierKernel)
    {T0 T h E_u : ℝ} (hT0 : 0 < T0) (hT0T : T0 < T) (hh : 0 < h) (hEu_nn : 0 ≤ E_u)
    (uR : ℝ → EnergySpace) (gradR : ℝ → Space3 → Fin 3 → Space3) (pR : ℝ → Space3 → ℝ)
    (huR_cont : ContinuousOn uR (Set.Ici T0))
    (hgradR_mem : ∀ T' : ℝ, T0 < T' → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradR tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (hgradR_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioi T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η x)))
    (hpR_mem : ∀ T' : ℝ, T0 < T' →
      MemLp (fun tx : ℝ × Space3 => pR tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (huR_en : ∀ t : ℝ, T0 ≤ t →
      ‖uR t‖ ^ 2 + 2 * ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x ≤ E_u)
    (huR_dist : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioi T0, ∫ x : Space3,
        (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k *
                partialDerivScalar k (fun y => η (t, y) i) x
          - pR t x * divVec (fun y => η (t, y)) x) = 0) :
    let μR := (volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)
    let UR10 : ℝ := ns.C_GN * E_u ^ ((2 : ℝ) / 3) * (E_u / 2)
    ∃ uR_rep : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) μR ∧
      (∀ t ∈ Set.Icc T0 T, uR_rep t =ᵐ[volume] (uR t).1) ∧
      MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3) μR ∧
      (∫ t in Set.Ioo T0 T, ∫ x : Space3, ‖uR_rep t x‖ ^ ((10 : ℝ) / 3) ≤ UR10) ∧
      (∀ i k : Fin 3,
        MemLp (fun tx : ℝ × Space3 => outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k)
          ((5 : ℝ≥0∞) / 3) μR ∧
        ∫ tx : ℝ × Space3, |outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k| ^ ((5 : ℝ) / 3) ∂μR ≤ UR10) ∧
      MemLp (fun tx : ℝ × Space3 => pR tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μR ∧
      (∫ tx : ℝ × Space3, |pR tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μR ≤ ns.C_CZ53 * UR10) := by
  dsimp only
  let μR : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)
  let UR10 : ℝ := ns.C_GN * E_u ^ ((2 : ℝ) / 3) * (E_u / 2)
  have huR_Icc : ContinuousOn uR (Set.Icc T0 T) := huR_cont.mono fun t ht => ht.1
  rcases energySpace_joint_rep hf hT0.le hT0T uR huR_Icc with ⟨uR_rep, huR_rep_meas, huR_rep_ae⟩
  have hgradR_weak_T : ∀ᵐ t ∂(volume.restrict (Set.Ioo T0 T)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η x)) :=
    ae_mono (Measure.restrict_mono (fun _ h => h.1 : Set.Ioo T0 T ⊆ Set.Ioi T0) le_rfl) hgradR_weak
  have huR_E : ∀ t ∈ Set.Ioo T0 T, ‖uR t‖ ^ 2 ≤ E_u := fun t ht => by
    have h1 := huR_en t ht.1.le
    have hgnn : 0 ≤ ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have huR_G : ∫ q in Set.Ioo T0 T, ∫ x : Space3, gradNormSq gradR q x ≤ E_u / 2 := by
    have h1 := huR_en T hT0T.le
    linarith [sq_nonneg ‖uR T‖]
  have huR_GN := ns.gagliardo_nirenberg_3d_global T0 T E_u (E_u / 2) uR uR_rep gradR hT0T hEu_nn (by linarith)
    huR_Icc huR_rep_meas huR_rep_ae (hgradR_mem T hT0T) hgradR_weak_T huR_E huR_G
  have hmoll_uR := mollify_spacetime_L103_and_commutator ker hT0T hh (by have := ns.C_GN_pos; positivity) (by linarith)
    uR uR_rep gradR huR_Icc huR_rep_ae huR_GN.1 huR_GN.2 (hgradR_mem T hT0T) hgradR_weak_T huR_G
  have hO := outerProd_L53_of_L103 huR_GN.1 hmoll_uR.1
  have h10_ne0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h10_neT : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h10_toReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have h53_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h53_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h53_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have hi_u : ∫ tx : ℝ × Space3, ‖uR_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μR ≤ UR10 := by
    have hi := (integrable_norm_rpow_iff huR_GN.1.aestronglyMeasurable h10_ne0 h10_neT).mpr huR_GN.1
    rw [h10_toReal] at hi; rw [integral_prod _ hi]; exact huR_GN.2
  have hi_m : ∫ tx : ℝ × Space3, ‖mollify ker h (uR tx.1).1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μR ≤ UR10 := by
    have hi := (integrable_norm_rpow_iff hmoll_uR.1.aestronglyMeasurable h10_ne0 h10_neT).mpr hmoll_uR.1
    rw [h10_toReal] at hi; rw [integral_prod _ hi]; exact hmoll_uR.2.1
  have htn_le : ∫ tx : ℝ × Space3,
      (tensorNormSq (outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2))) ^ ((5 : ℝ) / 6) ∂μR ≤ UR10 := by
    have := hO.2.2; linarith
  have hcomp_le : ∀ i k : Fin 3,
      ∫ tx : ℝ × Space3, |outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k| ^ ((5 : ℝ) / 3) ∂μR ≤ UR10 := by
    intro i k
    have hi := (integrable_norm_rpow_iff (hO.1 i k).aestronglyMeasurable h53_ne0 h53_neT).mpr (hO.1 i k)
    simp only [h53_toReal, Real.norm_eq_abs] at hi
    refine le_trans (integral_mono hi hO.2.1 fun tx => ?_) htn_le
    have h1 : |outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k| ^ 2 ≤
        tensorNormSq (outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2)) := by
      rw [sq_abs]
      exact le_trans (Finset.single_le_sum (f := fun r : Fin 3 => (outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i r) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
        (Finset.single_le_sum (f := fun r : Fin 3 => ∑ s : Fin 3, (outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) r s) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 6)
    have h3 : (|outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k| ^ 2) ^ ((5 : ℝ) / 6) =
        |outerProd (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k| ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_natCast |_| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    rwa [h3] at h2
  -- Identify `pR t =ᵐ ns.rieszPressure (outerProd (uR_rep t) (J_h uR t))` on `(T0, T)` via `ns.pressure_eq_riesz`
  let F_R : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i k => outerProd (uR_rep t x) (mollify ker h (uR t).1 x) i k
  have hFR_mem2 : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_R tx.1 tx.2 i k) 2 μR := by
    intro i k
    let C_ker : ℝ := (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2)
    have hCk : 0 ≤ C_ker := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (Real.rpow_nonneg hh.le _)
    have huR_L2 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) 2 μR := by
      refine (memLp_two_iff_integrable_sq_norm huR_rep_meas).mpr ?_
      have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖uR_rep tx.1 tx.2‖ ^ 2) μR := huR_rep_meas.norm.pow 2
      rw [integrable_prod_iff hms]
      refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                 exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (uR t).1).aestronglyMeasurable).mp
                   (Lp.memLp (uR t).1)).congr (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
      refine (integrableOn_const (C := E_u) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnn : (fun x : Space3 => ‖‖uR_rep t x‖ ^ 2‖) = fun x => ‖uR_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
      rw [hnn]
      have heq : ∫ x : Space3, ‖uR_rep t x‖ ^ 2 = ‖(uR t).1‖ ^ 2 := by
        rw [← l2_norm_sq_eq (uR t).1]
        exact integral_congr_ae (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
      rw [heq]; exact huR_E t ht
    refine (huR_L2.norm.const_mul (C_ker * Real.sqrt E_u)).mono' (hO.1 i k).aestronglyMeasurable ?_
    dsimp only [μR]; rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    have h1 := outerProd_sq_le (uR_rep tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k
    have hnu : ‖uR tx.1‖ ≤ Real.sqrt E_u := by
      have := Real.sqrt_le_sqrt (huR_E tx.1 htx.1); rwa [Real.sqrt_sq (norm_nonneg _)] at this
    have h2 : ‖mollify ker h (uR tx.1).1 tx.2‖ ≤ C_ker * Real.sqrt E_u :=
      le_trans (mollify_norm_le_L2 ker hh (uR tx.1).1 tx.2) (mul_le_mul_of_nonneg_left hnu hCk)
    have hsq : ‖F_R tx.1 tx.2 i k‖ ^ 2 ≤ (C_ker * Real.sqrt E_u * ‖uR_rep tx.1 tx.2‖) ^ 2 := by
      dsimp only [F_R]; rw [Real.norm_eq_abs, sq_abs, mul_pow]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖uR_rep tx.1 tx.2‖)
      linarith
    nlinarith [norm_nonneg (F_R tx.1 tx.2 i k), mul_nonneg (mul_nonneg hCk (Real.sqrt_nonneg E_u)) (norm_nonneg (uR_rep tx.1 tx.2))]
  have huR_dist_FR : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo T0 T ×ˢ Set.univ →
      ∫ t in Set.Ioo T0 T, ∫ x : Space3,
        (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_R t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - pR t x * divVec (fun y => η (t, y)) x) = 0 := by
    intro η h1 h2 h3
    have h_oi := huR_dist η h1 h2 (Set.Subset.trans h3 (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl))
    have hres : ∫ t in Set.Ioo T0 T, ∫ x : Space3,
        (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k *
              partialDerivScalar k (fun y => η (t, y) i) x
          - pR t x * divVec (fun y => η (t, y)) x) = 0 := by
      rw [← h_oi]
      refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet Set.Ioo_subset_Ioi_self
        (Filter.Eventually.of_forall fun t ht => ?_)).symm
      have hz : ∀ x : Space3,
          (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k *
                partialDerivScalar k (fun y => η (t, y) i) x
            - pR t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
        have hnot : (t, x) ∉ tsupport η := fun hm => ht.2 (h3 hm).1
        have hloc : η =ᶠ[𝓝 (t, x)] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with r hr
          exact image_eq_zero_of_notMem_tsupport hr
        have ht0 : timeDerivVec η t x = 0 := by
          unfold timeDerivVec
          have hl : (fun s : ℝ => η (s, x)) =ᶠ[𝓝 t] 0 :=
            (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
          rw [hl.deriv_eq]; simp
        have hsp : (fun y : Space3 => η (t, y)) =ᶠ[𝓝 x] 0 :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
        have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0 := fun i k => by
          have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
            simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hc.fderiv_eq]
        have hlap0 : laplacianVec (fun y => η (t, y)) x = 0 := by
          ext i; change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (t, y) i) z) x = 0
          refine Finset.sum_eq_zero fun k _ => ?_
          have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η (t, y) i) z) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hsp.eventually_nhds] with z hz
            have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
              simpa using congrArg (fun v : Space3 => v i) hy
            simp [partialDerivScalar, hc.fderiv_eq]
          rw [partialDerivScalar, hz1.fderiv_eq]; simp
        have hdiv0 : divVec (fun y => η (t, y)) x = 0 := Finset.sum_eq_zero fun i _ => hpd0 i i
        simp [ht0, hlap0, hpd0, hdiv0]
      simp_rw [hz, integral_zero]
    rw [← hres]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
    filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; simp [F_R, hx]
  have hpR_riesz := ns.pressure_eq_riesz T0 T uR F_R pR hT0T hFR_mem2 (hpR_mem T hT0T) huR_dist_FR
  have hFR_sl53 : ∀ᵐ t ∂(volume.restrict (Set.Ioo T0 T)), ∀ i k : Fin 3, MemLp (fun x => F_R t x i k) ((5 : ℝ≥0∞) / 3) volume := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
    have hi := (integrable_norm_rpow_iff (hO.1 i k).aestronglyMeasurable h53_ne0 h53_neT).mpr (hO.1 i k)
    have hsm_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo T0 T)), AEStronglyMeasurable (fun x => F_R t x i k) volume := by
      filter_upwards [Measure.ae_ae_of_ae_prod (hO.1 i k).coeFn_toLp] with t ht
      exact ((Lp.stronglyMeasurable _).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
    filter_upwards [hi.prod_right_ae, hsm_ae] with t h1 h2
    exact (integrable_norm_rpow_iff h2 h53_ne0 h53_neT).mp h1
  have hpR_sl53 : ∀ᵐ t ∂(volume.restrict (Set.Ioo T0 T)),
      Integrable (fun x : Space3 => |pR t x| ^ ((5 : ℝ) / 3)) volume ∧
      ∫ x : Space3, |pR t x| ^ ((5 : ℝ) / 3) ≤ ns.C_CZ53 * ∫ x : Space3, (tensorNormSq (F_R t x)) ^ ((5 : ℝ) / 6) := by
    filter_upwards [hpR_riesz, hFR_sl53] with t hpr hFRt
    have hr := ns.rieszPressure_L53 (F_R t) hFRt
    have hiR : Integrable (fun x : Space3 => |ns.rieszPressure (F_R t) x| ^ ((5 : ℝ) / 3)) volume := by
      have h := (integrable_norm_rpow_iff hr.1.aestronglyMeasurable h53_ne0 h53_neT).mpr hr.1
      simpa only [h53_toReal, Real.norm_eq_abs] using h
    have hae : (fun x : Space3 => |pR t x| ^ ((5 : ℝ) / 3)) =ᵐ[volume] fun x => |ns.rieszPressure (F_R t) x| ^ ((5 : ℝ) / 3) := by
      filter_upwards [hpr] with x hx; rw [hx]
    refine ⟨hiR.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]; exact hr.2
  have hpR_rpow_int : Integrable (fun tx : ℝ × Space3 => |pR tx.1 tx.2| ^ ((5 : ℝ) / 3)) μR := by
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => |pR tx.1 tx.2| ^ ((5 : ℝ) / 3)) μR :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable (hpR_mem T hT0T).aestronglyMeasurable)
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [hpR_sl53] with t ht; exact ht.1, ?_⟩
    refine (hO.2.1.integral_prod_left.const_mul ns.C_CZ53).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [hpR_sl53] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖|pR t x| ^ ((5 : ℝ) / 3)‖) = fun x => |pR t x| ^ ((5 : ℝ) / 3) :=
      funext fun x => Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [hnn]; exact ht.2
  have hpR_mem53 : MemLp (fun tx : ℝ × Space3 => pR tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μR :=
    (integrable_norm_rpow_iff (hpR_mem T hT0T).aestronglyMeasurable h53_ne0 h53_neT).mp
      (by simpa only [h53_toReal, Real.norm_eq_abs] using hpR_rpow_int)
  have hpR_bd53 : ∫ tx : ℝ × Space3, |pR tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μR ≤ ns.C_CZ53 * UR10 := by
    rw [integral_prod _ hpR_rpow_int]
    calc ∫ t in Set.Ioo T0 T, ∫ x : Space3, |pR t x| ^ ((5 : ℝ) / 3)
        ≤ ∫ t in Set.Ioo T0 T, ns.C_CZ53 * ∫ x : Space3, (tensorNormSq (F_R t x)) ^ ((5 : ℝ) / 6) :=
          integral_mono_ae hpR_rpow_int.integral_prod_left (hO.2.1.integral_prod_left.const_mul _)
            (by filter_upwards [hpR_sl53] with t ht; exact ht.2)
      _ = ns.C_CZ53 * ∫ tx : ℝ × Space3, (tensorNormSq (F_R tx.1 tx.2)) ^ ((5 : ℝ) / 6) ∂μR := by
          rw [integral_const_mul, integral_prod _ hO.2.1]
      _ ≤ ns.C_CZ53 * UR10 := mul_le_mul_of_nonneg_left htn_le ns.C_CZ53_pos.le
  exact ⟨uR_rep, huR_rep_meas, huR_rep_ae, huR_GN.1, huR_GN.2, fun i k => ⟨hO.1 i k, hcomp_le i k⟩, hpR_mem53, hpR_bd53⟩

/-! ## Section 5A: Weak Initial Convergence `u(q) - V_H(q) ⇀ g` as `q ↓ 0` -/

/-- Pointwise-in-time spatial slice bound for the solenoidal test pairing of a regularized
solution `w` at time `s ∈ (ε, T0]` using `dyadic_V_mul_w_L2_bound`. -/
private lemma weak_initial_slice_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    {a M T0 E_w CV CD B_pd : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (hM : 0 < M) (hT01 : T0 < 1) (_hEw_nn : 0 ≤ E_w)
    (hCV : 0 < CV) (hV_pt : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Space3,
      ‖multiApproxProfile c θ cfg b t x‖ ≤ CV * ∑ i : Fin m, (Real.sqrt t + ‖x - cfg.centers i‖)⁻¹)
    (_hCD : 0 ≤ CD) (hD_sl : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∀ i l : Fin 3, MemLp (fun x : Space3 => multiDefectTensor c θ cfg b t x i l) 2 volume) ∧
      ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b t x) ≤ CD)
    {ε h s : ℝ} (hε : 0 < ε) (hh : 0 < h) (hs : s ∈ Set.Icc ε T0)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (hboot : ∀ i : Fin m, supCenteredEnergy w gradW (cfg.centers i) a ε s ≤ M ^ 2)
    (hw_E : ‖w s‖ ^ 2 ≤ E_w)
    (w_rep_s : Space3 → Space3) (hw_rep_ae : w_rep_s =ᵐ[volume] (w s).1)
    (η : Space3 → Space3) (hη_lap_mem : MemLp (laplacianVec η) 2 volume)
    (hη_pd_mem : ∀ i l : Fin 3, MemLp (fun x : Space3 => partialDerivScalar l (fun y => η y i) x) 2 volume)
    (hBpd_nn : 0 ≤ B_pd) (hBpd_bd : ∀ i l : Fin 3, ∀ x : Space3, |partialDerivScalar l (fun y => η y i) x| ≤ B_pd) :
    let d : ℝ := (1 : ℝ) / 2 + 2 * a
    let C_dyad : ℝ := CV ^ 2 * (m : ℝ) ^ 2 * (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1)))
    let N_lap : ℝ := ‖hη_lap_mem.toLp (laplacianVec η)‖
    let N_pd : ℝ := ∑ i : Fin 3, ∑ l : Fin 3, ‖(hη_pd_mem i l).toLp _‖
    let F_w_s : Space3 → Fin 3 → Fin 3 → ℝ := fun x i l =>
      outerProd (w_rep_s x) (mollify ker h (w s).1 x) i l +
      outerProd (w_rep_s x) (multiApproxProfile c θ cfg b s x) i l +
      outerProd (multiApproxProfile c θ cfg b s x) (w_rep_s x) i l +
      multiDefectTensor c θ cfg b s x i l
    |∫ x : Space3, (inner ℝ ((w s).1 x) (laplacianVec η x) +
      ∑ i : Fin 3, ∑ l : Fin 3, F_w_s x i l * partialDerivScalar l (fun y => η y i) x)| ≤
    (Real.sqrt E_w * N_lap + 9 * E_w * B_pd + Real.sqrt CD * N_pd) +
      2 * Real.sqrt C_dyad * M * N_pd * s ^ ((d - 1) / 2) := by
  dsimp only
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  let C_dyad : ℝ := CV ^ 2 * (m : ℝ) ^ 2 * (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1)))
  let N_lap : ℝ := ‖hη_lap_mem.toLp (laplacianVec η)‖
  let N_pd : ℝ := ∑ i : Fin 3, ∑ l : Fin 3, ‖(hη_pd_mem i l).toLp _‖
  let F_w_s : Space3 → Fin 3 → Fin 3 → ℝ := fun x i l =>
    outerProd (w_rep_s x) (mollify ker h (w s).1 x) i l +
    outerProd (w_rep_s x) (multiApproxProfile c θ cfg b s x) i l +
    outerProd (multiApproxProfile c θ cfg b s x) (w_rep_s x) i l +
    multiDefectTensor c θ cfg b s x i l
  have ha_pos : 0 < a := lt_of_le_of_lt (by linarith [c.lam_bounds.1] : (0 : ℝ) ≤ c.lam) ha1
  have h2pow_lt : (2 : ℝ) ^ (4 * a - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (4 * a - 1) := by linarith
  have hC_dyad_nn : 0 ≤ C_dyad := by positivity
  have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
  have hs1 : s ≤ 1 := le_trans hs.2 hT01.le
  have hws_n : ‖w s‖ ≤ Real.sqrt E_w := by
    have := Real.sqrt_le_sqrt hw_E; rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hball_s : ∀ i : Fin m, ∀ r : ℝ, Real.sqrt s ≤ r →
      ∫ y in Metric.ball (cfg.centers i) r, ‖(w s).1 y‖ ^ 2 ≤ M ^ 2 * r ^ (2 * d) := fun i =>
    centeredEnergy_ball_le ha_pos hε hs.1 hs1 w hreg.continuous_H gradW hreg.grad_memLp2 (cfg.centers i) (hboot i)
  have hdyad_s := dyadic_V_mul_w_L2_bound c θ cfg b ha_pos ha2 hCV hV_pt hs_pos hs1 (w s).1 hball_s
  have hi_lap : Integrable (fun x : Space3 => inner ℝ ((w s).1 x) (laplacianVec η x)) volume :=
    (L2.integrable_inner (w s).1 (hη_lap_mem.toLp _)).congr (by
      filter_upwards [hη_lap_mem.coeFn_toLp] with x hx; rw [hx])
  have hbd_lap : |∫ x : Space3, inner ℝ ((w s).1 x) (laplacianVec η x)| ≤ Real.sqrt E_w * N_lap := by
    have hin : ∫ x : Space3, inner ℝ ((w s).1 x) (laplacianVec η x) =
        inner ℝ (w s).1 (hη_lap_mem.toLp _) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hη_lap_mem.coeFn_toLp] with x hx; rw [hx]
    rw [hin]
    exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hws_n (norm_nonneg _))
  have hmoll_L2_s := mollify_Lp_norm_le ker hh (by norm_num : (1 : ℝ) ≤ 2) (w s).1 (by simpa using Lp.memLp (w s).1)
  have hm2_s : MemLp (mollify ker h (w s).1) 2 volume := by simpa using hmoll_L2_s.1
  have hcomp_bd : ∀ i l : Fin 3,
      Integrable (fun x : Space3 => F_w_s x i l * partialDerivScalar l (fun y => η y i) x) volume ∧
      |∫ x : Space3, F_w_s x i l * partialDerivScalar l (fun y => η y i) x| ≤
        E_w * B_pd + (2 * Real.sqrt C_dyad * M * s ^ ((d - 1) / 2) + Real.sqrt CD) * ‖(hη_pd_mem i l).toLp _‖ := by
    intro i l
    have hae_Fw : (fun x : Space3 => F_w_s x i l * partialDerivScalar l (fun y => η y i) x) =ᵐ[volume]
        fun x =>
          outerProd ((w s).1 x) (mollify ker h (w s).1 x) i l * partialDerivScalar l (fun y => η y i) x +
          outerProd ((w s).1 x) (multiApproxProfile c θ cfg b s x) i l * partialDerivScalar l (fun y => η y i) x +
          outerProd (multiApproxProfile c θ cfg b s x) ((w s).1 x) i l * partialDerivScalar l (fun y => η y i) x +
          multiDefectTensor c θ cfg b s x i l * partialDerivScalar l (fun y => η y i) x := by
      filter_upwards [hw_rep_ae] with x hx; dsimp only [F_w_s]; rw [hx]; ring
    have ht1_m1 : MemLp (fun x : Space3 => (w s).1 x i) 2 volume :=
      (Lp.memLp (w s).1).norm.mono'
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (Lp.memLp (w s).1).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => PiLp.norm_apply_le _ i)
    have ht1_m2 : MemLp (fun x : Space3 => mollify ker h (w s).1 x l) 2 volume :=
      hm2_s.norm.mono'
        ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp_aestronglyMeasurable hm2_s.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => PiLp.norm_apply_le _ l)
    have hi1 : Integrable (fun x : Space3 =>
        outerProd ((w s).1 x) (mollify ker h (w s).1 x) i l * partialDerivScalar l (fun y => η y i) x) volume := by
      have hbase := (ht1_m1.norm.integrable_mul ht1_m2.norm).const_mul B_pd
      refine hbase.mono' ((ht1_m1.aestronglyMeasurable.mul ht1_m2.aestronglyMeasurable).mul (hη_pd_mem i l).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [outerProd]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      dsimp only [Pi.mul_apply]; simp only [Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (hBpd_bd i l x)
        (mul_nonneg (abs_nonneg ((w s).1 x i)) (abs_nonneg (mollify ker h (w s).1 x l)))
      nlinarith
    have hbd1 : |∫ x : Space3, outerProd ((w s).1 x) (mollify ker h (w s).1 x) i l *
          partialDerivScalar l (fun y => η y i) x| ≤ E_w * B_pd := by
      have hcs : ∫ x : Space3, ‖(w s).1 x‖ * ‖mollify ker h (w s).1 x‖ ≤ E_w := by
        have h1 : Integrable (fun x => ‖(w s).1 x‖ * ‖mollify ker h (w s).1 x‖) :=
          (Lp.memLp (w s).1).norm.integrable_mul hm2_s.norm
        have hdom : Integrable (fun x => (1 / 2 : ℝ) * ‖(w s).1 x‖ ^ 2 + (1 / 2 : ℝ) * ‖mollify ker h (w s).1 x‖ ^ 2) :=
          (((memLp_two_iff_integrable_sq_norm (Lp.memLp (w s).1).aestronglyMeasurable).mp (Lp.memLp (w s).1)).const_mul _).add
            (((memLp_two_iff_integrable_sq_norm hm2_s.aestronglyMeasurable).mp hm2_s).const_mul _)
        have hle := integral_mono h1 hdom fun x => by nlinarith [sq_nonneg (‖(w s).1 x‖ - ‖mollify ker h (w s).1 x‖)]
        rw [integral_add (((memLp_two_iff_integrable_sq_norm (Lp.memLp (w s).1).aestronglyMeasurable).mp (Lp.memLp (w s).1)).const_mul _)
          (((memLp_two_iff_integrable_sq_norm hm2_s.aestronglyMeasurable).mp hm2_s).const_mul _),
          integral_const_mul, integral_const_mul, l2_norm_sq_eq (w s).1] at hle
        have hmle : ∫ x : Space3, ‖mollify ker h (w s).1 x‖ ^ 2 ≤ E_w := by
          have h2 : ∫ x : Space3, ‖mollify ker h (w s).1 x‖ ^ 2 ≤ ‖(w s).1‖ ^ 2 := by
            rw [← l2_norm_sq_eq (w s).1]; simpa only [Real.rpow_two] using hmoll_L2_s.2
          exact le_trans h2 hw_E
        have hwle : ‖(w s).1‖ ^ 2 ≤ E_w := hw_E
        linarith
      calc |∫ x, outerProd ((w s).1 x) (mollify ker h (w s).1 x) i l * partialDerivScalar l (fun y => η y i) x|
          ≤ ∫ x, |outerProd ((w s).1 x) (mollify ker h (w s).1 x) i l * partialDerivScalar l (fun y => η y i) x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, B_pd * (‖(w s).1 x‖ * ‖mollify ker h (w s).1 x‖) :=
            integral_mono hi1.abs (((Lp.memLp (w s).1).norm.integrable_mul hm2_s.norm).const_mul B_pd) fun x => by
              rw [abs_mul]; dsimp only [outerProd]; rw [abs_mul]
              have h1 : |(w s).1 x i| * |mollify ker h (w s).1 x l| ≤ ‖(w s).1 x‖ * ‖mollify ker h (w s).1 x‖ :=
                mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((w s).1 x) i)
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mollify ker h (w s).1 x) l)
                  (abs_nonneg _) (norm_nonneg _)
              have h2 := mul_le_mul h1 (hBpd_bd i l x) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              linarith
        _ = B_pd * ∫ x, ‖(w s).1 x‖ * ‖mollify ker h (w s).1 x‖ := integral_const_mul _ _
        _ ≤ B_pd * E_w := mul_le_mul_of_nonneg_left hcs hBpd_nn
        _ = E_w * B_pd := mul_comm _ _
    have hVc : Continuous (multiApproxProfile c θ cfg b s) := by
      have hpair : Continuous (fun x : Space3 => (s, x)) := continuous_const.prodMk continuous_id
      simpa [Function.comp_def] using
        (multiApproxProfile_contDiffOn_spacetime c θ cfg b).continuousOn.comp_continuous hpair fun x => ⟨hs_pos, Set.mem_univ x⟩
    have hVw_m2 : MemLp (fun x : Space3 => outerProd ((w s).1 x) (multiApproxProfile c θ cfg b s x) i l) 2 volume := by
      have hm : AEStronglyMeasurable (fun x => outerProd ((w s).1 x) (multiApproxProfile c θ cfg b s x) i l) volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (Lp.memLp (w s).1).aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp hVc).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hm).mpr ?_
      refine hdyad_s.1.mono' (hm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := outerProd_sq_le ((w s).1 x) (multiApproxProfile c θ cfg b s x) i l; linarith
    have hVw_m3 : MemLp (fun x : Space3 => outerProd (multiApproxProfile c θ cfg b s x) ((w s).1 x) i l) 2 volume := by
      have hm : AEStronglyMeasurable (fun x => outerProd (multiApproxProfile c θ cfg b s x) ((w s).1 x) i l) volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hVc).aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp_aestronglyMeasurable (Lp.memLp (w s).1).aestronglyMeasurable)
      refine (memLp_two_iff_integrable_sq hm).mpr ?_
      refine hdyad_s.1.mono' (hm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact outerProd_sq_le (multiApproxProfile c θ cfg b s x) ((w s).1 x) i l
    have hVw_norm_le : ∀ (f : Space3 → ℝ) (hf2 : MemLp f 2 volume),
        (∀ x, (f x) ^ 2 ≤ ‖multiApproxProfile c θ cfg b s x‖ ^ 2 * ‖(w s).1 x‖ ^ 2) →
        |∫ x : Space3, f x * partialDerivScalar l (fun y => η y i) x| ≤
          Real.sqrt C_dyad * M * s ^ ((d - 1) / 2) * ‖(hη_pd_mem i l).toLp _‖ := by
      intro f hf2 hfle
      have hin : ∫ x : Space3, f x * partialDerivScalar l (fun y => η y i) x =
          inner ℝ (hf2.toLp f) ((hη_pd_mem i l).toLp _) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp, (hη_pd_mem i l).coeFn_toLp] with x h1 h2; rw [h1, h2]; exact mul_comm _ _
      rw [hin]
      have hfn : ‖hf2.toLp f‖ ≤ Real.sqrt C_dyad * M * s ^ ((d - 1) / 2) := by
        have hsq : ‖hf2.toLp f‖ ^ 2 ≤ C_dyad * M ^ 2 * s ^ (d - 1) := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ x : Space3, inner ℝ ((hf2.toLp f) x) ((hf2.toLp f) x) = ∫ x : Space3, (f x) ^ 2 := by
            refine integral_congr_ae ?_; filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx]; simp [sq]
          rw [heq]
          exact le_trans (integral_mono ((memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2) hdyad_s.1 hfle) hdyad_s.2
        have h2 := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (mul_nonneg hC_dyad_nn (sq_nonneg M)) (s ^ (d - 1)),
            Real.sqrt_mul hC_dyad_nn (M ^ 2), Real.sqrt_sq hM.le, Real.sqrt_eq_rpow (s ^ (d - 1)), ← Real.rpow_mul hs_pos.le] at h2
        have hexp : (d - 1) * ((1 : ℝ) / 2) = (d - 1) / 2 := by ring
        rwa [hexp] at h2
      exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hfn (norm_nonneg _))
    have hbd2 := hVw_norm_le _ hVw_m2 fun x => by
      have := outerProd_sq_le ((w s).1 x) (multiApproxProfile c θ cfg b s x) i l; linarith
    have hbd3 := hVw_norm_le _ hVw_m3 fun x => outerProd_sq_le (multiApproxProfile c θ cfg b s x) ((w s).1 x) i l
    have hDm := (hD_sl s hs_pos hs1).1 i l
    have hbd4 : |∫ x : Space3, multiDefectTensor c θ cfg b s x i l * partialDerivScalar l (fun y => η y i) x| ≤
        Real.sqrt CD * ‖(hη_pd_mem i l).toLp _‖ := by
      have hin : ∫ x : Space3, multiDefectTensor c θ cfg b s x i l * partialDerivScalar l (fun y => η y i) x =
          inner ℝ (hDm.toLp _) ((hη_pd_mem i l).toLp _) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hDm.coeFn_toLp, (hη_pd_mem i l).coeFn_toLp] with x h1 h2; rw [h1, h2]; exact mul_comm _ _
      rw [hin]
      have hDn : ‖hDm.toLp _‖ ≤ Real.sqrt CD := by
        have hsq : ‖hDm.toLp _‖ ^ 2 ≤ CD := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ x, inner ℝ ((hDm.toLp _) x) ((hDm.toLp _) x) = ∫ x, (multiDefectTensor c θ cfg b s x i l) ^ 2 := by
            refine integral_congr_ae ?_; filter_upwards [hDm.coeFn_toLp] with x hx; rw [hx]; simp [sq]
          rw [heq]
          have hti : Integrable (fun x => tensorNormSq (multiDefectTensor c θ cfg b s x)) volume :=
            integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun t' _ =>
              (memLp_two_iff_integrable_sq ((hD_sl s hs_pos hs1).1 r t').aestronglyMeasurable).mp ((hD_sl s hs_pos hs1).1 r t')
          exact le_trans (integral_mono ((memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).mp hDm) hti fun x =>
            le_trans (Finset.single_le_sum (f := fun r => (multiDefectTensor c θ cfg b s x i r) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ l))
              (Finset.single_le_sum (f := fun r => ∑ t', (multiDefectTensor c θ cfg b s x r t') ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))) (hD_sl s hs_pos hs1).2
        have h2 := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (norm_nonneg _)] at h2
      exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hDn (norm_nonneg _))
    have hi2 : Integrable (fun x : Space3 =>
        outerProd ((w s).1 x) (multiApproxProfile c θ cfg b s x) i l * partialDerivScalar l (fun y => η y i) x) volume :=
      hVw_m2.integrable_mul (hη_pd_mem i l)
    have hi3 : Integrable (fun x : Space3 =>
        outerProd (multiApproxProfile c θ cfg b s x) ((w s).1 x) i l * partialDerivScalar l (fun y => η y i) x) volume :=
      hVw_m3.integrable_mul (hη_pd_mem i l)
    have hi4 : Integrable (fun x : Space3 =>
        multiDefectTensor c θ cfg b s x i l * partialDerivScalar l (fun y => η y i) x) volume :=
      hDm.integrable_mul (hη_pd_mem i l)
    have hi12 : Integrable (fun x : Space3 =>
        outerProd ((w s).1 x) (mollify ker h (w s).1 x) i l * partialDerivScalar l (fun y => η y i) x +
        outerProd ((w s).1 x) (multiApproxProfile c θ cfg b s x) i l * partialDerivScalar l (fun y => η y i) x) volume :=
      hi1.add hi2
    have hi123 : Integrable (fun x : Space3 =>
        outerProd ((w s).1 x) (mollify ker h (w s).1 x) i l * partialDerivScalar l (fun y => η y i) x +
        outerProd ((w s).1 x) (multiApproxProfile c θ cfg b s x) i l * partialDerivScalar l (fun y => η y i) x +
        outerProd (multiApproxProfile c θ cfg b s x) ((w s).1 x) i l * partialDerivScalar l (fun y => η y i) x) volume :=
      hi12.add hi3
    have hi_sum := hi123.add hi4
    refine ⟨hi_sum.congr hae_Fw.symm, ?_⟩
    rw [integral_congr_ae hae_Fw, integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2]
    have htri := le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hbd1 hbd2)) hbd3)) hbd4)
    linarith
  have hi_flux : Integrable (fun x : Space3 => ∑ i : Fin 3, ∑ l : Fin 3, F_w_s x i l * partialDerivScalar l (fun y => η y i) x) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => (hcomp_bd i l).1
  rw [integral_add hi_lap hi_flux, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => (hcomp_bd i l).1]
  have hflux_bd : |∑ i : Fin 3, ∫ x, ∑ l : Fin 3, F_w_s x i l * partialDerivScalar l (fun y => η y i) x| ≤
      9 * E_w * B_pd + (2 * Real.sqrt C_dyad * M * s ^ ((d - 1) / 2) + Real.sqrt CD) * N_pd := by
    calc |∑ i : Fin 3, ∫ x, ∑ l : Fin 3, F_w_s x i l * partialDerivScalar l (fun y => η y i) x|
        ≤ ∑ i : Fin 3, |∫ x, ∑ l : Fin 3, F_w_s x i l * partialDerivScalar l (fun y => η y i) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ l : Fin 3, (E_w * B_pd + (2 * Real.sqrt C_dyad * M * s ^ ((d - 1) / 2) + Real.sqrt CD) * ‖(hη_pd_mem i l).toLp _‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_finsetSum _ fun l _ => (hcomp_bd i l).1]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ => (hcomp_bd i l).2)
      _ = 9 * E_w * B_pd + (2 * Real.sqrt C_dyad * M * s ^ ((d - 1) / 2) + Real.sqrt CD) * N_pd := by
          have hs1 : ∑ i : Fin 3, ∑ l : Fin 3, (E_w * B_pd + (2 * Real.sqrt C_dyad * M * s ^ ((d - 1) / 2) + Real.sqrt CD) * ‖(hη_pd_mem i l).toLp _‖) =
              (∑ _i : Fin 3, ∑ _l : Fin 3, E_w * B_pd) +
              (2 * Real.sqrt C_dyad * M * s ^ ((d - 1) / 2) + Real.sqrt CD) * N_pd := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            dsimp only [N_pd]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
          rw [hs1]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htri := le_trans (abs_add_le _ _) (add_le_add hbd_lap hflux_bd)
  linarith

/-- Weak initial convergence `u(q) - V_H(q) ⇀ g` tested against a single smooth compact
solenoidal test `η ∈ C_{c,σ}^∞`. -/
private lemma weak_initial_convergence_solenoidal
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    {a M T0 E_w : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (hM : 0 < M) (hT0 : 0 < T0) (hT01 : T0 < 1)
    (g : EnergySpace) (u V_H : ℝ → EnergySpace)
    (ε_seq h_seq : ℕ → ℝ) (w0_seq : ℕ → EnergySpace)
    (w_seq : ℕ → ℝ → EnergySpace) (gradW_seq : ℕ → ℝ → Space3 → Fin 3 → Space3)
    (p_w_seq : ℕ → ℝ → Space3 → ℝ)
    (hε_pos : ∀ k, 0 < ε_seq k) (hε_lt : ∀ k, ε_seq k < T0)
    (hε_zero : Filter.Tendsto ε_seq Filter.atTop (nhds 0))
    (hh_pos : ∀ k, 0 < h_seq k)
    (hw0_lim : Filter.Tendsto w0_seq Filter.atTop (nhds g))
    (hreg : ∀ k, IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      (w0_seq k) (ε_seq k) (h_seq k) (w_seq k) (gradW_seq k) (p_w_seq k))
    (hboot : ∀ k, ∀ i : Fin m, ∀ t ∈ Set.Icc (ε_seq k) T0,
      supCenteredEnergy (w_seq k) (gradW_seq k) (cfg.centers i) a (ε_seq k) t ≤ M ^ 2)
    (hw_E : ∀ k, ∀ t ∈ Set.Icc (ε_seq k) T0, ‖w_seq k t‖ ^ 2 ≤ E_w)
    (hweak_lim : ∀ q ∈ Set.Ioo (0 : ℝ) T0, ∀ φ : EnergySpace,
      Filter.Tendsto (fun k => inner ℝ (w_seq k q) φ) Filter.atTop (nhds (inner ℝ (u q - V_H q) φ)))
    (η : Space3 → Space3) (hη : IsSmoothCompactSolenoidal η) (φ : EnergySpace)
    (hφ_ae : (φ.1 : Space3 → Space3) =ᵐ[volume] η) :
    Filter.Tendsto (fun q : ℝ => inner ℝ (u q - V_H q) φ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g φ)) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have ha_pos : 0 < a := lt_of_le_of_lt (by linarith [c.lam_bounds.1] : (0 : ℝ) ≤ c.lam) ha1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have h2pow_lt : (2 : ℝ) ^ (4 * a - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (4 * a - 1) := by linarith
  rcases multiApproxProfile_pointwise_bound c θ cfg b with ⟨CV, hCV, _, hV_pt⟩
  rcases multiDefectTensor_L2_bound c θ cfg b with ⟨CD, hCD, hD_sl, hD_st⟩
  let C_dyad : ℝ := CV ^ 2 * (m : ℝ) ^ 2 * (1 + 4 / (1 - (2 : ℝ) ^ (4 * a - 1)))
  have hC_dyad_nn : 0 ≤ C_dyad := by positivity
  have hEw_nn : 0 ≤ E_w := le_trans (sq_nonneg _) (hw_E 0 (ε_seq 0) ⟨le_rfl, (hε_lt 0).le⟩)
  have hφ_pair : ∀ v : EnergySpace, ∫ x : Space3, inner ℝ (v.1 x) (η x) = inner ℝ v φ := fun v => by
    change ∫ x : Space3, inner ℝ (v.1 x) (η x) = inner ℝ v.1 φ.1
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hφ_ae] with x hx; rw [hx]
  have hpd_sm : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hfs =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hfs.fderiv_right (by simp))
  have hpd_supp : ∀ (f : Space3 → ℝ) (k : Fin 3), HasCompactSupport f →
      HasCompactSupport (fun y => partialDerivScalar k f y) := fun f k hfs =>
    HasCompactSupport.of_support_subset_isCompact hfs.isCompact fun x hx => by
      by_contra hnot
      have h0 : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by simp [partialDerivScalar, h0.fderiv_eq])
  have hη_pd_mem : ∀ i k : Fin 3, MemLp (fun x : Space3 => partialDerivScalar k (fun y => η y i) x) 2 volume := by
    intro i k
    have hi_sm : ContDiff ℝ ∞ (fun y : Space3 => η y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1
    have hi_supp : HasCompactSupport (fun y : Space3 => η y i) := hη.1.2.comp_left (g := fun v : Space3 => v i) (by simp)
    exact (hpd_sm _ k hi_sm).continuous.memLp_of_hasCompactSupport (hpd_supp _ k hi_supp)
  have hη_pd_inf : ∃ B_pd : ℝ, 0 ≤ B_pd ∧ ∀ i k : Fin 3, ∀ x : Space3,
      |partialDerivScalar k (fun y => η y i) x| ≤ B_pd := by
    have hex : ∀ i k : Fin 3, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Space3, |partialDerivScalar k (fun y => η y i) x| ≤ B := by
      intro i k
      have hi_sm : ContDiff ℝ ∞ (fun y : Space3 => η y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1
      have hi_supp : HasCompactSupport (fun y : Space3 => η y i) := hη.1.2.comp_left (g := fun v : Space3 => v i) (by simp)
      rcases (hpd_supp _ k hi_supp).isCompact.exists_bound_of_continuousOn (hpd_sm _ k hi_sm).continuous.continuousOn with ⟨B0, hB0⟩
      refine ⟨max B0 0, le_max_right _ _, fun x => ?_⟩
      by_cases hx : x ∈ tsupport (fun y => partialDerivScalar k (fun z => η z i) y)
      · have h := hB0 x hx; rw [Real.norm_eq_abs] at h; exact le_trans h (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
    choose B_ik hB_nn hB_bd using hex
    refine ⟨∑ i : Fin 3, ∑ k : Fin 3, B_ik i k, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB_nn _ _,
      fun i k x => le_trans (hB_bd i k x) (le_trans (Finset.single_le_sum (fun r _ => hB_nn i r) (Finset.mem_univ k))
        (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun s _ => hB_nn r s) (Finset.mem_univ i)))⟩
  rcases hη_pd_inf with ⟨B_pd, hBpd_nn, hBpd_bd⟩
  have hη_lap_mem : MemLp (laplacianVec η) 2 volume := by
    have hsm_lap : ContDiff ℝ ∞ (laplacianVec η) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      have hi_sm : ContDiff ℝ ∞ (fun y : Space3 => η y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1.1
      change ContDiff ℝ ∞ (fun x => ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η y i) z) x)
      exact ContDiff.sum fun k _ => hpd_sm _ k (hpd_sm _ k hi_sm)
    have hsupp : HasCompactSupport (laplacianVec η) :=
      HasCompactSupport.of_support_subset_isCompact hη.1.2.isCompact fun x hx => by
        by_contra hnot
        have h0 : η =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        apply hx; ext i
        change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η y i) z) x = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η y i) z) =ᶠ[𝓝 x] 0 := by
          filter_upwards [h0.eventually_nhds] with z hz
          have hc : (fun y : Space3 => η y i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
            simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hc.fderiv_eq]
        rw [partialDerivScalar, hz1.fderiv_eq]; simp
    exact hsm_lap.continuous.memLp_of_hasCompactSupport hsupp
  let N_lap : ℝ := ‖hη_lap_mem.toLp (laplacianVec η)‖
  let N_pd : ℝ := ∑ i : Fin 3, ∑ k : Fin 3, ‖(hη_pd_mem i k).toLp _‖
  let C1 : ℝ := Real.sqrt E_w * N_lap + 9 * E_w * B_pd + Real.sqrt CD * N_pd
  let C2 : ℝ := 2 * Real.sqrt C_dyad * M * N_pd * (2 / (d + 1))
  -- Uniform-in-`k` bound on `|inner ℝ (w_seq k q) φ - inner ℝ (w0_seq k) φ|` for `ε_seq k < q < T0`!
  have hdiff_k : ∀ (q : ℝ), q ∈ Set.Ioo (0 : ℝ) T0 → ∀ (k : ℕ), ε_seq k < q →
      |inner ℝ (w_seq k q) φ - inner ℝ (w0_seq k) φ| ≤ C1 * q + C2 * q ^ ((d + 1) / 2) := by
    intro q hq k hεq
    have hε1 : ε_seq k < 1 := lt_trans (hε_lt k) hT01
    have hq1 : q ≤ 1 := le_trans hq.2.le hT01.le
    let μk : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo (ε_seq k) 1)).prod (volume : Measure Space3)
    rcases energySpace_joint_rep hf (hε_pos k).le hε1 (w_seq k) (hreg k).continuous_H with ⟨w_rep, hw_rep_meas, hw_rep_ae⟩
    -- Apply `time_window_pairing_identity` to `w_seq k` on `[ε_seq k, 1]` at `s = ε_seq k, t = q`!
    let F_w : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i l =>
      outerProd (w_rep t x) (mollify ker (h_seq k) (w_seq k t).1 x) i l +
      outerProd (w_rep t x) (multiApproxProfile c θ cfg b t x) i l +
      outerProd (multiApproxProfile c θ cfg b t x) (w_rep t x) i l +
      multiDefectTensor c θ cfg b t x i l
    have hFw_mem2 : ∀ i l : Fin 3, MemLp (fun tx : ℝ × Space3 => F_w tx.1 tx.2 i l) 2 μk := by
      intro i l
      rcases isCompact_Icc.exists_bound_of_continuousOn (hreg k).continuous_H with ⟨Mw0, hMw0⟩
      let C_ker : ℝ := (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * (h_seq k) ^ (-(3 : ℝ) / 2)
      have hCk : 0 ≤ C_ker := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (Real.rpow_nonneg (hh_pos k).le _)
      let BV_k : ℝ := CV * (m : ℝ) * (Real.sqrt (ε_seq k))⁻¹
      have hBVk_nn : 0 ≤ BV_k := by positivity
      have hVk_unif : ∀ t ∈ Set.Ioo (ε_seq k) 1, ∀ x : Space3, ‖multiApproxProfile c θ cfg b t x‖ ≤ BV_k := fun t ht x => by
        have h1 := hV_pt t (lt_trans (hε_pos k) ht.1) ht.2.le x
        have hsum : ∑ j : Fin m, (Real.sqrt t + ‖x - cfg.centers j‖)⁻¹ ≤ (m : ℝ) * (Real.sqrt (ε_seq k))⁻¹ := by
          calc ∑ j : Fin m, (Real.sqrt t + ‖x - cfg.centers j‖)⁻¹
              ≤ ∑ _j : Fin m, (Real.sqrt (ε_seq k))⁻¹ := Finset.sum_le_sum fun j _ =>
                inv_anti₀ (Real.sqrt_pos.mpr (hε_pos k)) (by linarith [Real.sqrt_le_sqrt ht.1.le, norm_nonneg (x - cfg.centers j)])
            _ = (m : ℝ) * (Real.sqrt (ε_seq k))⁻¹ := by simp
        exact le_trans h1 (by dsimp [BV_k]; nlinarith)
      have hw_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) 2 μk := by
        refine (memLp_two_iff_integrable_sq_norm hw_rep_meas).mpr ?_
        have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μk := hw_rep_meas.norm.pow 2
        rw [integrable_prod_iff hms]
        refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                   exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w_seq k t).1).aestronglyMeasurable).mp
                     (Lp.memLp (w_seq k t).1)).congr (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
        refine (integrableOn_const (C := (max Mw0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hnn : (fun x : Space3 => ‖‖w_rep t x‖ ^ 2‖) = fun x => ‖w_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
        rw [hnn]
        have heq : ∫ x : Space3, ‖w_rep t x‖ ^ 2 = ‖(w_seq k t).1‖ ^ 2 := by
          rw [← l2_norm_sq_eq (w_seq k t).1]
          exact integral_congr_ae (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
        rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMw0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
      have hmoll_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker (h_seq k) (w_seq k tx.1).1 tx.2) μk := by
        have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker (h_seq k) (w_seq k tx.1).1 tx.2)
            (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo (ε_seq k) 1 ×ˢ Set.univ)) :=
          ((mollify_continuousOn_spacetime ker (hh_pos k) (hreg k).continuous_H).mono
            (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
            (measurableSet_Ioo.prod MeasurableSet.univ)
        rwa [← Measure.restrict_prod_eq_prod_univ] at h1
      have hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2) μk := by
        have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2)
            (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo (ε_seq k) 1 ×ˢ Set.univ)) :=
          ((multiApproxProfile_contDiffOn_spacetime c θ cfg b).continuousOn.mono
            (Set.prod_mono (fun (t : ℝ) (ht : t ∈ Set.Ioo (ε_seq k) 1) => lt_trans (hε_pos k) ht.1) Set.Subset.rfl)).aestronglyMeasurable
            (measurableSet_Ioo.prod MeasurableSet.univ)
        rwa [← Measure.restrict_prod_eq_prod_univ] at h1
      have ht1 : MemLp (fun tx : ℝ × Space3 => outerProd (w_rep tx.1 tx.2) (mollify ker (h_seq k) (w_seq k tx.1).1 tx.2) i l) 2 μk := by
        refine (hw_L2.norm.const_mul (C_ker * max Mw0 0)).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_rep_meas).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp_aestronglyMeasurable hmoll_m)) ?_
        dsimp only [μk]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (w_rep tx.1 tx.2) (mollify ker (h_seq k) (w_seq k tx.1).1 tx.2) i l
        have h2 : ‖mollify ker (h_seq k) (w_seq k tx.1).1 tx.2‖ ≤ C_ker * max Mw0 0 :=
          le_trans (mollify_norm_le_L2 ker (hh_pos k) (w_seq k tx.1).1 tx.2)
            (mul_le_mul_of_nonneg_left (le_trans (hMw0 tx.1 (Set.Ioo_subset_Icc_self htx.1)) (le_max_left _ _)) hCk)
        have hsq : ‖outerProd (w_rep tx.1 tx.2) (mollify ker (h_seq k) (w_seq k tx.1).1 tx.2) i l‖ ^ 2 ≤
            (C_ker * max Mw0 0 * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (w_rep tx.1 tx.2) (mollify ker (h_seq k) (w_seq k tx.1).1 tx.2) i l),
          mul_nonneg (mul_nonneg hCk (le_max_right Mw0 0)) (norm_nonneg (w_rep tx.1 tx.2))]
      have ht2 : MemLp (fun tx : ℝ × Space3 => outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i l) 2 μk := by
        refine (hw_L2.norm.const_mul BV_k).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_rep_meas).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp_aestronglyMeasurable hVm)) ?_
        dsimp only [μk]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i l
        have h2 := hVk_unif tx.1 htx.1 tx.2
        have hsq : ‖outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i l‖ ^ 2 ≤
            (BV_k * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i l),
          mul_nonneg hBVk_nn (norm_nonneg (w_rep tx.1 tx.2))]
      have ht3 : MemLp (fun tx : ℝ × Space3 => outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i l) 2 μk := by
        refine (hw_L2.norm.const_mul BV_k).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hVm).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp_aestronglyMeasurable hw_rep_meas)) ?_
        dsimp only [μk]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i l
        have h2 := hVk_unif tx.1 htx.1 tx.2
        have hsq : ‖outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i l‖ ^ 2 ≤
            (BV_k * ‖w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
          linarith
        nlinarith [norm_nonneg (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i l),
          mul_nonneg hBVk_nn (norm_nonneg (w_rep tx.1 tx.2))]
      exact ((ht1.add ht2).add ht3).add (hD_st (ε_seq k) (hε_pos k) hε1 i l)
    have hdist_Fw : ∀ Ψ : ℝ × Space3 → Space3, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
        tsupport Ψ ⊆ Set.Ioo (ε_seq k) 1 ×ˢ Set.univ →
        ∫ t in Set.Ioo (ε_seq k) 1, ∫ x : Space3,
          (-inner ℝ ((w_seq k t).1 x) (timeDerivVec Ψ t x + laplacianVec (fun y => Ψ (t, y)) x)
            - ∑ i : Fin 3, ∑ l : Fin 3, F_w t x i l * partialDerivScalar l (fun y => Ψ (t, y) i) x
            - p_w_seq k t x * divVec (fun y => Ψ (t, y)) x) = 0 := by
      intro Ψ h1 h2 h3
      rw [← (hreg k).distributional_eq Ψ h1 h2 h3]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; simp [F_w, hx]
    have htw := time_window_pairing_identity hf (hε_pos k).le hε1 (w_seq k) (hreg k).continuous_H
      F_w hFw_mem2 (p_w_seq k) (hreg k).pressure_memLp2 hdist_Fw η hη.1 ⟨le_rfl, hε1.le⟩ ⟨hεq.le, hq1⟩ hεq.le
    rw [(hreg k).init_eq, hφ_pair, hφ_pair] at htw
    simp_rw [hη.2, mul_zero, add_zero] at htw
    rw [htw]
    -- Bound the spatial integral for each `s ∈ (ε_seq k, q)` via `weak_initial_slice_bound`!
    have hslice_bd : ∀ s ∈ Set.Ioo (ε_seq k) q,
        |∫ x : Space3, (inner ℝ ((w_seq k s).1 x) (laplacianVec η x) +
          ∑ i : Fin 3, ∑ l : Fin 3, F_w s x i l * partialDerivScalar l (fun y => η y i) x)| ≤
        C1 + 2 * Real.sqrt C_dyad * M * N_pd * s ^ ((d - 1) / 2) := fun s hs =>
      weak_initial_slice_bound c θ ker cfg b ha1 ha2 hM hT01 hEw_nn hCV hV_pt hCD.le hD_sl
        (hε_pos k) (hh_pos k) ⟨hs.1.le, le_trans hs.2.le hq.2.le⟩
        (w0_seq k) (w_seq k) (gradW_seq k) (p_w_seq k) (hreg k)
        (fun i => hboot k i s ⟨hs.1.le, le_trans hs.2.le hq.2.le⟩)
        (hw_E k s ⟨hs.1.le, le_trans hs.2.le hq.2.le⟩)
        (w_rep s) (hw_rep_ae s ⟨hs.1.le, le_trans hs.2.le hq1⟩) η hη_lap_mem hη_pd_mem hBpd_nn hBpd_bd
    -- Integrate the slice bound over `s ∈ (ε_seq k, q)`!
    have hdom_int : IntegrableOn (fun s : ℝ => C1 + 2 * Real.sqrt C_dyad * M * N_pd * s ^ ((d - 1) / 2)) (Set.Ioo (ε_seq k) q) := by
      have h1 : IntervalIntegrable (fun s : ℝ => s ^ ((d - 1) / 2)) volume (ε_seq k) q :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hεq.le).mp h1).const_mul _)
    have hlhs_int : IntegrableOn (fun s : ℝ =>
        ∫ x : Space3, (inner ℝ ((w_seq k s).1 x) (laplacianVec η x) +
          ∑ i : Fin 3, ∑ l : Fin 3, F_w s x i l * partialDerivScalar l (fun y => η y i) x)) (Set.Ioo (ε_seq k) q) := by
      have hsub_q : (volume.restrict (Set.Ioo (ε_seq k) q)).prod (volume : Measure Space3) ≤ μk :=
        Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hq1) le_rfl) le_rfl
      have hlift_v : MemLp (fun tx : ℝ × Space3 => laplacianVec η tx.2) 2 μk := by
        refine (memLp_two_iff_integrable_sq_norm hη_lap_mem.aestronglyMeasurable.comp_snd).mpr ?_
        have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖laplacianVec η tx.2‖ ^ 2) μk :=
          (hη_lap_mem.aestronglyMeasurable.comp_snd).norm.pow 2
        rw [integrable_prod_iff hms]
        exact ⟨Filter.Eventually.of_forall fun _ =>
            (memLp_two_iff_integrable_sq_norm hη_lap_mem.aestronglyMeasurable).mp hη_lap_mem,
          integrableOn_const (C := ∫ x : Space3, ‖‖laplacianVec η x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
      have hlift_p : ∀ i l : Fin 3, MemLp (fun tx : ℝ × Space3 => partialDerivScalar l (fun y => η y i) tx.2) 2 μk := fun i l => by
        refine (memLp_two_iff_integrable_sq_norm (hη_pd_mem i l).aestronglyMeasurable.comp_snd).mpr ?_
        have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖partialDerivScalar l (fun y => η y i) tx.2‖ ^ 2) μk :=
          ((hη_pd_mem i l).aestronglyMeasurable.comp_snd).norm.pow 2
        rw [integrable_prod_iff hms]
        exact ⟨Filter.Eventually.of_forall fun _ =>
            (memLp_two_iff_integrable_sq_norm (hη_pd_mem i l).aestronglyMeasurable).mp (hη_pd_mem i l),
          integrableOn_const (C := ∫ x : Space3, ‖‖partialDerivScalar l (fun y => η y i) x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
      rcases isCompact_Icc.exists_bound_of_continuousOn (hreg k).continuous_H with ⟨Mw0, hMw0⟩
      have hw_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) 2 μk := by
        refine (memLp_two_iff_integrable_sq_norm hw_rep_meas).mpr ?_
        have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μk := hw_rep_meas.norm.pow 2
        rw [integrable_prod_iff hms]
        refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                   exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w_seq k t).1).aestronglyMeasurable).mp
                     (Lp.memLp (w_seq k t).1)).congr (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
        refine (integrableOn_const (C := (max Mw0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hnn : (fun x : Space3 => ‖‖w_rep t x‖ ^ 2‖) = fun x => ‖w_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
        rw [hnn]
        have heq : ∫ x : Space3, ‖w_rep t x‖ ^ 2 = ‖(w_seq k t).1‖ ^ 2 := by
          rw [← l2_norm_sq_eq (w_seq k t).1]
          exact integral_congr_ae (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
        rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMw0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
      have hp_int : Integrable (fun tx : ℝ × Space3 =>
          inner ℝ (w_rep tx.1 tx.2) (laplacianVec η tx.2) +
          ∑ i : Fin 3, ∑ l : Fin 3, F_w tx.1 tx.2 i l * partialDerivScalar l (fun y => η y i) tx.2) μk :=
        ((L2.integrable_inner (hw_L2.toLp _) (hlift_v.toLp _)).congr (by
          filter_upwards [hw_L2.coeFn_toLp, hlift_v.coeFn_toLp] with tx h1 h2; rw [h1, h2])).add
          (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => (hFw_mem2 i l).integrable_mul (hlift_p i l))
      refine (hp_int.mono_measure hsub_q).integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine integral_congr_ae ?_
      filter_upwards [hw_rep_ae s ⟨hs.1.le, le_trans hs.2.le hq1⟩] with x hx; rw [hx]
    have hpow_eval : ∫ s in Set.Ioo (ε_seq k) q, s ^ ((d - 1) / 2) ≤ (2 / (d + 1)) * q ^ ((d + 1) / 2) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεq.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (d - 1) / 2))]
      have hexp : (d - 1) / 2 + 1 = (d + 1) / 2 := by ring
      rw [hexp]
      have hε_nn : 0 ≤ (ε_seq k) ^ ((d + 1) / 2) := Real.rpow_nonneg (hε_pos k).le _
      have hpos : (0 : ℝ) < (d + 1) / 2 := by linarith
      calc (q ^ ((d + 1) / 2) - (ε_seq k) ^ ((d + 1) / 2)) / ((d + 1) / 2)
          ≤ q ^ ((d + 1) / 2) / ((d + 1) / 2) := div_le_div_of_nonneg_right (by linarith) hpos.le
        _ = (2 / (d + 1)) * q ^ ((d + 1) / 2) := by field_simp [hpos.ne']
    have hC1_nn : 0 ≤ C1 := by
      have hN_lap : 0 ≤ N_lap := norm_nonneg _
      have hN_pd : 0 ≤ N_pd := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      dsimp [C1]; positivity
    have hN_pd_nn : 0 ≤ N_pd := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc |∫ s in Set.Ioo (ε_seq k) q, ∫ x : Space3, (inner ℝ ((w_seq k s).1 x) (laplacianVec η x) +
            ∑ i : Fin 3, ∑ l : Fin 3, F_w s x i l * partialDerivScalar l (fun y => η y i) x)|
        ≤ ∫ s in Set.Ioo (ε_seq k) q, |∫ x : Space3, (inner ℝ ((w_seq k s).1 x) (laplacianVec η x) +
            ∑ i : Fin 3, ∑ l : Fin 3, F_w s x i l * partialDerivScalar l (fun y => η y i) x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioo (ε_seq k) q, (C1 + 2 * Real.sqrt C_dyad * M * N_pd * s ^ ((d - 1) / 2)) :=
          setIntegral_mono_on hlhs_int.abs hdom_int measurableSet_Ioo hslice_bd
      _ = (q - ε_seq k) * C1 + (2 * Real.sqrt C_dyad * M * N_pd) * ∫ s in Set.Ioo (ε_seq k) q, s ^ ((d - 1) / 2) := by
          have h1 : IntegrableOn (fun s : ℝ => 2 * Real.sqrt C_dyad * M * N_pd * s ^ ((d - 1) / 2)) (Set.Ioo (ε_seq k) q) :=
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hεq.le).mp
              (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
          rw [integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne)) h1,
              setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hεq.le),
              smul_eq_mul, integral_const_mul]
      _ ≤ q * C1 + (2 * Real.sqrt C_dyad * M * N_pd) * ((2 / (d + 1)) * q ^ ((d + 1) / 2)) := by
          have hε0 := hε_pos k
          have hterm1 : (q - ε_seq k) * C1 ≤ q * C1 := mul_le_mul_of_nonneg_right (by linarith) hC1_nn
          have hterm2 := mul_le_mul_of_nonneg_left hpow_eval (show 0 ≤ 2 * Real.sqrt C_dyad * M * N_pd by positivity)
          linarith
      _ = C1 * q + C2 * q ^ ((d + 1) / 2) := by dsimp [C2]; ring
  -- Pass `k → ∞` for each `q ∈ (0, T0)`!
  have hdiff_q : ∀ q ∈ Set.Ioo (0 : ℝ) T0,
      |inner ℝ (u q - V_H q) φ - inner ℝ g φ| ≤ C1 * q + C2 * q ^ ((d + 1) / 2) := by
    intro q hq
    have hlim_lhs : Filter.Tendsto (fun k : ℕ => |inner ℝ (w_seq k q) φ - inner ℝ (w0_seq k) φ|)
        Filter.atTop (nhds |inner ℝ (u q - V_H q) φ - inner ℝ g φ|) := by
      have h1 := hweak_lim q hq φ
      have h2 : Filter.Tendsto (fun k : ℕ => inner ℝ (w0_seq k) φ) Filter.atTop (nhds (inner ℝ g φ)) :=
        ((continuous_id.inner continuous_const).tendsto g).comp hw0_lim
      exact (h1.sub h2).abs
    have hev : ∀ᶠ k in Filter.atTop, |inner ℝ (w_seq k q) φ - inner ℝ (w0_seq k) φ| ≤ C1 * q + C2 * q ^ ((d + 1) / 2) := by
      filter_upwards [hε_zero.eventually (Iio_mem_nhds hq.1)] with k hk
      exact hdiff_k q hq k hk
    exact le_of_tendsto hlim_lhs hev
  -- Pass `q ↓ 0`!
  rw [Metric.tendsto_nhds]
  intro ε0 hε0
  have hlim_rhs : Filter.Tendsto (fun q : ℝ => C1 * q + C2 * q ^ ((d + 1) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Filter.Tendsto (fun q : ℝ => q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpow : Filter.Tendsto (fun q : ℝ => q ^ ((d + 1) / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc := (Real.continuousAt_rpow_const 0 ((d + 1) / 2) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa using (hid.const_mul C1).add (hpow.const_mul C2)
  filter_upwards [Ioo_mem_nhdsGT hT0, hlim_rhs.eventually (Iio_mem_nhds hε0)] with q hq hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hdiff_q q hq) hlt

/-- Weak initial convergence `u(q) - V_H(q) ⇀ g` in `EnergySpace` as `q ↓ 0`:
upgrades `weak_initial_convergence_solenoidal` from `C_{c,σ}^∞` to all `φ : EnergySpace`
via `solenoidal_tests_dense_in_energySpace`. -/
private lemma weak_initial_convergence_at_zero
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    {a M T0 E_w : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (hM : 0 < M) (hT0 : 0 < T0) (hT01 : T0 < 1) (hEw_pos : 0 < E_w)
    (g : EnergySpace) (u V_H : ℝ → EnergySpace)
    (ε_seq h_seq : ℕ → ℝ) (w0_seq : ℕ → EnergySpace)
    (w_seq : ℕ → ℝ → EnergySpace) (gradW_seq : ℕ → ℝ → Space3 → Fin 3 → Space3)
    (p_w_seq : ℕ → ℝ → Space3 → ℝ)
    (hε_pos : ∀ k, 0 < ε_seq k) (hε_lt : ∀ k, ε_seq k < T0)
    (hε_zero : Filter.Tendsto ε_seq Filter.atTop (nhds 0))
    (hh_pos : ∀ k, 0 < h_seq k)
    (hw0_lim : Filter.Tendsto w0_seq Filter.atTop (nhds g))
    (hreg : ∀ k, IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      (w0_seq k) (ε_seq k) (h_seq k) (w_seq k) (gradW_seq k) (p_w_seq k))
    (hboot : ∀ k, ∀ i : Fin m, ∀ t ∈ Set.Icc (ε_seq k) T0,
      supCenteredEnergy (w_seq k) (gradW_seq k) (cfg.centers i) a (ε_seq k) t ≤ M ^ 2)
    (hw_E : ∀ k, ∀ t ∈ Set.Icc (ε_seq k) T0, ‖w_seq k t‖ ^ 2 ≤ E_w)
    (hweak_lim : ∀ q ∈ Set.Ioo (0 : ℝ) T0, ∀ φ : EnergySpace,
      Filter.Tendsto (fun k => inner ℝ (w_seq k q) φ) Filter.atTop (nhds (inner ℝ (u q - V_H q) φ)))
    (hu_rem_bd : ∀ q ∈ Set.Ioo (0 : ℝ) T0, ‖u q - V_H q‖ ^ 2 ≤ E_w) :
    ∀ φ : EnergySpace,
      Filter.Tendsto (fun q : ℝ => inner ℝ (u q - V_H q) φ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g φ)) := by
  let S : Submodule ℝ EnergySpace :=
    Submodule.span ℝ { φ : EnergySpace | ∃ η : Space3 → Space3,
      IsSmoothCompactSolenoidal η ∧ (φ.1 : Space3 → Space3) =ᵐ[volume] η }
  have hS_tendsto : ∀ ψ ∈ S,
      Filter.Tendsto (fun q : ℝ => inner ℝ (u q - V_H q) ψ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g ψ)) := by
    intro ψ hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro φ ⟨η, hη, hφ_ae⟩
      exact weak_initial_convergence_solenoidal c hf θ ker cfg b ha1 ha2 hM hT0 hT01 g u V_H
        ε_seq h_seq w0_seq w_seq gradW_seq p_w_seq hε_pos hε_lt hε_zero hh_pos hw0_lim hreg
        hboot hw_E hweak_lim η hη φ hφ_ae
    · simp only [inner_zero_right]; exact tendsto_const_nhds
    · intro x y _ _ hx hy; simp only [inner_add_right]; exact hx.add hy
    · intro r x _ hx; simp only [real_inner_smul_right]; exact hx.const_mul r
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε0 hε0
  have hdense : S.topologicalClosure = ⊤ := solenoidal_tests_dense_in_energySpace hf
  have hmem_cl : φ ∈ closure (S : Set EnergySpace) := by
    have : φ ∈ S.topologicalClosure := hdense.symm ▸ Submodule.mem_top
    exact this
  let K : ℝ := Real.sqrt E_w + ‖g‖ + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  rcases Metric.mem_closure_iff.mp hmem_cl (ε0 / (3 * K)) (by positivity) with ⟨ψ, hψ_S, hφψ⟩
  rw [dist_eq_norm] at hφψ
  have hψ_lim := (Metric.tendsto_nhds.mp (hS_tendsto ψ hψ_S)) (ε0 / 3) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hT0, hψ_lim] with q hq hq_ψ
  rw [Real.dist_eq] at hq_ψ ⊢
  have hrem_n : ‖u q - V_H q‖ ≤ Real.sqrt E_w := by
    have := Real.sqrt_le_sqrt (hu_rem_bd q hq); rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hsplit : inner ℝ (u q - V_H q) φ - inner ℝ g φ =
      (inner ℝ (u q - V_H q) ψ - inner ℝ g ψ) + inner ℝ ((u q - V_H q) - g) (φ - ψ) := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [hsplit]
  have hK_le : ‖u q - V_H q‖ + ‖g‖ ≤ K := by
    change ‖u q - V_H q‖ + ‖g‖ ≤ Real.sqrt E_w + ‖g‖ + 1; linarith
  have hbd2 : |inner ℝ ((u q - V_H q) - g) (φ - ψ)| ≤ K * (ε0 / (3 * K)) := by
    calc |inner ℝ ((u q - V_H q) - g) (φ - ψ)|
        ≤ ‖(u q - V_H q) - g‖ * ‖φ - ψ‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖u q - V_H q‖ + ‖g‖) * ‖φ - ψ‖ := mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ K * (ε0 / (3 * K)) := mul_le_mul hK_le hφψ.le (norm_nonneg _) hK_pos.le
  have hK_cancel : K * (ε0 / (3 * K)) = ε0 / 3 := by field_simp [hK_pos.ne']
  rw [hK_cancel] at hbd2
  have htri := abs_add_le (inner ℝ (u q - V_H q) ψ - inner ℝ g ψ) (inner ℝ ((u q - V_H q) - g) (φ - ψ))
  linarith


/-! ## Section 5B: Switched Sequence Compactness Helpers and Main Theorem `sec6_switched_limit_from_prop_5_1` -/

/-- Glued distributional equation for a single switched solution `(u, p)` on `(ε, ∞)`,
with glued flux `F_glued` equal to `w ⊗ J_h w + w ⊗ V + V ⊗ w + V ⊗ V` on `(ε, T0)` and
`uR ⊗ J_h uR` on `(T0, ∞)`. -/
private lemma single_switched_glued_distributional_eq
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {ε T0 h : ℝ} (hε : 0 < ε) (hεT0 : ε < T0) (hT01 : T0 < 1) (hh : 0 < h)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (p_V : ℝ → Space3 → ℝ)
    (hpV_mem : MemLp (fun tx : ℝ × Space3 => p_V tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (hpV_dist : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo ε 1, ∫ x : Space3,
        (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p_V t x * divVec (fun y => η (t, y)) x) = 0)
    (uR : ℝ → EnergySpace) (pR : ℝ → Space3 → ℝ)
    (huR_init : uR T0 = w T0 + V_H T0)
    (huR_cont : ContinuousOn uR (Set.Ici T0))
    (hpR_mem : ∀ T' : ℝ, T0 < T' →
      MemLp (fun tx : ℝ × Space3 => pR tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (huR_dist : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioi T0, ∫ x : Space3,
        (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k *
                partialDerivScalar k (fun y => η (t, y) i) x
          - pR t x * divVec (fun y => η (t, y)) x) = 0) :
    let u : ℝ → EnergySpace := fun t => if t ≤ T0 then w t + V_H t else uR t
    let p : ℝ → Space3 → ℝ := fun t => if t ≤ T0 then fun x => p_w t x + p_V t x else pR t
    let F_gl : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i k =>
      if t ≤ T0 then
        outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k +
        outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k +
        outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k +
        outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k
      else outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k
    ∃ F_rep : ℝ → Space3 → Fin 3 → Fin 3 → ℝ,
      ContinuousOn u (Set.Ici ε) ∧
      (∀ t : ℝ, ε < t → ∀ i k : Fin 3, (fun x : Space3 => F_rep t x i k) =ᵐ[volume] fun x => F_gl t x i k) ∧
      (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3))) ∧
      (∀ T : ℝ, T0 < T → ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3))) ∧
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)) ∧
      (∀ T : ℝ, T0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3))) ∧
      (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioi ε ×ˢ (Set.univ : Set Space3) →
        ∫ t in Set.Ioi ε, ∫ x : Space3,
          (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - p t x * divVec (fun y => η (t, y)) x) = 0) := by
  dsimp only
  let u : ℝ → EnergySpace := fun t => if t ≤ T0 then w t + V_H t else uR t
  let p : ℝ → Space3 → ℝ := fun t => if t ≤ T0 then fun x => p_w t x + p_V t x else pR t
  let F_gl : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i k =>
    if t ≤ T0 then
      outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k +
      outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k +
      outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k +
      outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k
    else outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k
  have hε1 : ε < 1 := lt_trans hεT0 hT01
  have hw_Icc : ContinuousOn w (Set.Icc ε T0) := hreg.continuous_H.mono (Set.Icc_subset_Icc_right hT01.le)
  have hV_Icc : ContinuousOn V_H (Set.Icc ε T0) := hV_cont.mono fun t ht => lt_of_lt_of_le hε ht.1
  -- Continuity of `u` on `Set.Ici ε = Set.Icc ε T0 ∪ Set.Ici T0`
  have hu_cont : ContinuousOn u (Set.Ici ε) := by
    have hL : ContinuousOn u (Set.Icc ε T0) :=
      (hw_Icc.add hV_Icc).congr fun t ht => by dsimp [u]; simp only [ht.2, ↓reduceIte]
    have hR : ContinuousOn u (Set.Ici T0) :=
      huR_cont.congr fun t ht => by
        dsimp [u]
        by_cases hle : t ≤ T0
        · have heq : t = T0 := le_antisymm hle ht
          simp only [hle, ↓reduceIte]; rw [heq, huR_init]
        · simp only [hle, ↓reduceIte]
    have hunion : Set.Icc ε T0 ∪ Set.Ici T0 = Set.Ici ε := by
      ext t; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      constructor
      · rintro (⟨h1, _⟩ | h2); exact h1; exact le_trans hεT0.le h2
      · intro h1; rcases le_or_gt t T0 with hle | hgt
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr hgt.le
    rw [← hunion]
    exact hL.union_of_isClosed hR isClosed_Icc isClosed_Ici
  -- Build jointly measurable representative `F_rep` of `F_gl` on `(ε, ∞)` by gluing `w_rep` and `uR_rep`!
  rcases energySpace_joint_rep hf hε.le hεT0 w hw_Icc with ⟨w_rep, hw_rep_meas, hw_rep_ae⟩
  have huR_rep_all : ∀ n : ℕ, ∃ ur : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => ur tx.1 tx.2)
        ((volume.restrict (Set.Ioo T0 (T0 + (n : ℝ) + 1))).prod (volume : Measure Space3)) ∧
      ∀ s ∈ Set.Icc T0 (T0 + (n : ℝ) + 1), ur s =ᵐ[volume] (uR s).1 := fun n =>
    energySpace_joint_rep hf (lt_trans hε hεT0).le (by linarith [Nat.cast_nonneg (α := ℝ) n]) uR
      (huR_cont.mono fun s hs => hs.1)
  choose uR_rep huR_rep_meas huR_rep_ae using huR_rep_all
  -- Define a global measurable representative `uR_rep_glob` on `(T0, ∞)` by slicing into unit intervals!
  let uR_glob : ℝ → Space3 → Space3 := fun t x => uR_rep (Nat.floor (max (t - T0) 0)) t x
  have huR_glob_ae : ∀ t : ℝ, T0 ≤ t → uR_glob t =ᵐ[volume] (uR t).1 := fun t ht => by
    let n := Nat.floor (max (t - T0) 0)
    have hnn : 0 ≤ t - T0 := sub_nonneg.mpr ht
    have hle : t ≤ T0 + (n : ℝ) + 1 := by
      have h1 : max (t - T0) 0 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [max_eq_left hnn] at h1; linarith
    exact huR_rep_ae n t ⟨ht, hle⟩
  let F_rep : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun t x i k =>
    if t ≤ T0 then
      outerProd (w_rep t x) (mollify ker h (w t).1 x) i k +
      outerProd (w_rep t x) (multiApproxProfile c θ cfg b t x) i k +
      outerProd (multiApproxProfile c θ cfg b t x) (w_rep t x) i k +
      outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k
    else outerProd (uR_glob t x) (mollify ker h (uR t).1 x) i k
  have hF_rep_ae : ∀ t : ℝ, ε < t → ∀ i k : Fin 3, (fun x : Space3 => F_rep t x i k) =ᵐ[volume] fun x => F_gl t x i k := by
    intro t ht i k
    by_cases hle : t ≤ T0
    · filter_upwards [hw_rep_ae t ⟨ht.le, hle⟩] with x hx
      simp [F_rep, F_gl, hle, hx]
    · filter_upwards [huR_glob_ae t (le_of_not_ge hle)] with x hx
      simp [F_rep, F_gl, hle, hx]
  -- Apply `distributional_glue_at_T0` to `(u, F_rep, p)`!
  let μL : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
  have hsubM : μL ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
  rcases multiApproxFlux_memLp2 c θ cfg b V_H hV_ae hV_cont hε hε1 with ⟨_, BV, _, hBV_nn, _, hV_unif, hV_m1, hFV_m1, _⟩
  rcases multiDefectTensor_L2_bound c θ cfg b with ⟨_, _, _, hD_st⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hw_Icc with ⟨Mw0, hMw0⟩
  let C_ker : ℝ := (∫ z : Space3, (ker.j z) ^ 2) ^ ((1 : ℝ) / 2) * h ^ (-(3 : ℝ) / 2)
  have hCk : 0 ≤ C_ker := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (Real.rpow_nonneg hh.le _)
  have hw_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) 2 μL := by
    refine (memLp_two_iff_integrable_sq_norm hw_rep_meas).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μL := hw_rep_meas.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w t).1).aestronglyMeasurable).mp
                 (Lp.memLp (w t).1)).congr (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := (max Mw0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖w_rep t x‖ ^ 2‖) = fun x => ‖w_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖w_rep t x‖ ^ 2 = ‖(w t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (w t).1]
      exact integral_congr_ae (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMw0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
  have hF_left_m : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i k) 2 μL := by
    intro i k
    have hV_m := hV_m1.mono_measure hsubM
    have hmoll_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2) μL := by
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2)
          (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo ε T0 ×ˢ Set.univ)) :=
        ((mollify_continuousOn_spacetime ker hh hw_Icc).mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioo.prod MeasurableSet.univ)
      rwa [← Measure.restrict_prod_eq_prod_univ] at h1
    have ht1 : MemLp (fun tx : ℝ × Space3 => outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k) 2 μL := by
      refine (hw_L2.norm.const_mul (C_ker * max Mw0 0)).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_rep_meas).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hmoll_m)) ?_
      dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
      have h1 := outerProd_sq_le (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k
      have h2 : ‖mollify ker h (w tx.1).1 tx.2‖ ≤ C_ker * max Mw0 0 :=
        le_trans (mollify_norm_le_L2 ker hh (w tx.1).1 tx.2)
          (mul_le_mul_of_nonneg_left (le_trans (hMw0 tx.1 (Set.Ioo_subset_Icc_self htx.1)) (le_max_left _ _)) hCk)
      have hsq : ‖outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k‖ ^ 2 ≤
          (C_ker * max Mw0 0 * ‖w_rep tx.1 tx.2‖) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, mul_pow]
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
        linarith
      nlinarith [norm_nonneg (outerProd (w_rep tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2) i k),
        mul_nonneg (mul_nonneg hCk (le_max_right Mw0 0)) (norm_nonneg (w_rep tx.1 tx.2))]
    have ht2 : MemLp (fun tx : ℝ × Space3 => outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k) 2 μL := by
      refine (hw_L2.norm.const_mul BV).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_rep_meas).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hV_m.aestronglyMeasurable)) ?_
      dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
      have h1 := outerProd_sq_le (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k
      have h2 := hV_unif tx.1 ⟨htx.1.1.le, le_trans htx.1.2.le hT01.le⟩ tx.2
      have hsq : ‖outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k‖ ^ 2 ≤ (BV * ‖w_rep tx.1 tx.2‖) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, mul_pow]
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
        linarith
      nlinarith [norm_nonneg (outerProd (w_rep tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k),
        mul_nonneg hBV_nn (norm_nonneg (w_rep tx.1 tx.2))]
    have ht3 : MemLp (fun tx : ℝ × Space3 => outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k) 2 μL := by
      refine (hw_L2.norm.const_mul BV).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hV_m.aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hw_rep_meas)) ?_
      dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
      have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k
      have h2 := hV_unif tx.1 ⟨htx.1.1.le, le_trans htx.1.2.le hT01.le⟩ tx.2
      have hsq : ‖outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k‖ ^ 2 ≤ (BV * ‖w_rep tx.1 tx.2‖) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, mul_pow]
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖w_rep tx.1 tx.2‖)
        linarith
      nlinarith [norm_nonneg (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep tx.1 tx.2) i k),
        mul_nonneg hBV_nn (norm_nonneg (w_rep tx.1 tx.2))]
    have ht4 : MemLp (fun tx : ℝ × Space3 => outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i k) 2 μL :=
      (((hFV_m1 i k).mono_measure hsubM).add ((hD_st ε hε hε1 i k).mono_measure hsubM)).ae_eq
        (Filter.Eventually.of_forall fun tx => by dsimp only [Pi.add_apply, multiApproxFlux]; ring)
    have hsum := ((ht1.add ht2).add ht3).add ht4
    refine hsum.ae_eq ?_
    dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    simp [F_rep, htx.1.2.le]
  have hF_right_m : ∀ T : ℝ, T0 < T → ∀ i k : Fin 3,
      MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i k) 2
        ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)) := by
    intro T hT0T i k
    let μR : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)
    have huR_Icc : ContinuousOn uR (Set.Icc T0 T) := huR_cont.mono fun s hs => hs.1
    rcases energySpace_joint_rep hf (lt_trans hε hεT0).le hT0T uR huR_Icc with ⟨urT, hurT_meas, hurT_ae⟩
    rcases isCompact_Icc.exists_bound_of_continuousOn huR_Icc with ⟨Mr0, hMr0⟩
    have hur_L2 : MemLp (fun tx : ℝ × Space3 => urT tx.1 tx.2) 2 μR := by
      refine (memLp_two_iff_integrable_sq_norm hurT_meas).mpr ?_
      have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖urT tx.1 tx.2‖ ^ 2) μR := hurT_meas.norm.pow 2
      rw [integrable_prod_iff hms]
      refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                 exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (uR t).1).aestronglyMeasurable).mp
                   (Lp.memLp (uR t).1)).congr (by filter_upwards [hurT_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
      refine (integrableOn_const (C := (max Mr0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnn : (fun x : Space3 => ‖‖urT t x‖ ^ 2‖) = fun x => ‖urT t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
      rw [hnn]
      have heq : ∫ x : Space3, ‖urT t x‖ ^ 2 = ‖(uR t).1‖ ^ 2 := by
        rw [← l2_norm_sq_eq (uR t).1]
        exact integral_congr_ae (by filter_upwards [hurT_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
      rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMr0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
    have hmoll_m : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (uR tx.1).1 tx.2) μR := by
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (uR tx.1).1 tx.2)
          (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo T0 T ×ˢ Set.univ)) :=
        ((mollify_continuousOn_spacetime ker hh huR_Icc).mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioo.prod MeasurableSet.univ)
      rwa [← Measure.restrict_prod_eq_prod_univ] at h1
    have hbase : MemLp (fun tx : ℝ × Space3 => outerProd (urT tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k) 2 μR := by
      refine (hur_L2.norm.const_mul (C_ker * max Mr0 0)).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hurT_meas).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hmoll_m)) ?_
      dsimp only [μR]; rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
      have h1 := outerProd_sq_le (urT tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k
      have h2 : ‖mollify ker h (uR tx.1).1 tx.2‖ ≤ C_ker * max Mr0 0 :=
        le_trans (mollify_norm_le_L2 ker hh (uR tx.1).1 tx.2)
          (mul_le_mul_of_nonneg_left (le_trans (hMr0 tx.1 (Set.Ioo_subset_Icc_self htx.1)) (le_max_left _ _)) hCk)
      have hsq : ‖outerProd (urT tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k‖ ^ 2 ≤
          (C_ker * max Mr0 0 * ‖urT tx.1 tx.2‖) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, mul_pow]
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖urT tx.1 tx.2‖)
        linarith
      nlinarith [norm_nonneg (outerProd (urT tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k),
        mul_nonneg (mul_nonneg hCk (le_max_right Mr0 0)) (norm_nonneg (urT tx.1 tx.2))]
    -- Show `uR_glob =ᵐ[μR] urT` via `Measure.ae_prod_iff_ae_ae` / Fubini on `Ioo T0 T`!
    -- Even simpler: since `F_rep` on `(T0, T)` only needs `MemLp 2` on `Ioo T0 T` for `T`,
    -- `uR_glob` is measurable on `(T0, T)` because it is piecewise `uR_rep n` on `[T0 + n, T0 + n + 1)`!
    have hglob_ae_prod : (fun tx : ℝ × Space3 => outerProd (urT tx.1 tx.2) (mollify ker h (uR tx.1).1 tx.2) i k) =ᵐ[μR]
        fun tx => F_rep tx.1 tx.2 i k := by
      -- Prove `uR_glob` is `AEStronglyMeasurable` on `μR` using finite `Nat.ceil (T - T0)` pieces!
      let N : ℕ := Nat.ceil (T - T0) + 1
      have hglob_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => uR_glob tx.1 tx.2) μR := by
        have heq_piece : ∀ᵐ tx ∂μR, uR_glob tx.1 tx.2 =
            ∑ n ∈ Finset.range N, Set.indicator (Set.Ico (T0 + (n : ℝ)) (T0 + (n : ℝ) + 1) ×ˢ Set.univ)
              (fun p => uR_rep n p.1 p.2) tx := by
          dsimp only [μR]; rw [Measure.restrict_prod_eq_prod_univ]
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
          have hnn : 0 ≤ tx.1 - T0 := sub_nonneg.mpr htx.1.1.le
          let k0 := Nat.floor (tx.1 - T0)
          have hk0_lt : k0 < N := by
            have h1 : (k0 : ℝ) ≤ tx.1 - T0 := Nat.floor_le hnn
            have h2 : tx.1 - T0 ≤ (Nat.ceil (T - T0) : ℝ) := le_trans (by linarith [htx.1.2]) (Nat.le_ceil _)
            have h3 : k0 ≤ Nat.ceil (T - T0) := by exact_mod_cast le_trans h1 h2
            omega
          have hmem_k0 : tx ∈ Set.Ico (T0 + (k0 : ℝ)) (T0 + (k0 : ℝ) + 1) ×ˢ (Set.univ : Set Space3) :=
            ⟨⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (tx.1 - T0)]⟩, Set.mem_univ _⟩
          rw [Finset.sum_eq_single k0]
          · rw [Set.indicator_of_mem hmem_k0]; dsimp only [uR_glob]; rw [max_eq_left hnn]
          · intro n _ hne
            refine Set.indicator_of_notMem (fun hm => hne ?_) _
            have h1 : (n : ℝ) ≤ tx.1 - T0 := by linarith [hm.1.1]
            have h2 : tx.1 - T0 < (n : ℝ) + 1 := by linarith [hm.1.2]
            exact (Nat.floor_eq_iff hnn).mpr ⟨h1, h2⟩ |>.symm
          · intro hnot; exact absurd (Finset.mem_range.mpr hk0_lt) hnot
        refine AEStronglyMeasurable.congr ?_ (heq_piece.mono fun tx htx => htx.symm)
        refine Finset.aestronglyMeasurable_fun_sum _ fun n _ => ?_
        have hsub_n : (volume.restrict (Set.Ioo T0 T ∩ Set.Ico (T0 + (n : ℝ)) (T0 + (n : ℝ) + 1))).prod (volume : Measure Space3) ≤
            (volume.restrict (Set.Ioo T0 (T0 + (n : ℝ) + 1))).prod (volume : Measure Space3) :=
          Measure.prod_mono (Measure.restrict_mono
            (show Set.Ioo T0 T ∩ Set.Ico (T0 + (n : ℝ)) (T0 + (n : ℝ) + 1) ⊆ Set.Ioo T0 (T0 + (n : ℝ) + 1) from
              fun _ hs => ⟨hs.1.1, hs.2.2⟩) le_rfl) le_rfl
        have hm_n : AEStronglyMeasurable (fun p : ℝ × Space3 => uR_rep n p.1 p.2)
            (μR.restrict (Set.Ico (T0 + (n : ℝ)) (T0 + (n : ℝ) + 1) ×ˢ Set.univ)) := by
          dsimp only [μR]
          rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict (measurableSet_Ico.prod MeasurableSet.univ),
            Set.prod_inter_prod, Set.univ_inter, Set.inter_comm (Set.Ico _ _), ← Measure.restrict_prod_eq_prod_univ]
          exact (huR_rep_meas n).mono_measure hsub_n
        exact (aestronglyMeasurable_indicator_iff (measurableSet_Ico.prod MeasurableSet.univ)).mpr hm_n
      -- Now `urT` and `uR_glob` are both `AEStronglyMeasurable` on `μR` and agree a.e. on every slice `t ∈ (T0, T)`!
      have hdiff_m : AEMeasurable (fun tx : ℝ × Space3 => ‖urT tx.1 tx.2 - uR_glob tx.1 tx.2‖ₑ) μR :=
        (hurT_meas.sub hglob_meas).enorm
      have hzero_lint : ∫⁻ tx : ℝ × Space3, ‖urT tx.1 tx.2 - uR_glob tx.1 tx.2‖ₑ ∂μR = 0 := by
        rw [lintegral_prod _ hdiff_m]
        refine lintegral_eq_zero_iff' hdiff_m.lintegral_prod_right' |>.mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
        · exact (((Lp.memLp (uR t).1).aestronglyMeasurable.congr (hurT_ae t (Set.Ioo_subset_Icc_self ht)).symm).sub
            ((Lp.memLp (uR t).1).aestronglyMeasurable.congr (huR_glob_ae t ht.1.le).symm)).enorm
        · filter_upwards [hurT_ae t (Set.Ioo_subset_Icc_self ht), huR_glob_ae t ht.1.le] with x h1 h2
          simp [h1, h2]
      have hae_eq : ∀ᵐ tx ∂μR, urT tx.1 tx.2 = uR_glob tx.1 tx.2 := by
        have h0 := (lintegral_eq_zero_iff' hdiff_m).mp hzero_lint
        filter_upwards [h0] with tx htx
        exact sub_eq_zero.mp (enorm_eq_zero.mp htx)
      have hmem_ae : ∀ᵐ tx ∂μR, tx ∈ Set.Ioo T0 T ×ˢ (Set.univ : Set Space3) := by
        dsimp only [μR]; rw [Measure.restrict_prod_eq_prod_univ]
        exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
      filter_upwards [hae_eq, hmem_ae] with tx htx hmem
      simp [F_rep, not_le.mpr hmem.1.1, htx]
    exact hbase.ae_eq hglob_ae_prod
  have hp_left_m : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 μL := by
    refine ((hreg.pressure_memLp2.mono_measure hsubM).add (hpV_mem.mono_measure hsubM)).ae_eq ?_
    dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    simp [p, htx.1.2.le]
  have hp_right_m : ∀ T : ℝ, T0 < T → MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)) := by
    intro T hT0T
    refine (hpR_mem T hT0T).ae_eq ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
    simp [p, not_le.mpr htx.1.1]
  have hdist_L : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo ε T0 ×ˢ Set.univ →
      ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0 := by
    intro η hη_sm hη_supp hη_tsupp
    have hη_in1 : tsupport η ⊆ Set.Ioo ε 1 ×ˢ Set.univ :=
      Set.Subset.trans hη_tsupp (Set.prod_mono (Set.Ioo_subset_Ioo_right hT01.le) Set.Subset.rfl)
    have h1 := hreg.distributional_eq η hη_sm hη_supp hη_in1
    have h2 := hpV_dist η hη_sm hη_supp hη_in1
    have hvanish : ∀ (t : ℝ), t ∈ Set.Ioo ε 1 \ Set.Ioo ε T0 → ∀ x : Space3,
        timeDerivVec η t x = 0 ∧ laplacianVec (fun y => η (t, y)) x = 0 ∧
        (∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0) ∧
        divVec (fun y => η (t, y)) x = 0 := fun t ht x => by
      have hnot : (t, x) ∉ tsupport η := fun hm => ht.2 (hη_tsupp hm).1
      have hloc : η =ᶠ[𝓝 (t, x)] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with r hr
        exact image_eq_zero_of_notMem_tsupport hr
      have ht0 : timeDerivVec η t x = 0 := by
        unfold timeDerivVec
        have hl : (fun s : ℝ => η (s, x)) =ᶠ[𝓝 t] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
        rw [hl.deriv_eq]; simp
      have hsp : (fun y : Space3 => η (t, y)) =ᶠ[𝓝 x] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
      have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0 := fun i k => by
        have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
          simpa using congrArg (fun v : Space3 => v i) hy
        simp [partialDerivScalar, hc.fderiv_eq]
      have hlap0 : laplacianVec (fun y => η (t, y)) x = 0 := by
        ext i; change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (t, y) i) z) x = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η (t, y) i) z) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hsp.eventually_nhds] with z hz
          have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
            simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hc.fderiv_eq]
        rw [partialDerivScalar, hz1.fderiv_eq]; simp
      exact ⟨ht0, hlap0, hpd0, Finset.sum_eq_zero fun i _ => hpd0 i i⟩
    have h1' : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                + outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k
                + outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k
                + multiDefectTensor c θ cfg b t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
          - p_w t x * divVec (fun y => η (t, y)) x) = 0 := by
      rw [← h1]
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo_right hT01.le) (Filter.Eventually.of_forall fun t ht => by
          have hz : ∀ x : Space3,
              (-inner ℝ ((w t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
                - ∑ i : Fin 3, ∑ k : Fin 3,
                    (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k
                      + outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k
                      + outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k
                      + multiDefectTensor c θ cfg b t x i k) * partialDerivScalar k (fun y => η (t, y) i) x
                - p_w t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
            rcases hvanish t ht x with ⟨a1, a2, a3, a4⟩; simp [a1, a2, a3, a4]
          simp_rw [hz, integral_zero])).symm
    have h2' : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p_V t x * divVec (fun y => η (t, y)) x) = 0 := by
      rw [← h2]
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo_right hT01.le) (Filter.Eventually.of_forall fun t ht => by
          have hz : ∀ x : Space3,
              (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
                - ∑ i : Fin 3, ∑ k : Fin 3,
                    multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x
                - p_V t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
            rcases hvanish t ht x with ⟨a1, a2, a3, a4⟩; simp [a1, a2, a3, a4]
          simp_rw [hz, integral_zero])).symm
    have htl := spacetime_test_lin_memLp2 (a := ε) (b := T0) hη_sm hη_supp
    have htpd := fun i k => spacetime_test_pd_memLp2 (a := ε) (b := T0) hη_sm hη_supp i k
    have htdiv := spacetime_test_div_memLp2 (a := ε) (b := T0) hη_sm hη_supp
    have hV_m := hV_m1.mono_measure hsubM
    have hFV_m := fun i k => (hFV_m1 i k).mono_measure hsubM
    have hF1_m : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 =>
        F_rep tx.1 tx.2 i k - multiApproxFlux c θ cfg b tx.1 tx.2 i k) 2 μL :=
      fun i k => (hF_left_m i k).sub (hFV_m i k)
    have hprod1 : Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (w_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3, (F_rep tx.1 tx.2 i k - multiApproxFlux c θ cfg b tx.1 tx.2 i k) *
              partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_w tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) μL :=
      (((L2.integrable_inner (hw_L2.toLp _) (htl.toLp _)).congr (by
        filter_upwards [hw_L2.coeFn_toLp, htl.coeFn_toLp] with tx h1 h2; rw [h1, h2])).neg.sub
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hF1_m i k).integrable_mul (htpd i k))).sub
        ((hreg.pressure_memLp2.mono_measure hsubM).integrable_mul htdiv)
    have hprod2 : Integrable (fun tx : ℝ × Space3 =>
        -inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_V tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) μL :=
      (((L2.integrable_inner (hV_m.toLp _) (htl.toLp _)).congr (by
        filter_upwards [hV_m.coeFn_toLp, htl.coeFn_toLp] with tx h1 h2; rw [h1, h2])).neg.sub
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hFV_m i k).integrable_mul (htpd i k))).sub
        ((hpV_mem.mono_measure hsubM).integrable_mul htdiv)
    have hp1 : ∫ tx : ℝ × Space3,
        (-inner ℝ (w_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3, (F_rep tx.1 tx.2 i k - multiApproxFlux c θ cfg b tx.1 tx.2 i k) *
              partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_w tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) ∂μL = 0 := by
      rw [integral_prod _ hprod1, ← h1']
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx
      simp only [F_rep, ht.2.le, ↓reduceIte, multiApproxFlux, hx]
      have hsub_sum : ∀ i k : Fin 3,
          (outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k +
           outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k +
           outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k +
           outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k -
          (outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k -
           multiDefectTensor c θ cfg b t x i k)) =
          outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k +
          outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k +
          outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k +
          multiDefectTensor c θ cfg b t x i k := fun i k => by ring
      simp_rw [hsub_sum]
    have hp2 : ∫ tx : ℝ × Space3,
        (-inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_V tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) ∂μL = 0 := by
      rw [integral_prod _ hprod2, ← h2']
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hV_ae t (lt_trans hε ht.1)] with x hx; rw [hx]
    have hsum := integral_add hprod1 hprod2
    rw [hp1, hp2, add_zero] at hsum
    have hprod12 : Integrable (fun tx : ℝ × Space3 =>
        (-inner ℝ (w_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3, (F_rep tx.1 tx.2 i k - multiApproxFlux c θ cfg b tx.1 tx.2 i k) *
              partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_w tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) +
        (-inner ℝ (multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - p_V tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2)) μL := hprod1.add hprod2
    rw [integral_prod _ hprod12] at hsum
    rw [← hsum]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
    filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), hV_ae t (lt_trans hε ht.1),
      Lp.coeFn_add (w t).1 (V_H t).1] with x hwx hVx hadd
    have hu_x : (u t).1 x = w_rep t x + multiApproxProfile c θ cfg b t x := by
      dsimp only [u]; simp only [ht.2.le, ↓reduceIte]; change ((w t).1 + (V_H t).1) x = _; rw [hadd, Pi.add_apply, hwx, hVx]
    have hp_x : p t x = p_w t x + p_V t x := by dsimp only [p]; simp only [ht.2.le, ↓reduceIte]
    rw [hu_x, hp_x, inner_add_left]
    have hsum_eq : ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x =
        (∑ i : Fin 3, ∑ k : Fin 3, (F_rep t x i k - multiApproxFlux c θ cfg b t x i k) * partialDerivScalar k (fun y => η (t, y) i) x) +
        (∑ i : Fin 3, ∑ k : Fin 3, multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]; ring
  have hdist_R : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi T0 ×ˢ Set.univ →
      ∫ t in Set.Ioi T0, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0 := by
    intro η h1 h2 h3
    rw [← huR_dist η h1 h2 h3]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => integral_congr_ae ?_
    filter_upwards [huR_glob_ae t ht.le] with x hx
    simp [u, p, F_rep, not_le.mpr ht, hx]
  have hglued := distributional_glue_at_T0 hf hε.le hεT0 u hu_cont F_rep hF_left_m hF_right_m
    p hp_left_m hp_right_m hdist_L hdist_R
  exact ⟨F_rep, hu_cont, hF_rep_ae, hF_left_m, hF_right_m, hp_left_m, hp_right_m, hglued⟩

/-! ## Section 5C: Local Energy Gluing, Commutator Bounds, Equicontinuity, and Main Theorem -/

/-- Any compactly supported function on `ℝ × ℝ³` whose `tsupport` lies in `(0, ∞) × ℝ³`
has `tsupport` contained in `(δ, T) × ℝ³` with `0 < δ < T0 < T`. -/
private lemma exists_Ioo_strip_of_tsupport_Ioi {E : Type*} [Zero E]
    {T0 : ℝ} (hT0 : 0 < T0) {f : ℝ × Space3 → E}
    (hf_supp : HasCompactSupport f) (hf_tsupp : tsupport f ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) :
    ∃ (δ T : ℝ), 0 < δ ∧ δ < T0 ∧ T0 < T ∧ tsupport f ⊆ Set.Ioo δ T ×ˢ (Set.univ : Set Space3) := by
  by_cases hne : (tsupport f).Nonempty
  · have hK : IsCompact (Prod.fst '' tsupport f) := hf_supp.isCompact.image continuous_fst
    have hKne : (Prod.fst '' tsupport f).Nonempty := hne.image Prod.fst
    rcases hK.exists_isMinOn hKne continuousOn_id with ⟨tmin, htmin_mem, htmin_min⟩
    rcases hK.exists_isMaxOn hKne continuousOn_id with ⟨tmax, htmax_mem, htmax_max⟩
    rcases htmin_mem with ⟨⟨t0, x0⟩, hmem0, rfl⟩
    have ht0_pos : 0 < t0 := (hf_tsupp hmem0).1
    refine ⟨min (t0 / 2) (T0 / 2), max (tmax + 1) (T0 + 1), by positivity,
      lt_of_le_of_lt (min_le_right _ _) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_right _ _), fun p hp => ?_⟩
    have hp_fst : p.1 ∈ Prod.fst '' tsupport f := ⟨p, hp, rfl⟩
    have h1 : t0 ≤ p.1 := htmin_min hp_fst
    have h2 : p.1 ≤ tmax := htmax_max hp_fst
    exact ⟨⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
            lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩, Set.mem_univ _⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨T0 / 2, T0 + 1, by linarith, by linarith, by linarith, ?_⟩
    rw [hne]; exact Set.empty_subset _

/-- Integrability of the local-energy-inequality integrand `t ↦ ∫ x, (...)` on `Set.Ioo a b`
whenever `u_rep ∈ L² ∩ L^{10/3}`, `gradU ∈ L²`, and `p ∈ L²` on `(a, b) × ℝ³`. -/
private lemma lei_integrand_integrableOn {a b : ℝ} (_hab : a < b)
    (u : ℝ → EnergySpace) (u_rep : ℝ → Space3 → Space3)
    (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ)
    (hu_ae : ∀ t ∈ Set.Icc a b, u_rep t =ᵐ[volume] (u t).1)
    (hu_L2 : MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hu_L10 : MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hgrad_L2 : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hp_L2 : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (φ : ℝ × Space3 → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    IntegrableOn (fun t : ℝ => ∫ x : Space3,
      (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
          (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq gradU t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
            inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x))) (Set.Ioo a b) := by
  let μ : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  rcases scalar_test_bounds hφ_sm hφ_supp with
    ⟨C_φ, hCφ_pos, hφ_bd, hlin_bd, hgr_bd, _, hc_lin, hc_gr, _⟩
  have hu2_int : Integrable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu_L2.aestronglyMeasurable).mp hu_L2
  have hg2_int : Integrable (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2) μ :=
    integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq_norm (hgrad_L2 i).aestronglyMeasurable).mp (hgrad_L2 i)
  have hu3_int : Integrable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2 * ‖u_rep tx.1 tx.2‖) μ :=
    (integral_sq_mul_le_L2_L103 hu_L2 hu_L10 hu_L2 hu_L10).1
  have hpu_int : Integrable (fun tx : ℝ × Space3 => |p tx.1 tx.2| * ‖u_rep tx.1 tx.2‖) μ :=
    hp_L2.norm.integrable_mul hu_L2.norm
  have h1 : Integrable (fun tx : ℝ × Space3 =>
      -(1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 *
        (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2)) μ := by
    refine (hu2_int.const_mul ((1 / 2 : ℝ) * C_φ)).mono'
      (((hu_L2.aestronglyMeasurable.norm.pow 2).const_mul _).mul hc_lin.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun tx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul_of_nonneg_left (hlin_bd tx.1 tx.2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖u_rep tx.1 tx.2‖))
    linarith
  have h2 : Integrable (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2 * φ tx) μ := by
    refine (hg2_int.const_mul C_φ).mono' (hg2_int.aestronglyMeasurable.mul hφ_sm.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun tx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hnn_g : 0 ≤ gradNormSq gradU tx.1 tx.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := mul_le_mul_of_nonneg_left (hφ_bd tx.1 tx.2) hnn_g
    linarith
  have h3 : Integrable (fun tx : ℝ × Space3 =>
      ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 + p tx.1 tx.2) *
        inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μ := by
    have hdom : Integrable (fun tx : ℝ × Space3 =>
        ((1 / 2 : ℝ) * C_φ) * (‖u_rep tx.1 tx.2‖ ^ 2 * ‖u_rep tx.1 tx.2‖) +
        C_φ * (|p tx.1 tx.2| * ‖u_rep tx.1 tx.2‖)) μ :=
      (hu3_int.const_mul _).add (hpu_int.const_mul _)
    refine hdom.mono'
      ((((hu_L2.aestronglyMeasurable.norm.pow 2).const_mul _).add hp_L2.aestronglyMeasurable).mul
        (hu_L2.aestronglyMeasurable.inner hc_gr.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun tx => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hi : |inner ℝ (u_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)| ≤ ‖u_rep tx.1 tx.2‖ * C_φ :=
      le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hgr_bd tx.1 tx.2) (norm_nonneg _))
    have ha : |(1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 + p tx.1 tx.2| ≤ (1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2 + |p tx.1 tx.2| := by
      have := abs_add_le ((1 / 2 : ℝ) * ‖u_rep tx.1 tx.2‖ ^ 2) (p tx.1 tx.2)
      rwa [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg _))] at this
    have hmul := mul_le_mul ha hi (abs_nonneg _) (by positivity)
    linarith
  refine ((h1.add h2).sub h3).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine integral_congr_ae ?_
  filter_upwards [hu_ae t (Set.Ioo_subset_Icc_self ht)] with x hx
  dsimp only [Pi.sub_apply, Pi.add_apply]; rw [hx]

/-- Glued local energy identity for a single switched solution `(u, gradU, p)` on `(ε, T) × ℝ³` tests:
cancels the boundary term `(1/2) ∫ φ(T0) ‖u(T0)‖²` between `[ε, T0]` and `[T0, T]`. -/
private lemma glued_local_energy_identity_single
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {ε T0 T h : ℝ} (hε : 0 < ε) (hεT0 : ε < T0) (hT01 : T0 < 1) (hT0T : T0 < T) (hh : 0 < h)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (p_V : ℝ → Space3 → ℝ)
    (hpV_mem : MemLp (fun tx : ℝ × Space3 => p_V tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (hpV_dist : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo ε 1, ∫ x : Space3,
        (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              multiApproxFlux c θ cfg b t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p_V t x * divVec (fun y => η (t, y)) x) = 0)
    (uR : ℝ → EnergySpace) (gradR : ℝ → Space3 → Fin 3 → Space3) (pR : ℝ → Space3 → ℝ)
    (huR_init : uR T0 = w T0 + V_H T0)
    (huR_cont : ContinuousOn uR (Set.Ici T0))
    (hgradR_mem : ∀ T' : ℝ, T0 < T' → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradR tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (hgradR_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioi T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η x)))
    (hpR_mem : ∀ T' : ℝ, T0 < T' →
      MemLp (fun tx : ℝ × Space3 => pR tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (huR_dist : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioi T0, ∫ x : Space3,
        (-inner ℝ ((uR t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k *
                partialDerivScalar k (fun y => η (t, y) i) x
          - pR t x * divVec (fun y => η (t, y)) x) = 0)
    (w_rep : ℝ → Space3 → Space3)
    (hw_rep_ae : ∀ t ∈ Set.Icc ε T0, w_rep t =ᵐ[volume] (w t).1)
    (huL_L10 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (uR_rep : ℝ → Space3 → Space3)
    (huR_rep_ae : ∀ t ∈ Set.Icc T0 T, uR_rep t =ᵐ[volume] (uR t).1)
    (huR_L10 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)))
    (φ : ℝ × Space3 → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Set.Ioo ε T ×ˢ (Set.univ : Set Space3)) :
    let u : ℝ → EnergySpace := fun t => if t ≤ T0 then w t + V_H t else uR t
    let gradU : ℝ → Space3 → Fin 3 → Space3 := fun t =>
      if t ≤ T0 then fun x k => gradW t x k + multiGradV c θ cfg b t x k else gradR t
    let p : ℝ → Space3 → ℝ := fun t => if t ≤ T0 then fun x => p_w t x + p_V t x else pR t
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
          (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq gradU t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
            inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
    (∫ t in Set.Ioo ε T0, ∫ x : Space3,
      ((1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
              (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
                ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x))) +
    (∫ t in Set.Ioo T0 T, ∫ x : Space3,
      (1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 *
        inner ℝ (mollify ker h (uR t).1 x - (uR t).1 x) (gradScalar (fun y => φ (t, y)) x)) := by
  dsimp only
  let u : ℝ → EnergySpace := fun t => if t ≤ T0 then w t + V_H t else uR t
  let gradU : ℝ → Space3 → Fin 3 → Space3 := fun t =>
    if t ≤ T0 then fun x k => gradW t x k + multiGradV c θ cfg b t x k else gradR t
  let p : ℝ → Space3 → ℝ := fun t => if t ≤ T0 then fun x => p_w t x + p_V t x else pR t
  let μL : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
  let μR : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)
  have hφ_eps : ∀ x : Space3, φ (ε, x) = 0 := fun x =>
    image_eq_zero_of_notMem_tsupport fun hm => (lt_irrefl ε) (hφ_tsupp hm).1.1
  have hφ_T : ∀ x : Space3, φ (T, x) = 0 := fun x =>
    image_eq_zero_of_notMem_tsupport fun hm => (lt_irrefl T) (hφ_tsupp hm).1.2
  have hL := left_piece_local_energy_id c hf ns θ ker cfg b V_H hV_ae hV_cont hε hεT0 hT01 hh
    w0 w gradW p_w hreg p_V hpV_mem hpV_dist φ hφ_sm hφ_supp hφ_eps
  have hR := right_piece_local_energy_id hf ns ker (lt_trans hε hεT0) hT0T hh uR gradR pR
    huR_cont hgradR_mem hgradR_weak hpR_mem huR_dist φ hφ_sm hφ_supp hφ_T
  rw [huR_init] at hR
  -- Integrability of the LEI integrand on `Ioo ε T0` and `Ioo T0 T`
  have hsubM : μL ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
  have huL_ae : ∀ t ∈ Set.Icc ε T0, (fun x => w_rep t x + multiApproxProfile c θ cfg b t x) =ᵐ[volume] (w t + V_H t).1 := by
    intro t ht
    filter_upwards [hw_rep_ae t ht, hV_ae t (lt_of_lt_of_le hε ht.1), Lp.coeFn_add (w t).1 (V_H t).1] with x h1 h2 h3
    change w_rep t x + multiApproxProfile c θ cfg b t x = ((w t).1 + (V_H t).1) x
    rw [h3, Pi.add_apply, h1, h2]
  have huL_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) 2 μL := by
    have hcont : ContinuousOn (fun t => w t + V_H t) (Set.Icc ε T0) :=
      (hreg.continuous_H.mono (Set.Icc_subset_Icc_right hT01.le)).add (hV_cont.mono fun t ht => lt_of_lt_of_le hε ht.1)
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M0, hM0⟩
    refine (memLp_two_iff_integrable_sq_norm huL_L10.aestronglyMeasurable).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2) μL :=
      huL_L10.aestronglyMeasurable.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w t + V_H t).1).aestronglyMeasurable).mp
                 (Lp.memLp (w t + V_H t).1)).congr (by filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := (max M0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2‖) =
        fun x => ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2 = ‖(w t + V_H t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (w t + V_H t).1]
      exact integral_congr_ae (by filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hM0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
  have huR_L2 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) 2 μR := by
    have huR_Icc : ContinuousOn uR (Set.Icc T0 T) := huR_cont.mono fun t ht => ht.1
    rcases isCompact_Icc.exists_bound_of_continuousOn huR_Icc with ⟨M0, hM0⟩
    refine (memLp_two_iff_integrable_sq_norm huR_L10.aestronglyMeasurable).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖uR_rep tx.1 tx.2‖ ^ 2) μR :=
      huR_L10.aestronglyMeasurable.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (uR t).1).aestronglyMeasurable).mp
                 (Lp.memLp (uR t).1)).congr (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := (max M0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖uR_rep t x‖ ^ 2‖) = fun x => ‖uR_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖uR_rep t x‖ ^ 2 = ‖(uR t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (uR t).1]
      exact integral_congr_ae (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hM0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
  rcases multiGradV_L2_and_weakGrad c θ cfg b V_H hV_ae with ⟨hgradV_mem, _, _⟩
  have hgradL_L2 : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i + multiGradV c θ cfg b tx.1 tx.2 i) 2 μL :=
    fun i => ((hreg.grad_memLp2 i).mono_measure hsubM).add
      ((hgradV_mem i).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hε.le hT01.le) le_rfl) le_rfl))
  have hiL := lei_integrand_integrableOn hεT0 (fun t => w t + V_H t) (fun t x => w_rep t x + multiApproxProfile c θ cfg b t x)
    (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) (fun t x => p_w t x + p_V t x)
    huL_ae huL_L2 huL_L10 hgradL_L2 ((hreg.pressure_memLp2.mono_measure hsubM).add (hpV_mem.mono_measure hsubM)) φ hφ_sm hφ_supp
  have hiR := lei_integrand_integrableOn hT0T uR uR_rep gradR pR huR_rep_ae huR_L2 huR_L10 (hgradR_mem T hT0T) (hpR_mem T hT0T) φ hφ_sm hφ_supp
  let F_lei : ℝ → ℝ := fun t => ∫ x : Space3,
    (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
        (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
      + gradNormSq gradU t x * φ (t, x)
      - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
          inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x))
  have hF_oi_eq : ∫ t in Set.Ioi (0 : ℝ), F_lei t = ∫ t in Set.Ioo ε T, F_lei t := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun t ht => lt_trans hε ht.1) (Filter.Eventually.of_forall fun t ht => ?_)
    have hz : ∀ x : Space3,
        (-(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 *
            (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
          + gradNormSq gradU t x * φ (t, x)
          - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) *
              inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) = 0 := fun x => by
      have hnot : (t, x) ∉ tsupport φ := fun hm => ht.2 (hφ_tsupp hm).1
      have hloc : φ =ᶠ[𝓝 (t, x)] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with r hr
        exact image_eq_zero_of_notMem_tsupport hr
      have h0 : φ (t, x) = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hdt0 : timeDerivScalar φ t x = 0 := by
        unfold timeDerivScalar
        have hl : (fun s : ℝ => φ (s, x)) =ᶠ[𝓝 t] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
        rw [hl.deriv_eq]; simp
      have hsp : (fun y : Space3 => φ (t, y)) =ᶠ[𝓝 x] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
      have hgr0 : gradScalar (fun y => φ (t, y)) x = 0 := by
        ext k; simp [gradScalar, partialDerivScalar, hsp.fderiv_eq]
      have hlap0 : laplacianScalar (fun y => φ (t, y)) x = 0 := by
        change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => φ (t, y)) z) x = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => φ (t, y)) z) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hsp.eventually_nhds] with z hz
          have hz' : (fun y : Space3 => φ (t, y)) =ᶠ[𝓝 z] 0 := hz
          simp [partialDerivScalar, hz'.fderiv_eq]
        rw [partialDerivScalar, hz1.fderiv_eq]; simp
      simp [h0, hdt0, hlap0, hgr0]
    dsimp only [F_lei]; simp_rw [hz, integral_zero]
  have hiFL : IntegrableOn F_lei (Set.Ioo ε T0) := hiL.congr_fun (fun t ht => by
    dsimp only [F_lei, u, gradU, p, gradNormSq]; simp only [ht.2.le, ↓reduceIte]) measurableSet_Ioo
  have hiFR : IntegrableOn F_lei (Set.Ioo T0 T) := hiR.congr_fun (fun t ht => by
    dsimp only [F_lei, u, gradU, p, gradNormSq]; simp only [not_le.mpr ht.1, ↓reduceIte]) measurableSet_Ioo
  have hsplit : ∫ t in Set.Ioo ε T, F_lei t = (∫ t in Set.Ioo ε T0, F_lei t) + (∫ t in Set.Ioo T0 T, F_lei t) := by
    rw [measure_Ioo_split_at hεT0 hT0T, integral_add_measure hiFL hiFR]
  have hFL_eq : ∫ t in Set.Ioo ε T0, F_lei t =
      ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-(1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
            (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
          + gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) t x * φ (t, x)
          - ((1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 + (p_w t x + p_V t x)) *
              inner ℝ ((w t + V_H t).1 x) (gradScalar (fun y => φ (t, y)) x)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by dsimp only [F_lei, u, gradU, p, gradNormSq]; simp only [ht.2.le, ↓reduceIte]
  have hFR_eq : ∫ t in Set.Ioo T0 T, F_lei t =
      ∫ t in Set.Ioo T0 T, ∫ x : Space3,
        (-(1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 *
            (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
          + gradNormSq gradR t x * φ (t, x)
          - ((1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 + pR t x) *
              inner ℝ ((uR t).1 x) (gradScalar (fun y => φ (t, y)) x)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by dsimp only [F_lei, u, gradU, p, gradNormSq]; simp only [not_le.mpr ht.1, ↓reduceIte]
  change ∫ t in Set.Ioi (0 : ℝ), F_lei t = _
  rw [hF_oi_eq, hsplit, hFL_eq, hFR_eq]
  linarith

/-- Term 2 `L²` Cauchy-Schwarz bound on `(ε, T0)` (restricted to `(δ, T0)` where `V` is bounded
uniformly in `ε`) for the local energy commutator RHS. -/
private lemma switched_lei_error_term2
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    {E_V G_V : ℝ} (hEV_nn : 0 ≤ E_V) (hGV_nn : 0 ≤ G_V)
    (hgradV_bd : ∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x ≤ G_V)
    {δ T0 T C_φ BV_δ E_w G_w : ℝ}
    (hδ : 0 < δ) (hδT0 : δ < T0) (hT01 : T0 < 1)
    (hCφ_nn : 0 ≤ C_φ) (hBV_nn : 0 ≤ BV_δ) (hEw_nn : 0 ≤ E_w) (hGw_nn : 0 ≤ G_w)
    (hV_unif_δ : ∀ t ∈ Set.Icc δ T0, ∀ x : Space3, ‖multiApproxProfile c θ cfg b t x‖ ≤ BV_δ)
    (φ : ℝ × Space3 → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Set.Ioo δ T ×ˢ (Set.univ : Set Space3))
    (hφ_bd : ∀ t x, |φ (t, x)| ≤ C_φ)
    (hpd_bd : ∀ t x k, |partialDerivScalar k (fun y => φ (t, y)) x| ≤ C_φ)
    {ε h : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hh : 0 < h)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (hw_G : ∫ t in Set.Ioo ε T0, ∫ x : Space3, gradNormSq gradW t x ≤ G_w)
    (w_rep : ℝ → Space3 → Space3)
    (hw_rep_ae : ∀ t ∈ Set.Icc ε T0, w_rep t =ᵐ[volume] (w t).1)
    (huL_ae : ∀ t ∈ Set.Icc ε T0, (fun x => w_rep t x + multiApproxProfile c θ cfg b t x) =ᵐ[volume] (w t + V_H t).1)
    (huL_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (huL_L2_bd : ∫ tx : ℝ × Space3, ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2
      ∂((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)) ≤ 2 * E_w + 2 * E_V)
    (hew_L2 : MemLp (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (hew_L2_bd : ∫ tx : ℝ × Space3, ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ^ 2
      ∂((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)) ≤ h ^ 2 * G_w) :
    -(∫ t in Set.Ioo ε T0, ∫ x : Space3,
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
          (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
            ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) ≤
      9 * BV_δ * C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) * Real.sqrt G_w * h := by
  have hεT0 : ε < T0 := lt_trans hεδ hδT0
  let μL : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
  let μδ : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo δ T0)).prod (volume : Measure Space3)
  have hsubM : μL ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
  have hsubδ : μδ ≤ μL := Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hεδ.le) le_rfl) le_rfl
  rcases scalar_test_bounds hφ_sm hφ_supp with ⟨_, _, _, _, _, _, _, _, hc_pd⟩
  rcases multiGradV_L2_and_weakGrad c θ cfg b V_H hV_ae with ⟨hgradV_mem, _, _⟩
  have hgradW_sub : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2 μL :=
    fun i => (hreg.grad_memLp2 i).mono_measure hsubM
  have huL_sq_int : Integrable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2) μL :=
    (memLp_two_iff_integrable_sq_norm huL_L2.aestronglyMeasurable).mp huL_L2
  have hres : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
          (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
            ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x) =
      ∫ t in Set.Ioo δ T0, ∫ x : Space3,
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
          (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
            ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
      (Set.Ioo_subset_Ioo_left hεδ.le) (Filter.Eventually.of_forall fun t ht => ?_)
    have hz : ∀ x : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
            (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
              ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x) = 0 := fun x => by
      have hnot : (t, x) ∉ tsupport φ := fun hm => ht.2 ⟨(hφ_tsupp hm).1.1, ht.1.2⟩
      have hloc : φ =ᶠ[𝓝 (t, x)] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with r hr
        exact image_eq_zero_of_notMem_tsupport hr
      have h0 : φ (t, x) = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hsp : (fun y : Space3 => φ (t, y)) =ᶠ[𝓝 x] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
      have hpd0 : ∀ k : Fin 3, partialDerivScalar k (fun y => φ (t, y)) x = 0 := fun k => by
        simp [partialDerivScalar, hsp.fderiv_eq]
      simp [h0, hpd0]
    simp_rw [hz, integral_zero]
  rw [hres]
  have hgradL_sub : ∀ k : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) 2 μL :=
    fun k => (hgradW_sub k).add
      ((hgradV_mem k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hε.le hT01.le) le_rfl) le_rfl))
  have hgradL_bd : ∫ tx : ℝ × Space3, gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2 ∂μL ≤
      2 * G_w + 2 * G_V := by
    have hiW : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2) μL :=
      integrable_finsetSum _ fun k _ => (memLp_two_iff_integrable_sq_norm (hgradW_sub k).aestronglyMeasurable).mp (hgradW_sub k)
    have hiV1 : Integrable (fun tx : ℝ × Space3 => gradNormSq (multiGradV c θ cfg b) tx.1 tx.2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) :=
      integrable_finsetSum _ fun k _ => (memLp_two_iff_integrable_sq_norm (hgradV_mem k).aestronglyMeasurable).mp (hgradV_mem k)
    have hiV : Integrable (fun tx : ℝ × Space3 => gradNormSq (multiGradV c θ cfg b) tx.1 tx.2) μL :=
      hiV1.mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hε.le hT01.le) le_rfl) le_rfl)
    have hiL : Integrable (fun tx : ℝ × Space3 => gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2) μL :=
      integrable_finsetSum _ fun k _ => (memLp_two_iff_integrable_sq_norm (hgradL_sub k).aestronglyMeasurable).mp (hgradL_sub k)
    have hVle : ∫ tx : ℝ × Space3, gradNormSq (multiGradV c θ cfg b) tx.1 tx.2 ∂μL ≤ G_V := by
      rw [integral_prod _ hiV]
      exact le_trans (setIntegral_mono_set hiV1.integral_prod_left
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo hε.le hT01.le))) hgradV_bd
    calc ∫ tx, gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2 ∂μL
        ≤ ∫ tx, (2 * gradNormSq gradW tx.1 tx.2 + 2 * gradNormSq (multiGradV c θ cfg b) tx.1 tx.2) ∂μL :=
          integral_mono hiL ((hiW.const_mul 2).add (hiV.const_mul 2)) fun tx => by
            unfold gradNormSq; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k _ => ?_
            have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (gradW tx.1 tx.2 k) (multiGradV c θ cfg b tx.1 tx.2 k)) 2
            nlinarith [sq_nonneg (‖gradW tx.1 tx.2 k‖ - ‖multiGradV c θ cfg b tx.1 tx.2 k‖)]
      _ = 2 * (∫ t in Set.Ioo ε T0, ∫ x, gradNormSq gradW t x) +
          2 * (∫ tx, gradNormSq (multiGradV c θ cfg b) tx.1 tx.2 ∂μL) := by
          rw [integral_add (hiW.const_mul 2) (hiV.const_mul 2), integral_const_mul, integral_const_mul, integral_prod _ hiW]
      _ ≤ 2 * G_w + 2 * G_V := by linarith
  have hew_L2_δ : MemLp (fun tx : ℝ × Space3 => mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) 2 μδ :=
    hew_L2.mono_measure hsubδ
  have hV_mδ : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2) μδ := by
    have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => multiApproxProfile c θ cfg b tx.1 tx.2)
        (((volume : Measure ℝ).prod (volume : Measure Space3)).restrict (Set.Ioo δ T0 ×ˢ Set.univ)) :=
      ((multiApproxProfile_contDiffOn_spacetime c θ cfg b).continuousOn.mono
        (Set.prod_mono (fun t (ht : t ∈ Set.Ioo δ T0) => lt_trans hδ ht.1) Set.Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [← Measure.restrict_prod_eq_prod_univ] at h1
  have hcomp : ∀ i k : Fin 3,
      Integrable (fun tx : ℝ × Space3 =>
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k *
          (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i +
            (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
              partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) μδ ∧
      |∫ tx : ℝ × Space3,
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k *
          (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i +
            (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
              partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ∂μδ| ≤
        BV_δ * C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) * Real.sqrt G_w * h := by
    intro i k
    have hA_m : MemLp (fun tx : ℝ × Space3 =>
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k) 2 μδ := by
      refine (hew_L2_δ.norm.const_mul BV_δ).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hV_mδ).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hew_L2_δ.aestronglyMeasurable)) ?_
      dsimp only [μδ]; rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
      have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k
      have h2 := hV_unif_δ tx.1 (Set.Ioo_subset_Icc_self htx.1) tx.2
      have hsq : ‖outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k‖ ^ 2 ≤
          (BV_δ * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, mul_pow]
        exact le_trans h1 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _))
      nlinarith [norm_nonneg (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k),
        mul_nonneg hBV_nn (norm_nonneg (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2))]
    have hB1_m : MemLp (fun tx : ℝ × Space3 =>
        φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i) 2 μδ := by
      refine (((hgradL_sub k).mono_measure hsubδ).norm.const_mul C_φ).mono'
        (hφ_sm.continuous.aestronglyMeasurable.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable ((hgradL_sub k).mono_measure hsubδ).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun tx => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |(gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i| ≤
          ‖gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i
      exact mul_le_mul (hφ_bd tx.1 tx.2) h1 (abs_nonneg _) hCφ_nn
    have hB2_m : MemLp (fun tx : ℝ × Space3 =>
        (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
          partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) 2 μδ := by
      refine ((huL_L2.mono_measure hsubδ).norm.const_mul C_φ).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (huL_L2.mono_measure hsubδ).aestronglyMeasurable).mul
          (hc_pd k).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm C_φ]
      have h1 : |(w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i| ≤
          ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i
      exact mul_le_mul h1 (hpd_bd tx.1 tx.2 k) (abs_nonneg _) (norm_nonneg _)
    have hB_m := hB1_m.add hB2_m
    have hiAB := hA_m.integrable_mul hB_m
    refine ⟨hiAB, ?_⟩
    have hin : ∫ tx, outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k *
          (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i +
            (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
              partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ∂μδ =
        inner ℝ (hA_m.toLp _) (hB_m.toLp _) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hA_m.coeFn_toLp, hB_m.coeFn_toLp] with tx h1 h2; rw [h1, h2]; exact mul_comm _ _
    rw [hin]
    have hAn : ‖hA_m.toLp _‖ ≤ BV_δ * Real.sqrt G_w * h := by
      have hsq : ‖hA_m.toLp _‖ ^ 2 ≤ (BV_δ * Real.sqrt G_w * h) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ tx, inner ℝ ((hA_m.toLp _) tx) ((hA_m.toLp _) tx) ∂μδ =
            ∫ tx, (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k) ^ 2 ∂μδ := by
          refine integral_congr_ae ?_; filter_upwards [hA_m.coeFn_toLp] with tx htx; rw [htx]; simp [sq]
        rw [heq]
        have hdom : Integrable (fun tx : ℝ × Space3 => BV_δ ^ 2 * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ^ 2) μδ :=
          ((memLp_two_iff_integrable_sq_norm hew_L2_δ.aestronglyMeasurable).mp hew_L2_δ).const_mul _
        have hle1 : ∫ tx, (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k) ^ 2 ∂μδ ≤
            ∫ tx, BV_δ ^ 2 * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ^ 2 ∂μδ := by
          refine integral_mono_ae ((memLp_two_iff_integrable_sq hA_m.aestronglyMeasurable).mp hA_m) hdom ?_
          dsimp only [μδ]; rw [Measure.restrict_prod_eq_prod_univ]
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
          exact le_trans (outerProd_sq_le _ _ i k)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hV_unif_δ tx.1 (Set.Ioo_subset_Icc_self htx.1) tx.2) 2) (sq_nonneg _))
        rw [integral_const_mul] at hle1
        have hmon : ∫ tx, ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ^ 2 ∂μδ ≤ h ^ 2 * G_w :=
          le_trans (integral_mono_measure hsubδ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            ((memLp_two_iff_integrable_sq_norm hew_L2.aestronglyMeasurable).mp hew_L2)) hew_L2_bd
        have h2 := le_trans hle1 (mul_le_mul_of_nonneg_left hmon (sq_nonneg BV_δ))
        have h3 : (BV_δ * Real.sqrt G_w * h) ^ 2 = BV_δ ^ 2 * (h ^ 2 * G_w) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hGw_nn]; ring
        linarith
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    have hB1n : ‖hB1_m.toLp _‖ ≤ C_φ * Real.sqrt (2 * G_w + 2 * G_V) := by
      have hsq : ‖hB1_m.toLp _‖ ^ 2 ≤ (C_φ * Real.sqrt (2 * G_w + 2 * G_V)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ tx, inner ℝ ((hB1_m.toLp _) tx) ((hB1_m.toLp _) tx) ∂μδ =
            ∫ tx, (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i) ^ 2 ∂μδ := by
          refine integral_congr_ae ?_; filter_upwards [hB1_m.coeFn_toLp] with tx htx
          rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [heq]
        have hhi : Integrable (fun tx : ℝ × Space3 => gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2) μL :=
          integrable_finsetSum _ fun r _ => (memLp_two_iff_integrable_sq_norm (hgradL_sub r).aestronglyMeasurable).mp (hgradL_sub r)
        have hle1 : ∫ tx, (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i) ^ 2 ∂μδ ≤
            C_φ ^ 2 * ∫ tx, gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2 ∂μδ := by
          rw [← integral_const_mul]
          refine integral_mono ((memLp_two_iff_integrable_sq hB1_m.aestronglyMeasurable).mp hB1_m)
            ((hhi.mono_measure hsubδ).const_mul _) fun tx => ?_
          rw [mul_pow]
          have h1 : (φ tx) ^ 2 ≤ C_φ ^ 2 := by rw [← sq_abs (φ tx)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd tx.1 tx.2) 2
          have h2 : ((gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i) ^ 2 ≤
              gradNormSq (fun t x r => gradW t x r + multiGradV c θ cfg b t x r) tx.1 tx.2 := by
            have ha : ((gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i) ^ 2 ≤
                ‖gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k‖ ^ 2 := by
              rw [← sq_abs ((gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i)]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i) 2
            exact le_trans ha (Finset.single_le_sum (f := fun r => ‖gradW tx.1 tx.2 r + multiGradV c θ cfg b tx.1 tx.2 r‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
          exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        have hmon : ∫ tx, gradNormSq (fun t x k => gradW t x k + multiGradV c θ cfg b t x k) tx.1 tx.2 ∂μδ ≤ 2 * G_w + 2 * G_V :=
          le_trans (integral_mono_measure hsubδ (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hhi) hgradL_bd
        have h2 := le_trans hle1 (mul_le_mul_of_nonneg_left hmon (sq_nonneg C_φ))
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        exact h2
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hCφ_nn (Real.sqrt_nonneg _))] at h2
    have hB2n : ‖hB2_m.toLp _‖ ≤ C_φ * Real.sqrt (2 * E_w + 2 * E_V) := by
      have hsq : ‖hB2_m.toLp _‖ ^ 2 ≤ (C_φ * Real.sqrt (2 * E_w + 2 * E_V)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ tx, inner ℝ ((hB2_m.toLp _) tx) ((hB2_m.toLp _) tx) ∂μδ =
            ∫ tx, ((w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
              partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ^ 2 ∂μδ := by
          refine integral_congr_ae ?_; filter_upwards [hB2_m.coeFn_toLp] with tx htx
          rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [heq]
        have hle1 : ∫ tx, ((w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
              partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ^ 2 ∂μδ ≤
            C_φ ^ 2 * ∫ tx, ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 ∂μδ := by
          rw [← integral_const_mul]
          refine integral_mono ((memLp_two_iff_integrable_sq hB2_m.aestronglyMeasurable).mp hB2_m)
            ((huL_sq_int.mono_measure hsubδ).const_mul _) fun tx => ?_
          rw [mul_pow, mul_comm (C_φ ^ 2)]
          have h1 : ((w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i) ^ 2 ≤
              ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 := by
            rw [← sq_abs ((w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i) 2
          have h2 : (partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ^ 2 ≤ C_φ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpd_bd tx.1 tx.2 k) 2
          exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        have hmon : ∫ tx, ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 ∂μδ ≤ 2 * E_w + 2 * E_V :=
          le_trans (integral_mono_measure hsubδ (Filter.Eventually.of_forall fun _ => sq_nonneg _) huL_sq_int) huL_L2_bd
        have h2 := le_trans hle1 (mul_le_mul_of_nonneg_left hmon (sq_nonneg C_φ))
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        exact h2
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hCφ_nn (Real.sqrt_nonneg _))] at h2
    have hBn : ‖hB_m.toLp _‖ ≤ C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) := by
      have hteq : hB_m.toLp _ = hB1_m.toLp _ + hB2_m.toLp _ := MemLp.toLp_add hB1_m hB2_m
      rw [hteq]; have htri := norm_add_le (hB1_m.toLp _) (hB2_m.toLp _); linarith
    calc |inner ℝ (hA_m.toLp _) (hB_m.toLp _)|
        ≤ ‖hA_m.toLp _‖ * ‖hB_m.toLp _‖ := abs_real_inner_le_norm _ _
      _ ≤ (BV_δ * Real.sqrt G_w * h) * (C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V))) :=
          mul_le_mul hAn hBn (norm_nonneg _) (by positivity)
      _ = BV_δ * C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) * Real.sqrt G_w * h := by ring
  have hsum_int : Integrable (fun tx : ℝ × Space3 =>
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k *
          (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i +
            (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
              partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) μδ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hcomp i k).1
  have heq2 : ∫ t in Set.Ioo δ T0, ∫ x : Space3,
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
          (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
            ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x) =
      ∫ tx : ℝ × Space3,
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k *
            (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i +
              (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
                partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ∂μδ := by
    rw [integral_prod _ hsum_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
    have htL : t ∈ Set.Icc ε T0 := ⟨le_trans hεδ.le ht.1.le, ht.2.le⟩
    filter_upwards [hw_rep_ae t htL, huL_ae t htL] with x h1 h2; simp_rw [h2, h1]
  rw [heq2]
  have habs : |∫ tx : ℝ × Space3,
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k *
          (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i +
            (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
              partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) ∂μδ| ≤
      9 * BV_δ * C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) * Real.sqrt G_w * h := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hcomp i k).1]
    calc |∑ i : Fin 3, ∫ tx, ∑ k : Fin 3, _ ∂μδ|
        ≤ ∑ i : Fin 3, |∫ tx, ∑ k : Fin 3, _ ∂μδ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, ∑ _k : Fin 3,
            (BV_δ * C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) * Real.sqrt G_w * h) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => (hcomp i k).1]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => (hcomp i k).2)
      _ = 9 * BV_δ * C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) * Real.sqrt G_w * h := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact le_trans (neg_le_abs _) habs

/-- Term 3 `L² ∩ L^{10/3}` interpolation bound on `(T0, T)` for the pure mollified continuation
commutator RHS. -/
private lemma switched_lei_error_term3
    (ker : MollifierKernel)
    {T0 T C_φ E_u UR10 h : ℝ} (hT0T : T0 < T) (hh : 0 < h)
    (hCφ_nn : 0 ≤ C_φ) (hEu_nn : 0 ≤ E_u) (hUR10_nn : 0 ≤ UR10)
    (φ : ℝ × Space3 → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hgr_bd : ∀ t x, ‖gradScalar (fun y => φ (t, y)) x‖ ≤ C_φ)
    (uR : ℝ → EnergySpace) (gradR : ℝ → Space3 → Fin 3 → Space3)
    (huR_cont : ContinuousOn uR (Set.Ici T0))
    (hgradR_mem : ∀ T' : ℝ, T0 < T' → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradR tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (hgradR_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioi T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η x)))
    (huR_en : ∀ t : ℝ, T0 ≤ t →
      ‖uR t‖ ^ 2 + 2 * ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x ≤ E_u)
    (uR_rep : ℝ → Space3 → Space3)
    (huR_rep_ae : ∀ t ∈ Set.Icc T0 T, uR_rep t =ᵐ[volume] (uR t).1)
    (huR_L10 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)))
    (huR_L10_bd : ∫ t in Set.Ioo T0 T, ∫ x : Space3, ‖uR_rep t x‖ ^ ((10 : ℝ) / 3) ≤ UR10) :
    ∫ t in Set.Ioo T0 T, ∫ x : Space3,
      (1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 *
        inner ℝ (mollify ker h (uR t).1 x - (uR t).1 x) (gradScalar (fun y => φ (t, y)) x) ≤
      (1 / 2 : ℝ) * C_φ * ((T - T0) * E_u) ^ ((1 : ℝ) / 6) * UR10 ^ ((1 : ℝ) / 2) *
        (E_u / 2) ^ ((1 : ℝ) / 12) * ((2 : ℝ) ^ ((10 : ℝ) / 3) * UR10) ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 6) := by
  let μR : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)
  rcases scalar_test_bounds hφ_sm hφ_supp with ⟨_, _, _, _, _, _, _, hc_gr, _⟩
  have huR_Icc : ContinuousOn uR (Set.Icc T0 T) := huR_cont.mono fun t ht => ht.1
  have huR_G : ∫ t in Set.Ioo T0 T, ∫ x : Space3, gradNormSq gradR t x ≤ E_u / 2 := by
    have h1 := huR_en T hT0T.le; nlinarith [sq_nonneg ‖uR T‖]
  have hgradR_weak_T : ∀ᵐ t ∂(volume.restrict (Set.Ioo T0 T)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η x)) :=
    ae_mono (Measure.restrict_mono (fun _ h => h.1 : Set.Ioo T0 T ⊆ Set.Ioi T0) le_rfl) hgradR_weak
  have hcomm_R := mollify_spacetime_L103_and_commutator ker hT0T hh hUR10_nn (by linarith) uR uR_rep gradR
    huR_Icc huR_rep_ae huR_L10 huR_L10_bd (hgradR_mem T hT0T) hgradR_weak_T huR_G
  have h10_ne0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h10_neT : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h10_toReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have huR_sq_int : Integrable (fun tx : ℝ × Space3 => ‖uR_rep tx.1 tx.2‖ ^ 2) μR := by
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖uR_rep tx.1 tx.2‖ ^ 2) μR :=
      huR_L10.aestronglyMeasurable.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (uR t).1).aestronglyMeasurable).mp
                 (Lp.memLp (uR t).1)).congr (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := E_u) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖uR_rep t x‖ ^ 2‖) = fun x => ‖uR_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖uR_rep t x‖ ^ 2 = ‖(uR t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (uR t).1]
      exact integral_congr_ae (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]
    have h1 := huR_en t ht.1.le
    have h2 : 0 ≤ ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    change ‖uR t‖ ^ 2 ≤ E_u; linarith
  have huR_L2 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) 2 μR :=
    (memLp_two_iff_integrable_sq_norm huR_L10.aestronglyMeasurable).mpr huR_sq_int
  have huR_L2_bd : ∫ tx : ℝ × Space3, ‖uR_rep tx.1 tx.2‖ ^ 2 ∂μR ≤ (T - T0) * E_u := by
    rw [integral_prod _ huR_sq_int]
    calc ∫ t in Set.Ioo T0 T, ∫ x : Space3, ‖uR_rep t x‖ ^ 2
        ≤ ∫ _t in Set.Ioo T0 T, E_u :=
          setIntegral_mono_on huR_sq_int.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun t ht => by
              have heq : ∫ x : Space3, ‖uR_rep t x‖ ^ 2 = ‖(uR t).1‖ ^ 2 := by
                rw [← l2_norm_sq_eq (uR t).1]
                exact integral_congr_ae (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
              rw [heq]
              have h1 := huR_en t ht.1.le
              have h2 : 0 ≤ ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x :=
                setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
              change ‖uR t‖ ^ 2 ≤ E_u; linarith
      _ = (T - T0) * E_u := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hT0T.le), smul_eq_mul]
  have hI3_interp := integral_sq_mul_le_L2_L103 huR_L2 huR_L10 hcomm_R.2.2.1 hcomm_R.2.2.2.2.1
  have hT3_int : Integrable (fun tx : ℝ × Space3 =>
      (1 / 2 : ℝ) * ‖uR_rep tx.1 tx.2‖ ^ 2 *
        inner ℝ (mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μR := by
    refine (hI3_interp.1.const_mul ((1 / 2 : ℝ) * C_φ)).mono'
      (((huR_L2.aestronglyMeasurable.norm.pow 2).const_mul _).mul
        (hcomm_R.2.2.1.aestronglyMeasurable.inner hc_gr.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun tx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
    have hi : |inner ℝ (mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)| ≤
        ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ * C_φ :=
      le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hgr_bd tx.1 tx.2) (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖uR_rep tx.1 tx.2‖))
    have heq_r : (1 / 2 : ℝ) * ‖uR_rep tx.1 tx.2‖ ^ 2 * (‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ * C_φ) =
        (1 / 2 : ℝ) * C_φ * (‖uR_rep tx.1 tx.2‖ ^ 2 * ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖) := by ring
    exact le_trans hmul heq_r.le
  have heq : ∫ t in Set.Ioo T0 T, ∫ x : Space3,
      (1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 *
        inner ℝ (mollify ker h (uR t).1 x - (uR t).1 x) (gradScalar (fun y => φ (t, y)) x) =
      ∫ tx : ℝ × Space3,
        (1 / 2 : ℝ) * ‖uR_rep tx.1 tx.2‖ ^ 2 *
          inner ℝ (mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ∂μR := by
    rw [integral_prod _ hT3_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
    filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]
  rw [heq]
  have h1 := integral_mono hT3_int (hI3_interp.1.const_mul ((1 / 2 : ℝ) * C_φ)) fun tx => by
    have hi : inner ℝ (mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ≤
        ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ * C_φ :=
      le_trans (le_abs_self _) (le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_left (hgr_bd tx.1 tx.2) (norm_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖uR_rep tx.1 tx.2‖))
    have heq_r : (1 / 2 : ℝ) * ‖uR_rep tx.1 tx.2‖ ^ 2 * (‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ * C_φ) =
        (1 / 2 : ℝ) * C_φ * (‖uR_rep tx.1 tx.2‖ ^ 2 * ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖) := by ring
    exact le_trans hmul heq_r.le
  rw [integral_const_mul] at h1
  have huR10_prod : ∫ tx : ℝ × Space3, ‖uR_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μR ≤ UR10 := by
    have hi := (integrable_norm_rpow_iff huR_L10.aestronglyMeasurable h10_ne0 h10_neT).mpr huR_L10
    rw [h10_toReal] at hi; rw [integral_prod _ hi]; exact huR_L10_bd
  have hp1 := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) huR_L2_bd (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hp2 := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) huR10_prod (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hp3 := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hcomm_R.2.2.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 12)
  have hp4 := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hcomm_R.2.2.2.2.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hhpow : (h ^ 2 * (E_u / 2)) ^ ((1 : ℝ) / 12) = (E_u / 2) ^ ((1 : ℝ) / 12) * h ^ ((1 : ℝ) / 6) := by
    rw [Real.mul_rpow (sq_nonneg h) (by linarith), ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
    norm_num; ring
  rw [hhpow] at hp3
  have hprod_le :
      (∫ tx, ‖uR_rep tx.1 tx.2‖ ^ 2 ∂μR) ^ ((1 : ℝ) / 6) *
      (∫ tx, ‖uR_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μR) ^ ((1 : ℝ) / 2) *
      (∫ tx, ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ ^ 2 ∂μR) ^ ((1 : ℝ) / 12) *
      (∫ tx, ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μR) ^ ((1 : ℝ) / 4) ≤
      ((T - T0) * E_u) ^ ((1 : ℝ) / 6) * UR10 ^ ((1 : ℝ) / 2) *
      ((E_u / 2) ^ ((1 : ℝ) / 12) * h ^ ((1 : ℝ) / 6)) * ((2 : ℝ) ^ ((10 : ℝ) / 3) * UR10) ^ ((1 : ℝ) / 4) :=
    mul_le_mul (mul_le_mul (mul_le_mul hp1 hp2 (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)
      (Real.rpow_nonneg (mul_nonneg (by linarith) hEu_nn) _)) hp3 (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg (by linarith) hEu_nn) _) (Real.rpow_nonneg hUR10_nn _))) hp4
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) (by positivity)
  have hmul_le := mul_le_mul_of_nonneg_left (le_trans hI3_interp.2 hprod_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hCφ_nn)
  linarith

/-- Uniform-in-`(ε, h)` bound `≤ C_1 * h^{1/6} + C_2 * h` on the commutator RHS of
`glued_local_energy_identity_single` for `tsupport φ ⊆ (δ, T) × ℝ³` and `0 < ε < δ < T0 < T`. -/
private lemma switched_local_energy_error_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {E_V G_V : ℝ} (hEV_nn : 0 ≤ E_V) (hGV_nn : 0 ≤ G_V)
    (hV_bd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖V_H t‖ ^ 2 ≤ E_V)
    (hgradV_bd : ∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x ≤ G_V)
    {δ T0 T C_φ BV_δ E_w G_w W10 UL10 E_u UR10 : ℝ}
    (hδ : 0 < δ) (hδT0 : δ < T0) (hT01 : T0 < 1) (hT0T : T0 < T)
    (hCφ_nn : 0 ≤ C_φ) (hBV_nn : 0 ≤ BV_δ)
    (hEw_nn : 0 ≤ E_w) (hGw_nn : 0 ≤ G_w) (hW10_nn : 0 ≤ W10) (hUL10_nn : 0 ≤ UL10)
    (hEu_nn : 0 ≤ E_u) (hUR10_nn : 0 ≤ UR10)
    (hV_unif_δ : ∀ t ∈ Set.Icc δ T0, ∀ x : Space3, ‖multiApproxProfile c θ cfg b t x‖ ≤ BV_δ)
    (φ : ℝ × Space3 → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Set.Ioo δ T ×ˢ (Set.univ : Set Space3))
    (hφ_bd : ∀ t x, |φ (t, x)| ≤ C_φ)
    (hgr_bd : ∀ t x, ‖gradScalar (fun y => φ (t, y)) x‖ ≤ C_φ)
    (hpd_bd : ∀ t x k, |partialDerivScalar k (fun y => φ (t, y)) x| ≤ C_φ)
    {ε h : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hh : 0 < h)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (hw_E : ∀ t ∈ Set.Icc ε T0, ‖w t‖ ^ 2 ≤ E_w)
    (hw_G : ∫ t in Set.Ioo ε T0, ∫ x : Space3, gradNormSq gradW t x ≤ G_w)
    (w_rep : ℝ → Space3 → Space3)
    (hw_rep_ae : ∀ t ∈ Set.Icc ε T0, w_rep t =ᵐ[volume] (w t).1)
    (hw_L10 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (hw_L10_bd : ∫ t in Set.Ioo ε T0, ∫ x : Space3, ‖w_rep t x‖ ^ ((10 : ℝ) / 3) ≤ W10)
    (huL_L10 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (huL_L10_bd : ∫ t in Set.Ioo ε T0, ∫ x : Space3, ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ ((10 : ℝ) / 3) ≤ UL10)
    (uR : ℝ → EnergySpace) (gradR : ℝ → Space3 → Fin 3 → Space3)
    (huR_cont : ContinuousOn uR (Set.Ici T0))
    (hgradR_mem : ∀ T' : ℝ, T0 < T' → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradR tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (hgradR_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioi T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η x)))
    (huR_en : ∀ t : ℝ, T0 ≤ t →
      ‖uR t‖ ^ 2 + 2 * ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x ≤ E_u)
    (uR_rep : ℝ → Space3 → Space3)
    (huR_rep_ae : ∀ t ∈ Set.Icc T0 T, uR_rep t =ᵐ[volume] (uR t).1)
    (huR_L10 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)))
    (huR_L10_bd : ∫ t in Set.Ioo T0 T, ∫ x : Space3, ‖uR_rep t x‖ ^ ((10 : ℝ) / 3) ≤ UR10) :
    (∫ t in Set.Ioo ε T0, ∫ x : Space3,
      ((1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
              (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
                ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x))) +
    (∫ t in Set.Ioo T0 T, ∫ x : Space3,
      (1 / 2 : ℝ) * ‖(uR t).1 x‖ ^ 2 *
        inner ℝ (mollify ker h (uR t).1 x - (uR t).1 x) (gradScalar (fun y => φ (t, y)) x)) ≤
    ((1 / 2 : ℝ) * C_φ * (2 * E_w + 2 * E_V) ^ ((1 : ℝ) / 6) * UL10 ^ ((1 : ℝ) / 2) *
        G_w ^ ((1 : ℝ) / 12) * ((2 : ℝ) ^ ((10 : ℝ) / 3) * W10) ^ ((1 : ℝ) / 4) +
      (1 / 2 : ℝ) * C_φ * ((T - T0) * E_u) ^ ((1 : ℝ) / 6) * UR10 ^ ((1 : ℝ) / 2) *
        (E_u / 2) ^ ((1 : ℝ) / 12) * ((2 : ℝ) ^ ((10 : ℝ) / 3) * UR10) ^ ((1 : ℝ) / 4)) * h ^ ((1 : ℝ) / 6) +
    (9 * BV_δ * C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) * Real.sqrt G_w) * h := by
  have hεT0 : ε < T0 := lt_trans hεδ hδT0
  let μL : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
  have hsubM : μL ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
  rcases scalar_test_bounds hφ_sm hφ_supp with ⟨_, _, _, _, _, _, _, hc_gr, hc_pd⟩
  rcases multiGradV_L2_and_weakGrad c θ cfg b V_H hV_ae with ⟨hgradV_mem, _, _⟩
  have hw_Icc : ContinuousOn w (Set.Icc ε T0) := hreg.continuous_H.mono (Set.Icc_subset_Icc_right hT01.le)
  have hgradW_sub : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2 μL :=
    fun i => (hreg.grad_memLp2 i).mono_measure hsubM
  have hgradW_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradW t x i) (η x) = -(∫ x : Space3, inner ℝ ((w t).1 x) (partialDerivVec i η x)) :=
    ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) hreg.weak_grad
  have hcomm_w := mollify_spacetime_L103_and_commutator ker hεT0 hh hW10_nn hGw_nn w w_rep gradW
    hw_Icc hw_rep_ae hw_L10 hw_L10_bd hgradW_sub hgradW_weak hw_G
  -- `uL_rep ∈ L²(μL)` with `∫ ‖uL_rep‖² ≤ 2 E_w + 2 E_V`
  have huL_ae : ∀ t ∈ Set.Icc ε T0, (fun x => w_rep t x + multiApproxProfile c θ cfg b t x) =ᵐ[volume] (w t + V_H t).1 := by
    intro t ht
    filter_upwards [hw_rep_ae t ht, hV_ae t (lt_of_lt_of_le hε ht.1), Lp.coeFn_add (w t).1 (V_H t).1] with x h1 h2 h3
    change w_rep t x + multiApproxProfile c θ cfg b t x = ((w t).1 + (V_H t).1) x; rw [h3, Pi.add_apply, h1, h2]
  have huL_sq_int : Integrable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2) μL := by
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2) μL :=
      huL_L10.aestronglyMeasurable.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w t + V_H t).1).aestronglyMeasurable).mp
                 (Lp.memLp (w t + V_H t).1)).congr (by filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := 2 * E_w + 2 * E_V) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2‖) =
        fun x => ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2 = ‖(w t + V_H t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (w t + V_H t).1]
      exact integral_congr_ae (by filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (w t) (V_H t)) 2
    have h1 := hw_E t (Set.Ioo_subset_Icc_self ht)
    have h2 := hV_bd t ⟨lt_trans hε ht.1, lt_trans ht.2 hT01⟩
    change ‖w t + V_H t‖ ^ 2 ≤ 2 * E_w + 2 * E_V
    nlinarith [sq_nonneg (‖w t‖ - ‖V_H t‖)]
  have huL_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) 2 μL :=
    (memLp_two_iff_integrable_sq_norm huL_L10.aestronglyMeasurable).mpr huL_sq_int
  have huL_L2_bd : ∫ tx : ℝ × Space3, ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 ∂μL ≤ 2 * E_w + 2 * E_V := by
    rw [integral_prod _ huL_sq_int]
    calc ∫ t in Set.Ioo ε T0, ∫ x : Space3, ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2
        ≤ ∫ _t in Set.Ioo ε T0, (2 * E_w + 2 * E_V) :=
          setIntegral_mono_on huL_sq_int.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun t ht => by
              have heq : ∫ x : Space3, ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2 = ‖(w t + V_H t).1‖ ^ 2 := by
                rw [← l2_norm_sq_eq (w t + V_H t).1]
                exact integral_congr_ae (by filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
              rw [heq]
              have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (w t) (V_H t)) 2
              have h1 := hw_E t (Set.Ioo_subset_Icc_self ht)
              have h2 := hV_bd t ⟨lt_trans hε ht.1, lt_trans ht.2 hT01⟩
              change ‖w t + V_H t‖ ^ 2 ≤ 2 * E_w + 2 * E_V
              nlinarith [sq_nonneg (‖w t‖ - ‖V_H t‖)]
      _ = (T0 - ε) * (2 * E_w + 2 * E_V) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hεT0.le), smul_eq_mul]
      _ ≤ 1 * (2 * E_w + 2 * E_V) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = 2 * E_w + 2 * E_V := one_mul _
  -- Term 1 bound via `integral_sq_mul_le_L2_L103` on `μL`!
  have h10_ne0 : ((10 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have h10_neT : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  have h10_toReal : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have hI1_interp := integral_sq_mul_le_L2_L103 huL_L2 huL_L10 hcomm_w.2.2.1 hcomm_w.2.2.2.2.1
  have hT1_int : Integrable (fun tx : ℝ × Space3 =>
      (1 / 2 : ℝ) * ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 *
        inner ℝ (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)) μL := by
    refine (hI1_interp.1.const_mul ((1 / 2 : ℝ) * C_φ)).mono'
      (((huL_L2.aestronglyMeasurable.norm.pow 2).const_mul _).mul
        (hcomm_w.2.2.1.aestronglyMeasurable.inner hc_gr.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun tx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
    have hi : |inner ℝ (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)| ≤
        ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ * C_φ :=
      le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hgr_bd tx.1 tx.2) (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖))
    have heq_r : (1 / 2 : ℝ) * ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 *
        (‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ * C_φ) =
        (1 / 2 : ℝ) * C_φ * (‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 *
          ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖) := by ring
    exact le_trans hmul heq_r.le
  have hT1_le : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
      (1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
        inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x) ≤
      (1 / 2 : ℝ) * C_φ * (2 * E_w + 2 * E_V) ^ ((1 : ℝ) / 6) * UL10 ^ ((1 : ℝ) / 2) *
        G_w ^ ((1 : ℝ) / 12) * ((2 : ℝ) ^ ((10 : ℝ) / 3) * W10) ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 6) := by
    have heq : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x) =
        ∫ tx : ℝ × Space3,
          (1 / 2 : ℝ) * ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 *
            inner ℝ (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ∂μL := by
      rw [integral_prod _ hT1_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
      filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), huL_ae t (Set.Ioo_subset_Icc_self ht)] with x h1 h2
      rw [h2, h1]
    rw [heq]
    have h1 := integral_mono hT1_int (hI1_interp.1.const_mul ((1 / 2 : ℝ) * C_φ)) fun tx => by
      have hi : inner ℝ (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2) ≤
          ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ * C_φ :=
        le_trans (le_abs_self _) (le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_left (hgr_bd tx.1 tx.2) (norm_nonneg _)))
      have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖))
      have heq_r : (1 / 2 : ℝ) * ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 *
          (‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ * C_φ) =
          (1 / 2 : ℝ) * C_φ * (‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 *
            ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖) := by ring
      exact le_trans hmul heq_r.le
    rw [integral_const_mul] at h1
    have huL10_prod : ∫ tx : ℝ × Space3, ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μL ≤ UL10 := by
      have hi := (integrable_norm_rpow_iff huL_L10.aestronglyMeasurable h10_ne0 h10_neT).mpr huL_L10
      rw [h10_toReal] at hi; rw [integral_prod _ hi]; exact huL_L10_bd
    have hp1 := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) huL_L2_bd (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hp2 := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) huL10_prod (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hp3 := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hcomm_w.2.2.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 12)
    have hp4 := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hcomm_w.2.2.2.2.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hhpow : (h ^ 2 * G_w) ^ ((1 : ℝ) / 12) = G_w ^ ((1 : ℝ) / 12) * h ^ ((1 : ℝ) / 6) := by
      rw [Real.mul_rpow (sq_nonneg h) hGw_nn, ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
      norm_num; ring
    rw [hhpow] at hp3
    have hprod_le :
        (∫ tx, ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2 ∂μL) ^ ((1 : ℝ) / 6) *
        (∫ tx, ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μL) ^ ((1 : ℝ) / 2) *
        (∫ tx, ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ^ 2 ∂μL) ^ ((1 : ℝ) / 12) *
        (∫ tx, ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ^ ((10 : ℝ) / 3) ∂μL) ^ ((1 : ℝ) / 4) ≤
        (2 * E_w + 2 * E_V) ^ ((1 : ℝ) / 6) * UL10 ^ ((1 : ℝ) / 2) *
        (G_w ^ ((1 : ℝ) / 12) * h ^ ((1 : ℝ) / 6)) * ((2 : ℝ) ^ ((10 : ℝ) / 3) * W10) ^ ((1 : ℝ) / 4) :=
      mul_le_mul (mul_le_mul (mul_le_mul hp1 hp2 (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)
        (Real.rpow_nonneg (by linarith) _)) hp3 (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hUL10_nn _))) hp4
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) (by positivity)
    have hmul_le := mul_le_mul_of_nonneg_left (le_trans hI1_interp.2 hprod_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hCφ_nn)
    linarith
  -- Term 2 bound via `switched_lei_error_term2`!
  have hT2_le := switched_lei_error_term2 c θ ker cfg b V_H hV_ae hEV_nn hGV_nn hgradV_bd
    hδ hδT0 hT01 hCφ_nn hBV_nn hEw_nn hGw_nn hV_unif_δ φ hφ_sm hφ_supp hφ_tsupp hφ_bd hpd_bd
    hε hεδ hh w0 w gradW p_w hreg hw_G w_rep hw_rep_ae huL_ae huL_L2 huL_L2_bd hcomm_w.2.2.1 hcomm_w.2.2.2.1
  -- Term 3 bound via `switched_lei_error_term3`!
  have hT3_le := switched_lei_error_term3 ker hT0T hh hCφ_nn hEu_nn hUR10_nn φ hφ_sm hφ_supp hgr_bd
    uR gradR huR_cont hgradR_mem hgradR_weak huR_en uR_rep huR_rep_ae huR_L10 huR_L10_bd
  -- Split the left integral `(T1 - T2)` and combine all three bounds!
  have hL_split : ∫ t in Set.Ioo ε T0, ∫ x : Space3,
      ((1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
              (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
                ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) =
      (∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x)) -
      (∫ t in Set.Ioo ε T0, ∫ x : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
            (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
              ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) := by
    -- Both pieces are integrable on `μL` (`T1` via `hT1_int`, `T2` because it vanishes on `Ioo ε δ` and is integrable on `Ioo δ T0`!)
    have hT1_sl : IntegrableOn (fun t : ℝ => ∫ x : Space3,
        (1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x)) (Set.Ioo ε T0) :=
      hT1_int.integral_prod_left.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        refine integral_congr_ae ?_
        filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), huL_ae t (Set.Ioo_subset_Icc_self ht)] with x h1 h2
        rw [h2, h1])
    -- Build `IntegrableOn` for `T2` on `Ioo ε T0` by splitting at `δ` (`0` on `Ioo ε δ`, `hsum_int` on `Ioo δ T0`)!
    have hT2_int_ε : Integrable (fun tx : ℝ × Space3 =>
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k *
            (φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i +
              (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i *
                partialDerivScalar k (fun y => φ (tx.1, y)) tx.2)) μL := by
      have hgradL_sub : ∀ k : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) 2 μL :=
        fun k => (hgradW_sub k).add
          ((hgradV_mem k).mono_measure (Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hε.le hT01.le) le_rfl) le_rfl))
      have hε1 : ε < 1 := lt_trans hεT0 hT01
      rcases multiApproxFlux_memLp2 c θ cfg b V_H hV_ae hV_cont hε hε1 with ⟨_, BV_ε, _, hBVε_nn, _, hVε_unif, hV_m1, _, _⟩
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      have hA : MemLp (fun tx : ℝ × Space3 =>
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k) 2 μL := by
        refine (hcomm_w.2.2.1.norm.const_mul BV_ε).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hV_m1.mono_measure hsubM).aestronglyMeasurable).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hcomm_w.2.2.1.aestronglyMeasurable)) ?_
        rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        have h1 := outerProd_sq_le (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k
        have h2 := hVε_unif tx.1 ⟨htx.1.1.le, le_trans htx.1.2.le hT01.le⟩ tx.2
        have hsq : ‖outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k‖ ^ 2 ≤
            (BV_ε * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
          exact le_trans h1 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _))
        nlinarith [norm_nonneg (outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2) i k),
          mul_nonneg hBVε_nn (norm_nonneg (mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2))]
      have hB1 : MemLp (fun tx : ℝ × Space3 => φ tx * (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i) 2 μL := by
        refine ((hgradL_sub k).norm.const_mul C_φ).mono'
          (hφ_sm.continuous.aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (hgradL_sub k).aestronglyMeasurable))
          (Filter.Eventually.of_forall fun tx => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hφ_bd tx.1 tx.2)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradW tx.1 tx.2 k + multiGradV c θ cfg b tx.1 tx.2 k) i) (abs_nonneg _) hCφ_nn)
      have hB2 : MemLp (fun tx : ℝ × Space3 =>
          (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i * partialDerivScalar k (fun y => φ (tx.1, y)) tx.2) 2 μL := by
        refine (huL_L2.norm.const_mul C_φ).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable huL_L2.aestronglyMeasurable).mul
            (hc_pd k).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun tx => by
            rw [Real.norm_eq_abs, abs_mul, mul_comm C_φ]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) i)
              (hpd_bd tx.1 tx.2 k) (abs_nonneg _) (norm_nonneg _))
      exact hA.integrable_mul (hB1.add hB2)
    have hT2_sl : IntegrableOn (fun t : ℝ => ∫ x : Space3,
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
            (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
              ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) (Set.Ioo ε T0) :=
      hT2_int_ε.integral_prod_left.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        refine integral_congr_ae ?_
        filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), huL_ae t (Set.Ioo_subset_Icc_self ht)] with x h1 h2
        simp_rw [h2, h1])
    rw [← integral_sub hT1_sl hT2_sl]
    refine integral_congr_ae ?_
    filter_upwards [hT1_int.prod_right_ae, hT2_int_ε.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    have h1' : Integrable (fun x : Space3 =>
        (1 / 2 : ℝ) * ‖(w t + V_H t).1 x‖ ^ 2 *
          inner ℝ (mollify ker h (w t).1 x - (w t).1 x) (gradScalar (fun y => φ (t, y)) x)) volume :=
      h1.congr (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), huL_ae t (Set.Ioo_subset_Icc_self ht)] with x ha hb; rw [hb, ha])
    have h2' : Integrable (fun x : Space3 =>
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (multiApproxProfile c θ cfg b t x) (mollify ker h (w t).1 x - (w t).1 x) i k *
            (φ (t, x) * (gradW t x k + multiGradV c θ cfg b t x k) i +
              ((w t + V_H t).1 x i) * partialDerivScalar k (fun y => φ (t, y)) x)) volume :=
      h2.congr (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), huL_ae t (Set.Ioo_subset_Icc_self ht)] with x ha hb; simp_rw [hb, ha])
    exact integral_sub h1' h2'
  rw [hL_split]; linarith

/-- Two jointly measurable functions on `s × ℝ³` that agree a.e. on every slice `t ∈ s`
agree a.e. for the product measure `(volume.restrict s).prod volume`. -/
private lemma ae_prod_of_ae_slices {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ × Space3 → ℝ}
    (hf : AEStronglyMeasurable f ((volume.restrict s).prod (volume : Measure Space3)))
    (hg : AEStronglyMeasurable g ((volume.restrict s).prod (volume : Measure Space3)))
    (hsl : ∀ t ∈ s, (fun x : Space3 => f (t, x)) =ᵐ[volume] fun x => g (t, x)) :
    f =ᵐ[(volume.restrict s).prod (volume : Measure Space3)] g := by
  let μ := (volume.restrict s).prod (volume : Measure Space3)
  have hd : AEMeasurable (fun tx => ‖f tx - g tx‖ₑ) μ := (hf.sub hg).enorm
  have h0 : ∫⁻ tx, ‖f tx - g tx‖ₑ ∂μ = 0 := by
    rw [lintegral_prod _ hd]
    refine (lintegral_eq_zero_iff' hd.lintegral_prod_right').mpr ?_
    filter_upwards [ae_restrict_mem hs,
      Measure.ae_ae_of_ae_prod hf.ae_eq_mk, Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with t ht h1 h2
    have hsm : AEMeasurable (fun x : Space3 => ‖f (t, x) - g (t, x)‖ₑ) volume := by
      have hfm : AEStronglyMeasurable (fun x : Space3 => f (t, x)) volume :=
        (hf.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
          (h1.mono fun x hx => hx.symm)
      have hgm : AEStronglyMeasurable (fun x : Space3 => g (t, x)) volume :=
        (hg.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
          (h2.mono fun x hx => hx.symm)
      exact (hfm.sub hgm).enorm
    refine (lintegral_eq_zero_iff' hsm).mpr ?_
    filter_upwards [hsl t ht] with x hx; simp [hx]
  filter_upwards [(lintegral_eq_zero_iff' hd).mp h0] with tx htx
  exact sub_eq_zero.mp (enorm_eq_zero.mp htx)

/-- Distributional commutator error bound for a single switched solution `(u, p)` against a
smooth compactly supported vector test `η` with `tsupport η ⊆ (δ, T) × ℝ³`:
`|∫_{Ioi 0} ∫ x, (unmollified NS integrand)| ≤ C_dist * h`. -/
private lemma switched_distributional_error_bound
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {δ T0 T B_η E_w G_w E_u : ℝ} (_hδ : 0 < δ) (hδT0 : δ < T0) (hT01 : T0 < 1) (hT0T : T0 < T)
    (hBη_nn : 0 ≤ B_η) (hEw_nn : 0 ≤ E_w) (hGw_nn : 0 ≤ G_w) (hEu_nn : 0 ≤ E_u)
    (η : ℝ × Space3 → Space3) (hη_sm : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_tsupp : tsupport η ⊆ Set.Ioo δ T ×ˢ (Set.univ : Set Space3))
    (hη_pd_bd : ∀ i k : Fin 3, ∀ t x, |partialDerivScalar k (fun y => η (t, y) i) x| ≤ B_η)
    {ε h : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hh : 0 < h)
    (w0 : EnergySpace) (w : ℝ → EnergySpace) (gradW : ℝ → Space3 → Fin 3 → Space3) (p_w : ℝ → Space3 → ℝ)
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      w0 ε h w gradW p_w)
    (hw_E : ∀ t ∈ Set.Icc ε T0, ‖w t‖ ^ 2 ≤ E_w)
    (hw_G : ∫ t in Set.Ioo ε T0, ∫ x : Space3, gradNormSq gradW t x ≤ G_w)
    (p_V : ℝ → Space3 → ℝ) (uR : ℝ → EnergySpace) (gradR : ℝ → Space3 → Fin 3 → Space3) (pR : ℝ → Space3 → ℝ)
    (huR_cont : ContinuousOn uR (Set.Ici T0))
    (hgradR_mem : ∀ T' : ℝ, T0 < T' → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradR tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (hgradR_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioi T0)),
      ∀ i : Fin 3, ∀ η0 : Space3 → Space3, IsSmoothCompactVec η0 →
        ∫ x : Space3, inner ℝ (gradR t x i) (η0 x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η0 x)))
    (huR_en : ∀ t : ℝ, T0 ≤ t →
      ‖uR t‖ ^ 2 + 2 * ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x ≤ E_u)
    (w_rep : ℝ → Space3 → Space3)
    (hw_rep_ae : ∀ t ∈ Set.Icc ε T0, w_rep t =ᵐ[volume] (w t).1)
    (hw_L10 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (huL_L10 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (uR_rep : ℝ → Space3 → Space3)
    (huR_rep_ae : ∀ t ∈ Set.Icc T0 T, uR_rep t =ᵐ[volume] (uR t).1)
    (huR_L10 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) ((10 : ℝ≥0∞) / 3)
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)))
    (F_rep : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (hF_rep_ae : ∀ t : ℝ, ε < t → ∀ i k : Fin 3,
      (fun x : Space3 => F_rep t x i k) =ᵐ[volume] fun x =>
        if t ≤ T0 then
          outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k +
          outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k +
          outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k +
          outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k
        else outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k)
    (hF_left_m : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (hF_right_m : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)))
    (hp_left_m : MemLp (fun tx : ℝ × Space3 => p_w tx.1 tx.2 + p_V tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)))
    (hp_right_m : MemLp (fun tx : ℝ × Space3 => pR tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)))
    (hglued :
      let u : ℝ → EnergySpace := fun t => if t ≤ T0 then w t + V_H t else uR t
      let p : ℝ → Space3 → ℝ := fun t => if t ≤ T0 then fun x => p_w t x + p_V t x else pR t
      ∫ t in Set.Ioi ε, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0) :
    let u : ℝ → EnergySpace := fun t => if t ≤ T0 then w t + V_H t else uR t
    let p : ℝ → Space3 → ℝ := fun t => if t ≤ T0 then fun x => p_w t x + p_V t x else pR t
    |∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x)| ≤
      9 * B_η * (Real.sqrt (E_w * G_w) + Real.sqrt ((T - T0) * E_u * (E_u / 2))) * h := by
  dsimp only
  let u : ℝ → EnergySpace := fun t => if t ≤ T0 then w t + V_H t else uR t
  let p : ℝ → Space3 → ℝ := fun t => if t ≤ T0 then fun x => p_w t x + p_V t x else pR t
  have hεT0 : ε < T0 := lt_trans hεδ hδT0
  have hεT : ε < T := lt_trans hεT0 hT0T
  let μL : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo ε T0)).prod (volume : Measure Space3)
  let μR : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo T0 T)).prod (volume : Measure Space3)
  have hsubM : μL ≤ (volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3) :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
  have hvanish : ∀ (t : ℝ), t ∉ Set.Ioo ε T → ∀ x : Space3,
      timeDerivVec η t x = 0 ∧ laplacianVec (fun y => η (t, y)) x = 0 ∧
      (∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0) ∧
      divVec (fun y => η (t, y)) x = 0 := fun t ht x => by
    have hnot : (t, x) ∉ tsupport η := fun hm => ht ⟨lt_trans hεδ (hη_tsupp hm).1.1, (hη_tsupp hm).1.2⟩
    have hloc : η =ᶠ[𝓝 (t, x)] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with r hr
      exact image_eq_zero_of_notMem_tsupport hr
    have ht0 : timeDerivVec η t x = 0 := by
      unfold timeDerivVec
      have hl : (fun s : ℝ => η (s, x)) =ᶠ[𝓝 t] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
      rw [hl.deriv_eq]; simp
    have hsp : (fun y : Space3 => η (t, y)) =ᶠ[𝓝 x] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
    have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => η (t, y) i) x = 0 := fun i k => by
      have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
        simpa using congrArg (fun v : Space3 => v i) hy
      simp [partialDerivScalar, hc.fderiv_eq]
    have hlap0 : laplacianVec (fun y => η (t, y)) x = 0 := by
      ext i; change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (t, y) i) z) x = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η (t, y) i) z) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hsp.eventually_nhds] with z hz
        have hc : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
          simpa using congrArg (fun v : Space3 => v i) hy
        simp [partialDerivScalar, hc.fderiv_eq]
      rw [partialDerivScalar, hz1.fderiv_eq]; simp
    exact ⟨ht0, hlap0, hpd0, Finset.sum_eq_zero fun i _ => hpd0 i i⟩
  have hred_un : ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) =
      ∫ t in Set.Ioo ε T, ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun t ht => lt_trans hε ht.1) (Filter.Eventually.of_forall fun t ht => by
        have hz : ∀ x, (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
          rcases hvanish t ht.2 x with ⟨a1, a2, a3, a4⟩; simp [a1, a2, a3, a4]
        simp_rw [hz, integral_zero])
  have hred_gl : ∫ t in Set.Ioo ε T, ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) = 0 := by
    rw [← hglued]
    exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Set.Ioo_subset_Ioi_self (Filter.Eventually.of_forall fun t ht => by
        have hz : ∀ x, (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) = 0 := fun x => by
          rcases hvanish t ht.2 x with ⟨a1, a2, a3, a4⟩; simp [a1, a2, a3, a4]
        simp_rw [hz, integral_zero])).symm
  have hw_Icc : ContinuousOn w (Set.Icc ε T0) := hreg.continuous_H.mono (Set.Icc_subset_Icc_right hT01.le)
  have huR_Icc : ContinuousOn uR (Set.Icc T0 T) := huR_cont.mono fun t ht => ht.1
  have huL_ae : ∀ t ∈ Set.Icc ε T0, (fun x => w_rep t x + multiApproxProfile c θ cfg b t x) =ᵐ[volume] (w t + V_H t).1 := by
    intro t ht
    filter_upwards [hw_rep_ae t ht, hV_ae t (lt_of_lt_of_le hε ht.1), Lp.coeFn_add (w t).1 (V_H t).1] with x h1 h2 h3
    change w_rep t x + multiApproxProfile c θ cfg b t x = ((w t).1 + (V_H t).1) x; rw [h3, Pi.add_apply, h1, h2]
  have hw_sq_int : Integrable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μL := by
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2‖ ^ 2) μL :=
      hw_L10.aestronglyMeasurable.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w t).1).aestronglyMeasurable).mp
                 (Lp.memLp (w t).1)).congr (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := E_w) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖w_rep t x‖ ^ 2‖) = fun x => ‖w_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖w_rep t x‖ ^ 2 = ‖(w t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (w t).1]
      exact integral_congr_ae (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]; exact hw_E t (Set.Ioo_subset_Icc_self ht)
  have hw_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2) 2 μL :=
    (memLp_two_iff_integrable_sq_norm hw_L10.aestronglyMeasurable).mpr hw_sq_int
  have hw_L2_bd : ∫ tx : ℝ × Space3, ‖w_rep tx.1 tx.2‖ ^ 2 ∂μL ≤ E_w := by
    rw [integral_prod _ hw_sq_int]
    calc ∫ t in Set.Ioo ε T0, ∫ x : Space3, ‖w_rep t x‖ ^ 2
        ≤ ∫ _t in Set.Ioo ε T0, E_w :=
          setIntegral_mono_on hw_sq_int.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun t ht => by
              have heq : ∫ x : Space3, ‖w_rep t x‖ ^ 2 = ‖(w t).1‖ ^ 2 := by
                rw [← l2_norm_sq_eq (w t).1]
                exact integral_congr_ae (by filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
              rw [heq]; exact hw_E t (Set.Ioo_subset_Icc_self ht)
      _ = (T0 - ε) * E_w := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hεT0.le), smul_eq_mul]
      _ ≤ 1 * E_w := mul_le_mul_of_nonneg_right (by linarith) hEw_nn
      _ = E_w := one_mul _
  have huL_L2 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2) 2 μL := by
    have hcont : ContinuousOn (fun t => w t + V_H t) (Set.Icc ε T0) :=
      hw_Icc.add (hV_cont.mono fun t ht => lt_of_lt_of_le hε ht.1)
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M0, hM0⟩
    refine (memLp_two_iff_integrable_sq_norm huL_L10.aestronglyMeasurable).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2‖ ^ 2) μL :=
      huL_L10.aestronglyMeasurable.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (w t + V_H t).1).aestronglyMeasurable).mp
                 (Lp.memLp (w t + V_H t).1)).congr (by filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := (max M0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2‖) =
        fun x => ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖w_rep t x + multiApproxProfile c θ cfg b t x‖ ^ 2 = ‖(w t + V_H t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (w t + V_H t).1]
      exact integral_congr_ae (by filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hM0 t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)) 2
  have huR_sq_int : Integrable (fun tx : ℝ × Space3 => ‖uR_rep tx.1 tx.2‖ ^ 2) μR := by
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖uR_rep tx.1 tx.2‖ ^ 2) μR :=
      huR_L10.aestronglyMeasurable.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (uR t).1).aestronglyMeasurable).mp
                 (Lp.memLp (uR t).1)).congr (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := E_u) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖uR_rep t x‖ ^ 2‖) = fun x => ‖uR_rep t x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖uR_rep t x‖ ^ 2 = ‖(uR t).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (uR t).1]
      exact integral_congr_ae (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
    rw [heq]
    have h1 := huR_en t ht.1.le
    have h2 : 0 ≤ ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    change ‖uR t‖ ^ 2 ≤ E_u; linarith
  have huR_L2 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2) 2 μR :=
    (memLp_two_iff_integrable_sq_norm huR_L10.aestronglyMeasurable).mpr huR_sq_int
  have huR_L2_bd : ∫ tx : ℝ × Space3, ‖uR_rep tx.1 tx.2‖ ^ 2 ∂μR ≤ (T - T0) * E_u := by
    rw [integral_prod _ huR_sq_int]
    calc ∫ t in Set.Ioo T0 T, ∫ x : Space3, ‖uR_rep t x‖ ^ 2
        ≤ ∫ _t in Set.Ioo T0 T, E_u :=
          setIntegral_mono_on huR_sq_int.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun t ht => by
              have heq : ∫ x : Space3, ‖uR_rep t x‖ ^ 2 = ‖(uR t).1‖ ^ 2 := by
                rw [← l2_norm_sq_eq (uR t).1]
                exact integral_congr_ae (by filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx; rw [hx])
              rw [heq]
              have h1 := huR_en t ht.1.le
              have h2 : 0 ≤ ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq gradR q x :=
                setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
              change ‖uR t‖ ^ 2 ≤ E_u; linarith
      _ = (T - T0) * E_u := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hT0T.le), smul_eq_mul]
  have hgradW_sub : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2 μL :=
    fun i => (hreg.grad_memLp2 i).mono_measure hsubM
  have hgradW_weak : ∀ᵐ t ∂(volume.restrict (Set.Ioo ε T0)),
      ∀ i : Fin 3, ∀ η0 : Space3 → Space3, IsSmoothCompactVec η0 →
        ∫ x : Space3, inner ℝ (gradW t x i) (η0 x) = -(∫ x : Space3, inner ℝ ((w t).1 x) (partialDerivVec i η0 x)) :=
    ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) hreg.weak_grad
  have hcomm_w := mollify_spacetime_L103_and_commutator ker hεT0 hh
    (integral_nonneg fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hGw_nn
    w w_rep gradW hw_Icc hw_rep_ae hw_L10 le_rfl hgradW_sub hgradW_weak hw_G
  have huR_G : ∫ t in Set.Ioo T0 T, ∫ x : Space3, gradNormSq gradR t x ≤ E_u / 2 := by
    have h1 := huR_en T hT0T.le; nlinarith [sq_nonneg ‖uR T‖]
  have hgradR_weak_T : ∀ᵐ t ∂(volume.restrict (Set.Ioo T0 T)),
      ∀ i : Fin 3, ∀ η0 : Space3 → Space3, IsSmoothCompactVec η0 →
        ∫ x : Space3, inner ℝ (gradR t x i) (η0 x) = -(∫ x : Space3, inner ℝ ((uR t).1 x) (partialDerivVec i η0 x)) :=
    ae_mono (Measure.restrict_mono (fun _ h => h.1 : Set.Ioo T0 T ⊆ Set.Ioi T0) le_rfl) hgradR_weak
  have hcomm_R := mollify_spacetime_L103_and_commutator ker hT0T hh
    (integral_nonneg fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
    uR uR_rep gradR huR_Icc huR_rep_ae huR_L10 le_rfl (hgradR_mem T hT0T) hgradR_weak_T huR_G
  -- Integrability of glued integrand on `μL` and `μR`
  have hgl_L_int : Integrable (fun tx : ℝ × Space3 =>
      -inner ℝ (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2)
          (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
        - ∑ i : Fin 3, ∑ k : Fin 3, F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
        - (p_w tx.1 tx.2 + p_V tx.1 tx.2) * divVec (fun y => η (tx.1, y)) tx.2) μL := by
    have htl := spacetime_test_lin_memLp2 (a := ε) (b := T0) hη_sm hη_supp
    have htpd := fun i k => spacetime_test_pd_memLp2 (a := ε) (b := T0) hη_sm hη_supp i k
    have htdiv := spacetime_test_div_memLp2 (a := ε) (b := T0) hη_sm hη_supp
    exact (((L2.integrable_inner (huL_L2.toLp _) (htl.toLp _)).congr (by
      filter_upwards [huL_L2.coeFn_toLp, htl.coeFn_toLp] with tx h1 h2; rw [h1, h2])).neg.sub
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hF_left_m i k).integrable_mul (htpd i k))).sub
      (hp_left_m.integrable_mul htdiv)
  have hgl_R_int : Integrable (fun tx : ℝ × Space3 =>
      -inner ℝ (uR_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
        - ∑ i : Fin 3, ∑ k : Fin 3, F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
        - pR tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) μR := by
    have htl := spacetime_test_lin_memLp2 (a := T0) (b := T) hη_sm hη_supp
    have htpd := fun i k => spacetime_test_pd_memLp2 (a := T0) (b := T) hη_sm hη_supp i k
    have htdiv := spacetime_test_div_memLp2 (a := T0) (b := T) hη_sm hη_supp
    exact (((L2.integrable_inner (huR_L2.toLp _) (htl.toLp _)).congr (by
      filter_upwards [huR_L2.coeFn_toLp, htl.coeFn_toLp] with tx h1 h2; rw [h1, h2])).neg.sub
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hF_right_m i k).integrable_mul (htpd i k))).sub
      (hp_right_m.integrable_mul htdiv)
  -- Commutator integrability and `L²` Cauchy-Schwarz bounds on `μL` and `μR`
  have hcomm_L_comp : ∀ i k : Fin 3,
      Integrable (fun tx : ℝ × Space3 =>
        outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2) μL ∧
      |∫ tx : ℝ × Space3,
        outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μL| ≤
        B_η * Real.sqrt (E_w * G_w) * h := by
    intro i k
    have hm1 : MemLp (fun tx : ℝ × Space3 => w_rep tx.1 tx.2 i) 2 μL :=
      hw_L2.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_L2.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => PiLp.norm_apply_le _ i)
    have hm2 : MemLp (fun tx : ℝ × Space3 => (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) k) 2 μL :=
      hcomm_w.2.2.1.norm.mono'
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable (hw_L2.aestronglyMeasurable.sub hcomm_w.1.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun tx => by
          have h1 := PiLp.norm_apply_le (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) k
          rwa [norm_sub_rev] at h1)
    have hpd_m := (spacetime_test_pd_memLp2 (a := ε) (b := T0) hη_sm hη_supp i k).aestronglyMeasurable
    have hi : Integrable (fun tx : ℝ × Space3 =>
        outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2) μL := by
      refine ((hm1.norm.integrable_mul hm2.norm).const_mul B_η).mono'
        ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul hpd_m)
        (Filter.Eventually.of_forall fun tx => ?_)
      dsimp only [outerProd]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      dsimp only [Pi.mul_apply]; simp only [Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (hη_pd_bd i k tx.1 tx.2)
        (mul_nonneg (abs_nonneg (w_rep tx.1 tx.2 i)) (abs_nonneg ((w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) k)))
      nlinarith
    refine ⟨hi, ?_⟩
    have hcs : ∫ tx, ‖w_rep tx.1 tx.2‖ * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ∂μL ≤
        Real.sqrt (E_w * G_w) * h := by
      have hin : ∫ tx, ‖w_rep tx.1 tx.2‖ * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ∂μL =
          inner ℝ (hw_L2.norm.toLp _) (hcomm_w.2.2.1.norm.toLp _) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hw_L2.norm.coeFn_toLp, hcomm_w.2.2.1.norm.coeFn_toLp] with tx h1 h2
        rw [h1, h2]; exact mul_comm _ _
      rw [hin]
      have hn1 : ‖hw_L2.norm.toLp _‖ ≤ Real.sqrt E_w := by
        have hsq : ‖hw_L2.norm.toLp _‖ ^ 2 ≤ E_w := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ tx, inner ℝ ((hw_L2.norm.toLp _) tx) ((hw_L2.norm.toLp _) tx) ∂μL =
              ∫ tx, ‖w_rep tx.1 tx.2‖ ^ 2 ∂μL := by
            refine integral_congr_ae ?_; filter_upwards [hw_L2.norm.coeFn_toLp] with tx htx; rw [htx]; simp [sq]
          rw [heq]; exact hw_L2_bd
        have h2 := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (norm_nonneg _)] at h2
      have hn2 : ‖hcomm_w.2.2.1.norm.toLp _‖ ≤ Real.sqrt G_w * h := by
        have hsq : ‖hcomm_w.2.2.1.norm.toLp _‖ ^ 2 ≤ G_w * h ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ tx, inner ℝ ((hcomm_w.2.2.1.norm.toLp _) tx) ((hcomm_w.2.2.1.norm.toLp _) tx) ∂μL =
              ∫ tx, ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ^ 2 ∂μL := by
            refine integral_congr_ae ?_; filter_upwards [hcomm_w.2.2.1.norm.coeFn_toLp] with tx htx; rw [htx]; simp [sq]
          rw [heq]; linarith [hcomm_w.2.2.2.1]
        have h2 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hGw_nn (h ^ 2), Real.sqrt_sq hh.le] at h2
      calc inner ℝ (hw_L2.norm.toLp _) (hcomm_w.2.2.1.norm.toLp _)
          ≤ ‖hw_L2.norm.toLp _‖ * ‖hcomm_w.2.2.1.norm.toLp _‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
        _ ≤ Real.sqrt E_w * (Real.sqrt G_w * h) := mul_le_mul hn1 hn2 (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (E_w * G_w) * h := by rw [← mul_assoc, ← Real.sqrt_mul hEw_nn]
    calc |∫ tx, outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
            partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μL|
        ≤ ∫ tx, |outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
            partialDerivScalar k (fun y => η (tx.1, y) i) tx.2| ∂μL := abs_integral_le_integral_abs
      _ ≤ ∫ tx, B_η * (‖w_rep tx.1 tx.2‖ * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖) ∂μL :=
          integral_mono hi.abs ((hw_L2.norm.integrable_mul hcomm_w.2.2.1.norm).const_mul B_η) fun tx => by
            dsimp only [outerProd]; rw [abs_mul, abs_mul]
            have h1 : |w_rep tx.1 tx.2 i| ≤ ‖w_rep tx.1 tx.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w_rep tx.1 tx.2) i
            have h2 : |(w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) k| ≤ ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ := by
              have ha : |(w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) k| ≤ ‖w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) k
              rwa [norm_sub_rev] at ha
            have h3 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) (hη_pd_bd i k tx.1 tx.2)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            nlinarith
      _ = B_η * ∫ tx, ‖w_rep tx.1 tx.2‖ * ‖mollify ker h (w tx.1).1 tx.2 - w_rep tx.1 tx.2‖ ∂μL := integral_const_mul _ _
      _ ≤ B_η * (Real.sqrt (E_w * G_w) * h) := mul_le_mul_of_nonneg_left hcs hBη_nn
      _ = B_η * Real.sqrt (E_w * G_w) * h := by ring
  have hcomm_R_comp : ∀ i k : Fin 3,
      Integrable (fun tx : ℝ × Space3 =>
        outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2) μR ∧
      |∫ tx : ℝ × Space3,
        outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μR| ≤
        B_η * Real.sqrt ((T - T0) * E_u * (E_u / 2)) * h := by
    intro i k
    have hm1 : MemLp (fun tx : ℝ × Space3 => uR_rep tx.1 tx.2 i) 2 μR :=
      huR_L2.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable huR_L2.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx => PiLp.norm_apply_le _ i)
    have hm2 : MemLp (fun tx : ℝ × Space3 => (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) k) 2 μR :=
      hcomm_R.2.2.1.norm.mono'
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable (huR_L2.aestronglyMeasurable.sub hcomm_R.1.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun tx => by
          have h1 := PiLp.norm_apply_le (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) k
          rwa [norm_sub_rev] at h1)
    have hpd_m := (spacetime_test_pd_memLp2 (a := T0) (b := T) hη_sm hη_supp i k).aestronglyMeasurable
    have hi : Integrable (fun tx : ℝ × Space3 =>
        outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2) μR := by
      refine ((hm1.norm.integrable_mul hm2.norm).const_mul B_η).mono'
        ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul hpd_m)
        (Filter.Eventually.of_forall fun tx => ?_)
      dsimp only [outerProd]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      dsimp only [Pi.mul_apply]; simp only [Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (hη_pd_bd i k tx.1 tx.2)
        (mul_nonneg (abs_nonneg (uR_rep tx.1 tx.2 i)) (abs_nonneg ((uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) k)))
      nlinarith
    refine ⟨hi, ?_⟩
    have hcs : ∫ tx, ‖uR_rep tx.1 tx.2‖ * ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ ∂μR ≤
        Real.sqrt ((T - T0) * E_u * (E_u / 2)) * h := by
      have hin : ∫ tx, ‖uR_rep tx.1 tx.2‖ * ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ ∂μR =
          inner ℝ (huR_L2.norm.toLp _) (hcomm_R.2.2.1.norm.toLp _) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [huR_L2.norm.coeFn_toLp, hcomm_R.2.2.1.norm.coeFn_toLp] with tx h1 h2
        rw [h1, h2]; exact mul_comm _ _
      rw [hin]
      have hn1 : ‖huR_L2.norm.toLp _‖ ≤ Real.sqrt ((T - T0) * E_u) := by
        have hsq : ‖huR_L2.norm.toLp _‖ ^ 2 ≤ (T - T0) * E_u := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ tx, inner ℝ ((huR_L2.norm.toLp _) tx) ((huR_L2.norm.toLp _) tx) ∂μR =
              ∫ tx, ‖uR_rep tx.1 tx.2‖ ^ 2 ∂μR := by
            refine integral_congr_ae ?_; filter_upwards [huR_L2.norm.coeFn_toLp] with tx htx; rw [htx]; simp [sq]
          rw [heq]; exact huR_L2_bd
        have h2 := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (norm_nonneg _)] at h2
      have hn2 : ‖hcomm_R.2.2.1.norm.toLp _‖ ≤ Real.sqrt (E_u / 2) * h := by
        have hsq : ‖hcomm_R.2.2.1.norm.toLp _‖ ^ 2 ≤ (E_u / 2) * h ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ tx, inner ℝ ((hcomm_R.2.2.1.norm.toLp _) tx) ((hcomm_R.2.2.1.norm.toLp _) tx) ∂μR =
              ∫ tx, ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ ^ 2 ∂μR := by
            refine integral_congr_ae ?_; filter_upwards [hcomm_R.2.2.1.norm.coeFn_toLp] with tx htx; rw [htx]; simp [sq]
          rw [heq]; linarith [hcomm_R.2.2.2.1]
        have h2 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by linarith) (h ^ 2), Real.sqrt_sq hh.le] at h2
      calc inner ℝ (huR_L2.norm.toLp _) (hcomm_R.2.2.1.norm.toLp _)
          ≤ ‖huR_L2.norm.toLp _‖ * ‖hcomm_R.2.2.1.norm.toLp _‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
        _ ≤ Real.sqrt ((T - T0) * E_u) * (Real.sqrt (E_u / 2) * h) := mul_le_mul hn1 hn2 (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((T - T0) * E_u * (E_u / 2)) * h := by
            rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (by linarith) hEu_nn)]
    calc |∫ tx, outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
            partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μR|
        ≤ ∫ tx, |outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
            partialDerivScalar k (fun y => η (tx.1, y) i) tx.2| ∂μR := abs_integral_le_integral_abs
      _ ≤ ∫ tx, B_η * (‖uR_rep tx.1 tx.2‖ * ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖) ∂μR :=
          integral_mono hi.abs ((huR_L2.norm.integrable_mul hcomm_R.2.2.1.norm).const_mul B_η) fun tx => by
            dsimp only [outerProd]; rw [abs_mul, abs_mul]
            have h1 : |uR_rep tx.1 tx.2 i| ≤ ‖uR_rep tx.1 tx.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (uR_rep tx.1 tx.2) i
            have h2 : |(uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) k| ≤ ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ := by
              have ha : |(uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) k| ≤ ‖uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) k
              rwa [norm_sub_rev] at ha
            have h3 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) (hη_pd_bd i k tx.1 tx.2)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            nlinarith
      _ = B_η * ∫ tx, ‖uR_rep tx.1 tx.2‖ * ‖mollify ker h (uR tx.1).1 tx.2 - uR_rep tx.1 tx.2‖ ∂μR := integral_const_mul _ _
      _ ≤ B_η * (Real.sqrt ((T - T0) * E_u * (E_u / 2)) * h) := mul_le_mul_of_nonneg_left hcs hBη_nn
      _ = B_η * Real.sqrt ((T - T0) * E_u * (E_u / 2)) * h := by ring
  have hcomm_L_sum : Integrable (fun tx : ℝ × Space3 =>
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2) μL :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hcomm_L_comp i k).1
  have hcomm_R_sum : Integrable (fun tx : ℝ × Space3 =>
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2) μR :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hcomm_R_comp i k).1
  -- Split `Ioo ε T` into `Ioo ε T0` and `Ioo T0 T` for both unmollified and glued integrals!
  have h_un_L : IntegrableOn (fun t : ℝ => ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x)) (Set.Ioo ε T0) ∧
      ∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) =
      (∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x)) -
      ∫ tx : ℝ × Space3,
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
            partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μL := by
    have hdiff_L : Integrable (fun tx : ℝ × Space3 =>
        (-inner ℝ (w_rep tx.1 tx.2 + multiApproxProfile c θ cfg b tx.1 tx.2)
            (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - (p_w tx.1 tx.2 + p_V tx.1 tx.2) * divVec (fun y => η (tx.1, y)) tx.2) -
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
            partialDerivScalar k (fun y => η (tx.1, y) i) tx.2) μL := hgl_L_int.sub hcomm_L_sum
    have hcongr_L : (fun t : ℝ => ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x)) =ᵐ[volume.restrict (Set.Ioo ε T0)]
        fun t => ∫ x : Space3,
          ((-inner ℝ (w_rep t x + multiApproxProfile c θ cfg b t x)
              (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - (p_w t x + p_V t x) * divVec (fun y => η (t, y)) x) -
           ∑ i : Fin 3, ∑ k : Fin 3,
             outerProd (w_rep t x) (w_rep t x - mollify ker h (w t).1 x) i k *
               partialDerivScalar k (fun y => η (t, y) i) x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine integral_congr_ae ?_
      have hF_all : ∀ᵐ x : Space3, ∀ i k : Fin 3, F_rep t x i k =
          outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k +
          outerProd ((w t).1 x) (multiApproxProfile c θ cfg b t x) i k +
          outerProd (multiApproxProfile c θ cfg b t x) ((w t).1 x) i k +
          outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i k := by
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
        filter_upwards [hF_rep_ae t ht.1 i k] with x hx; simp [ht.2.le] at hx; exact hx
      filter_upwards [hw_rep_ae t (Set.Ioo_subset_Icc_self ht), huL_ae t (Set.Ioo_subset_Icc_self ht), hF_all] with x hwx huLx hFx
      dsimp only [u, p]; simp only [ht.2.le, ↓reduceIte, ← huLx]
      have hsum_id : ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (w_rep t x + multiApproxProfile c θ cfg b t x) (w_rep t x + multiApproxProfile c θ cfg b t x) i k *
            partialDerivScalar k (fun y => η (t, y) i) x =
          (∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x) +
          (∑ i : Fin 3, ∑ k : Fin 3, outerProd (w_rep t x) (w_rep t x - mollify ker h (w t).1 x) i k *
            partialDerivScalar k (fun y => η (t, y) i) x) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [hFx i k, ← hwx]; dsimp only [outerProd]; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
      rw [hsum_id]; ring
    refine ⟨hdiff_L.integral_prod_left.congr hcongr_L.symm, ?_⟩
    rw [integral_congr_ae hcongr_L, ← integral_prod _ hdiff_L, integral_sub hgl_L_int hcomm_L_sum, integral_prod _ hgl_L_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
    filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx
    dsimp only [u, p]; simp only [ht.2.le, ↓reduceIte, hx]
  have h_un_R : IntegrableOn (fun t : ℝ => ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x)) (Set.Ioo T0 T) ∧
      ∫ t in Set.Ioo T0 T, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x) =
      (∫ t in Set.Ioo T0 T, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x)) -
      ∫ tx : ℝ × Space3,
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
            partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μR := by
    have hdiff_R : Integrable (fun tx : ℝ × Space3 =>
        (-inner ℝ (uR_rep tx.1 tx.2) (timeDerivVec η tx.1 tx.2 + laplacianVec (fun y => η (tx.1, y)) tx.2)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η (tx.1, y) i) tx.2
          - pR tx.1 tx.2 * divVec (fun y => η (tx.1, y)) tx.2) -
        ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
            partialDerivScalar k (fun y => η (tx.1, y) i) tx.2) μR := hgl_R_int.sub hcomm_R_sum
    have hcongr_R : (fun t : ℝ => ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3,
              outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x)) =ᵐ[volume.restrict (Set.Ioo T0 T)]
        fun t => ∫ x : Space3,
          ((-inner ℝ (uR_rep t x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
            - pR t x * divVec (fun y => η (t, y)) x) -
           ∑ i : Fin 3, ∑ k : Fin 3,
             outerProd (uR_rep t x) (uR_rep t x - mollify ker h (uR t).1 x) i k *
               partialDerivScalar k (fun y => η (t, y) i) x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine integral_congr_ae ?_
      have hF_all : ∀ᵐ x : Space3, ∀ i k : Fin 3,
          F_rep t x i k = outerProd ((uR t).1 x) (mollify ker h (uR t).1 x) i k := by
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
        filter_upwards [hF_rep_ae t (lt_trans hεT0 ht.1) i k] with x hx; simp [not_le.mpr ht.1] at hx; exact hx
      filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht), hF_all] with x hurx hFx
      dsimp only [u, p]; simp only [not_le.mpr ht.1, ↓reduceIte, ← hurx]
      have hsum_id : ∑ i : Fin 3, ∑ k : Fin 3,
          outerProd (uR_rep t x) (uR_rep t x) i k * partialDerivScalar k (fun y => η (t, y) i) x =
          (∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x) +
          (∑ i : Fin 3, ∑ k : Fin 3, outerProd (uR_rep t x) (uR_rep t x - mollify ker h (uR t).1 x) i k *
            partialDerivScalar k (fun y => η (t, y) i) x) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [hFx i k, ← hurx]; dsimp only [outerProd]; simp only [PiLp.sub_apply]; ring
      rw [hsum_id]; ring
    refine ⟨hdiff_R.integral_prod_left.congr hcongr_R.symm, ?_⟩
    rw [integral_congr_ae hcongr_R, ← integral_prod _ hdiff_R, integral_sub hgl_R_int hcomm_R_sum, integral_prod _ hgl_R_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_congr_ae ?_
    filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx
    dsimp only [u, p]; simp only [not_le.mpr ht.1, ↓reduceIte, hx]
  have hgl_L_sl : IntegrableOn (fun t : ℝ => ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x)) (Set.Ioo ε T0) :=
    hgl_L_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine integral_congr_ae ?_; filter_upwards [huL_ae t (Set.Ioo_subset_Icc_self ht)] with x hx
      dsimp only [u, p]; simp only [ht.2.le, ↓reduceIte, hx])
  have hgl_R_sl : IntegrableOn (fun t : ℝ => ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x)) (Set.Ioo T0 T) :=
    hgl_R_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine integral_congr_ae ?_; filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht)] with x hx
      dsimp only [u, p]; simp only [not_le.mpr ht.1, ↓reduceIte, hx])
  have hgl_split : ∫ t in Set.Ioo ε T, ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) =
      (∫ t in Set.Ioo ε T0, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x)) +
      (∫ t in Set.Ioo T0 T, ∫ x : Space3,
        (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => η (t, y) i) x
          - p t x * divVec (fun y => η (t, y)) x)) := by
    rw [measure_Ioo_split_at hεT0 hT0T, integral_add_measure hgl_L_sl hgl_R_sl]
  have hun_split : ∫ t in Set.Ioo ε T, ∫ x : Space3,
      (-inner ℝ ((u t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd ((u t).1 x) ((u t).1 x) i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) =
      -(∫ tx : ℝ × Space3,
          ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
              partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μL) -
       (∫ tx : ℝ × Space3,
          ∑ i : Fin 3, ∑ k : Fin 3,
            outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
              partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μR) := by
    rw [measure_Ioo_split_at hεT0 hT0T, integral_add_measure h_un_L.1 h_un_R.1, h_un_L.2, h_un_R.2]
    linarith [hred_gl, hgl_split]
  rw [hred_un, hun_split]
  have hbdL : |∫ tx : ℝ × Space3,
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μL| ≤
      9 * B_η * Real.sqrt (E_w * G_w) * h := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hcomm_L_comp i k).1]
    calc |∑ i : Fin 3, ∫ tx, ∑ k : Fin 3, _ ∂μL|
        ≤ ∑ i : Fin 3, |∫ tx, ∑ k : Fin 3, _ ∂μL| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, ∑ _k : Fin 3, (B_η * Real.sqrt (E_w * G_w) * h) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => (hcomm_L_comp i k).1]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => (hcomm_L_comp i k).2)
      _ = 9 * B_η * Real.sqrt (E_w * G_w) * h := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hbdR : |∫ tx : ℝ × Space3,
      ∑ i : Fin 3, ∑ k : Fin 3,
        outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
          partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μR| ≤
      9 * B_η * Real.sqrt ((T - T0) * E_u * (E_u / 2)) * h := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hcomm_R_comp i k).1]
    calc |∑ i : Fin 3, ∫ tx, ∑ k : Fin 3, _ ∂μR|
        ≤ ∑ i : Fin 3, |∫ tx, ∑ k : Fin 3, _ ∂μR| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, ∑ _k : Fin 3, (B_η * Real.sqrt ((T - T0) * E_u * (E_u / 2)) * h) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => (hcomm_R_comp i k).1]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => (hcomm_R_comp i k).2)
      _ = 9 * B_η * Real.sqrt ((T - T0) * E_u * (E_u / 2)) * h := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htri := abs_sub (-(∫ tx : ℝ × Space3, ∑ i : Fin 3, ∑ k : Fin 3,
      outerProd (w_rep tx.1 tx.2) (w_rep tx.1 tx.2 - mollify ker h (w tx.1).1 tx.2) i k *
        partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μL))
    (∫ tx : ℝ × Space3, ∑ i : Fin 3, ∑ k : Fin 3,
      outerProd (uR_rep tx.1 tx.2) (uR_rep tx.1 tx.2 - mollify ker h (uR tx.1).1 tx.2) i k *
        partialDerivScalar k (fun y => η (tx.1, y) i) tx.2 ∂μR)
  rw [abs_neg] at htri; linarith

/-- Uniform modulus of equicontinuity `C1 * |t - s| + C2 * |t - s|^{2/5}` on `[δ, T]`
for `t ↦ ∫ ⟨u(t), η⟩` of a glued switched solution, depending ONLY on `(η, M0, B_F, B_p)`. -/
private lemma switched_equicontinuity_modulus
    (hf : GeneralHeatAndFredholmInputs)
    {δ T0 T M0 B_F B_p : ℝ} (hδ : 0 < δ) (hδT0 : δ < T0) (hT0T : T0 < T)
    (hM0_nn : 0 ≤ M0) (hBF_nn : 0 ≤ B_F) (hBp_nn : 0 ≤ B_p)
    (η : Space3 → Space3) (hη : IsSmoothCompactVec η) :
    ∃ (C1 C2 : ℝ), 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ (u : ℝ → EnergySpace) (F_rep : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (p : ℝ → Space3 → ℝ),
        ContinuousOn u (Set.Icc δ T) →
        (∀ t ∈ Set.Icc δ T, ‖u t‖ ≤ M0) →
        (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i k) 2
          ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3))) →
        (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i k) ((5 : ℝ≥0∞) / 3)
          ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3))) →
        (∀ i k : Fin 3, ∫ tx : ℝ × Space3, |F_rep tx.1 tx.2 i k| ^ ((5 : ℝ) / 3)
          ∂((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ≤ B_F) →
        MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
          ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) →
        MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3)
          ((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) →
        (∫ tx : ℝ × Space3, |p tx.1 tx.2| ^ ((5 : ℝ) / 3)
          ∂((volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)) ≤ B_p) →
        (∀ Ψ : ℝ × Space3 → Space3, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
          tsupport Ψ ⊆ Set.Ioo δ T ×ˢ (Set.univ : Set Space3) →
          ∫ t in Set.Ioo δ T, ∫ x : Space3,
            (-inner ℝ ((u t).1 x) (timeDerivVec Ψ t x + laplacianVec (fun y => Ψ (t, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3, F_rep t x i k * partialDerivScalar k (fun y => Ψ (t, y) i) x
              - p t x * divVec (fun y => Ψ (t, y)) x) = 0) →
        ∀ s ∈ Set.Icc δ T, ∀ t ∈ Set.Icc δ T,
          |(∫ x : Space3, inner ℝ ((u s).1 x) (η x)) - (∫ x : Space3, inner ℝ ((u t).1 x) (η x))| ≤
            C1 * |s - t| + C2 * |s - t| ^ ((2 : ℝ) / 5) := by
  have hδT : δ < T := lt_trans hδT0 hT0T
  have hpd_sm : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hfs =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hfs.fderiv_right (by simp))
  have hpd_supp : ∀ (f : Space3 → ℝ) (k : Fin 3), HasCompactSupport f →
      HasCompactSupport (fun y => partialDerivScalar k f y) := fun f k hfs =>
    HasCompactSupport.of_support_subset_isCompact hfs.isCompact fun x hx => by
      by_contra hnot
      have h0 : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by simp [partialDerivScalar, h0.fderiv_eq])
  have hpd_cont : ∀ i k : Fin 3, Continuous (fun y : Space3 => partialDerivScalar k (fun z => η z i) y) := fun i k =>
    (hpd_sm _ k ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1)).continuous
  have hpd_csupp : ∀ i k : Fin 3, HasCompactSupport (fun y : Space3 => partialDerivScalar k (fun z => η z i) y) := fun i k =>
    hpd_supp _ k (hη.2.comp_left (g := fun v : Space3 => v i) (by simp))
  have hdiv_cont : Continuous (divVec η) := continuous_finsetSum _ fun i _ => hpd_cont i i
  have hdiv_csupp : HasCompactSupport (divVec η) :=
    HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => by
      by_contra hnot
      have h0 : η =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply hx; refine Finset.sum_eq_zero fun i _ => ?_
      have hc : (fun z : Space3 => η z i) =ᶠ[𝓝 x] 0 := h0.mono fun z hz => by simpa using congrArg (fun v : Space3 => v i) hz
      simp [partialDerivScalar, hc.fderiv_eq]
  have hlap_mem : MemLp (laplacianVec η) 2 volume := by
    have hsm : ContDiff ℝ ∞ (laplacianVec η) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        change ContDiff ℝ ∞ (fun x => ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η y i) z) x)
        exact ContDiff.sum fun k _ => hpd_sm _ k (hpd_sm _ k ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1)))
    have hsupp : HasCompactSupport (laplacianVec η) :=
      HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => by
        by_contra hnot
        have h0 : η =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        apply hx; ext i
        change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η y i) z) x = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η y i) z) =ᶠ[𝓝 x] 0 := by
          filter_upwards [h0.eventually_nhds] with z hz
          have hc : (fun y : Space3 => η y i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hc.fderiv_eq]
        rw [partialDerivScalar, hz1.fderiv_eq]; simp
    exact hsm.continuous.memLp_of_hasCompactSupport hsupp
  let C1 : ℝ := M0 * ‖hlap_mem.toLp (laplacianVec η)‖
  let C2 : ℝ := B_F ^ ((3 : ℝ) / 5) *
      (∑ i : Fin 3, ∑ k : Fin 3, (∫ x : Space3, |partialDerivScalar k (fun y => η y i) x| ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5)) +
    B_p ^ ((3 : ℝ) / 5) * (∫ x : Space3, |divVec η x| ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5)
  have hC1_nn : 0 ≤ C1 := mul_nonneg hM0_nn (norm_nonneg _)
  have hC2_nn : 0 ≤ C2 := add_nonneg
    (mul_nonneg (Real.rpow_nonneg hBF_nn _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _))
    (mul_nonneg (Real.rpow_nonneg hBp_nn _) (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _))
  refine ⟨C1, C2, hC1_nn, hC2_nn, ?_⟩
  intro u F_rep p hu_cont hu_bd hF_m2 hF_m53 hF_bd hp_m2 hp_m53 hp_bd hdist
  have hord : ∀ s ∈ Set.Icc δ T, ∀ t ∈ Set.Icc δ T, s ≤ t →
      |(∫ x : Space3, inner ℝ ((u t).1 x) (η x)) - (∫ x : Space3, inner ℝ ((u s).1 x) (η x))| ≤
        C1 * (t - s) + C2 * (t - s) ^ ((2 : ℝ) / 5) := by
    intro s hs t ht hst
    have htw := time_window_pairing_identity hf hδ.le hδT u hu_cont F_rep hF_m2 p hp_m2 hdist η hη hs ht hst
    rw [htw]
    let μ := (volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3)
    let μ_st := (volume.restrict (Set.Ioo s t)).prod (volume : Measure Space3)
    have hsub_st : μ_st ≤ μ := Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hs.1 ht.2) le_rfl) le_rfl
    rcases energySpace_joint_rep hf hδ.le hδT u hu_cont with ⟨u_rep, hu_rep_meas, hu_rep_ae⟩
    have hu_L2 : MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm hu_rep_meas).mpr ?_
      have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2) μ := hu_rep_meas.norm.pow 2
      rw [integrable_prod_iff hms]
      refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
                 exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u q).1).aestronglyMeasurable).mp
                   (Lp.memLp (u q).1)).congr (by filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx]), ?_⟩
      refine (integrableOn_const (C := M0 ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnn : (fun x : Space3 => ‖‖u_rep q x‖ ^ 2‖) = fun x => ‖u_rep q x‖ ^ 2 := funext fun x => Real.norm_of_nonneg (sq_nonneg _)
      rw [hnn]
      have heq : ∫ x : Space3, ‖u_rep q x‖ ^ 2 = ‖(u q).1‖ ^ 2 := by
        rw [← l2_norm_sq_eq (u q).1]
        exact integral_congr_ae (by filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx])
      rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (hu_bd q (Set.Ioo_subset_Icc_self hq)) 2
    have hlift_lap : MemLp (fun tx : ℝ × Space3 => laplacianVec η tx.2) 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm hlap_mem.aestronglyMeasurable.comp_snd).mpr ?_
      have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖laplacianVec η tx.2‖ ^ 2) μ :=
        (hlap_mem.aestronglyMeasurable.comp_snd).norm.pow 2
      rw [integrable_prod_iff hms]
      exact ⟨Filter.Eventually.of_forall fun _ =>
          (memLp_two_iff_integrable_sq_norm hlap_mem.aestronglyMeasurable).mp hlap_mem,
        integrableOn_const (C := ∫ x : Space3, ‖‖laplacianVec η x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
    have hlift_pd : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => η y i) tx.2) 2 μ := fun i k => by
      have hm2 : MemLp (fun y : Space3 => partialDerivScalar k (fun z => η z i) y) 2 volume :=
        (hpd_cont i k).memLp_of_hasCompactSupport (hpd_csupp i k)
      refine (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable.comp_snd).mpr ?_
      have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖partialDerivScalar k (fun y => η y i) tx.2‖ ^ 2) μ :=
        (hm2.aestronglyMeasurable.comp_snd).norm.pow 2
      rw [integrable_prod_iff hms]
      exact ⟨Filter.Eventually.of_forall fun _ =>
          (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2,
        integrableOn_const (C := ∫ x : Space3, ‖‖partialDerivScalar k (fun z => η z i) x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
    have hlift_div : MemLp (fun tx : ℝ × Space3 => divVec η tx.2) 2 μ := by
      have hm2 : MemLp (divVec η) 2 volume := hdiv_cont.memLp_of_hasCompactSupport hdiv_csupp
      refine (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable.comp_snd).mpr ?_
      have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖divVec η tx.2‖ ^ 2) μ :=
        (hm2.aestronglyMeasurable.comp_snd).norm.pow 2
      rw [integrable_prod_iff hms]
      exact ⟨Filter.Eventually.of_forall fun _ =>
          (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2,
        integrableOn_const (C := ∫ x : Space3, ‖‖divVec η x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
    have hi_lap_st : Integrable (fun tx : ℝ × Space3 => inner ℝ (u_rep tx.1 tx.2) (laplacianVec η tx.2)) μ_st :=
      ((L2.integrable_inner (hu_L2.toLp _) (hlift_lap.toLp _)).congr (by
        filter_upwards [hu_L2.coeFn_toLp, hlift_lap.coeFn_toLp] with tx h1 h2; rw [h1, h2])).mono_measure hsub_st
    have hi_F_st : ∀ i k : Fin 3, Integrable (fun tx : ℝ × Space3 =>
        F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2) μ_st := fun i k =>
      ((hF_m2 i k).integrable_mul (hlift_pd i k)).mono_measure hsub_st
    have hi_p_st : Integrable (fun tx : ℝ × Space3 => p tx.1 tx.2 * divVec η tx.2) μ_st :=
      (hp_m2.integrable_mul hlift_div).mono_measure hsub_st
    have hsum_int : Integrable (fun tx : ℝ × Space3 =>
        inner ℝ (u_rep tx.1 tx.2) (laplacianVec η tx.2) +
        (∑ i : Fin 3, ∑ k : Fin 3, F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2) +
        p tx.1 tx.2 * divVec η tx.2) μ_st :=
      (hi_lap_st.add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi_F_st i k)).add hi_p_st
    have hsplit_eq : ∫ q in Set.Ioo s t, ∫ x : Space3,
        (inner ℝ ((u q).1 x) (laplacianVec η x) +
          ∑ i : Fin 3, ∑ k : Fin 3, F_rep q x i k * partialDerivScalar k (fun y => η y i) x +
          p q x * divVec η x) =
        (∫ q in Set.Ioo s t, ∫ x : Space3, inner ℝ ((u q).1 x) (laplacianVec η x)) +
        (∑ i : Fin 3, ∑ k : Fin 3, ∫ q in Set.Ioo s t, ∫ x : Space3,
          F_rep q x i k * partialDerivScalar k (fun y => η y i) x) +
        (∫ q in Set.Ioo s t, ∫ x : Space3, p q x * divVec η x) := by
      have h1 : ∫ q in Set.Ioo s t, ∫ x : Space3,
          (inner ℝ ((u q).1 x) (laplacianVec η x) +
            ∑ i : Fin 3, ∑ k : Fin 3, F_rep q x i k * partialDerivScalar k (fun y => η y i) x +
            p q x * divVec η x) =
          ∫ tx : ℝ × Space3,
            (inner ℝ (u_rep tx.1 tx.2) (laplacianVec η tx.2) +
              (∑ i : Fin 3, ∑ k : Fin 3, F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2) +
              p tx.1 tx.2 * divVec η tx.2) ∂μ_st := by
        rw [integral_prod _ hsum_int]
        refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
        filter_upwards [hu_rep_ae q ⟨le_trans hs.1 hq.1.le, le_trans hq.2.le ht.2⟩] with x hx; rw [hx]
      have hi_F_sum : Integrable (fun tx : ℝ × Space3 =>
          ∑ i : Fin 3, ∑ k : Fin 3, F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2) μ_st :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi_F_st i k
      have hi_12 : Integrable (fun tx : ℝ × Space3 =>
          inner ℝ (u_rep tx.1 tx.2) (laplacianVec η tx.2) +
          ∑ i : Fin 3, ∑ k : Fin 3, F_rep tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2) μ_st :=
        hi_lap_st.add hi_F_sum
      rw [h1, integral_add hi_12 hi_p_st, integral_add hi_lap_st hi_F_sum,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi_F_st i k,
        integral_prod _ hi_lap_st, integral_prod _ hi_p_st]
      congr 1; congr 1
      · refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
        filter_upwards [hu_rep_ae q ⟨le_trans hs.1 hq.1.le, le_trans hq.2.le ht.2⟩] with x hx; rw [hx]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun k _ => hi_F_st i k]
        exact Finset.sum_congr rfl fun k _ => integral_prod _ (hi_F_st i k)
    rw [hsplit_eq]
    have hbd_lap : |∫ q in Set.Ioo s t, ∫ x : Space3, inner ℝ ((u q).1 x) (laplacianVec η x)| ≤ C1 * (t - s) := by
      have hsl_int : IntegrableOn (fun q : ℝ => ∫ x : Space3, inner ℝ ((u q).1 x) (laplacianVec η x)) (Set.Ioo s t) :=
        hi_lap_st.integral_prod_left.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
          refine integral_congr_ae ?_
          filter_upwards [hu_rep_ae q ⟨le_trans hs.1 hq.1.le, le_trans hq.2.le ht.2⟩] with x hx; rw [hx])
      calc |∫ q in Set.Ioo s t, ∫ x : Space3, inner ℝ ((u q).1 x) (laplacianVec η x)|
          ≤ ∫ q in Set.Ioo s t, |∫ x : Space3, inner ℝ ((u q).1 x) (laplacianVec η x)| := abs_integral_le_integral_abs
        _ ≤ ∫ _q in Set.Ioo s t, C1 :=
            setIntegral_mono_on hsl_int.abs (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun q hq => by
              have hin : ∫ x : Space3, inner ℝ ((u q).1 x) (laplacianVec η x) =
                  inner ℝ (u q).1 (hlap_mem.toLp (laplacianVec η)) := by
                rw [L2.inner_def]; refine integral_congr_ae ?_
                filter_upwards [hlap_mem.coeFn_toLp] with x hx; rw [hx]
              rw [hin]
              exact le_trans (abs_real_inner_le_norm _ _)
                (mul_le_mul_of_nonneg_right (hu_bd q ⟨le_trans hs.1 hq.1.le, le_trans hq.2.le ht.2⟩) (norm_nonneg _))
        _ = C1 * (t - s) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul, mul_comm]
    have hbd_F : |∑ i : Fin 3, ∑ k : Fin 3, ∫ q in Set.Ioo s t, ∫ x : Space3,
          F_rep q x i k * partialDerivScalar k (fun y => η y i) x| ≤
        B_F ^ ((3 : ℝ) / 5) *
          (∑ i : Fin 3, ∑ k : Fin 3, (∫ x : Space3, |partialDerivScalar k (fun y => η y i) x| ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5)) *
          (t - s) ^ ((2 : ℝ) / 5) := by
      calc |∑ i : Fin 3, ∑ k : Fin 3, ∫ q in Set.Ioo s t, ∫ x : Space3,
              F_rep q x i k * partialDerivScalar k (fun y => η y i) x|
          ≤ ∑ i : Fin 3, ∑ k : Fin 3, |∫ q in Set.Ioo s t, ∫ x : Space3,
              F_rep q x i k * partialDerivScalar k (fun y => η y i) x| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin 3, ∑ k : Fin 3,
              B_F ^ ((3 : ℝ) / 5) * (∫ x : Space3, |partialDerivScalar k (fun y => η y i) x| ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) *
                (t - s) ^ ((2 : ℝ) / 5) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
              integral_L53_time_window_bound hδT hBF_nn (hF_m53 i k) (hF_bd i k) (hpd_cont i k) (hpd_csupp i k) hs ht hst
        _ = B_F ^ ((3 : ℝ) / 5) *
              (∑ i : Fin 3, ∑ k : Fin 3, (∫ x : Space3, |partialDerivScalar k (fun y => η y i) x| ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5)) *
              (t - s) ^ ((2 : ℝ) / 5) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hbd_p := integral_L53_time_window_bound hδT hBp_nn hp_m53 hp_bd hdiv_cont hdiv_csupp hs ht hst
    have htri := le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hbd_lap hbd_F)) hbd_p)
    dsimp only [C2]; linarith
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm (∫ x, inner ℝ ((u s).1 x) (η x)), abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hord s hs t ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hord t ht s hs hts

/-- Extracts a Leray--Hopf limit `(u, gradU, p)` along a strictly increasing subsequence `sub`
from the glued switched approximation sequence `(u_seq, grad_seq, p_seq)` via
`ns.leray_hopf_compactness`. -/
private lemma switched_seq_extract_limit
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs) (ns : GeneralMollifiedNSInputs)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (V_H : ℝ → EnergySpace)
    (hV_ae : ∀ t : ℝ, 0 < t → ((V_H t).1 : Space3 → Space3) =ᵐ[volume] multiApproxProfile c θ cfg b t)
    (hV_cont : ContinuousOn V_H (Set.Ioi 0))
    {E_V G_V T0 E_w G_w E_u : ℝ}
    (hEV_nn : 0 ≤ E_V) (hGV_nn : 0 ≤ G_V)
    (hV_bd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖V_H t‖ ^ 2 ≤ E_V)
    (hgradV_bd : ∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : Space3, gradNormSq (multiGradV c θ cfg b) t x ≤ G_V)
    (hT0 : 0 < T0) (hT01 : T0 < 1)
    (hEw_nn : 0 ≤ E_w) (hGw_nn : 0 ≤ G_w) (hEu_nn : 0 ≤ E_u)
    (hEu_ge : 2 * E_w + 2 * E_V ≤ E_u)
    (ε_seq h_seq : ℕ → ℝ) (w0_seq : ℕ → EnergySpace)
    (w_seq : ℕ → ℝ → EnergySpace) (gradW_seq : ℕ → ℝ → Space3 → Fin 3 → Space3)
    (p_w_seq p_V_seq : ℕ → ℝ → Space3 → ℝ)
    (uR_seq : ℕ → ℝ → EnergySpace) (gradR_seq : ℕ → ℝ → Space3 → Fin 3 → Space3)
    (pR_seq : ℕ → ℝ → Space3 → ℝ)
    (hε_pos : ∀ k, 0 < ε_seq k) (hε_lt : ∀ k, ε_seq k < T0)
    (hε_zero : Filter.Tendsto ε_seq Filter.atTop (nhds 0))
    (hh_pos : ∀ k, 0 < h_seq k) (hh_zero : Filter.Tendsto h_seq Filter.atTop (nhds 0))
    (hreg : ∀ k, IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
      (w0_seq k) (ε_seq k) (h_seq k) (w_seq k) (gradW_seq k) (p_w_seq k))
    (hw_E : ∀ k, ∀ t ∈ Set.Icc (ε_seq k) T0, ‖w_seq k t‖ ^ 2 ≤ E_w)
    (hw_G : ∀ k, ∫ t in Set.Ioo (ε_seq k) T0, ∫ x : Space3, gradNormSq (gradW_seq k) t x ≤ G_w)
    (hpV_mem : ∀ k, MemLp (fun tx : ℝ × Space3 => p_V_seq k tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo (ε_seq k) 1)).prod (volume : Measure Space3)))
    (hpV_riesz : ∀ k, ∀ᵐ t ∂(volume.restrict (Set.Ioo (ε_seq k) 1)),
      p_V_seq k t =ᵐ[volume] ns.rieszPressure (multiApproxFlux c θ cfg b t))
    (hpV_dist : ∀ k, ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo (ε_seq k) 1 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioo (ε_seq k) 1, ∫ x : Space3,
        (-inner ℝ ((V_H t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ l : Fin 3,
              multiApproxFlux c θ cfg b t x i l * partialDerivScalar l (fun y => η (t, y) i) x
          - p_V_seq k t x * divVec (fun y => η (t, y)) x) = 0)
    (huR_init : ∀ k, uR_seq k T0 = w_seq k T0 + V_H T0)
    (huR_cont : ∀ k, ContinuousOn (uR_seq k) (Set.Ici T0))
    (hgradR_mem : ∀ k, ∀ T' : ℝ, T0 < T' → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradR_seq k tx.1 tx.2 i) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (hgradR_weak : ∀ k, ∀ᵐ t ∂(volume.restrict (Set.Ioi T0)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradR_seq k t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR_seq k t).1 x) (partialDerivVec i η x)))
    (hpR_mem : ∀ k, ∀ T' : ℝ, T0 < T' →
      MemLp (fun tx : ℝ × Space3 => pR_seq k tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)))
    (huR_en : ∀ k, ∀ t : ℝ, T0 ≤ t →
      ‖uR_seq k t‖ ^ 2 + 2 * ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq (gradR_seq k) q x ≤ E_u)
    (huR_dist : ∀ k, ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi T0 ×ˢ (Set.univ : Set Space3) →
      ∫ t in Set.Ioi T0, ∫ x : Space3,
        (-inner ℝ ((uR_seq k t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
          - ∑ i : Fin 3, ∑ l : Fin 3,
              outerProd ((uR_seq k t).1 x) (mollify ker (h_seq k) (uR_seq k t).1 x) i l *
                partialDerivScalar l (fun y => η (t, y) i) x
          - pR_seq k t x * divVec (fun y => η (t, y)) x) = 0) :
    let u_seq : ℕ → ℝ → EnergySpace := fun k t => if t ≤ T0 then w_seq k t + V_H t else uR_seq k t
    ∃ (sub : ℕ → ℕ), StrictMono sub ∧
      ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
        (∀ t : ℝ, 0 < t → ∀ φ : EnergySpace,
          Filter.Tendsto (fun k => inner ℝ (u_seq (sub k) t) φ) Filter.atTop (nhds (inner ℝ (u t) φ))) ∧
        (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0)) ∧
        (∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T) ∧
        (∀ T : ℝ, 0 < T → ∀ i : Fin 3,
          MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T)) ∧
        IsWeakSpatialGrad u gradU ∧
        (∀ T : ℝ, 0 < T →
          MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) ∧
        SatisfiesDistributionalNS u p ∧
        SatisfiesLocalEnergyInequalityPos u gradU p := by
  dsimp only
  let u_seq : ℕ → ℝ → EnergySpace := fun k t => if t ≤ T0 then w_seq k t + V_H t else uR_seq k t
  let grad_seq : ℕ → ℝ → Space3 → Fin 3 → Space3 := fun k t =>
    if t ≤ T0 then fun x i => gradW_seq k t x i + multiGradV c θ cfg b t x i else gradR_seq k t
  let p_seq : ℕ → ℝ → Space3 → ℝ := fun k t => if t ≤ T0 then fun x => p_w_seq k t x + p_V_seq k t x else pR_seq k t
  -- Uniform constants independent of `k, δ, T`!
  let M0 : ℝ := Real.sqrt E_u
  let G0 : ℝ := (2 * G_w + 2 * G_V) + E_u / 2
  let W10 : ℝ := ns.C_GN * E_w ^ ((2 : ℝ) / 3) * G_w
  let V10 : ℝ := ns.C_GN * E_V ^ ((2 : ℝ) / 3) * G_V
  let UL10 : ℝ := ns.C_GN * (2 * E_w + 2 * E_V) ^ ((2 : ℝ) / 3) * (2 * G_w + 2 * G_V)
  let UR10 : ℝ := ns.C_GN * E_u ^ ((2 : ℝ) / 3) * (E_u / 2)
  let BF0 : ℝ := 32 * (W10 + V10) + UR10
  let P0 : ℝ := 32 * ns.C_CZ53 * (W10 + V10) + ns.C_CZ53 * UR10
  have hW10_nn : 0 ≤ W10 := by have := ns.C_GN_pos; positivity
  have hV10_nn : 0 ≤ V10 := by have := ns.C_GN_pos; positivity
  have hUL10_nn : 0 ≤ UL10 := by have := ns.C_GN_pos; positivity
  have hUR10_nn : 0 ≤ UR10 := by have := ns.C_GN_pos; positivity
  have hBF0_nn : 0 ≤ BF0 := by linarith
  have hP0_nn : 0 ≤ P0 := by have := ns.C_CZ53_pos; positivity
  have hM0_nn : 0 ≤ M0 := Real.sqrt_nonneg _
  rcases multiGradV_L2_and_weakGrad c θ cfg b V_H hV_ae with ⟨hgradV_mem, _, hgradV_weak⟩
  -- Per-`k` glued distributional equation and left-piece `L^{10/3}`/`L^{5/3}` bounds!
  have hgl_all : ∀ k, ∃ F_rep : ℝ → Space3 → Fin 3 → Fin 3 → ℝ,
      ContinuousOn (u_seq k) (Set.Ici (ε_seq k)) ∧
      (∀ t : ℝ, ε_seq k < t → ∀ i l : Fin 3, (fun x : Space3 => F_rep t x i l) =ᵐ[volume] fun x =>
        if t ≤ T0 then
          outerProd ((w_seq k t).1 x) (mollify ker (h_seq k) (w_seq k t).1 x) i l +
          outerProd ((w_seq k t).1 x) (multiApproxProfile c θ cfg b t x) i l +
          outerProd (multiApproxProfile c θ cfg b t x) ((w_seq k t).1 x) i l +
          outerProd (multiApproxProfile c θ cfg b t x) (multiApproxProfile c θ cfg b t x) i l
        else outerProd ((uR_seq k t).1 x) (mollify ker (h_seq k) (uR_seq k t).1 x) i l) ∧
      (∀ i l : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i l) 2
        ((volume.restrict (Set.Ioo (ε_seq k) T0)).prod (volume : Measure Space3))) ∧
      (∀ T' : ℝ, T0 < T' → ∀ i l : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep tx.1 tx.2 i l) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3))) ∧
      MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo (ε_seq k) T0)).prod (volume : Measure Space3)) ∧
      (∀ T' : ℝ, T0 < T' → MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3))) ∧
      (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioi (ε_seq k) ×ˢ (Set.univ : Set Space3) →
        ∫ t in Set.Ioi (ε_seq k), ∫ x : Space3,
          (-inner ℝ ((u_seq k t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
            - ∑ i : Fin 3, ∑ l : Fin 3, F_rep t x i l * partialDerivScalar l (fun y => η (t, y) i) x
            - p_seq k t x * divVec (fun y => η (t, y)) x) = 0) := fun k =>
    single_switched_glued_distributional_eq c hf θ ker cfg b V_H hV_ae hV_cont
      (hε_pos k) (hε_lt k) hT01 (hh_pos k) (w0_seq k) (w_seq k) (gradW_seq k) (p_w_seq k) (hreg k)
      (p_V_seq k) (hpV_mem k) (hpV_dist k) (uR_seq k) (pR_seq k) (huR_init k) (huR_cont k) (hpR_mem k) (huR_dist k)
  choose F_rep hu_cont hF_rep_ae hF_left_m hF_right_m hp_left_m hp_right_m hglued using hgl_all
  have hL_bds := fun k => left_piece_L103_and_L53_bounds c hf ns θ ker cfg b V_H hV_ae hV_cont
    hEV_nn hGV_nn hV_bd hgradV_bd (hε_pos k) (hε_lt k) hT01 (hh_pos k) hEw_nn hGw_nn
    (w0_seq k) (w_seq k) (gradW_seq k) (p_w_seq k) (hreg k) (hw_E k) (hw_G k)
    (p_V_seq k) (hpV_mem k) (hpV_riesz k)
  choose w_rep hw_rep_meas hw_rep_ae hw_L10 hw_L10_bd huL_L10 huL_L10_bd hFL_53 hpL_53 hpL_53_bd using hL_bds
  -- Uniform `L^∞`, `L²_grad`, weak grad, and `L^{5/3}` bounds on any extended strip `[δ', T']` with `0 < ε_k < δ' < T0 < T'`!
  have hu_norm_bd : ∀ k, ∀ t : ℝ, ε_seq k ≤ t → ‖u_seq k t‖ ≤ M0 := by
    intro k t ht
    have hsq : ‖u_seq k t‖ ^ 2 ≤ E_u := by
      dsimp only [u_seq]
      split_ifs with hle
      · have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (w_seq k t) (V_H t)) 2
        have h1 := hw_E k t ⟨ht, hle⟩
        have h2 := hV_bd t ⟨lt_of_lt_of_le (hε_pos k) ht, lt_of_le_of_lt hle hT01⟩
        nlinarith [sq_nonneg (‖w_seq k t‖ - ‖V_H t‖)]
      · have h1 := huR_en k t (le_of_not_ge hle)
        have hgnn : 0 ≤ ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq (gradR_seq k) q x :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
    have h2 := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (norm_nonneg _)] at h2
  have hstrip_bds : ∀ (δ' T' : ℝ), 0 < δ' → δ' < T0 → T0 < T' → ∀ k : ℕ, ε_seq k < δ' →
      let μ := (volume.restrict (Set.Ioo δ' T')).prod (volume : Measure Space3)
      (∀ᵐ t ∂(volume.restrict (Set.Ioo δ' T')),
        ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ x : Space3, inner ℝ (grad_seq k t x i) (η x) = -(∫ x : Space3, inner ℝ ((u_seq k t).1 x) (partialDerivVec i η x))) ∧
      (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 μ ∧
        ∫ tx : ℝ × Space3, ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ∂μ ≤ G0) ∧
      (∀ i l : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep k tx.1 tx.2 i l) ((5 : ℝ≥0∞) / 3) μ ∧
        ∫ tx : ℝ × Space3, |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3) ∂μ ≤ BF0) ∧
      MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μ ∧
      (∫ tx : ℝ × Space3, |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μ ≤ P0) := by
    intro δ' T' hδ' hδ'T0 hT0T' k hεk
    dsimp only
    let μ := (volume.restrict (Set.Ioo δ' T')).prod (volume : Measure Space3)
    let μL := (volume.restrict (Set.Ioo (ε_seq k) T0)).prod (volume : Measure Space3)
    let μL' := (volume.restrict (Set.Ioo δ' T0)).prod (volume : Measure Space3)
    let μR := (volume.restrict (Set.Ioo T0 T')).prod (volume : Measure Space3)
    have hμ_split : μ = μL' + μR := prod_measure_Ioo_split_at hδ'T0 hT0T'
    have hsubL' : μL' ≤ μL := Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hεk.le) le_rfl) le_rfl
    have hsubM : μL ≤ (volume.restrict (Set.Ioo (ε_seq k) 1)).prod (volume : Measure Space3) :=
      Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT01.le) le_rfl) le_rfl
    have hsubV : μL' ≤ (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3) :=
      Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hδ'.le hT01.le) le_rfl) le_rfl
    rcases right_piece_L103_and_L53_bounds hf ns ker hT0 hT0T' (hh_pos k) hEu_nn
      (uR_seq k) (gradR_seq k) (pR_seq k) (huR_cont k) (hgradR_mem k) (hgradR_weak k) (hpR_mem k)
      (huR_en k) (huR_dist k) with
      ⟨uR_rep, huR_rep_meas, huR_rep_ae, _, _, hFR_53, hpR_53, hpR_53_bd⟩
    -- 1. Weak gradient on `Ioo δ' T'`
    have hwg : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ' T')),
        ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ x : Space3, inner ℝ (grad_seq k t x i) (η x) = -(∫ x : Space3, inner ℝ ((u_seq k t).1 x) (partialDerivVec i η x)) := by
      rw [measure_Ioo_split_at hδ'T0 hT0T', ae_add_measure_iff]
      constructor
      · have hgw_sub : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ' T0)),
            ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ x : Space3, inner ℝ (gradW_seq k t x i) (η x) = -(∫ x : Space3, inner ℝ ((w_seq k t).1 x) (partialDerivVec i η x)) :=
          ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hεk.le hT01.le) le_rfl) (hreg k).weak_grad
        have hgw_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ' T0)), ∀ i : Fin 3, MemLp (fun x => gradW_seq k t x i) 2 volume := by
          rw [ae_all_iff]; intro i
          have hm := ((hreg k).grad_memLp2 i).mono_measure (le_trans hsubL' hsubM)
          have hint := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
          have hsm : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ' T0)), AEStronglyMeasurable (fun x => gradW_seq k t x i) volume := by
            filter_upwards [Measure.ae_ae_of_ae_prod hm.coeFn_toLp] with t ht
            exact ((Lp.stronglyMeasurable _).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
          filter_upwards [hint.prod_right_ae, hsm] with t h1 h2; exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
        have hgv_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ' T0)), ∀ i : Fin 3, MemLp (fun x => multiGradV c θ cfg b t x i) 2 volume := by
          rw [ae_all_iff]; intro i
          have hm := (hgradV_mem i).mono_measure hsubV
          have hint := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
          have hsm : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ' T0)), AEStronglyMeasurable (fun x => multiGradV c θ cfg b t x i) volume := by
            filter_upwards [Measure.ae_ae_of_ae_prod hm.coeFn_toLp] with t ht
            exact ((Lp.stronglyMeasurable _).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht
          filter_upwards [hint.prod_right_ae, hsm] with t h1 h2; exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
        filter_upwards [hgw_sub, hgw_sl, hgv_sl, ae_restrict_mem measurableSet_Ioo] with t htw hgw hgv ht i η hη
        dsimp only [grad_seq, u_seq]; simp only [ht.2.le, ↓reduceIte]
        have hη_L2 : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
        have hpd_L2 : MemLp (partialDerivVec i η) 2 volume := by
          have hc : Continuous (partialDerivVec i η) :=
            (ContinuousLinearMap.apply ℝ Space3 (basis3 i)).continuous.comp (hη.1.continuous_fderiv (by simp))
          have hs : HasCompactSupport (partialDerivVec i η) :=
            HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => by
              by_contra hnot
              have h0 : η =ᶠ[𝓝 x] 0 := by
                filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
                exact image_eq_zero_of_notMem_tsupport hy
              exact hx (by simp [partialDerivVec, h0.fderiv_eq])
          exact hc.memLp_of_hasCompactSupport hs
        have hi1 : Integrable (fun x : Space3 => inner ℝ (gradW_seq k t x i) (η x)) :=
          (L2.integrable_inner ((hgw i).toLp _) (hη_L2.toLp _)).congr (by
            filter_upwards [(hgw i).coeFn_toLp, hη_L2.coeFn_toLp] with x h1 h2; rw [h1, h2])
        have hi2 : Integrable (fun x : Space3 => inner ℝ (multiGradV c θ cfg b t x i) (η x)) :=
          (L2.integrable_inner ((hgv i).toLp _) (hη_L2.toLp _)).congr (by
            filter_upwards [(hgv i).coeFn_toLp, hη_L2.coeFn_toLp] with x h1 h2; rw [h1, h2])
        have hi3 : Integrable (fun x : Space3 => inner ℝ ((w_seq k t).1 x) (partialDerivVec i η x)) :=
          (L2.integrable_inner (w_seq k t).1 (hpd_L2.toLp _)).congr (by filter_upwards [hpd_L2.coeFn_toLp] with x hx; rw [hx])
        have hi4 : Integrable (fun x : Space3 => inner ℝ ((V_H t).1 x) (partialDerivVec i η x)) :=
          (L2.integrable_inner (V_H t).1 (hpd_L2.toLp _)).congr (by filter_upwards [hpd_L2.coeFn_toLp] with x hx; rw [hx])
        have hadd_r : ∫ x : Space3, inner ℝ ((w_seq k t + V_H t).1 x) (partialDerivVec i η x) =
            (∫ x : Space3, inner ℝ ((w_seq k t).1 x) (partialDerivVec i η x)) +
            (∫ x : Space3, inner ℝ ((V_H t).1 x) (partialDerivVec i η x)) := by
          rw [← integral_add hi3 hi4]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (w_seq k t).1 (V_H t).1] with x hx
          change inner ℝ (((w_seq k t).1 + (V_H t).1) x) _ = _; rw [hx, Pi.add_apply, inner_add_left]
        simp_rw [inner_add_left]
        rw [integral_add hi1 hi2, htw i η hη, hgradV_weak t (lt_trans hδ' ht.1) i η hη, hadd_r]; ring
      · have hgr_sub : ∀ᵐ t ∂(volume.restrict (Set.Ioo T0 T')),
            ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ x : Space3, inner ℝ (gradR_seq k t x i) (η x) = -(∫ x : Space3, inner ℝ ((uR_seq k t).1 x) (partialDerivVec i η x)) :=
          ae_mono (Measure.restrict_mono (fun _ h => h.1 : Set.Ioo T0 T' ⊆ Set.Ioi T0) le_rfl) (hgradR_weak k)
        filter_upwards [hgr_sub, ae_restrict_mem measurableSet_Ioo] with t htr ht i η hη
        dsimp only [grad_seq, u_seq]; simp only [not_le.mpr ht.1, ↓reduceIte]; exact htr i η hη
    -- 2. `L²` gradient bound on `μ = μL' + μR`
    have hg_bd : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 μ ∧
        ∫ tx : ℝ × Space3, ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ∂μ ≤ G0 := by
      intro i
      have hmL : MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 μL' := by
        refine ((((hreg k).grad_memLp2 i).mono_measure (le_trans hsubL' hsubM)).add
          ((hgradV_mem i).mono_measure hsubV)).ae_eq ?_
        dsimp only [μL']; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        dsimp only [grad_seq, Pi.add_apply]; simp only [htx.1.2.le, ↓reduceIte]
      have hmR : MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 μR := by
        refine (hgradR_mem k T' hT0T' i).ae_eq ?_
        rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        simp only [grad_seq, not_le.mpr htx.1.1, ↓reduceIte]
      have hm_all : MemLp (fun tx : ℝ × Space3 => grad_seq k tx.1 tx.2 i) 2 μ := by
        rw [hμ_split]; exact hmL.add_measure hmR
      refine ⟨hm_all, ?_⟩
      have hiL := (memLp_two_iff_integrable_sq_norm hmL.aestronglyMeasurable).mp hmL
      have hiR := (memLp_two_iff_integrable_sq_norm hmR.aestronglyMeasurable).mp hmR
      rw [hμ_split, integral_add_measure hiL hiR]
      have hbdL : ∫ tx, ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ∂μL' ≤ 2 * G_w + 2 * G_V := by
        have hW : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradW_seq k) tx.1 tx.2) μL :=
          integrable_finsetSum _ fun r _ => (memLp_two_iff_integrable_sq_norm (((hreg k).grad_memLp2 r).mono_measure hsubM).aestronglyMeasurable).mp
            (((hreg k).grad_memLp2 r).mono_measure hsubM)
        have hV : Integrable (fun tx : ℝ × Space3 => gradNormSq (multiGradV c θ cfg b) tx.1 tx.2)
            ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure Space3)) :=
          integrable_finsetSum _ fun r _ => (memLp_two_iff_integrable_sq_norm (hgradV_mem r).aestronglyMeasurable).mp (hgradV_mem r)
        have hdom : Integrable (fun tx : ℝ × Space3 =>
            2 * gradNormSq (gradW_seq k) tx.1 tx.2 + 2 * gradNormSq (multiGradV c θ cfg b) tx.1 tx.2) μL' :=
          ((hW.mono_measure hsubL').const_mul 2).add ((hV.mono_measure hsubV).const_mul 2)
        have hle1 : ∫ tx, ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ∂μL' ≤
            ∫ tx, (2 * gradNormSq (gradW_seq k) tx.1 tx.2 + 2 * gradNormSq (multiGradV c θ cfg b) tx.1 tx.2) ∂μL' := by
          refine integral_mono_ae hiL hdom ?_
          dsimp only [μL']; rw [Measure.restrict_prod_eq_prod_univ]
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
          dsimp only [grad_seq]; simp only [htx.1.2.le, ↓reduceIte]
          have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (gradW_seq k tx.1 tx.2 i) (multiGradV c θ cfg b tx.1 tx.2 i)) 2
          have h1 : ‖gradW_seq k tx.1 tx.2 i‖ ^ 2 ≤ gradNormSq (gradW_seq k) tx.1 tx.2 :=
            Finset.single_le_sum (f := fun r => ‖gradW_seq k tx.1 tx.2 r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          have h2 : ‖multiGradV c θ cfg b tx.1 tx.2 i‖ ^ 2 ≤ gradNormSq (multiGradV c θ cfg b) tx.1 tx.2 :=
            Finset.single_le_sum (f := fun r => ‖multiGradV c θ cfg b tx.1 tx.2 r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          nlinarith [sq_nonneg (‖gradW_seq k tx.1 tx.2 i‖ - ‖multiGradV c θ cfg b tx.1 tx.2 i‖)]
        rw [integral_add ((hW.mono_measure hsubL').const_mul 2) ((hV.mono_measure hsubV).const_mul 2),
          integral_const_mul, integral_const_mul] at hle1
        have hWle : ∫ tx, gradNormSq (gradW_seq k) tx.1 tx.2 ∂μL' ≤ G_w :=
          le_trans (integral_mono_measure hsubL' (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hW)
            (by rw [integral_prod _ hW]; exact hw_G k)
        have hVle : ∫ tx, gradNormSq (multiGradV c θ cfg b) tx.1 tx.2 ∂μL' ≤ G_V :=
          le_trans (integral_mono_measure hsubV (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hV)
            (by rw [integral_prod _ hV]; exact hgradV_bd)
        linarith
      have hbdR : ∫ tx, ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ∂μR ≤ E_u / 2 := by
        have hRint : Integrable (fun tx : ℝ × Space3 => gradNormSq (gradR_seq k) tx.1 tx.2) μR :=
          integrable_finsetSum _ fun r _ => (memLp_two_iff_integrable_sq_norm (hgradR_mem k T' hT0T' r).aestronglyMeasurable).mp (hgradR_mem k T' hT0T' r)
        have hle1 : ∫ tx, ‖grad_seq k tx.1 tx.2 i‖ ^ 2 ∂μR ≤ ∫ tx, gradNormSq (gradR_seq k) tx.1 tx.2 ∂μR := by
          refine integral_mono_ae hiR hRint ?_
          dsimp only [μR]; rw [Measure.restrict_prod_eq_prod_univ]
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
          dsimp only [grad_seq]; simp only [not_le.mpr htx.1.1, ↓reduceIte]
          exact Finset.single_le_sum (f := fun r => ‖gradR_seq k tx.1 tx.2 r‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [integral_prod _ hRint] at hle1
        have h1 := huR_en k T' hT0T'.le
        nlinarith [sq_nonneg ‖uR_seq k T'‖]
      dsimp only [G0]; linarith
    -- 3. `L^{5/3}` flux bound on `μ = μL' + μR`
    have h53_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
    have h53_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
    have h53_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
    have hF_bd : ∀ i l : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep k tx.1 tx.2 i l) ((5 : ℝ≥0∞) / 3) μ ∧
        ∫ tx : ℝ × Space3, |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3) ∂μ ≤ BF0 := by
      intro i l
      have haeL : (fun tx : ℝ × Space3 =>
          outerProd (w_rep k tx.1 tx.2) (mollify ker (h_seq k) (w_seq k tx.1).1 tx.2) i l +
          outerProd (w_rep k tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i l +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep k tx.1 tx.2) i l +
          outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i l) =ᵐ[μL]
          fun tx => F_rep k tx.1 tx.2 i l :=
        ae_prod_of_ae_slices measurableSet_Ioo (hFL_53 k i l).1.aestronglyMeasurable
          (hF_left_m k i l).aestronglyMeasurable fun t ht => by
            filter_upwards [hw_rep_ae k t (Set.Ioo_subset_Icc_self ht), hF_rep_ae k t ht.1 i l] with x h1 h2
            rw [h2]; simp [ht.2.le, h1]
      have haeR : (fun tx : ℝ × Space3 =>
          outerProd (uR_rep tx.1 tx.2) (mollify ker (h_seq k) (uR_seq k tx.1).1 tx.2) i l) =ᵐ[μR]
          fun tx => F_rep k tx.1 tx.2 i l :=
        ae_prod_of_ae_slices measurableSet_Ioo (hFR_53 i l).1.aestronglyMeasurable
          (hF_right_m k T' hT0T' i l).aestronglyMeasurable fun t ht => by
            filter_upwards [huR_rep_ae t (Set.Ioo_subset_Icc_self ht), hF_rep_ae k t (lt_trans (hε_lt k) ht.1) i l] with x h1 h2
            rw [h2]; simp [not_le.mpr ht.1, h1]
      have hmL_full : MemLp (fun tx : ℝ × Space3 => F_rep k tx.1 tx.2 i l) ((5 : ℝ≥0∞) / 3) μL :=
        (hFL_53 k i l).1.ae_eq haeL
      have hmL' : MemLp (fun tx : ℝ × Space3 => F_rep k tx.1 tx.2 i l) ((5 : ℝ≥0∞) / 3) μL' :=
        hmL_full.mono_measure hsubL'
      have hmR : MemLp (fun tx : ℝ × Space3 => F_rep k tx.1 tx.2 i l) ((5 : ℝ≥0∞) / 3) μR :=
        (hFR_53 i l).1.ae_eq haeR
      have hm_all : MemLp (fun tx : ℝ × Space3 => F_rep k tx.1 tx.2 i l) ((5 : ℝ≥0∞) / 3) μ := by
        rw [hμ_split]; exact hmL'.add_measure hmR
      refine ⟨hm_all, ?_⟩
      have hiL_full : Integrable (fun tx : ℝ × Space3 => |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3)) μL := by
        have h := (integrable_norm_rpow_iff hmL_full.aestronglyMeasurable h53_ne0 h53_neT).mpr hmL_full
        simpa only [h53_toReal, Real.norm_eq_abs] using h
      have hiL' : Integrable (fun tx : ℝ × Space3 => |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3)) μL' :=
        hiL_full.mono_measure hsubL'
      have hiR : Integrable (fun tx : ℝ × Space3 => |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3)) μR := by
        have h := (integrable_norm_rpow_iff hmR.aestronglyMeasurable h53_ne0 h53_neT).mpr hmR
        simpa only [h53_toReal, Real.norm_eq_abs] using h
      rw [hμ_split, integral_add_measure hiL' hiR]
      have h1 : ∫ tx, |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3) ∂μL' ≤ 32 * (W10 + V10) := by
        refine le_trans (integral_mono_measure hsubL' (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hiL_full) ?_
        have hcongr : ∫ tx, |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3) ∂μL =
            ∫ tx, |outerProd (w_rep k tx.1 tx.2) (mollify ker (h_seq k) (w_seq k tx.1).1 tx.2) i l +
              outerProd (w_rep k tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i l +
              outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (w_rep k tx.1 tx.2) i l +
              outerProd (multiApproxProfile c θ cfg b tx.1 tx.2) (multiApproxProfile c θ cfg b tx.1 tx.2) i l| ^ ((5 : ℝ) / 3) ∂μL :=
          integral_congr_ae (by filter_upwards [haeL] with tx htx; rw [htx])
        rw [hcongr]; exact (hFL_53 k i l).2
      have h2 : ∫ tx, |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3) ∂μR ≤ UR10 := by
        have hcongr : ∫ tx, |F_rep k tx.1 tx.2 i l| ^ ((5 : ℝ) / 3) ∂μR =
            ∫ tx, |outerProd (uR_rep tx.1 tx.2) (mollify ker (h_seq k) (uR_seq k tx.1).1 tx.2) i l| ^ ((5 : ℝ) / 3) ∂μR :=
          integral_congr_ae (by filter_upwards [haeR] with tx htx; rw [htx])
        rw [hcongr]; exact (hFR_53 i l).2
      dsimp only [BF0]; linarith
    -- 4. `L^{5/3}` pressure bound on `μ = μL' + μR`
    have hp_bd : MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μ ∧
        ∫ tx : ℝ × Space3, |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μ ≤ P0 := by
      have haeL : (fun tx : ℝ × Space3 => p_w_seq k tx.1 tx.2 + p_V_seq k tx.1 tx.2) =ᵐ[μL]
          fun tx => p_seq k tx.1 tx.2 := by
        dsimp only [μL]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        dsimp only [p_seq]; simp only [htx.1.2.le, ↓reduceIte]
      have haeR : (fun tx : ℝ × Space3 => pR_seq k tx.1 tx.2) =ᵐ[μR]
          fun tx => p_seq k tx.1 tx.2 := by
        dsimp only [μR]; rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
        dsimp only [p_seq]; simp only [not_le.mpr htx.1.1, ↓reduceIte]
      have hmL_full : MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μL :=
        (hpL_53 k).ae_eq haeL
      have hmL' : MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μL' :=
        hmL_full.mono_measure hsubL'
      have hmR : MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μR :=
        hpR_53.ae_eq haeR
      have hm_all : MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) ((5 : ℝ≥0∞) / 3) μ := by
        rw [hμ_split]; exact hmL'.add_measure hmR
      refine ⟨hm_all, ?_⟩
      have hiL_full : Integrable (fun tx : ℝ × Space3 => |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3)) μL := by
        have h := (integrable_norm_rpow_iff hmL_full.aestronglyMeasurable h53_ne0 h53_neT).mpr hmL_full
        simpa only [h53_toReal, Real.norm_eq_abs] using h
      have hiL' : Integrable (fun tx : ℝ × Space3 => |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3)) μL' :=
        hiL_full.mono_measure hsubL'
      have hiR : Integrable (fun tx : ℝ × Space3 => |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3)) μR := by
        have h := (integrable_norm_rpow_iff hmR.aestronglyMeasurable h53_ne0 h53_neT).mpr hmR
        simpa only [h53_toReal, Real.norm_eq_abs] using h
      rw [hμ_split, integral_add_measure hiL' hiR]
      have h1 : ∫ tx, |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μL' ≤ 32 * ns.C_CZ53 * (W10 + V10) := by
        refine le_trans (integral_mono_measure hsubL' (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hiL_full) ?_
        have hcongr : ∫ tx, |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μL =
            ∫ tx, |p_w_seq k tx.1 tx.2 + p_V_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μL :=
          integral_congr_ae (by filter_upwards [haeL] with tx htx; rw [htx])
        rw [hcongr]; exact hpL_53_bd k
      have h2 : ∫ tx, |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μR ≤ ns.C_CZ53 * UR10 := by
        have hcongr : ∫ tx, |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μR =
            ∫ tx, |pR_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3) ∂μR :=
          integral_congr_ae (by filter_upwards [haeR] with tx htx; rw [htx])
        rw [hcongr]; exact hpR_53_bd
      dsimp only [P0]; linarith
    exact ⟨hwg, hg_bd, hF_bd, hp_bd.1, hp_bd.2⟩
  -- Apply `ns.leray_hopf_compactness`!
  refine ns.leray_hopf_compactness u_seq grad_seq p_seq ?_ ?_ ?_ ?_
  · -- (H1): strip bounds + equicontinuity on every `[δ, T]` (`0 < δ < T`)
    intro δ T hδ hδT
    let δ' : ℝ := min δ (T0 / 2)
    let T' : ℝ := max T (T0 + 1)
    have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
    have hδ'T0 : δ' < T0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hT0T' : T0 < T' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hT_le : T ≤ T' := le_max_left _ _
    have hsub_st : (volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3) ≤
        (volume.restrict (Set.Ioo δ' T')).prod (volume : Measure Space3) :=
      Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hδ'_le hT_le) le_rfl) le_rfl
    rcases (Filter.eventually_atTop.mp (hε_zero.eventually (Iio_mem_nhds hδ'_pos))) with ⟨K0, hK0⟩
    refine ⟨K0, ?_, ?_, ⟨M0, ?_⟩, ⟨G0, ?_⟩, ⟨P0, ?_⟩, ?_⟩
    · intro k hk φ
      exact ((continuous_id.inner continuous_const).comp_continuousOn
        ((hu_cont k).mono fun t ht => le_trans (hK0 k hk).le (le_trans hδ'_le ht.1)))
    · intro k hk
      exact ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hδ'_le hT_le) le_rfl)
        (hstrip_bds δ' T' hδ'_pos hδ'T0 hT0T' k (hK0 k hk)).1
    · intro k hk t ht
      exact hu_norm_bd k t (le_trans (hK0 k hk).le (le_trans hδ'_le ht.1))
    · intro k hk i
      have hb := (hstrip_bds δ' T' hδ'_pos hδ'T0 hT0T' k (hK0 k hk)).2.1 i
      refine ⟨hb.1.mono_measure hsub_st, ?_⟩
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      exact le_trans (integral_mono_measure hsub_st (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm hb.1.aestronglyMeasurable).mp hb.1)) hb.2
    · intro k hk
      have hb := (hstrip_bds δ' T' hδ'_pos hδ'T0 hT0T' k (hK0 k hk)).2.2.2
      refine ⟨hb.1.mono_measure hsub_st, ?_⟩
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      have h53_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
      have h53_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
      have h53_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
      have hi : Integrable (fun tx : ℝ × Space3 => |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3))
          ((volume.restrict (Set.Ioo δ' T')).prod (volume : Measure Space3)) := by
        have h := (integrable_norm_rpow_iff hb.1.aestronglyMeasurable h53_ne0 h53_neT).mpr hb.1
        simpa only [h53_toReal, Real.norm_eq_abs] using h
      exact le_trans (integral_mono_measure hsub_st
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hi) hb.2
    · -- Equicontinuity on `[δ, T]` via `switched_equicontinuity_modulus` on `[δ', T']`!
      intro η hη ε_eq hε_eq
      rcases switched_equicontinuity_modulus hf hδ'_pos hδ'T0 hT0T' hM0_nn hBF0_nn hP0_nn η hη with
        ⟨C1, C2, hC1_nn, hC2_nn, hmod⟩
      let ρ_eq : ℝ := min (ε_eq / (2 * (C1 + 1))) ((ε_eq / (2 * (C2 + 1))) ^ ((5 : ℝ) / 2))
      have hρ_pos : 0 < ρ_eq := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
      refine ⟨ρ_eq, hρ_pos, fun k hk s hs t ht hst => ?_⟩
      have hεk := hK0 k hk
      have hb := hstrip_bds δ' T' hδ'_pos hδ'T0 hT0T' k hεk
      have hμ_sp := prod_measure_Ioo_split_at hδ'T0 hT0T'
      have hsubL' : (volume.restrict (Set.Ioo δ' T0)).prod (volume : Measure Space3) ≤
          (volume.restrict (Set.Ioo (ε_seq k) T0)).prod (volume : Measure Space3) :=
        Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hεk.le) le_rfl) le_rfl
      have hF_m2 : ∀ i l : Fin 3, MemLp (fun tx : ℝ × Space3 => F_rep k tx.1 tx.2 i l) 2
          ((volume.restrict (Set.Ioo δ' T')).prod (volume : Measure Space3)) := fun i l => by
        rw [hμ_sp]; exact ((hF_left_m k i l).mono_measure hsubL').add_measure (hF_right_m k T' hT0T' i l)
      have hp_m2 : MemLp (fun tx : ℝ × Space3 => p_seq k tx.1 tx.2) 2
          ((volume.restrict (Set.Ioo δ' T')).prod (volume : Measure Space3)) := by
        rw [hμ_sp]; exact ((hp_left_m k).mono_measure hsubL').add_measure (hp_right_m k T' hT0T')
      have hdist_k : ∀ Ψ : ℝ × Space3 → Space3, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
          tsupport Ψ ⊆ Set.Ioo δ' T' ×ˢ (Set.univ : Set Space3) →
          ∫ q in Set.Ioo δ' T', ∫ x : Space3,
            (-inner ℝ ((u_seq k q).1 x) (timeDerivVec Ψ q x + laplacianVec (fun y => Ψ (q, y)) x)
              - ∑ i : Fin 3, ∑ l : Fin 3, F_rep k q x i l * partialDerivScalar l (fun y => Ψ (q, y) i) x
              - p_seq k q x * divVec (fun y => Ψ (q, y)) x) = 0 := by
        intro Ψ h1 h2 h3
        have h_oi := hglued k Ψ h1 h2 (Set.Subset.trans h3 (Set.prod_mono (fun q hq => lt_trans hεk hq.1) Set.Subset.rfl))
        rw [← h_oi]
        refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          (fun q hq => lt_trans hεk hq.1) (Filter.Eventually.of_forall fun q hq => ?_)).symm
        have hz : ∀ x : Space3,
            (-inner ℝ ((u_seq k q).1 x) (timeDerivVec Ψ q x + laplacianVec (fun y => Ψ (q, y)) x)
              - ∑ i : Fin 3, ∑ l : Fin 3, F_rep k q x i l * partialDerivScalar l (fun y => Ψ (q, y) i) x
              - p_seq k q x * divVec (fun y => Ψ (q, y)) x) = 0 := fun x => by
          have hnot : (q, x) ∉ tsupport Ψ := fun hm => hq.2 (h3 hm).1
          have hloc : Ψ =ᶠ[𝓝 (q, x)] 0 := by
            filter_upwards [(isClosed_tsupport Ψ).isOpen_compl.mem_nhds hnot] with r hr
            exact image_eq_zero_of_notMem_tsupport hr
          have ht0 : timeDerivVec Ψ q x = 0 := by
            unfold timeDerivVec
            have hl : (fun r : ℝ => Ψ (r, x)) =ᶠ[𝓝 q] 0 :=
              (continuous_id.prodMk continuous_const).continuousAt.eventually hloc
            rw [hl.deriv_eq]; simp
          have hsp : (fun y : Space3 => Ψ (q, y)) =ᶠ[𝓝 x] 0 :=
            (continuous_const.prodMk continuous_id).continuousAt.eventually hloc
          have hpd0 : ∀ i l : Fin 3, partialDerivScalar l (fun y => Ψ (q, y) i) x = 0 := fun i l => by
            have hc : (fun y : Space3 => Ψ (q, y) i) =ᶠ[𝓝 x] 0 := hsp.mono fun y hy => by
              simpa using congrArg (fun v : Space3 => v i) hy
            simp [partialDerivScalar, hc.fderiv_eq]
          have hlap0 : laplacianVec (fun y => Ψ (q, y)) x = 0 := by
            ext i; change ∑ l : Fin 3, partialDerivScalar l (fun z => partialDerivScalar l (fun y => Ψ (q, y) i) z) x = 0
            refine Finset.sum_eq_zero fun l _ => ?_
            have hz1 : (fun z : Space3 => partialDerivScalar l (fun y => Ψ (q, y) i) z) =ᶠ[𝓝 x] 0 := by
              filter_upwards [hsp.eventually_nhds] with z hz
              have hc : (fun y : Space3 => Ψ (q, y) i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
                simpa using congrArg (fun v : Space3 => v i) hy
              simp [partialDerivScalar, hc.fderiv_eq]
            rw [partialDerivScalar, hz1.fderiv_eq]; simp
          have hdiv0 : divVec (fun y => Ψ (q, y)) x = 0 := Finset.sum_eq_zero fun i _ => hpd0 i i
          simp [ht0, hlap0, hpd0, hdiv0]
        simp_rw [hz, integral_zero]
      have hle := hmod (u_seq k) (F_rep k) (p_seq k)
        ((hu_cont k).mono fun q hq => le_trans hεk.le hq.1)
        (fun q hq => hu_norm_bd k q (le_trans hεk.le hq.1))
        hF_m2 (fun i l => (hb.2.2.1 i l).1) (fun i l => (hb.2.2.1 i l).2)
        hp_m2 hb.2.2.2.1 hb.2.2.2.2 hdist_k
        s ⟨le_trans hδ'_le hs.1, le_trans hs.2 hT_le⟩
        t ⟨le_trans hδ'_le ht.1, le_trans ht.2 hT_le⟩
      have h1 : C1 * |s - t| < ε_eq / 2 := by
        have hst1 : |s - t| < ε_eq / (2 * (C1 + 1)) := lt_of_lt_of_le hst (min_le_left _ _)
        have hpos1 : (0 : ℝ) < C1 + 1 := by linarith
        calc C1 * |s - t| ≤ (C1 + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (C1 + 1) * (ε_eq / (2 * (C1 + 1))) := mul_lt_mul_of_pos_left hst1 hpos1
          _ = ε_eq / 2 := by field_simp [hpos1.ne']
      have h2 : C2 * |s - t| ^ ((2 : ℝ) / 5) < ε_eq / 2 := by
        have hst2 : |s - t| < (ε_eq / (2 * (C2 + 1))) ^ ((5 : ℝ) / 2) := lt_of_lt_of_le hst (min_le_right _ _)
        have hpos2 : (0 : ℝ) < C2 + 1 := by linarith
        have hrpow : |s - t| ^ ((2 : ℝ) / 5) ≤ ε_eq / (2 * (C2 + 1)) := by
          have h := Real.rpow_le_rpow (abs_nonneg _) hst2.le (by norm_num : (0 : ℝ) ≤ 2 / 5)
          rwa [← Real.rpow_mul (by positivity), show ((5 : ℝ) / 2) * ((2 : ℝ) / 5) = 1 by norm_num, Real.rpow_one] at h
        calc C2 * |s - t| ^ ((2 : ℝ) / 5) ≤ C2 * (ε_eq / (2 * (C2 + 1))) := mul_le_mul_of_nonneg_left hrpow hC2_nn
          _ < (C2 + 1) * (ε_eq / (2 * (C2 + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε_eq / 2 := by field_simp [hpos2.ne']
      linarith
  · -- (H2): uniform-in-`δ` bounds `M0, G0, P0`!
    intro T hT
    refine ⟨M0, G0, P0, fun δ hδ hδT => ?_⟩
    let δ' : ℝ := min δ (T0 / 2)
    let T' : ℝ := max T (T0 + 1)
    have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
    have hδ'T0 : δ' < T0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hT0T' : T0 < T' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hT_le : T ≤ T' := le_max_left _ _
    have hsub_st : (volume.restrict (Set.Ioo δ T)).prod (volume : Measure Space3) ≤
        (volume.restrict (Set.Ioo δ' T')).prod (volume : Measure Space3) :=
      Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hδ'_le hT_le) le_rfl) le_rfl
    rcases (Filter.eventually_atTop.mp (hε_zero.eventually (Iio_mem_nhds hδ'_pos))) with ⟨K0, hK0⟩
    refine ⟨K0, fun k hk => ?_⟩
    have hb := hstrip_bds δ' T' hδ'_pos hδ'T0 hT0T' k (hK0 k hk)
    refine ⟨fun t ht => hu_norm_bd k t (le_trans (hK0 k hk).le (le_trans hδ'_le ht.1)), fun i => ?_, ?_⟩
    · rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      exact le_trans (integral_mono_measure hsub_st (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm (hb.2.1 i).1.aestronglyMeasurable).mp (hb.2.1 i).1)) (hb.2.1 i).2
    · rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      have h53_ne0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
      have h53_neT : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by simp [ENNReal.div_eq_top]
      have h53_toReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
      have hi : Integrable (fun tx : ℝ × Space3 => |p_seq k tx.1 tx.2| ^ ((5 : ℝ) / 3))
          ((volume.restrict (Set.Ioo δ' T')).prod (volume : Measure Space3)) := by
        have h := (integrable_norm_rpow_iff hb.2.2.2.1.aestronglyMeasurable h53_ne0 h53_neT).mpr hb.2.2.2.1
        simpa only [h53_toReal, Real.norm_eq_abs] using h
      exact le_trans (integral_mono_measure hsub_st
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hi) hb.2.2.2.2
  · -- (H3): distributional NS residual → 0
    intro η hη_sm hη_supp hη_tsupp
    rcases exists_Ioo_strip_of_tsupport_Ioi hT0 hη_supp hη_tsupp with ⟨δ, T, hδ, hδT0, hT0T, hη_strip⟩
    -- Uniform bound `B_η` on `|∂_l η_i|`
    have hex_B : ∃ B_η : ℝ, 0 ≤ B_η ∧ ∀ i l : Fin 3, ∀ t x, |partialDerivScalar l (fun y => η (t, y) i) x| ≤ B_η := by
      have hex : ∀ i l : Fin 3, ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, |partialDerivScalar l (fun y => η (t, y) i) x| ≤ B := by
        intro i l
        have hc : Continuous (fun tx : ℝ × Space3 => partialDerivScalar l (fun y => η (tx.1, y) i) tx.2) := by
          have heq : (fun tx : ℝ × Space3 => partialDerivScalar l (fun y => η (tx.1, y) i) tx.2) =
              fun tx => fderiv ℝ (fun p => η p i) tx ((0 : ℝ), basis3 l) := funext fun ⟨s, x⟩ => by
            unfold partialDerivScalar
            have hf_i : ContDiff ℝ ∞ (fun p : ℝ × Space3 => η p i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη_sm
            have hcomp := (hf_i.differentiable (by simp) (s, x)).hasFDerivAt.comp x
              ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
            change fderiv ℝ ((fun p : ℝ × Space3 => η p i) ∘ fun y : Space3 => (s, y)) x (basis3 l) = _
            rw [hcomp.fderiv]; rfl
          rw [heq]
          exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 l)).continuous.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη_sm).continuous_fderiv (by simp))
        rcases hη_supp.isCompact.exists_bound_of_continuousOn hc.continuousOn with ⟨B0, hB0⟩
        refine ⟨max B0 0, le_max_right _ _, fun t x => ?_⟩
        by_cases hm : (t, x) ∈ tsupport η
        · have h := hB0 (t, x) hm; rw [Real.norm_eq_abs] at h; exact le_trans h (le_max_left _ _)
        · have hloc : η =ᶠ[𝓝 (t, x)] 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hm] with r hr
            exact image_eq_zero_of_notMem_tsupport hr
          have hsp : (fun y : Space3 => η (t, y) i) =ᶠ[𝓝 x] 0 :=
            ((continuous_const.prodMk continuous_id).continuousAt.eventually hloc).mono fun y hy => by
              simpa using congrArg (fun v : Space3 => v i) hy
          simp [partialDerivScalar, hsp.fderiv_eq]
      choose B_il hB_nn hB_bd using hex
      refine ⟨∑ i : Fin 3, ∑ l : Fin 3, B_il i l, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB_nn _ _,
        fun i l t x => le_trans (hB_bd i l t x) (le_trans (Finset.single_le_sum (fun r _ => hB_nn i r) (Finset.mem_univ l))
          (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun s _ => hB_nn r s) (Finset.mem_univ i)))⟩
    rcases hex_B with ⟨B_η, hBη_nn, hBη_bd⟩
    let C_dist : ℝ := 9 * B_η * (Real.sqrt (E_w * G_w) + Real.sqrt ((T - T0) * E_u * (E_u / 2)))
    rw [Metric.tendsto_nhds]
    intro ε0 hε0
    have hlim : Filter.Tendsto (fun k => C_dist * h_seq k) Filter.atTop (nhds 0) := by
      simpa using hh_zero.const_mul C_dist
    filter_upwards [hε_zero.eventually (Iio_mem_nhds hδ), hlim.eventually (Iio_mem_nhds hε0)] with k hkδ hklt
    rw [Real.dist_eq, sub_zero]
    rcases right_piece_L103_and_L53_bounds hf ns ker hT0 hT0T (hh_pos k) hEu_nn
      (uR_seq k) (gradR_seq k) (pR_seq k) (huR_cont k) (hgradR_mem k) (hgradR_weak k) (hpR_mem k)
      (huR_en k) (huR_dist k) with ⟨uR_rep, _, huR_rep_ae, huR_L10, _, _, _, _⟩
    have hpL_m2 : MemLp (fun tx : ℝ × Space3 => p_w_seq k tx.1 tx.2 + p_V_seq k tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo (ε_seq k) T0)).prod (volume : Measure Space3)) := by
      refine (hp_left_m k).ae_eq ?_
      rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
      dsimp only [p_seq]; simp only [htx.1.2.le, ↓reduceIte]
    have hgl_k := hglued k η hη_sm hη_supp
      (Set.Subset.trans hη_strip (Set.prod_mono (fun q hq => lt_trans hkδ hq.1) Set.Subset.rfl))
    have hbd := switched_distributional_error_bound c θ ker cfg b V_H hV_ae hV_cont
      hδ hδT0 hT01 hT0T hBη_nn hEw_nn hGw_nn hEu_nn η hη_sm hη_supp hη_strip hBη_bd
      (hε_pos k) hkδ (hh_pos k) (w0_seq k) (w_seq k) (gradW_seq k) (p_w_seq k) (hreg k)
      (hw_E k) (hw_G k) (p_V_seq k) (uR_seq k) (gradR_seq k) (pR_seq k) (huR_cont k)
      (hgradR_mem k) (hgradR_weak k) (huR_en k) (w_rep k) (hw_rep_ae k) (hw_L10 k) (huL_L10 k)
      uR_rep huR_rep_ae huR_L10 (F_rep k) (hF_rep_ae k) (hF_left_m k) (hF_right_m k T hT0T)
      hpL_m2 (hpR_mem k T hT0T) hgl_k
    exact lt_of_le_of_lt hbd hklt
  · -- (H4): local energy inequality residual `≤ δ_tol` eventually!
    intro φ hφ_sm hφ_supp hφ_tsupp _hφ_nn δ_tol hδ_tol
    rcases exists_Ioo_strip_of_tsupport_Ioi hT0 hφ_supp hφ_tsupp with ⟨δ, T, hδ, hδT0, hT0T, hφ_strip⟩
    rcases scalar_test_bounds hφ_sm hφ_supp with ⟨C_φ, hCφ_pos, hφ_bd, _, hgr_bd, hpd_bd, _, _, _⟩
    rcases multiApproxProfile_pointwise_bound c θ cfg b with ⟨CV, hCV, _, hV_pt⟩
    let BV_δ : ℝ := CV * (m : ℝ) * (Real.sqrt δ)⁻¹
    have hBVδ_nn : 0 ≤ BV_δ := by positivity
    have hV_unif_δ : ∀ t ∈ Set.Icc δ T0, ∀ x : Space3, ‖multiApproxProfile c θ cfg b t x‖ ≤ BV_δ := fun t ht x => by
      have h1 := hV_pt t (lt_of_lt_of_le hδ ht.1) (le_trans ht.2 hT01.le) x
      have hsum : ∑ i : Fin m, (Real.sqrt t + ‖x - cfg.centers i‖)⁻¹ ≤ (m : ℝ) * (Real.sqrt δ)⁻¹ := by
        calc ∑ i : Fin m, (Real.sqrt t + ‖x - cfg.centers i‖)⁻¹
            ≤ ∑ _i : Fin m, (Real.sqrt δ)⁻¹ := Finset.sum_le_sum fun i _ =>
              inv_anti₀ (Real.sqrt_pos.mpr hδ) (by linarith [Real.sqrt_le_sqrt ht.1, norm_nonneg (x - cfg.centers i)])
          _ = (m : ℝ) * (Real.sqrt δ)⁻¹ := by simp
      exact le_trans h1 (by dsimp [BV_δ]; nlinarith)
    let C_err1 : ℝ :=
      (1 / 2 : ℝ) * C_φ * (2 * E_w + 2 * E_V) ^ ((1 : ℝ) / 6) * UL10 ^ ((1 : ℝ) / 2) *
        G_w ^ ((1 : ℝ) / 12) * ((2 : ℝ) ^ ((10 : ℝ) / 3) * W10) ^ ((1 : ℝ) / 4) +
      (1 / 2 : ℝ) * C_φ * ((T - T0) * E_u) ^ ((1 : ℝ) / 6) * UR10 ^ ((1 : ℝ) / 2) *
        (E_u / 2) ^ ((1 : ℝ) / 12) * ((2 : ℝ) ^ ((10 : ℝ) / 3) * UR10) ^ ((1 : ℝ) / 4)
    let C_err2 : ℝ :=
      9 * BV_δ * C_φ * (Real.sqrt (2 * G_w + 2 * G_V) + Real.sqrt (2 * E_w + 2 * E_V)) * Real.sqrt G_w
    have hlim_err : Filter.Tendsto (fun k => C_err1 * (h_seq k) ^ ((1 : ℝ) / 6) + C_err2 * h_seq k)
        Filter.atTop (nhds 0) := by
      have hp : Filter.Tendsto (fun k => (h_seq k) ^ ((1 : ℝ) / 6)) Filter.atTop (nhds 0) := by
        have hc := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 6) (Or.inr (by norm_num))).tendsto
        rw [Real.zero_rpow (by norm_num)] at hc
        exact hc.comp hh_zero
      simpa using (hp.const_mul C_err1).add (hh_zero.const_mul C_err2)
    have hev := (hε_zero.eventually (Iio_mem_nhds hδ)).and (hlim_err.eventually (Iio_mem_nhds hδ_tol))
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rcases hN k hk with ⟨hkδ, hklt⟩
    rcases right_piece_L103_and_L53_bounds hf ns ker hT0 hT0T (hh_pos k) hEu_nn
      (uR_seq k) (gradR_seq k) (pR_seq k) (huR_cont k) (hgradR_mem k) (hgradR_weak k) (hpR_mem k)
      (huR_en k) (huR_dist k) with ⟨uR_rep, _, huR_rep_ae, huR_L10, huR_L10_bd, _, _, _⟩
    have hid := glued_local_energy_identity_single c hf ns θ ker cfg b V_H hV_ae hV_cont
      (hε_pos k) (hε_lt k) hT01 hT0T (hh_pos k) (w0_seq k) (w_seq k) (gradW_seq k) (p_w_seq k) (hreg k)
      (p_V_seq k) (hpV_mem k) (hpV_dist k) (uR_seq k) (gradR_seq k) (pR_seq k) (huR_init k) (huR_cont k)
      (hgradR_mem k) (hgradR_weak k) (hpR_mem k) (huR_dist k) (w_rep k) (hw_rep_ae k) (huL_L10 k)
      uR_rep huR_rep_ae huR_L10 φ hφ_sm hφ_supp
      (Set.Subset.trans hφ_strip (Set.prod_mono (Set.Ioo_subset_Ioo_left hkδ.le) Set.Subset.rfl))
    have hbd := switched_local_energy_error_bound c θ ker cfg b V_H hV_ae hV_cont
      hEV_nn hGV_nn hV_bd hgradV_bd hδ hδT0 hT01 hT0T hCφ_pos.le hBVδ_nn hEw_nn hGw_nn hW10_nn hUL10_nn
      hEu_nn hUR10_nn hV_unif_δ φ hφ_sm hφ_supp hφ_strip hφ_bd hgr_bd hpd_bd
      (hε_pos k) hkδ (hh_pos k) (w0_seq k) (w_seq k) (gradW_seq k) (p_w_seq k) (hreg k) (hw_E k) (hw_G k)
      (w_rep k) (hw_rep_ae k) (hw_L10 k) (hw_L10_bd k) (huL_L10 k) (huL_L10_bd k)
      (uR_seq k) (gradR_seq k) (huR_cont k) (hgradR_mem k) (hgradR_weak k) (huR_en k)
      uR_rep huR_rep_ae huR_L10 huR_L10_bd
    dsimp only [u_seq, grad_seq, p_seq]
    rw [hid]
    exact le_trans hbd hklt.le

/-! ## Section 5D: Main Theorem `sec6_switched_limit_from_prop_5_1` -/

/-- Section 6 switched-approximation limit theorem: given Proposition 5.1, produces uniform
`M > 0` and `T0 ∈ (0, 1)` such that every `b ∈ [-1, 1]^m` yields a global suitable Leray--Hopf
solution `(u, gradU, p)` from `g + ∑ i, psiAt i` obeying the centered remainder bound
`‖u(t) - V_b(t)‖_{L²(B_{R√t}(x_i))} ≤ M R^{1/2 + 2a} t^{a + 1/4}` for all `i`, `R ≥ 1`, `t ∈ (0, T0]`. -/
theorem sec6_switched_limit_from_prop_5_1
    (c : CIJPProfileData) (hf : GeneralHeatAndFredholmInputs)
    (ns : GeneralMollifiedNSInputs) (brouwer : BrouwerNoRetraction)
    (a : ℝ) (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4) (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (psiAt : Fin m → EnergySpace)
    (hpsi : ∀ i : Fin m, ((psiAt i).1 : Space3 → Space3) =ᵐ[volume]
      fun x => localizedField c.U0 (θ.dilate (cfg.radii i)) (x - cfg.centers i))
    (g : EnergySpace) (hg : ∀ i : Fin m, CenteredBound g (cfg.centers i))
    (hProp51 : ∀ (ker : MollifierKernel),
      ∃ (M T : ℝ), 0 < M ∧ 0 < T ∧ T < 1 ∧
        ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (ε h : ℝ),
          0 < ε → ε < T → 0 < h → h ≤ Real.sqrt ε →
          ∃ (f : Fin m → sp.F) (w0 : EnergySpace) (w : ℝ → EnergySpace)
            (gradW : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
            (∀ k : Fin m, sp.lyapNorm (f k) ≤ 2) ∧
            ((w0.1 : Space3 → Space3) =ᵐ[volume] fun x =>
              mollify ker ε g.1 x +
                ∑ k : Fin m, ε ^ (a - (1 / 2 : ℝ)) • (sp.embed (f k)).1 ((Real.sqrt ε)⁻¹ • (x - cfg.centers k))) ∧
            IsRegularizedSolution ker (multiApproxProfile c θ cfg b) (multiDefectTensor c θ cfg b)
              w0 ε h w gradW p ∧
            (∀ k : Fin m, ∀ t ∈ Set.Icc ε T,
              supCenteredEnergy w gradW (cfg.centers k) a ε t ≤ M ^ 2 ∧
              sp.lyapNorm (rescaledProjCoord sp w (cfg.centers k) t) ≤ 1)) :
    ∃ (M T0 : ℝ), 0 < M ∧ 0 < T0 ∧ T0 < 1 ∧
      ∀ b : Fin m → Set.Icc (-1 : ℝ) 1,
        ∃ (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
          IsGlobalSuitableLerayHopfSolution u gradU p (g + ∑ i : Fin m, psiAt i) ∧
          (∀ i : Fin m, ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ T0 →
            ∫ y in Metric.ball (cfg.centers i) (R * Real.sqrt t),
              ‖(u t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 ≤
                (M * R ^ ((1 : ℝ) / 2 + 2 * a) * t ^ (a + (1 : ℝ) / 4)) ^ 2) := by
  let _ := brouwer
  let _ := hg
  let ker : MollifierKernel := explicitMollifierKernel
  rcases hProp51 ker with ⟨M, T0, hM, hT0, hT01, hP51⟩
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have ha_pos : 0 < a := lt_of_le_of_lt (by linarith [c.lam_bounds.1] : (0 : ℝ) ≤ c.lam) ha1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  refine ⟨M, T0, hM, hT0, hT01, ?_⟩
  intro b
  -- 1. Build `V_H(t) ∈ EnergySpace` representing `multiApproxProfile c θ cfg b t` on `(0, ∞)`
  rcases multiApproxProfile_V_H_exists c θ cfg psiAt hpsi b with ⟨V_H, hV_ae⟩
  have hV_cont : ContinuousOn V_H (Set.Ioi 0) := multiApproxProfile_V_H_continuousOn c θ cfg b V_H hV_ae
  have hV_lim : Filter.Tendsto V_H (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ i : Fin m, psiAt i)) :=
    multiApproxProfile_V_H_tendsto c θ cfg psiAt hpsi b V_H hV_ae
  rcases multiGradV_L2_and_weakGrad c θ cfg b V_H hV_ae with ⟨_, ⟨G_V, hGV_nn, hgradV_bd⟩, _⟩
  -- Uniform `H`-energy bound `E_V` for `V_H` on `(0, 1)`
  have hex_EV : ∃ E_V : ℝ, 0 ≤ E_V ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖V_H t‖ ^ 2 ≤ E_V := by
    have hev := Metric.tendsto_nhdsWithin_nhds.mp hV_lim 1 zero_lt_one
    rcases hev with ⟨δ0, hδ0_pos, hδ0⟩
    let δ1 : ℝ := min (δ0 / 2) (1 / 2)
    have hδ1_pos : 0 < δ1 := lt_min (by linarith) (by norm_num)
    have hδ1_lt : δ1 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    rcases isCompact_Icc.exists_bound_of_continuousOn
        (hV_cont.mono (fun t (ht : t ∈ Set.Icc δ1 1) => lt_of_lt_of_le hδ1_pos ht.1)) with ⟨B1, hB1⟩
    let B : ℝ := max (‖∑ i : Fin m, psiAt i‖ + 1) (max B1 0)
    have hB_nn : 0 ≤ B := le_trans (le_max_right B1 0) (le_max_right _ _)
    refine ⟨B ^ 2, sq_nonneg _, fun t ht => ?_⟩
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases hle : t < δ1
    · have hdist : dist t 0 < δ0 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact lt_of_lt_of_le hle (le_trans (min_le_left _ _) (by linarith))
      have h1 : ‖V_H t - ∑ i : Fin m, psiAt i‖ < 1 := by
        simpa [dist_eq_norm] using hδ0 ht.1 hdist
      have htri := norm_add_le (V_H t - ∑ i : Fin m, psiAt i) (∑ i : Fin m, psiAt i)
      rw [sub_add_cancel] at htri
      exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (hB1 t ⟨le_of_not_gt hle, ht.2.le⟩) (le_trans (le_max_left B1 0) (le_max_right _ _))
  rcases hex_EV with ⟨E_V, hEV_nn, hV_bd⟩
  -- 2. Construct the switched sequence with `ε_k = h_k = T0 / (k + 2)`!
  let ε_seq : ℕ → ℝ := fun k => T0 / ((k : ℝ) + 2)
  let h_seq : ℕ → ℝ := ε_seq
  have hε_pos : ∀ k, 0 < ε_seq k := fun k => by dsimp [ε_seq]; positivity
  have hε_lt : ∀ k, ε_seq k < T0 := fun k => by
    dsimp [ε_seq]; rw [div_lt_iff₀ (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hε_le_sqrt : ∀ k, h_seq k ≤ Real.sqrt (ε_seq k) := fun k => by
    dsimp [h_seq]
    have h1 : ε_seq k < 1 := lt_trans (hε_lt k) hT01
    have hsq : (ε_seq k) ^ 2 ≤ ε_seq k := by nlinarith [hε_pos k]
    have h2 := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (hε_pos k).le] at h2
  have hε_zero : Filter.Tendsto ε_seq Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε_seq, div_eq_mul_inv] using hinv.const_mul T0
  have hreg_all := fun k => hP51 b (ε_seq k) (h_seq k) (hε_pos k) (hε_lt k) (hε_pos k) (hε_le_sqrt k)
  choose f_seq w0_seq w_seq gradW_seq p_w_seq hf_bd hw0_ae hreg hboot_full using hreg_all
  have hpV_all := fun k => multiApproxProfile_pressure_exists c hf ns θ ker cfg b V_H hV_ae hV_cont
    (hε_pos k) (lt_trans (hε_lt k) hT01)
  choose p_V_seq hpV_mem hpV_riesz hpV_dist using hpV_all
  have huR_all := fun k => ns.pure_mollified_NS_global ker T0 (h_seq k) hT0 (hε_pos k) (w_seq k T0 + V_H T0)
  choose uR_seq gradR_seq pR_seq huR_init huR_cont hgradR_mem hgradR_weak hpR_mem huR_en0 huR_dist _huR_lei using huR_all
  -- 3. Strong convergence `w0_seq k → g` and sharp uniform energy bounds!
  have hw0_lim : Filter.Tendsto w0_seq Filter.atTop (nhds g) :=
    initial_correction_tendsto_g ha1 sp ker cfg g ε_seq hε_pos hε_zero f_seq hf_bd w0_seq hw0_ae
  rcases regularized_energy_sharp_bound c hf θ cfg b ha1 ha2 with ⟨C_E, hCE_pos, hsharp_reg⟩
  have hex_W0 : ∃ W0_bd : ℝ, 0 ≤ W0_bd ∧ ∀ k, ‖w0_seq k‖ ^ 2 ≤ W0_bd := by
    rcases (Metric.tendsto_nhds.mp hw0_lim 1 zero_lt_one).exists_forall_of_atTop with ⟨N0, hN0⟩
    let B0 : ℝ := max (‖g‖ + 1) (Finset.sup' (Finset.range (N0 + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (fun k => ‖w0_seq k‖))
    have hB0_nn : 0 ≤ B0 := le_trans (by positivity) (le_max_left _ _)
    refine ⟨B0 ^ 2, sq_nonneg _, fun k => pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
    by_cases hk : N0 ≤ k
    · have h1 : ‖w0_seq k - g‖ < 1 := by simpa [dist_eq_norm] using hN0 k hk
      have htri := norm_add_le (w0_seq k - g) g; rw [sub_add_cancel] at htri
      exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (Finset.le_sup' (f := fun j => ‖w0_seq j‖) (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  rcases hex_W0 with ⟨W0_bd, hW0_nn, hW0_bd⟩
  let E_w : ℝ := W0_bd + C_E * (M ^ 2 + 1) + 1
  have hEw_pos : 0 < E_w := by dsimp [E_w]; positivity
  have hw_sharp_k : ∀ k, ∀ t ∈ Set.Icc (ε_seq k) T0,
      ‖w_seq k t‖ ^ 2 + ∫ q in Set.Ioo (ε_seq k) t, ∫ x : Space3, gradNormSq (gradW_seq k) q x ≤
        ‖w0_seq k‖ ^ 2 + C_E * (M ^ 2 * t ^ d + t) := fun k t ht =>
    hsharp_reg ker M (ε_seq k) (h_seq k) T0 (w0_seq k) (w_seq k) (gradW_seq k) (p_w_seq k)
      hM (hε_pos k) (hε_lt k) hT01 (hreg k) (fun i q hq => (hboot_full k i q hq).1) t ht
  have hw_E : ∀ k, ∀ t ∈ Set.Icc (ε_seq k) T0, ‖w_seq k t‖ ^ 2 ≤ E_w := by
    intro k t ht
    have h1 := hw_sharp_k k t ht
    have hgnn : 0 ≤ ∫ q in Set.Ioo (ε_seq k) t, ∫ x : Space3, gradNormSq (gradW_seq k) q x :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht1 : t ≤ 1 := le_trans ht.2 hT01.le
    have htpow : t ^ d ≤ 1 := Real.rpow_le_one (lt_of_lt_of_le (hε_pos k) ht.1).le ht1 hd_pos.le
    have h2 : M ^ 2 * t ^ d + t ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M]
    have h3 := hW0_bd k
    dsimp only [E_w]; nlinarith
  have hw_G : ∀ k, ∫ q in Set.Ioo (ε_seq k) T0, ∫ x : Space3, gradNormSq (gradW_seq k) q x ≤ E_w := by
    intro k
    have h1 := hw_sharp_k k T0 ⟨(hε_lt k).le, le_rfl⟩
    have hT0pow : T0 ^ d ≤ 1 := Real.rpow_le_one hT0.le hT01.le hd_pos.le
    have h2 : M ^ 2 * T0 ^ d + T0 ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M]
    have h3 := hW0_bd k
    dsimp only [E_w]; nlinarith [sq_nonneg ‖w_seq k T0‖]
  let E_u : ℝ := 2 * E_w + 2 * E_V
  have hEu_nn : 0 ≤ E_u := by dsimp [E_u]; linarith
  have huR_en : ∀ k, ∀ t : ℝ, T0 ≤ t →
      ‖uR_seq k t‖ ^ 2 + 2 * ∫ q in Set.Ioo T0 t, ∫ x : Space3, gradNormSq (gradR_seq k) q x ≤ E_u := by
    intro k t ht
    refine le_trans (huR_en0 k t ht) ?_
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (w_seq k T0) (V_H T0)) 2
    have h1 := hw_E k T0 ⟨(hε_lt k).le, le_rfl⟩
    have h2 := hV_bd T0 ⟨hT0, hT01⟩
    dsimp only [E_u]; nlinarith [sq_nonneg (‖w_seq k T0‖ - ‖V_H T0‖)]
  -- 4. Extract global Leray--Hopf limit `(u, gradU, p)` along `sub` via `switched_seq_extract_limit`!
  rcases switched_seq_extract_limit c hf ns θ ker cfg b V_H hV_ae hV_cont hEV_nn hGV_nn hV_bd hgradV_bd
    hT0 hT01 hEw_pos.le hEw_pos.le hEu_nn le_rfl ε_seq h_seq w0_seq w_seq gradW_seq p_w_seq p_V_seq
    uR_seq gradR_seq pR_seq hε_pos hε_lt hε_zero hε_pos hε_zero hreg hw_E hw_G hpV_mem hpV_riesz hpV_dist
    huR_init huR_cont hgradR_mem hgradR_weak hpR_mem huR_en huR_dist with
    ⟨sub, hsub_mono, u, gradU, p, hweak_u, hu_wcont, hu_lbd, hgrad_mem, hgrad_weak, hp_mem, hdist_NS, hlei_pos⟩
  -- Weak convergence of the subsequence `w_seq (sub k) t ⇀ u t - V_H t` for every `t ∈ (0, T0]`!
  have hweak_w : ∀ t : ℝ, 0 < t → t ≤ T0 → ∀ φ : EnergySpace,
      Filter.Tendsto (fun k => inner ℝ (w_seq (sub k) t) φ) Filter.atTop (nhds (inner ℝ (u t - V_H t) φ)) := by
    intro t ht htT0 φ
    have h1 := hweak_u t ht φ
    have heq : (fun k => inner ℝ (w_seq (sub k) t) φ) =
        fun k => inner ℝ (if t ≤ T0 then w_seq (sub k) t + V_H t else uR_seq (sub k) t) φ - inner ℝ (V_H t) φ := by
      funext k; simp only [htT0, ↓reduceIte, inner_add_left]; ring
    rw [heq, inner_sub_left]
    exact h1.sub tendsto_const_nhds
  -- 5. Sharp norm bound `‖u q - V_H q‖² ≤ ‖g‖² + C_E * (M² q^d + q)` for `q ∈ (0, T0]` by weak LSC!
  have hSharp : ∀ q : ℝ, 0 < q → q ≤ T0 →
      ‖u q - V_H q‖ ^ 2 ≤ ‖g‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q) := by
    intro q hq hqT0
    have hlim_in : Filter.Tendsto (fun k => inner ℝ (w_seq (sub k) q) (u q - V_H q))
        Filter.atTop (nhds (‖u q - V_H q‖ ^ 2)) := by
      simpa [real_inner_self_eq_norm_sq] using hweak_w q hq hqT0 (u q - V_H q)
    have hsub_ε : Filter.Tendsto (fun k => ε_seq (sub k)) Filter.atTop (nhds 0) :=
      hε_zero.comp hsub_mono.tendsto_atTop
    have hsub_w0 : Filter.Tendsto (fun k => ‖w0_seq (sub k)‖ ^ 2) Filter.atTop (nhds (‖g‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto g).comp (hw0_lim.comp hsub_mono.tendsto_atTop)
    have hlim_rhs : Filter.Tendsto (fun k =>
        Real.sqrt (‖w0_seq (sub k)‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q)) * ‖u q - V_H q‖)
        Filter.atTop (nhds (Real.sqrt (‖g‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q)) * ‖u q - V_H q‖)) :=
      ((Real.continuous_sqrt.tendsto _).comp (hsub_w0.add tendsto_const_nhds)).mul tendsto_const_nhds
    have hev_le : ∀ᶠ k in Filter.atTop,
        inner ℝ (w_seq (sub k) q) (u q - V_H q) ≤
          Real.sqrt (‖w0_seq (sub k)‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q)) * ‖u q - V_H q‖ := by
      filter_upwards [hsub_ε.eventually (Iio_mem_nhds hq)] with k hk
      have h1 := hw_sharp_k (sub k) q ⟨hk.le, hqT0⟩
      have hgnn : 0 ≤ ∫ s in Set.Ioo (ε_seq (sub k)) q, ∫ x : Space3, gradNormSq (gradW_seq (sub k)) s x :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hwn : ‖w_seq (sub k) q‖ ≤ Real.sqrt (‖w0_seq (sub k)‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q)) := by
        have h2 := Real.sqrt_le_sqrt (by linarith : ‖w_seq (sub k) q‖ ^ 2 ≤ ‖w0_seq (sub k)‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q))
        rwa [Real.sqrt_sq (norm_nonneg _)] at h2
      exact le_trans (le_abs_self _) (le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right hwn (norm_nonneg _)))
    have hle := le_of_tendsto_of_tendsto hlim_in hlim_rhs hev_le
    have hnn : 0 ≤ ‖g‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q) := by positivity
    have hsq := Real.sq_sqrt hnn
    nlinarith [norm_nonneg (u q - V_H q), Real.sqrt_nonneg (‖g‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q)),
      sq_nonneg (‖u q - V_H q‖ - Real.sqrt (‖g‖ ^ 2 + C_E * (M ^ 2 * q ^ d + q)))]
  -- 6. Weak initial convergence `u q - V_H q ⇀ g` as `q ↓ 0`, strong attainment via `sec6_strong_initial_trace_proof`,
  --    and global suitable Leray--Hopf solution via `ns.energy_extension_to_zero`!
  have hu_rem_bd : ∀ q ∈ Set.Ioo (0 : ℝ) T0, ‖u q - V_H q‖ ^ 2 ≤ E_w := fun q hq => by
    have h1 := hSharp q hq.1 hq.2.le
    have hqpow : q ^ d ≤ 1 := Real.rpow_le_one hq.1.le (le_trans hq.2.le hT01.le) hd_pos.le
    have h2 : M ^ 2 * q ^ d + q ≤ M ^ 2 + 1 := by nlinarith [sq_nonneg M, hq.2, hT01]
    have hg_le : ‖g‖ ^ 2 ≤ W0_bd := by
      have hlim_g : Filter.Tendsto (fun k => ‖w0_seq k‖ ^ 2) Filter.atTop (nhds (‖g‖ ^ 2)) :=
        ((continuous_norm.pow 2).tendsto g).comp hw0_lim
      exact le_of_tendsto hlim_g (Filter.Eventually.of_forall hW0_bd)
    dsimp only [E_w]; nlinarith
  have hWeak : ∀ φ : EnergySpace,
      Filter.Tendsto (fun q : ℝ => inner ℝ (u q - V_H q) φ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g φ)) :=
    weak_initial_convergence_at_zero c hf θ ker cfg b ha1 ha2 hM hT0 hT01 hEw_pos g u V_H
      (fun k => ε_seq (sub k)) (fun k => h_seq (sub k)) (fun k => w0_seq (sub k))
      (fun k => w_seq (sub k)) (fun k => gradW_seq (sub k)) (fun k => p_w_seq (sub k))
      (fun k => hε_pos (sub k)) (fun k => hε_lt (sub k))
      (hε_zero.comp hsub_mono.tendsto_atTop) (fun k => hε_pos (sub k))
      (hw0_lim.comp hsub_mono.tendsto_atTop) (fun k => hreg (sub k))
      (fun k i t ht => (hboot_full (sub k) i t ht).1) (fun k t ht => hw_E (sub k) t ht)
      (fun q hq φ => hweak_w q hq.1 hq.2.le φ) hu_rem_bd
  have hStrongTrace : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (g + ∑ i : Fin m, psiAt i)) :=
    sec6_strong_initial_trace_proof u V_H g (∑ i : Fin m, psiAt i) C_E M d T0 hd_pos hT0 hWeak hSharp hV_lim
  have hext := ns.energy_extension_to_zero u gradU p (g + ∑ i : Fin m, psiAt i)
    hu_wcont hStrongTrace hu_lbd hgrad_mem hgrad_weak hp_mem hdist_NS hlei_pos
  have hLH : IsGlobalSuitableLerayHopfSolution u gradU p (g + ∑ i : Fin m, psiAt i) :=
    ⟨hu_wcont, hStrongTrace, hu_lbd, hgrad_mem, hgrad_weak, hp_mem, hdist_NS, hext.1, hext.2⟩
  -- 7. Centered remainder bound via `centeredEnergy_ball_le` + `weak_lsc_ball_energySpace`!
  refine ⟨u, gradU, p, hLH, ?_⟩
  intro i R hR t ht htT0
  have hsub_ε : Filter.Tendsto (fun k => ε_seq (sub k)) Filter.atTop (nhds 0) :=
    hε_zero.comp hsub_mono.tendsto_atTop
  rcases Filter.eventually_atTop.mp (hsub_ε.eventually (Iio_mem_nhds ht)) with ⟨K1, hK1⟩
  let r : ℝ := R * Real.sqrt t
  have hr_ge : Real.sqrt t ≤ r := by
    dsimp [r]; nlinarith [Real.sqrt_nonneg t]
  have hball_k : ∀ k : ℕ,
      ∫ y in Metric.ball (cfg.centers i) r, ‖(w_seq (sub (k + K1)) t).1 y‖ ^ 2 ≤
        (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 := by
    intro k
    have hεk : ε_seq (sub (k + K1)) < t := hK1 (k + K1) (Nat.le_add_left K1 k)
    have h1 := centeredEnergy_ball_le ha_pos (hε_pos (sub (k + K1))) hεk.le (le_trans htT0 hT01.le)
      (w_seq (sub (k + K1))) (hreg (sub (k + K1))).continuous_H (gradW_seq (sub (k + K1)))
      (hreg (sub (k + K1))).grad_memLp2 (cfg.centers i)
      (hboot_full (sub (k + K1)) i t ⟨hεk.le, htT0⟩).1 r hr_ge
    have hrpow : M ^ 2 * r ^ (2 * d) = (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2 := by
      dsimp only [r, d]
      rw [Real.mul_rpow (by linarith) (Real.sqrt_nonneg t), Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (R ^ ((1 : ℝ) / 2 + 2 * a)) 2, ← Real.rpow_mul (by linarith),
        ← Real.rpow_natCast (t ^ (a + (1 : ℝ) / 4)) 2, ← Real.rpow_mul ht.le]
      have he1 : ((1 : ℝ) / 2 + 2 * a) * (2 : ℕ) = 2 * ((1 : ℝ) / 2 + 2 * a) := by push_cast; ring
      have he2 : ((1 : ℝ) / 2) * (2 * ((1 : ℝ) / 2 + 2 * a)) = (a + (1 : ℝ) / 4) * (2 : ℕ) := by push_cast; ring
      rw [he1, he2]; ring
    linarith
  have hweak_shift : ∀ φ : EnergySpace,
      Filter.Tendsto (fun k => inner ℝ (w_seq (sub (k + K1)) t) φ)
        Filter.atTop (nhds (inner ℝ (u t - V_H t) φ)) := fun φ =>
    (hweak_w t ht htT0 φ).comp (Filter.tendsto_add_atTop_nat K1)
  have hlsc := weak_lsc_ball_energySpace (center := cfg.centers i) (r := r)
    (z_seq := fun k => w_seq (sub (k + K1)) t) (z := u t - V_H t)
    (C := (M * R ^ d * t ^ (a + (1 : ℝ) / 4)) ^ 2) (sq_nonneg _) hweak_shift hball_k
  have hcongr : ∫ y in Metric.ball (cfg.centers i) r, ‖(u t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 =
      ∫ y in Metric.ball (cfg.centers i) r, ‖(u t - V_H t).1 y‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [Lp.coeFn_sub (u t).1 (V_H t).1, hV_ae t ht] with y hsub hVy _
    change ‖(u t).1 y - multiApproxProfile c θ cfg b t y‖ ^ 2 = ‖((u t).1 - (V_H t).1) y‖ ^ 2
    rw [hsub, Pi.sub_apply, hVy]
  rw [hcongr]; exact hlsc

end NavierStokesPrevalence
