-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.DyadicShells
public import NavierStokesPrevalence.Proofs.EnergySpaceProps
public import NavierStokesPrevalence.Proofs.MultiCenterDim
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalAndDeriv
public import NavierStokesPrevalence.Proofs.Section4PartBDeriv
public import NavierStokesPrevalence.Proofs.Section4PartBFormula

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Part (b) — Step 2: Weak-Derivative `L¹` FTC, Initial Trace, Rescaled PDE, and Equicontinuity -/

namespace Section4PartB

/-- Rescaling identity for `partialDerivScalar` of a scaled translated test `y ↦ c0 • η (s • (y - x0))`. -/
lemma partialDerivScalar_rescaled {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η)
    (c0 s : ℝ) (x0 x : Space3) (r k : Fin 3) :
    partialDerivScalar k (fun y => (c0 • η (s • (y - x0))) r) x =
      (c0 * s) * partialDerivScalar k (fun z => η z r) (s • (x - x0)) := by
  have hηr : ContDiff ℝ ∞ (fun z : Space3 => η z r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hη
  have haff : HasFDerivAt (fun y : Space3 => s • (y - x0))
      (s • ContinuousLinearMap.id ℝ Space3) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x0).const_smul s
  have hcomp := ((hηr.differentiable (by simp) _).hasFDerivAt.comp x haff).const_mul c0
  have heq : (fun y : Space3 => (c0 • η (s • (y - x0))) r) =
      fun y => c0 * ((fun z : Space3 => η z r) ∘ fun y => s • (y - x0)) y := by
    funext y; simp
  have hf := hcomp.fderiv
  unfold partialDerivScalar
  rw [heq, hf]
  simp [mul_assoc]

/-- Rescaling identity for `divVec` of `y ↦ c0 • η (s • (y - x0))`. -/
lemma divVec_rescaled {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η)
    (c0 s : ℝ) (x0 x : Space3) :
    divVec (fun y => c0 • η (s • (y - x0))) x = (c0 * s) * divVec η (s • (x - x0)) := by
  unfold divVec
  simp_rw [partialDerivScalar_rescaled hη c0 s x0 x]
  rw [Finset.mul_sum]

/-- Rescaling identity for `laplacianVec` of `y ↦ c0 • η (s • (y - x0))`. -/
lemma laplacianVec_rescaled {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η)
    (c0 s : ℝ) (x0 x : Space3) :
    laplacianVec (fun y => c0 • η (s • (y - x0))) x =
      (c0 * s ^ 2) • laplacianVec η (s • (x - x0)) := by
  ext r
  simp only [laplacianVec, laplacianScalar, divVec, gradScalar, WithLp.equiv_symm_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : (fun y => partialDerivScalar k (fun w => (c0 • η (s • (w - x0))) r) y) =
      fun y => (c0 * s) * ((fun z => partialDerivScalar k (fun w => η w r) z) ∘ fun y => s • (y - x0)) y := by
    funext y; exact partialDerivScalar_rescaled hη c0 s x0 y r k
  change partialDerivScalar k (fun y => partialDerivScalar k (fun w => (c0 • η (s • (w - x0))) r) y) x =
    (c0 * s ^ 2) * partialDerivScalar k (fun y => partialDerivScalar k (fun z => η z r) y) (s • (x - x0))
  rw [hinner]
  have hpk_cd : ContDiff ℝ ∞ (fun z => partialDerivScalar k (fun w => η w r) z) :=
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hη).fderiv_right (m := ∞) (by simp))
  have haff : HasFDerivAt (fun y : Space3 => s • (y - x0))
      (s • ContinuousLinearMap.id ℝ Space3) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x0).const_smul s
  have hcomp := ((hpk_cd.differentiable (by simp) _).hasFDerivAt.comp x haff).const_mul (c0 * s)
  have hf := hcomp.fderiv
  unfold partialDerivScalar at hf ⊢
  rw [hf]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- Product of two scalar `L²` functions on `Space3` is integrable. -/
lemma integrable_mul_of_memLp_two {f g : Space3 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun y : Space3 => f y * g y) volume := by
  have hnorm : Integrable (fun y : Space3 => ‖f y‖ ^ 2 + ‖g y‖ ^ 2) volume :=
    hf.norm.integrable_sq.add hg.norm.integrable_sq
  refine hnorm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f y| - |g y|)]

/-- `L¹` weak-derivative FTC on `[a, b]`: if `f` is continuous on `[a, b]`, `g ∈ L¹(a, b)`,
and `∫_a^b (-f χ' - g χ) = 0` for all `χ ∈ C_c^∞(a, b)`, then `f(s2) - f(s1) = ∫_{s1}^{s2} g`
for all `a ≤ s1 ≤ s2 ≤ b`. -/
lemma sub_eq_setIntegral_of_weak_deriv_L1 {a b : ℝ} (hab : a < b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hg : IntegrableOn g (Set.Ioo a b))
    (hweak : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo a b →
      ∫ s in Set.Ioo a b, (-f s * deriv χ s - g s * χ s) = 0) :
    ∀ s1 ∈ Set.Icc a b, ∀ s2 ∈ Set.Icc a b, s1 ≤ s2 →
      f s2 - f s1 = ∫ s in Set.Ioo s1 s2, g s := by
  have hg_ii : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]; exact hg
  let G : ℝ → ℝ := fun s => ∫ r in a..s, g r
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hg_ii (a := a)
      (by rw [Set.uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)
    simpa [G, Set.uIcc_of_le hab.le] using h1
  let H : ℝ → ℝ := fun s => f s - G s
  have hH_cont : ContinuousOn H (Set.Icc a b) := hf.sub hG_cont
  have hH_weak : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo a b →
      ∫ s in Set.Ioo a b, (-H s * deriv χ s - 0 * χ s) = 0 := by
    intro χ hχ_cd hχ_supp hχ_sub
    have hχb : χ b = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
      not_lt.mpr le_rfl (hχ_sub hmem).2
    obtain ⟨Mχ, hMχ⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (hχ_cd.continuous_deriv (by simp)).continuousOn
    let Mχ' : ℝ := max Mχ 0
    -- Fubini on `(a, b) × (a, b)` for `K(r, s) = if r < s then g r * deriv χ s else 0`
    let K : ℝ × ℝ → ℝ := fun p => if p.1 < p.2 then g p.1 * deriv χ p.2 else 0
    have hK_meas : AEStronglyMeasurable K
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd |>.measurableSet
      have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * deriv χ p.2)
          ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
        hg.aestronglyMeasurable.comp_fst.mul
          ((hχ_cd.continuous_deriv (by simp)).aestronglyMeasurable.restrict.comp_snd)
      exact hprod_m.indicator hset |>.congr (Filter.Eventually.of_forall fun p => by
        by_cases h : p.1 < p.2 <;> simp [K, Set.indicator, h])
    have hK_int : Integrable K ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
      have hdom' : Integrable (fun p : ℝ × ℝ => |g p.1| * (fun _ : ℝ => Mχ') p.2)
          ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
        hg.abs.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      refine hdom'.mono' hK_meas ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      dsimp [K]
      split_ifs
      · rw [abs_mul]
        have hle : |deriv χ p.2| ≤ Mχ' :=
          (show |deriv χ p.2| ≤ Mχ from by simpa [Real.norm_eq_abs] using hMχ p.2 ⟨hp.2.1.le, hp.2.2.le⟩).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (le_max_right _ _)
    have hswap := integral_integral_swap (f := fun r s => K (r, s)) hK_int
    have hLHS : ∫ s in Set.Ioo a b, ∫ r in Set.Ioo a b, K (r, s) =
        ∫ s in Set.Ioo a b, G s * deriv χ s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hG_eq : G s = ∫ r in Set.Ioo a s, g r := by
        dsimp [G]
        rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
      rw [hG_eq, ← integral_mul_const]
      have hind : ∀ r ∈ Set.Ioo a b, K (r, s) = (Set.Ioo a s).indicator (fun r => g r * deriv χ s) r := by
        intro r hr
        by_cases hrs : r < s
        · simp [K, Set.indicator, hrs, hr.1]
        · simp [K, Set.indicator, hrs]
      rw [setIntegral_congr_fun measurableSet_Ioo hind,
        setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hs.2.le)]
    have hRHS : ∫ r in Set.Ioo a b, ∫ s in Set.Ioo a b, K (r, s) =
        -(∫ r in Set.Ioo a b, g r * χ r) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hind : ∀ s ∈ Set.Ioo a b, K (r, s) = (Set.Ioo r b).indicator (fun s => g r * deriv χ s) s := by
        intro s hs
        by_cases hrs : r < s
        · simp [K, Set.indicator, hrs, hs.2]
        · simp [K, Set.indicator, hrs]
      rw [setIntegral_congr_fun measurableSet_Ioo hind,
        setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left hr.1.le),
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hχ_cd.differentiable (by simp) s).hasDerivAt)
          ((hχ_cd.continuous_deriv (by simp)).intervalIntegrable r b),
        hχb, zero_sub, mul_neg]
    have hG_ibp : ∫ s in Set.Ioo a b, G s * deriv χ s = -(∫ r in Set.Ioo a b, g r * χ r) := by
      rw [← hLHS, ← hswap, hRHS]
    have hint_f : IntegrableOn (fun s => f s * deriv χ s) (Set.Ioo a b) :=
      (hf.mul (hχ_cd.continuous_deriv (by simp)).continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_G : IntegrableOn (fun s => G s * deriv χ s) (Set.Ioo a b) :=
      (hG_cont.mul (hχ_cd.continuous_deriv (by simp)).continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_g : IntegrableOn (fun s => g s * χ s) (Set.Ioo a b) := by
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ_cd.continuous.continuousOn
      refine (hg.abs.mul_const (max M0 0)).mono'
        (hg.aestronglyMeasurable.mul hχ_cd.continuous.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((show |χ s| ≤ M0 from by simpa [Real.norm_eq_abs] using hM0 s ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)) (abs_nonneg _)
    have hw := hweak χ hχ_cd hχ_supp hχ_sub
    have hw_rew : (fun s => -f s * deriv χ s - g s * χ s) = fun s => -(f s * deriv χ s) - g s * χ s := by
      funext s; ring
    have hint_fn : IntegrableOn (fun s => -(f s * deriv χ s)) (Set.Ioo a b) := hint_f.neg
    rw [hw_rew, integral_sub hint_fn hint_g, integral_neg] at hw
    have hH_rew : (fun s => -H s * deriv χ s - 0 * χ s) = fun s => -(f s * deriv χ s) + G s * deriv χ s := by
      funext s; dsimp [H]; ring
    rw [hH_rew, integral_add hint_fn hint_G, integral_neg, hG_ibp]
    linarith
  have hH_deriv := hasDerivWithinAt_of_weak_deriv_continuous hab hH_cont continuousOn_const hH_weak
  have hH_const : ∀ s1 ∈ Set.Icc a b, ∀ s2 ∈ Set.Icc a b, H s2 = H s1 := by
    intro s1 hs1 s2 hs2
    exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hH_deriv s hs).differentiableWithinAt)
      (fun s hs => by
        have h1 := (hH_deriv s hs).hasFDerivWithinAt
        have h2 := h1.fderivWithin (uniqueDiffOn_Icc hab s hs)
        rw [h2]; ext; simp)
      hs2 hs1
  intro s1 hs1 s2 hs2 h12
  have heq := hH_const s1 hs1 s2 hs2
  dsimp [H, G] at heq
  have hsplit : (∫ r in a..s2, g r) - (∫ r in a..s1, g r) = ∫ r in s1..s2, g r := by
    have h1 : IntervalIntegrable g volume a s1 := hg_ii.mono_set (by
      rw [Set.uIcc_of_le hs1.1, Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hs1.2)
    have h2 : IntervalIntegrable g volume s1 s2 := hg_ii.mono_set (by
      rw [Set.uIcc_of_le h12, Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc hs1.1 hs2.2)
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [show f s2 - f s1 = (∫ r in a..s2, g r) - (∫ r in a..s1, g r) by linarith,
    hsplit, intervalIntegral.integral_of_le h12, integral_Ioc_eq_integral_Ioo]

/-- Elementary `L^{5/3}` membership for `f * g` when `f, g ∈ L²(ℝ³)` and `g` is bounded:
`|f * g|^{5/3} ≤ |f|^2 + |g|^{10} ≤ |f|^2 + B^8 |g|^2`. -/
lemma memLp_five_thirds_mul_of_memLp_two_bdd {f g : Space3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hg_bdd : ∀ y : Space3, |g y| ≤ B) :
    MemLp (fun y : Space3 => f y * g y) ((5 : ℝ≥0∞) / 3) volume := by
  have hmeas : AEStronglyMeasurable (fun y : Space3 => f y * g y) volume :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hp0 : ((5 : ℝ≥0∞) / 3) ≠ 0 := by norm_num
  have hptop : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := by
    exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  have htoReal : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by
    rw [ENNReal.toReal_div]; norm_num
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hptop hmeas, htoReal]
  have hdom_int : Integrable (fun y : Space3 => ‖f y‖ ^ 2 + B ^ 8 * ‖g y‖ ^ 2) volume :=
    hf.norm.integrable_sq.add (hg.norm.integrable_sq.const_mul (B ^ 8))
  have hpt_le : ∀ y : Space3, ‖f y * g y‖ ^ ((5 : ℝ) / 3) ≤ ‖f y‖ ^ 2 + B ^ 8 * ‖g y‖ ^ 2 := by
    intro y
    set a := |f y|
    set b := |g y|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    have hnorm_eq : ‖f y * g y‖ = a * b := by rw [Real.norm_eq_abs, abs_mul]
    rw [hnorm_eq, Real.mul_rpow ha hb, Real.norm_eq_abs, Real.norm_eq_abs]
    have hb10 : b ^ (10 : ℝ) ≤ B ^ 8 * b ^ 2 := by
      have h1 : b ^ (10 : ℝ) = b ^ (8 : ℕ) * b ^ (2 : ℕ) := by
        rw [← pow_add, ← Real.rpow_natCast]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (hg_bdd y) 8) (sq_nonneg b)
    by_cases hle : a ≤ b ^ (5 : ℕ)
    · have ha53 : a ^ ((5 : ℝ) / 3) ≤ (b ^ (5 : ℕ)) ^ ((5 : ℝ) / 3) :=
        Real.rpow_le_rpow ha hle (by positivity)
      have hprod : a ^ ((5 : ℝ) / 3) * b ^ ((5 : ℝ) / 3) ≤ b ^ (10 : ℝ) := by
        by_cases hb0 : b = 0
        · have ha0 : a = 0 := le_antisymm (by simpa [hb0] using hle) ha
          simp [ha0, hb0]
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          calc a ^ ((5 : ℝ) / 3) * b ^ ((5 : ℝ) / 3)
              ≤ (b ^ (5 : ℕ)) ^ ((5 : ℝ) / 3) * b ^ ((5 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_right ha53 (Real.rpow_nonneg hb _)
            _ = b ^ ((25 : ℝ) / 3) * b ^ ((5 : ℝ) / 3) := by
                rw [← Real.rpow_natCast b 5, ← Real.rpow_mul hb]; norm_num
            _ = b ^ (10 : ℝ) := by rw [← Real.rpow_add hb_pos]; norm_num
      linarith [sq_nonneg a]
    · push Not at hle
      have ha_pos : 0 < a := lt_of_le_of_lt (pow_nonneg hb 5) hle
      have hb53 : b ^ ((5 : ℝ) / 3) ≤ a ^ ((1 : ℝ) / 3) := by
        have h1 : (b ^ (5 : ℕ)) ^ ((1 : ℝ) / 3) ≤ a ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (pow_nonneg hb 5) hle.le (by positivity)
        rw [← Real.rpow_natCast b 5, ← Real.rpow_mul hb] at h1
        simpa [show (5 : ℝ) * (3 : ℝ)⁻¹ = (5 : ℝ) / 3 by ring] using h1
      have hprod : a ^ ((5 : ℝ) / 3) * b ^ ((5 : ℝ) / 3) ≤ a ^ 2 := by
        calc a ^ ((5 : ℝ) / 3) * b ^ ((5 : ℝ) / 3)
            ≤ a ^ ((5 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hb53 (Real.rpow_nonneg ha _)
          _ = a ^ (2 : ℝ) := by rw [← Real.rpow_add ha_pos]; norm_num
          _ = a ^ 2 := Real.rpow_two a
      linarith [mul_nonneg (pow_nonneg hB 8) (sq_nonneg b)]
  have hlint_le : ∫⁻ y : Space3, (‖f y * g y‖ₑ) ^ ((5 : ℝ) / 3) ≤
      ∫⁻ y : Space3, ENNReal.ofReal (‖f y‖ ^ 2 + B ^ 8 * ‖g y‖ ^ 2) := by
    refine lintegral_mono fun y => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hpt_le y)
  have hfin := hdom_int.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => by positivity)] at hfin
  exact lt_of_le_of_lt hlint_le hfin

set_option maxHeartbeats 400000 in
/-- Local weak limit of the rescaled initial datum `(√t_j)^{1 - 2a} w0_j(x_i + √t_j ·)`
against any smooth compactly supported vector test `η`.
Handles `σ = 0`, `0 < σ < 1`, and `σ = 1` (including the `ε_j = t_j` branch) uniformly! -/
lemma rescaled_initial_weak_limit
    {c : CIJPProfileData} {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (g : EnergySpace)
    (hg : ∀ k : Fin m, CenteredBound g (cfg.centers k)) (i : Fin m)
    (ε t : ℕ → ℝ) (f : ℕ → Fin m → sp.F) (w0 : ℕ → EnergySpace)
    (f_lim : Fin m → sp.F) (σ : ℝ) (hσ0 : 0 ≤ σ) (_hσ1 : σ ≤ 1)
    (ht_pos : ∀ j, 0 < ε j ∧ ε j ≤ t j ∧ t j ≤ 1)
    (ht_zero : Filter.Tendsto t Filter.atTop (nhds 0))
    (hσ_lim : Filter.Tendsto (fun j => ε j / t j) Filter.atTop (nhds σ))
    (hf_lim : ∀ k : Fin m, Filter.Tendsto (fun j => f j k) Filter.atTop (nhds (f_lim k)))
    (hw0_ae : ∀ j, ((w0 j).1 : Space3 → Space3) =ᵐ[volume] fun x =>
      mollify ker (ε j) g.1 x +
        ∑ k : Fin m, (ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (x - cfg.centers k))) :
    ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      Filter.Tendsto (fun j =>
        ∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) •
          (w0 j).1 (cfg.centers i + Real.sqrt (t j) • y)) (η y))
        Filter.atTop (nhds (if σ = 0 then 0 else
          ∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_lim i)).1 ((Real.sqrt σ)⁻¹ • y)) (η y))) := by
  intro η hη
  have ha_pos : 0 < a := lt_trans (by linarith [c.lam_bounds.1]) ha1
  have hsq_zero : Filter.Tendsto (fun j => Real.sqrt (t j)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht_zero
  obtain ⟨R0, hR0⟩ := hη.2.isCompact.isBounded.subset_closedBall (0 : Space3)
  let Rη : ℝ := max R0 1 + 1
  have hRη_pos : 0 < Rη := by dsimp [Rη]; linarith [le_max_right R0 1]
  have hη_ball : tsupport η ⊆ Metric.ball (0 : Space3) Rη :=
    hR0.trans ((Metric.closedBall_subset_closedBall (le_max_left R0 1)).trans
      (Metric.closedBall_subset_ball (by dsimp [Rη]; linarith)))
  have hη_zero_out : ∀ y ∉ Metric.ball (0 : Space3) Rη, η y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => hy (hη_ball hmem)
  have hη_mem : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
  let Nη : ℝ := Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖η y‖ ^ 2)
  have hNη_nn : 0 ≤ Nη := Real.sqrt_nonneg _
  -- Step 1: Mollified `g` term vanishes in `L²(B_{Rη})` as `r_j → 0`
  have hg_lim : Filter.Tendsto (fun j =>
      ∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) •
        mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) (η y))
      Filter.atTop (nhds 0) := by
    rcases hg i with ⟨Cg, hCg⟩
    let Cg' : ℝ := max Cg 0
    have hCg_nn : 0 ≤ Cg' := le_max_right Cg 0
    have hev_small : ∀ᶠ j in Filter.atTop, Real.sqrt (t j) * (Rη + 1) ≤ 1 := by
      have h1 := Metric.tendsto_atTop.mp hsq_zero (1 / (Rη + 1)) (by positivity)
      rcases h1 with ⟨N0, hN0⟩
      rw [Filter.eventually_atTop]
      refine ⟨N0, fun j hj => ?_⟩
      have hlt := hN0 j hj
      rw [Real.dist_eq, sub_zero, abs_of_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1))] at hlt
      rw [lt_div_iff₀ (by positivity)] at hlt; linarith
    have hbd_ev : ∀ᶠ j in Filter.atTop,
        ‖∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) •
          mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) (η y)‖ ≤
          (Real.sqrt (t j)) ^ (1 - 2 * a) * (Real.sqrt (Cg' * (Rη + 1) ^ 3) * Nη) := by
      filter_upwards [hev_small] with j hj_small
      have hεj : 0 < ε j := (ht_pos j).1
      have htj : 0 < t j := lt_of_lt_of_le hεj (ht_pos j).2.1
      have hsqj : 0 < Real.sqrt (t j) := Real.sqrt_pos.mpr htj
      have hsqj_le1 : Real.sqrt (t j) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (ht_pos j).2.2
      have hεj_le_sq : ε j ≤ Real.sqrt (t j) := by
        calc ε j ≤ t j := (ht_pos j).2.1
          _ = Real.sqrt (t j) * Real.sqrt (t j) := (Real.mul_self_sqrt htj.le).symm
          _ ≤ Real.sqrt (t j) * 1 := mul_le_mul_of_nonneg_left hsqj_le1 hsqj.le
          _ = Real.sqrt (t j) := mul_one _
      rw [Real.norm_eq_abs,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hη_zero_out y hy, inner_zero_right]]
      have hm_mem : MemLp (fun y : Space3 => (Real.sqrt (t j)) ^ (1 - 2 * a) •
          mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) 2 volume := by
        have hm0 : MemLp (mollify ker (ε j) g.1) 2 volume := (integral_mollify_sq_le ker hεj (Lp.memLp g.1)).1
        have h1 : MemLp (fun y : Space3 => (hm0.toLp _ : Space3 → Space3) (cfg.centers i + Real.sqrt (t j) • y)) 2 volume :=
          memLp_comp_add_smul (hm0.toLp _) (cfg.centers i) hsqj
        have h2 : MemLp (fun y : Space3 => mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) 2 volume := by
          refine h1.ae_eq ?_
          have hqmp : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i + Real.sqrt (t j) • y) volume volume := by
            let e : Space3 ≃ₜ Space3 := (Homeomorph.smulOfNeZero (Real.sqrt (t j)) hsqj.ne').trans (Homeomorph.addLeft (cfg.centers i))
            have hfun : (fun y : Space3 => cfg.centers i + Real.sqrt (t j) • y) = ⇑e := by funext y; rfl
            rw [hfun]
            refine ⟨e.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
            rw [Measure.map_apply e.measurable hs]
            have hpre : e ⁻¹' s = (Real.sqrt (t j))⁻¹ • ((fun u => cfg.centers i + u) ⁻¹' s) := by
              ext y; simp [e, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hsqj.ne')]
            change volume (e ⁻¹' s) = 0
            rw [hpre, Measure.addHaar_smul, finrank_euclideanSpace_fin]
            rw [(measurePreserving_add_left (volume : Measure Space3) (cfg.centers i)).measure_preimage hs.nullMeasurableSet, h0, mul_zero]
          exact hqmp.ae_eq_comp hm0.coeFn_toLp
        exact h2.const_smul ((Real.sqrt (t j)) ^ (1 - 2 * a))
      have hint_in : IntegrableOn (fun y : Space3 => inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) •
          mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) (η y)) (Metric.ball (0 : Space3) Rη) :=
        ((L2.integrable_inner (hm_mem.toLp _) (hη_mem.toLp η)).congr (by
          filter_upwards [hm_mem.coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2])).integrableOn
      have hcs := setIntegral_ball_mul_le_sqrt (R := Rη)
        (hm_mem.norm.restrict (s := Metric.ball (0 : Space3) Rη))
        (hη_mem.norm.restrict (s := Metric.ball (0 : Space3) Rη))
      simp_rw [abs_of_nonneg (norm_nonneg _)] at hcs
      have hL2_bd : ∫ y in Metric.ball (0 : Space3) Rη,
          ‖(Real.sqrt (t j)) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)‖ ^ 2 ≤
          ((Real.sqrt (t j)) ^ (1 - 2 * a)) ^ 2 * (Cg' * (Rη + 1) ^ 3) := by
        have hrew : (fun y : Space3 => ‖(Real.sqrt (t j)) ^ (1 - 2 * a) •
            mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)‖ ^ 2) =
            fun y => ((Real.sqrt (t j)) ^ (1 - 2 * a)) ^ 2 *
              ‖mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)‖ ^ 2 := by
          funext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hsqj.le _), mul_pow]
        rw [hrew, integral_const_mul,
          setIntegral_ball_comp_add_smul (cfg.centers i) hsqj hRη_pos (fun x => ‖mollify ker (ε j) g.1 x‖ ^ 2), smul_eq_mul]
        have hmoll_le := integral_ball_mollify_sq_le ker hεj (r := Real.sqrt (t j) * Rη) (by positivity) (cfg.centers i) (Lp.memLp g.1)
        have hball_sub : ∫ y in Metric.ball (cfg.centers i) (Real.sqrt (t j) * Rη + ε j), ‖g.1 y‖ ^ 2 ≤
            ∫ y in Metric.ball (cfg.centers i) (Real.sqrt (t j) * (Rη + 1)), ‖g.1 y‖ ^ 2 :=
          setIntegral_mono_set ((Lp.memLp g.1).norm.integrable_sq).integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
        have hcb := hCg (Real.sqrt (t j) * (Rη + 1)) (by positivity) hj_small
        have hg_ball : ∫ y in Metric.ball (cfg.centers i) (Real.sqrt (t j) * (Rη + 1)), ‖g.1 y‖ ^ 2 ≤
            Cg' * (Real.sqrt (t j) * (Rη + 1)) ^ 3 := by
          have hpos_r : 0 < Real.sqrt (t j) * (Rη + 1) := by positivity
          have h1 := mul_le_mul_of_nonneg_left (hcb.trans (le_max_left Cg 0)) (Real.rpow_nonneg hpos_r.le 3)
          rw [← mul_assoc, ← Real.rpow_add hpos_r, add_neg_cancel, Real.rpow_zero, one_mul] at h1
          rw [mul_comm ((Real.sqrt (t j) * (Rη + 1)) ^ (3 : ℝ))] at h1
          simpa [Cg', Real.rpow_natCast] using h1
        have hstep := (hmoll_le.trans hball_sub).trans hg_ball
        have hcancel : (Real.sqrt (t j)) ^ (-(3 : ℝ)) * (Cg' * (Real.sqrt (t j) * (Rη + 1)) ^ 3) =
            Cg' * (Rη + 1) ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast (Real.sqrt (t j)) 3]
          calc (Real.sqrt (t j)) ^ (-(3 : ℝ)) * (Cg' * ((Real.sqrt (t j)) ^ (3 : ℝ) * (Rη + 1) ^ 3))
              = ((Real.sqrt (t j)) ^ (-(3 : ℝ)) * (Real.sqrt (t j)) ^ (3 : ℝ)) * (Cg' * (Rη + 1) ^ 3) := by ring
            _ = Cg' * (Rη + 1) ^ 3 := by rw [← Real.rpow_add hsqj]; norm_num
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        calc (Real.sqrt (t j)) ^ (-(3 : ℝ)) * ∫ x in Metric.ball (cfg.centers i) (Real.sqrt (t j) * Rη),
                ‖mollify ker (ε j) g.1 x‖ ^ 2
            ≤ (Real.sqrt (t j)) ^ (-(3 : ℝ)) * (Cg' * (Real.sqrt (t j) * (Rη + 1)) ^ 3) :=
              mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hsqj.le _)
          _ = Cg' * (Rη + 1) ^ 3 := hcancel
      have hsqrt_le : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη,
          ‖(Real.sqrt (t j)) ^ (1 - 2 * a) • mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)‖ ^ 2) ≤
          (Real.sqrt (t j)) ^ (1 - 2 * a) * Real.sqrt (Cg' * (Rη + 1) ^ 3) := by
        have h1 := Real.sqrt_le_sqrt hL2_bd
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hsqj.le _)] at h1
        exact h1
      calc |∫ y in Metric.ball (0 : Space3) Rη, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) •
              mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) (η y)|
          ≤ ∫ y in Metric.ball (0 : Space3) Rη, |inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) •
              mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) (η y)| := abs_integral_le_integral_abs
        _ ≤ ∫ y in Metric.ball (0 : Space3) Rη, ‖(Real.sqrt (t j)) ^ (1 - 2 * a) •
              mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)‖ * ‖η y‖ :=
            setIntegral_mono_on hint_in.abs (integrable_mul_of_memLp_two hm_mem.norm hη_mem.norm).integrableOn
              measurableSet_ball fun y _ => abs_real_inner_le_norm _ _
        _ ≤ (Real.sqrt (t j)) ^ (1 - 2 * a) * Real.sqrt (Cg' * (Rη + 1) ^ 3) * Nη :=
            hcs.trans (mul_le_mul_of_nonneg_right hsqrt_le hNη_nn)
        _ = (Real.sqrt (t j)) ^ (1 - 2 * a) * (Real.sqrt (Cg' * (Rη + 1) ^ 3) * Nη) := by ring
    have hpow_zero : Filter.Tendsto (fun j => (Real.sqrt (t j)) ^ (1 - 2 * a) * (Real.sqrt (Cg' * (Rη + 1) ^ 3) * Nη))
        Filter.atTop (nhds 0) := by
      have he_pos : 0 < 1 - 2 * a := by linarith
      have h1 : Filter.Tendsto (fun j => (Real.sqrt (t j)) ^ (1 - 2 * a)) Filter.atTop (nhds ((0 : ℝ) ^ (1 - 2 * a))) :=
        (Real.continuous_rpow_const he_pos.le).continuousAt.tendsto.comp hsq_zero
      rw [Real.zero_rpow he_pos.ne'] at h1
      simpa using h1.mul_const (Real.sqrt (Cg' * (Rη + 1) ^ 3) * Nη)
    exact squeeze_zero_norm' hbd_ev hpow_zero
  -- Step 2: Other centers `k ≠ i` vanish as `j → ∞`
  have hother_lim : ∀ k : Fin m, k ≠ i →
      Filter.Tendsto (fun j =>
        ∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers k)))) (η y))
        Filter.atTop (nhds 0) := by
    intro k hki
    rcases LaneA.exists_min_center_sep cfg with ⟨d_sep, hd_sep_pos, hd_sep⟩
    have hdist_ki : d_sep ≤ ‖cfg.centers i - cfg.centers k‖ := by
      simpa [dist_eq_norm] using hd_sep i k hki.symm
    have hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0) :=
      squeeze_zero (fun j => (ht_pos j).1.le) (fun j => (ht_pos j).2.1) ht_zero
    have hsqε_zero : Filter.Tendsto (fun j => Real.sqrt (ε j)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hε_zero
    -- Tail of `‖(sp.embed (f_lim k)).1‖²` outside `B_M(0)` tends to `0` as `M → ∞`
    have htail_zero : ∀ δ : ℝ, 0 < δ → ∃ M0 : ℝ, 0 < M0 ∧
        ∫ z in (Metric.ball (0 : Space3) M0)ᶜ, ‖(sp.embed (f_lim k)).1 z‖ ^ 2 < δ := by
      intro δ hδ
      have hint_f : Integrable (fun z : Space3 => ‖(sp.embed (f_lim k)).1 z‖ ^ 2) volume :=
        (Lp.memLp (sp.embed (f_lim k)).1).norm.integrable_sq
      have htend : Filter.Tendsto (fun n : ℕ => ∫ z in Metric.ball (0 : Space3) (n : ℝ),
          ‖(sp.embed (f_lim k)).1 z‖ ^ 2) Filter.atTop (nhds (∫ z : Space3, ‖(sp.embed (f_lim k)).1 z‖ ^ 2)) := by
        have hdom : ∀ n : ℕ, Integrable (fun z : Space3 => (Metric.ball (0 : Space3) (n : ℝ)).indicator
            (fun y => ‖(sp.embed (f_lim k)).1 y‖ ^ 2) z) volume := fun n =>
          hint_f.indicator measurableSet_ball
        have hconv : Filter.Tendsto (fun n : ℕ => ∫ z : Space3, (Metric.ball (0 : Space3) (n : ℝ)).indicator
            (fun y => ‖(sp.embed (f_lim k)).1 y‖ ^ 2) z) Filter.atTop
            (nhds (∫ z : Space3, ‖(sp.embed (f_lim k)).1 z‖ ^ 2)) := by
          refine tendsto_integral_of_dominated_convergence (fun z => ‖(sp.embed (f_lim k)).1 z‖ ^ 2)
            (fun n => (hint_f.indicator measurableSet_ball).aestronglyMeasurable) hint_f
            (fun n => Filter.Eventually.of_forall fun z => by
              rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
              exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) z)
            (Filter.Eventually.of_forall fun z => ?_)
          obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hmem : z ∈ Metric.ball (0 : Space3) (n : ℝ) := by
            rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
          simp [Set.indicator_of_mem hmem]
        simpa only [integral_indicator measurableSet_ball] using hconv
      rcases Metric.tendsto_atTop.mp htend δ hδ with ⟨N0, hN0⟩
      refine ⟨max (N0 : ℝ) 1, by positivity, ?_⟩
      have h1 := hN0 (max N0 1) (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at h1
      have hcompl : ∫ z in (Metric.ball (0 : Space3) (max (N0 : ℝ) 1))ᶜ, ‖(sp.embed (f_lim k)).1 z‖ ^ 2 =
          (∫ z : Space3, ‖(sp.embed (f_lim k)).1 z‖ ^ 2) -
          (∫ z in Metric.ball (0 : Space3) (max (N0 : ℝ) 1), ‖(sp.embed (f_lim k)).1 z‖ ^ 2) := by
        have hadd := integral_add_compl (s := Metric.ball (0 : Space3) (max (N0 : ℝ) 1)) measurableSet_ball hint_f
        linarith
      have hcast : (↑(max N0 1) : ℝ) = max (N0 : ℝ) 1 := by simp
      rw [hcompl, ← hcast]; linarith [h1.1]
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let δ1 : ℝ := (δ / (Nη + 1)) ^ 2 / 4
    have hδ1_pos : 0 < δ1 := by positivity
    rcases htail_zero δ1 hδ1_pos with ⟨M0, hM0, htail_lt⟩
    rcases Metric.tendsto_atTop.mp (hf_lim k) (Real.sqrt δ1) (Real.sqrt_pos.mpr hδ1_pos) with ⟨N1, hN1⟩
    rcases Metric.tendsto_atTop.mp hsq_zero (d_sep / (2 * Rη)) (by positivity) with ⟨N2, hN2⟩
    rcases Metric.tendsto_atTop.mp hsqε_zero (d_sep / (2 * M0)) (by positivity) with ⟨N3, hN3⟩
    refine ⟨max N1 (max N2 N3), fun j hj => ?_⟩
    have hj1 : N1 ≤ j := le_trans (le_max_left _ _) hj
    have hj2 : N2 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
    have hj3 : N3 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
    have hεj : 0 < ε j := (ht_pos j).1
    have htj : 0 < t j := lt_of_lt_of_le hεj (ht_pos j).2.1
    have hsqj : 0 < Real.sqrt (t j) := Real.sqrt_pos.mpr htj
    have hsqε : 0 < Real.sqrt (ε j) := Real.sqrt_pos.mpr hεj
    have hσj_le1 : ε j / t j ≤ 1 := (div_le_one htj).mpr (ht_pos j).2.1
    have hsq_lt : Real.sqrt (t j) * Rη < d_sep / 2 := by
      have h := hN2 j hj2; rw [Real.dist_eq, sub_zero, abs_of_pos hsqj] at h
      rw [lt_div_iff₀ (by positivity)] at h; linarith
    have hM0_lt : M0 * Real.sqrt (ε j) < d_sep / 2 := by
      have h := hN3 j hj3; rw [Real.dist_eq, sub_zero, abs_of_pos hsqε] at h
      rw [lt_div_iff₀ (by positivity)] at h; linarith
    rw [Real.dist_eq, sub_zero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hη_zero_out y hy, inner_zero_right]]
    let αj : ℝ := (Real.sqrt (t j)) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ))
    let qj : ℝ := Real.sqrt (t j) / Real.sqrt (ε j)
    let x0k : Space3 := (Real.sqrt (ε j))⁻¹ • (cfg.centers i - cfg.centers k)
    have hqj_pos : 0 < qj := div_pos hsqj hsqε
    have harg_eq : ∀ y : Space3,
        (Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers k) = x0k + qj • y := fun y => by
      dsimp [x0k, qj]
      rw [show cfg.centers i + Real.sqrt (t j) • y - cfg.centers k =
          (cfg.centers i - cfg.centers k) + Real.sqrt (t j) • y by abel,
        smul_add, smul_smul, div_eq_inv_mul]
    have hfn_mem : MemLp (fun y : Space3 => αj • (sp.embed (f j k)).1 (x0k + qj • y)) 2 volume :=
      (memLp_comp_add_smul (sp.embed (f j k)).1 x0k hqj_pos).const_smul αj
    have hrew_fn : ∀ y : Space3, (Real.sqrt (t j)) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
        (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers k))) =
        αj • (sp.embed (f j k)).1 (x0k + qj • y) := fun y => by
      rw [smul_smul, harg_eq]
    simp_rw [hrew_fn]
    have hint_in : IntegrableOn (fun y : Space3 => inner ℝ (αj • (sp.embed (f j k)).1 (x0k + qj • y)) (η y))
        (Metric.ball (0 : Space3) Rη) :=
      ((L2.integrable_inner (hfn_mem.toLp _) (hη_mem.toLp η)).congr (by
        filter_upwards [hfn_mem.coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2])).integrableOn
    have hcs := setIntegral_ball_mul_le_sqrt (R := Rη)
      (hfn_mem.norm.restrict (s := Metric.ball (0 : Space3) Rη))
      (hη_mem.norm.restrict (s := Metric.ball (0 : Space3) Rη))
    simp_rw [abs_of_nonneg (norm_nonneg _)] at hcs
    -- Change variable `z = x0k + qj • y`: ball maps into `(Metric.ball 0 M0)ᶜ`!
    have hball_out : Metric.ball x0k (qj * Rη) ⊆ (Metric.ball (0 : Space3) M0)ᶜ := by
      intro z hz hmem0
      rw [Metric.mem_ball, dist_zero_right] at hmem0
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hx0k_norm : ‖x0k‖ ≥ d_sep / Real.sqrt (ε j) := by
        dsimp [x0k]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqε.le), ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right hdist_ki hsqε.le
      have htri : ‖x0k‖ ≤ ‖z - x0k‖ + ‖z‖ := by
        have := norm_sub_le (x0k - z) (-z)
        simpa [sub_neg_eq_add, norm_sub_rev] using norm_add_le (x0k - z) z
      have h1 : d_sep / Real.sqrt (ε j) < qj * Rη + M0 := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hsqε
      rw [div_mul_cancel₀ _ hsqε.ne', add_mul] at h2
      have hqj_mul : qj * Rη * Real.sqrt (ε j) = Real.sqrt (t j) * Rη := by
        dsimp [qj]; field_simp [hsqε.ne']
      rw [hqj_mul] at h2; linarith
    have hcoeff_le1 : αj ^ 2 * qj ^ (-(3 : ℝ)) ≤ 1 := by
      have hα_pos : 0 < αj := mul_pos (Real.rpow_pos_of_pos hsqj _) (Real.rpow_pos_of_pos hεj _)
      have hα_eq : αj ^ 2 * qj ^ (-(3 : ℝ)) = (ε j / t j) ^ ((1 : ℝ) / 2 + 2 * a) := by
        dsimp [αj, qj]
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hsqj.le, ← Real.rpow_mul hεj.le,
          Real.div_rpow hsqj.le hsqε.le, Real.div_rpow hεj.le htj.le,
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul htj.le, ← Real.rpow_mul htj.le, ← Real.rpow_mul hεj.le]
        have h2 : (ε j) ^ ((a - (1 : ℝ) / 2) * 2) / (ε j) ^ ((1 : ℝ) / 2 * (-3)) =
            (ε j) ^ ((1 : ℝ) / 2 + 2 * a) := by
          rw [← Real.rpow_sub hεj]; congr 1; ring
        have h1 : (t j) ^ ((1 : ℝ) / 2 * ((1 - 2 * a) * 2)) * (t j) ^ ((1 : ℝ) / 2 * (-3)) =
            ((t j) ^ ((1 : ℝ) / 2 + 2 * a))⁻¹ := by
          rw [← Real.rpow_add htj, ← Real.rpow_neg htj.le]; congr 1; ring
        calc (t j) ^ ((1 : ℝ) / 2 * ((1 - 2 * a) * 2)) * (ε j) ^ ((a - 1 / 2) * 2) *
              ((t j) ^ ((1 : ℝ) / 2 * (-3)) / (ε j) ^ ((1 : ℝ) / 2 * (-3)))
            = ((t j) ^ ((1 : ℝ) / 2 * ((1 - 2 * a) * 2)) * (t j) ^ ((1 : ℝ) / 2 * (-3))) *
              ((ε j) ^ ((a - 1 / 2) * 2) / (ε j) ^ ((1 : ℝ) / 2 * (-3))) := by ring
          _ = ((t j) ^ ((1 : ℝ) / 2 + 2 * a))⁻¹ * (ε j) ^ ((1 : ℝ) / 2 + 2 * a) := by rw [h1, h2]
          _ = (ε j) ^ ((1 : ℝ) / 2 + 2 * a) / (t j) ^ ((1 : ℝ) / 2 + 2 * a) := by rw [mul_comm, ← div_eq_mul_inv]
      rw [hα_eq]
      exact Real.rpow_le_one (div_nonneg hεj.le htj.le) hσj_le1 (by positivity)
    have hL2_lt : ∫ y in Metric.ball (0 : Space3) Rη, ‖αj • (sp.embed (f j k)).1 (x0k + qj • y)‖ ^ 2 < 4 * δ1 := by
      have hrew : (fun y : Space3 => ‖αj • (sp.embed (f j k)).1 (x0k + qj • y)‖ ^ 2) =
          fun y => αj ^ 2 * ‖(sp.embed (f j k)).1 (x0k + qj • y)‖ ^ 2 := by
        funext y; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hrew, integral_const_mul,
        setIntegral_ball_comp_add_smul x0k hqj_pos hRη_pos (fun z => ‖(sp.embed (f j k)).1 z‖ ^ 2), smul_eq_mul, ← mul_assoc]
      have hset_le : ∫ z in Metric.ball x0k (qj * Rη), ‖(sp.embed (f j k)).1 z‖ ^ 2 ≤
          ∫ z in (Metric.ball (0 : Space3) M0)ᶜ, ‖(sp.embed (f j k)).1 z‖ ^ 2 :=
        setIntegral_mono_set ((Lp.memLp (sp.embed (f j k)).1).norm.integrable_sq).integrableOn
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hball_out)
      have htri_L2 : ∫ z in (Metric.ball (0 : Space3) M0)ᶜ, ‖(sp.embed (f j k)).1 z‖ ^ 2 ≤
          2 * ‖f j k - f_lim k‖ ^ 2 + 2 * ∫ z in (Metric.ball (0 : Space3) M0)ᶜ, ‖(sp.embed (f_lim k)).1 z‖ ^ 2 := by
        have hdiff_ae : ∀ᵐ z : Space3, ‖(sp.embed (f j k)).1 z‖ ^ 2 ≤
            2 * ‖((sp.embed (f j k - f_lim k)).1 : Space3 → Space3) z‖ ^ 2 +
            2 * ‖(sp.embed (f_lim k)).1 z‖ ^ 2 := by
          have hsub : (sp.embed (f j k - f_lim k)).1 = (sp.embed (f j k)).1 - (sp.embed (f_lim k)).1 := by simp
          rw [hsub]
          filter_upwards [Lp.coeFn_sub (sp.embed (f j k)).1 (sp.embed (f_lim k)).1] with z hz
          have h1 : (((sp.embed (f j k)).1 - (sp.embed (f_lim k)).1 : L2Field) : Space3 → Space3) z =
              (sp.embed (f j k)).1 z - (sp.embed (f_lim k)).1 z := hz
          rw [h1]
          have htri : ‖(sp.embed (f j k)).1 z‖ ≤ ‖(sp.embed (f j k)).1 z - (sp.embed (f_lim k)).1 z‖ +
              ‖(sp.embed (f_lim k)).1 z‖ := by simpa using norm_add_le ((sp.embed (f j k)).1 z - (sp.embed (f_lim k)).1 z) ((sp.embed (f_lim k)).1 z)
          nlinarith [sq_nonneg (‖(sp.embed (f j k)).1 z - (sp.embed (f_lim k)).1 z‖ - ‖(sp.embed (f_lim k)).1 z‖),
            norm_nonneg ((sp.embed (f j k)).1 z)]
        have hint1 : IntegrableOn (fun z : Space3 => 2 * ‖(sp.embed (f j k - f_lim k)).1 z‖ ^ 2) (Metric.ball (0 : Space3) M0)ᶜ :=
          (((Lp.memLp (sp.embed (f j k - f_lim k)).1).norm.integrable_sq).const_mul 2).integrableOn
        have hint2 : IntegrableOn (fun z : Space3 => 2 * ‖(sp.embed (f_lim k)).1 z‖ ^ 2) (Metric.ball (0 : Space3) M0)ᶜ :=
          (((Lp.memLp (sp.embed (f_lim k)).1).norm.integrable_sq).const_mul 2).integrableOn
        have hint12 : IntegrableOn (fun z : Space3 => 2 * ‖(sp.embed (f j k - f_lim k)).1 z‖ ^ 2 +
            2 * ‖(sp.embed (f_lim k)).1 z‖ ^ 2) (Metric.ball (0 : Space3) M0)ᶜ := hint1.add hint2
        have hstep1 := setIntegral_mono_ae_restrict ((Lp.memLp (sp.embed (f j k)).1).norm.integrable_sq).integrableOn
          hint12 (ae_restrict_of_ae hdiff_ae)
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hstep1
        have hglob : ∫ z in (Metric.ball (0 : Space3) M0)ᶜ, ‖(sp.embed (f j k - f_lim k)).1 z‖ ^ 2 ≤
            ‖f j k - f_lim k‖ ^ 2 := by
          have h1 := setIntegral_le_integral (s := (Metric.ball (0 : Space3) M0)ᶜ)
            ((Lp.memLp (sp.embed (f j k - f_lim k)).1).norm.integrable_sq)
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          rw [LaneA.integral_norm_sq_eq_norm_sq] at h1
          have hnm : ‖(sp.embed (f j k - f_lim k)).1‖ = ‖f j k - f_lim k‖ :=
            sp.embed.norm_map (f j k - f_lim k)
          rw [hnm] at h1; exact h1
        linarith
      have hf_diff_lt : ‖f j k - f_lim k‖ ^ 2 < δ1 := by
        have h := hN1 j hj1; rw [dist_eq_norm] at h
        calc ‖f j k - f_lim k‖ ^ 2 < (Real.sqrt δ1) ^ 2 := by nlinarith [norm_nonneg (f j k - f_lim k), Real.sqrt_nonneg δ1]
          _ = δ1 := Real.sq_sqrt hδ1_pos.le
      have htot_lt : ∫ z in Metric.ball x0k (qj * Rη), ‖(sp.embed (f j k)).1 z‖ ^ 2 < 4 * δ1 := by
        linarith [hset_le, htri_L2, htail_lt, hf_diff_lt]
      have hnn : 0 ≤ ∫ z in Metric.ball x0k (qj * Rη), ‖(sp.embed (f j k)).1 z‖ ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
      nlinarith
    have hsqrt_lt : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖αj • (sp.embed (f j k)).1 (x0k + qj • y)‖ ^ 2) <
        δ / (Nη + 1) := by
      have h1 : Real.sqrt (4 * δ1) = δ / (Nη + 1) := by
        dsimp [δ1]
        rw [show 4 * ((δ / (Nη + 1)) ^ 2 / 4) = (δ / (Nη + 1)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [← h1]
      exact Real.sqrt_lt_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _) hL2_lt
    calc |∫ y in Metric.ball (0 : Space3) Rη, inner ℝ (αj • (sp.embed (f j k)).1 (x0k + qj • y)) (η y)|
        ≤ ∫ y in Metric.ball (0 : Space3) Rη, |inner ℝ (αj • (sp.embed (f j k)).1 (x0k + qj • y)) (η y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in Metric.ball (0 : Space3) Rη, ‖αj • (sp.embed (f j k)).1 (x0k + qj • y)‖ * ‖η y‖ :=
          setIntegral_mono_on hint_in.abs (integrable_mul_of_memLp_two hfn_mem.norm hη_mem.norm).integrableOn
            measurableSet_ball fun y _ => abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖αj • (sp.embed (f j k)).1 (x0k + qj • y)‖ ^ 2) * Nη := hcs
      _ ≤ (δ / (Nη + 1)) * Nη := mul_le_mul_of_nonneg_right hsqrt_lt.le hNη_nn
      _ < δ := by
          have hpos : 0 < Nη + 1 := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]; nlinarith
  -- Step 3: Center `k = i` term limit (both `σ = 0` and `0 < σ ≤ 1`)
  have hself_lim : Filter.Tendsto (fun j =>
      ∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
        (sp.embed (f j i)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers i)))) (η y))
      Filter.atTop (nhds (if σ = 0 then 0 else
        ∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f_lim i)).1 ((Real.sqrt σ)⁻¹ • y)) (η y))) := by
    have hsimp_i : ∀ j,
        (∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j i)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers i)))) (η y)) =
        (ε j / t j) ^ (a + 1) * ∫ z : Space3, inner ℝ ((sp.embed (f j i)).1 z) (η (Real.sqrt (ε j / t j) • z)) := by
      intro j
      have hεj : 0 < ε j := (ht_pos j).1
      have htj : 0 < t j := lt_of_lt_of_le hεj (ht_pos j).2.1
      have hσj : 0 < ε j / t j := div_pos hεj htj
      have hsqσ : 0 < Real.sqrt (ε j / t j) := Real.sqrt_pos.mpr hσj
      have hcoeff : (Real.sqrt (t j)) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ)) = (ε j / t j) ^ (a - (1 / 2 : ℝ)) := by
        calc (Real.sqrt (t j)) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ))
            = (ε j) ^ (a - (1 / 2 : ℝ)) * (t j) ^ (-(a - (1 / 2 : ℝ))) := by
              rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_mul htj.le]; congr 2; ring
          _ = (ε j / t j) ^ (a - (1 / 2 : ℝ)) := by
              rw [Real.rpow_neg htj.le, ← div_eq_mul_inv, ← Real.div_rpow hεj.le htj.le]
      have hscale : (Real.sqrt (ε j))⁻¹ * Real.sqrt (t j) = (Real.sqrt (ε j / t j))⁻¹ := by
        rw [Real.sqrt_div hεj.le, inv_div, div_eq_inv_mul]
      have hrew1 : (fun y : Space3 => inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f j i)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers i)))) (η y)) =
          fun y => (ε j / t j) ^ (a - (1 / 2 : ℝ)) *
            inner ℝ ((sp.embed (f j i)).1 ((Real.sqrt (ε j / t j))⁻¹ • y)) (η y) := by
        funext y
        rw [add_sub_cancel_left, smul_smul, hcoeff, smul_smul, hscale, real_inner_smul_left]
      rw [hrew1, integral_const_mul]
      have hchg := space3_smul_integral (Real.sqrt (ε j / t j))⁻¹ (inv_pos.mpr hsqσ)
        (fun z : Space3 => inner ℝ ((sp.embed (f j i)).1 z) (η (Real.sqrt (ε j / t j) • z)))
      have hrew2 : (fun y : Space3 => inner ℝ ((sp.embed (f j i)).1 ((Real.sqrt (ε j / t j))⁻¹ • y)) (η y)) =
          fun y => inner ℝ ((sp.embed (f j i)).1 ((Real.sqrt (ε j / t j))⁻¹ • y))
            (η (Real.sqrt (ε j / t j) • ((Real.sqrt (ε j / t j))⁻¹ • y))) := by
        funext y; rw [smul_inv_smul₀ hsqσ.ne']
      rw [hrew2, hchg, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [Real.inv_rpow hsqσ.le, Real.rpow_neg hsqσ.le, inv_inv, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hσj.le, ← Real.rpow_add hσj]
      congr 1; ring
    simp_rw [hsimp_i]
    by_cases hσ_zero : σ = 0
    · simp only [hσ_zero, ↓reduceIte]
      rcases Metric.tendsto_atTop.mp (hf_lim i) 1 one_pos with ⟨Nf, hNf⟩
      let Mf : ℝ := ‖f_lim i‖ + 1
      have hbd_ev : ∀ᶠ j in Filter.atTop,
          ‖(ε j / t j) ^ (a + 1) * ∫ z : Space3, inner ℝ ((sp.embed (f j i)).1 z) (η (Real.sqrt (ε j / t j) • z))‖ ≤
            (ε j / t j) ^ ((1 : ℝ) / 4 + a) * (Mf * ‖hη_mem.toLp η‖) := by
        rw [Filter.eventually_atTop]
        refine ⟨Nf, fun j hj => ?_⟩
        have hεj : 0 < ε j := (ht_pos j).1
        have htj : 0 < t j := lt_of_lt_of_le hεj (ht_pos j).2.1
        have hσj : 0 < ε j / t j := div_pos hεj htj
        have hsqσ : 0 < Real.sqrt (ε j / t j) := Real.sqrt_pos.mpr hσj
        have hη_s : MemLp (fun z : Space3 => η (Real.sqrt (ε j / t j) • z)) 2 volume :=
          (hη.1.continuous.comp (continuous_const_smul _)).memLp_of_hasCompactSupport
            (hη.2.comp_homeomorph (Homeomorph.smulOfNeZero (Real.sqrt (ε j / t j)) hsqσ.ne'))
        have hinner_eq : ∫ z : Space3, inner ℝ ((sp.embed (f j i)).1 z) (η (Real.sqrt (ε j / t j) • z)) =
            inner ℝ (sp.embed (f j i)).1 (hη_s.toLp _) := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hη_s.coeFn_toLp] with z hz; rw [hz]
        have hnorm_ηs : ‖hη_s.toLp _‖ = (ε j / t j) ^ (-(3 : ℝ) / 4) * ‖hη_mem.toLp η‖ := by
          have hsq : ‖hη_s.toLp _‖ ^ 2 = ((ε j / t j) ^ (-(3 : ℝ) / 4) * ‖hη_mem.toLp η‖) ^ 2 := by
            rw [← LaneA.integral_norm_sq_eq_norm_sq, mul_pow, ← LaneA.integral_norm_sq_eq_norm_sq]
            have h1 : ∫ z : Space3, ‖(hη_s.toLp _ : Space3 → Space3) z‖ ^ 2 =
                ∫ z : Space3, ‖η (Real.sqrt (ε j / t j) • z)‖ ^ 2 :=
              integral_congr_ae (by filter_upwards [hη_s.coeFn_toLp] with z hz; rw [hz])
            have h2 : ∫ z : Space3, ‖(hη_mem.toLp η : Space3 → Space3) z‖ ^ 2 = ∫ z : Space3, ‖η z‖ ^ 2 :=
              integral_congr_ae (by filter_upwards [hη_mem.coeFn_toLp] with z hz; rw [hz])
            rw [h1, h2, space3_smul_integral (Real.sqrt (ε j / t j)) hsqσ (fun y => ‖η y‖ ^ 2), smul_eq_mul]
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσj.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hσj.le]
            congr 1; ring
          nlinarith [norm_nonneg (hη_s.toLp _), mul_nonneg (Real.rpow_nonneg hσj.le (-(3 : ℝ) / 4)) (norm_nonneg (hη_mem.toLp η))]
        have hf_le : ‖(sp.embed (f j i)).1‖ ≤ Mf := by
          have h1 : ‖(sp.embed (f j i)).1‖ = ‖f j i‖ := sp.embed.norm_map _
          have h2 := hNf j hj; rw [dist_eq_norm] at h2
          have htri : ‖f j i‖ ≤ ‖f j i - f_lim i‖ + ‖f_lim i‖ := by simpa using norm_add_le (f j i - f_lim i) (f_lim i)
          dsimp [Mf]; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hσj _), hinner_eq]
        calc (ε j / t j) ^ (a + 1) * |inner ℝ (sp.embed (f j i)).1 (hη_s.toLp _)|
            ≤ (ε j / t j) ^ (a + 1) * (‖(sp.embed (f j i)).1‖ * ‖hη_s.toLp _‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.rpow_nonneg hσj.le _)
          _ ≤ (ε j / t j) ^ (a + 1) * (Mf * ((ε j / t j) ^ (-(3 : ℝ) / 4) * ‖hη_mem.toLp η‖)) := by
              rw [hnorm_ηs]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_le (by positivity))
                (Real.rpow_nonneg hσj.le _)
          _ = ((ε j / t j) ^ (a + 1) * (ε j / t j) ^ (-(3 : ℝ) / 4)) * (Mf * ‖hη_mem.toLp η‖) := by ring
          _ = (ε j / t j) ^ ((1 : ℝ) / 4 + a) * (Mf * ‖hη_mem.toLp η‖) := by
              rw [← Real.rpow_add hσj]; congr 2; ring
      have hpow_z : Filter.Tendsto (fun j => (ε j / t j) ^ ((1 : ℝ) / 4 + a) * (Mf * ‖hη_mem.toLp η‖))
          Filter.atTop (nhds 0) := by
        have he_pos : 0 < (1 : ℝ) / 4 + a := by positivity
        have h1 : Filter.Tendsto (fun j => (ε j / t j) ^ ((1 : ℝ) / 4 + a)) Filter.atTop (nhds ((0 : ℝ) ^ ((1 : ℝ) / 4 + a))) :=
          (Real.continuous_rpow_const he_pos.le).continuousAt.tendsto.comp (by simpa [hσ_zero] using hσ_lim)
        rw [Real.zero_rpow he_pos.ne'] at h1
        simpa using h1.mul_const (Mf * ‖hη_mem.toLp η‖)
      exact squeeze_zero_norm' hbd_ev hpow_z
    · simp only [hσ_zero, ↓reduceIte]
      have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ_zero)
      have hsqσ_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ_pos
      have hrhs_eq : ∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) •
            (sp.embed (f_lim i)).1 ((Real.sqrt σ)⁻¹ • y)) (η y) =
          σ ^ (a + 1) * ∫ z : Space3, inner ℝ ((sp.embed (f_lim i)).1 z) (η (Real.sqrt σ • z)) := by
        have h1 : (fun y : Space3 => inner ℝ (σ ^ (a - (1 / 2 : ℝ)) •
              (sp.embed (f_lim i)).1 ((Real.sqrt σ)⁻¹ • y)) (η y)) =
            fun y => σ ^ (a - (1 / 2 : ℝ)) *
              inner ℝ ((sp.embed (f_lim i)).1 ((Real.sqrt σ)⁻¹ • y)) (η (Real.sqrt σ • ((Real.sqrt σ)⁻¹ • y))) := by
          funext y; rw [smul_inv_smul₀ hsqσ_pos.ne', real_inner_smul_left]
        rw [h1, integral_const_mul,
          space3_smul_integral (Real.sqrt σ)⁻¹ (inv_pos.mpr hsqσ_pos)
            (fun z => inner ℝ ((sp.embed (f_lim i)).1 z) (η (Real.sqrt σ • z))),
          smul_eq_mul, ← mul_assoc]
        congr 1
        rw [Real.inv_rpow hsqσ_pos.le, Real.rpow_neg hsqσ_pos.le, inv_inv, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hσ_pos.le, ← Real.rpow_add hσ_pos]
        congr 1; ring
      rw [hrhs_eq]
      have hpow_lim : Filter.Tendsto (fun j => (ε j / t j) ^ (a + 1)) Filter.atTop (nhds (σ ^ (a + 1))) :=
        (Real.continuousAt_rpow_const σ (a + 1) (Or.inl hσ_pos.ne')).tendsto.comp hσ_lim
      have hint_lim : Filter.Tendsto (fun j =>
          ∫ z : Space3, inner ℝ ((sp.embed (f j i)).1 z) (η (Real.sqrt (ε j / t j) • z)))
          Filter.atTop (nhds (∫ z : Space3, inner ℝ ((sp.embed (f_lim i)).1 z) (η (Real.sqrt σ • z)))) := by
        -- Use `continuousOn_pairing_L2`? Even simpler: `L2.inner` continuity directly!
        have hsqσ_lim : Filter.Tendsto (fun j => Real.sqrt (ε j / t j)) Filter.atTop (nhds (Real.sqrt σ)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hσ_lim
        have hη_L2_lim : Filter.Tendsto (fun j =>
            ((hη.1.continuous.comp (continuous_const_smul (Real.sqrt (ε j / t j)))).memLp_of_hasCompactSupport
              (p := 2) (μ := (volume : Measure Space3))
              (hη.2.comp_homeomorph (Homeomorph.smulOfNeZero (Real.sqrt (ε j / t j))
                (Real.sqrt_pos.mpr (div_pos (ht_pos j).1 (lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1))).ne'))).toLp _)
            Filter.atTop (nhds (((hη.1.continuous.comp (continuous_const_smul (Real.sqrt σ))).memLp_of_hasCompactSupport
              (p := 2) (μ := (volume : Measure Space3))
              (hη.2.comp_homeomorph (Homeomorph.smulOfNeZero (Real.sqrt σ) hsqσ_pos.ne'))).toLp _)) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          have hη_uc : UniformContinuous η := hη.2.uniformContinuous_of_continuous hη.1.continuous
          let R_big : ℝ := (2 / Real.sqrt σ) * Rη
          have hRbig_pos : 0 < R_big := by positivity
          let V_big : ℝ := (volume (Metric.closedBall (0 : Space3) R_big)).toReal
          have hVbig_nn : 0 ≤ V_big := ENNReal.toReal_nonneg
          obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.uniformContinuous_iff.mp hη_uc (δ / Real.sqrt (V_big + 1)) (by positivity)
          have hδ2 : 0 < min (Real.sqrt σ / 2) (δ1 / (R_big + 1)) := lt_min (by positivity) (by positivity)
          rcases Metric.tendsto_atTop.mp hsqσ_lim (min (Real.sqrt σ / 2) (δ1 / (R_big + 1))) hδ2 with ⟨N0, hN0⟩
          refine ⟨N0, fun j hj => ?_⟩
          have hj_lt := hN0 j hj
          have hge_half : Real.sqrt σ / 2 ≤ Real.sqrt (ε j / t j) := by
            have h1 := lt_of_lt_of_le hj_lt (min_le_left _ _)
            rw [Real.dist_eq, abs_lt] at h1; linarith [h1.1]
          have hdiff_lt : |Real.sqrt (ε j / t j) - Real.sqrt σ| < δ1 / (R_big + 1) := by
            simpa [Real.dist_eq] using lt_of_lt_of_le hj_lt (min_le_right _ _)
          have hmj : MemLp (fun z : Space3 => η (Real.sqrt (ε j / t j) • z)) 2 volume :=
            (hη.1.continuous.comp (continuous_const_smul (Real.sqrt (ε j / t j)))).memLp_of_hasCompactSupport
              (hη.2.comp_homeomorph (Homeomorph.smulOfNeZero (Real.sqrt (ε j / t j))
                (Real.sqrt_pos.mpr (div_pos (ht_pos j).1 (lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1))).ne'))
          have hm0 : MemLp (fun z : Space3 => η (Real.sqrt σ • z)) 2 volume :=
            (hη.1.continuous.comp (continuous_const_smul (Real.sqrt σ))).memLp_of_hasCompactSupport
              (hη.2.comp_homeomorph (Homeomorph.smulOfNeZero (Real.sqrt σ) hsqσ_pos.ne'))
          let f_j : L2Field := hmj.toLp _
          let f_0 : L2Field := hm0.toLp _
          change dist f_j f_0 < δ
          rw [dist_eq_norm]
          have hsq_lt : ‖f_j - f_0‖ ^ 2 < δ ^ 2 := by
            rw [← LaneA.integral_norm_sq_eq_norm_sq]
            have hcongr : (fun z : Space3 => ‖((f_j - f_0 : L2Field) : Space3 → Space3) z‖ ^ 2) =ᵐ[volume]
                fun z => ‖η (Real.sqrt (ε j / t j) • z) - η (Real.sqrt σ • z)‖ ^ 2 := by
              filter_upwards [Lp.coeFn_sub f_j f_0, hmj.coeFn_toLp, hm0.coeFn_toLp] with z hz1 hz2 hz3
              have : ((f_j - f_0 : L2Field) : Space3 → Space3) z = f_j z - f_0 z := hz1
              rw [this, hz2, hz3]
            rw [integral_congr_ae hcongr,
              ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space3) R_big) fun z hz => by
                have hz_gt : R_big < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
                have h1 : Real.sqrt (ε j / t j) • z ∉ Metric.ball (0 : Space3) Rη := by
                  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), not_lt]
                  calc Rη = (Real.sqrt σ / 2) * R_big := by dsimp [R_big]; field_simp [hsqσ_pos.ne']
                    _ ≤ Real.sqrt (ε j / t j) * ‖z‖ := mul_le_mul hge_half hz_gt.le (by positivity) (Real.sqrt_nonneg _)
                have h2 : Real.sqrt σ • z ∉ Metric.ball (0 : Space3) Rη := by
                  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hsqσ_pos.le, not_lt]
                  calc Rη = (Real.sqrt σ / 2) * R_big := by dsimp [R_big]; field_simp [hsqσ_pos.ne']
                    _ ≤ Real.sqrt σ * ‖z‖ := mul_le_mul (by linarith) hz_gt.le (by positivity) hsqσ_pos.le
                rw [hη_zero_out _ h1, hη_zero_out _ h2, sub_self, norm_zero, zero_pow (by norm_num)]]
            have hint_d : IntegrableOn (fun z : Space3 => ‖η (Real.sqrt (ε j / t j) • z) - η (Real.sqrt σ • z)‖ ^ 2)
                (Metric.closedBall (0 : Space3) R_big) :=
              (((hη.1.continuous.comp (continuous_const_smul _)).sub
                (hη.1.continuous.comp (continuous_const_smul _))).norm.pow 2).continuousOn.integrableOn_compact
                (isCompact_closedBall (0 : Space3) R_big)
            have hle : ∫ z in Metric.closedBall (0 : Space3) R_big,
                ‖η (Real.sqrt (ε j / t j) • z) - η (Real.sqrt σ • z)‖ ^ 2 ≤
                ∫ _z in Metric.closedBall (0 : Space3) R_big, (δ / Real.sqrt (V_big + 1)) ^ 2 :=
              setIntegral_mono_on hint_d (integrableOn_const (hs := measure_closedBall_lt_top.ne))
                measurableSet_closedBall fun z hz => by
                  have hz_le : ‖z‖ ≤ R_big := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
                  have hdz : dist (Real.sqrt (ε j / t j) • z) (Real.sqrt σ • z) < δ1 := by
                    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
                    calc |Real.sqrt (ε j / t j) - Real.sqrt σ| * ‖z‖
                        ≤ |Real.sqrt (ε j / t j) - Real.sqrt σ| * (R_big + 1) :=
                          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
                      _ < (δ1 / (R_big + 1)) * (R_big + 1) := mul_lt_mul_of_pos_right hdiff_lt (by positivity)
                      _ = δ1 := div_mul_cancel₀ _ (by positivity)
                  have hlt := hδ1 hdz; rw [dist_eq_norm] at hlt
                  exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
            rw [setIntegral_const, smul_eq_mul, Measure.real, div_pow, Real.sq_sqrt (by positivity)] at hle
            have hlt2 : V_big * (δ ^ 2 / (V_big + 1)) < δ ^ 2 := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hδ]
            linarith
          nlinarith [norm_nonneg (f_j - f_0)]
        have hf_L2_lim : Filter.Tendsto (fun j => (sp.embed (f j i)).1) Filter.atTop (nhds (sp.embed (f_lim i)).1) :=
          (continuous_subtype_val.comp sp.embed.continuous).continuousAt.tendsto.comp (hf_lim i)
        have hinner_lim := Filter.Tendsto.inner (𝕜 := ℝ) hf_L2_lim hη_L2_lim
        have hlim_eq : inner ℝ (sp.embed (f_lim i)).1
            (((hη.1.continuous.comp (continuous_const_smul (Real.sqrt σ))).memLp_of_hasCompactSupport
              (p := 2) (μ := (volume : Measure Space3))
              (hη.2.comp_homeomorph (Homeomorph.smulOfNeZero (Real.sqrt σ) hsqσ_pos.ne'))).toLp _) =
            ∫ z : Space3, inner ℝ ((sp.embed (f_lim i)).1 z) (η (Real.sqrt σ • z)) := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [((hη.1.continuous.comp (continuous_const_smul (Real.sqrt σ))).memLp_of_hasCompactSupport
              (p := 2) (μ := (volume : Measure Space3))
              (hη.2.comp_homeomorph (Homeomorph.smulOfNeZero (Real.sqrt σ) hsqσ_pos.ne'))).coeFn_toLp] with z hz
          rw [hz]; rfl
        rw [hlim_eq] at hinner_lim
        refine hinner_lim.congr (fun j => ?_)
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [((hη.1.continuous.comp (continuous_const_smul (Real.sqrt (ε j / t j)))).memLp_of_hasCompactSupport
            (p := 2) (μ := (volume : Measure Space3))
            (hη.2.comp_homeomorph (Homeomorph.smulOfNeZero (Real.sqrt (ε j / t j))
              (Real.sqrt_pos.mpr (div_pos (ht_pos j).1 (lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1))).ne'))).coeFn_toLp] with z hz
        rw [hz]; rfl
      exact hpow_lim.mul hint_lim
  -- Combine Steps 1, 2, 3 via `hw0_ae`!
  have hsum_lim : Filter.Tendsto (fun j =>
      (∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) •
          mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) (η y)) +
      ∑ k : Fin m,
        ∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers k)))) (η y))
      Filter.atTop (nhds (if σ = 0 then 0 else
        ∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f_lim i)).1 ((Real.sqrt σ)⁻¹ • y)) (η y))) := by
    have hsum_k : Filter.Tendsto (fun j => ∑ k : Fin m,
        ∫ y : Space3, inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
          (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers k)))) (η y))
        Filter.atTop (nhds (∑ k : Fin m, if k = i then (if σ = 0 then 0 else
          ∫ y : Space3, inner ℝ (σ ^ (a - (1 / 2 : ℝ)) • (sp.embed (f_lim i)).1 ((Real.sqrt σ)⁻¹ • y)) (η y)) else 0)) :=
      tendsto_finsetSum _ fun k _ => by
        by_cases hki : k = i
        · subst hki; simpa using hself_lim
        · simp only [hki, ↓reduceIte]; exact hother_lim k hki
    have htot := hg_lim.add hsum_k
    simpa [Finset.sum_ite_eq'] using htot
  refine hsum_lim.congr fun j => ?_
  have hεj : 0 < ε j := (ht_pos j).1
  have htj : 0 < t j := lt_of_lt_of_le hεj (ht_pos j).2.1
  have hsqj : 0 < Real.sqrt (t j) := Real.sqrt_pos.mpr htj
  have hsqε : 0 < Real.sqrt (ε j) := Real.sqrt_pos.mpr hεj
  have hqmp : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i + Real.sqrt (t j) • y) volume volume := by
    let e : Space3 ≃ₜ Space3 := (Homeomorph.smulOfNeZero (Real.sqrt (t j)) hsqj.ne').trans (Homeomorph.addLeft (cfg.centers i))
    have hfun : (fun y : Space3 => cfg.centers i + Real.sqrt (t j) • y) = ⇑e := by funext y; rfl
    rw [hfun]
    refine ⟨e.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply e.measurable hs]
    have hpre : e ⁻¹' s = (Real.sqrt (t j))⁻¹ • ((fun u => cfg.centers i + u) ⁻¹' s) := by
      ext y; simp [e, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hsqj.ne')]
    change volume (e ⁻¹' s) = 0
    rw [hpre, Measure.addHaar_smul, finrank_euclideanSpace_fin]
    rw [(measurePreserving_add_left (volume : Measure Space3) (cfg.centers i)).measure_preimage hs.nullMeasurableSet, h0, mul_zero]
  have hint_g : Integrable (fun y : Space3 => inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) •
      mollify ker (ε j) g.1 (cfg.centers i + Real.sqrt (t j) • y)) (η y)) volume := by
    have hm0 : MemLp (mollify ker (ε j) g.1) 2 volume := (integral_mollify_sq_le ker hεj (Lp.memLp g.1)).1
    have h1 := (memLp_comp_add_smul (hm0.toLp _) (cfg.centers i) hsqj).ae_eq (hqmp.ae_eq_comp hm0.coeFn_toLp)
    have h2 := h1.const_smul ((Real.sqrt (t j)) ^ (1 - 2 * a))
    refine (L2.integrable_inner (h2.toLp _) (hη_mem.toLp η)).congr ?_
    filter_upwards [h2.coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2]; rfl
  have hint_k : ∀ k : Fin m, Integrable (fun y : Space3 =>
      inner ℝ ((Real.sqrt (t j)) ^ (1 - 2 * a) • ((ε j) ^ (a - (1 / 2 : ℝ)) •
        (sp.embed (f j k)).1 ((Real.sqrt (ε j))⁻¹ • (cfg.centers i + Real.sqrt (t j) • y - cfg.centers k)))) (η y)) volume := by
    intro k
    let qj : ℝ := Real.sqrt (t j) / Real.sqrt (ε j)
    let x0k : Space3 := (Real.sqrt (ε j))⁻¹ • (cfg.centers i - cfg.centers k)
    have hmem : MemLp (fun y : Space3 => ((Real.sqrt (t j)) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ))) •
        (sp.embed (f j k)).1 (x0k + qj • y)) 2 volume :=
      show MemLp (fun y : Space3 => ((Real.sqrt (t j)) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ))) •
          (sp.embed (f j k)).1 (x0k + qj • y)) 2 volume from
        (memLp_comp_add_smul (sp.embed (f j k)).1 x0k (div_pos hsqj hsqε)).const_smul
          ((Real.sqrt (t j)) ^ (1 - 2 * a) * (ε j) ^ (a - (1 / 2 : ℝ)))
    refine (L2.integrable_inner (hmem.toLp _) (hη_mem.toLp η)).congr ?_
    filter_upwards [hmem.coeFn_toLp, hη_mem.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2]; dsimp [x0k, qj]
    rw [smul_smul, show cfg.centers i + Real.sqrt (t j) • y - cfg.centers k =
        (cfg.centers i - cfg.centers k) + Real.sqrt (t j) • y by abel,
      smul_add, smul_smul, show Real.sqrt (t j) / Real.sqrt (ε j) = (Real.sqrt (ε j))⁻¹ * Real.sqrt (t j) by ring]
  rw [← integral_finsetSum _ fun k _ => hint_k k, ← integral_add hint_g (integrable_finsetSum _ fun k _ => hint_k k)]
  refine integral_congr_ae ?_
  filter_upwards [hqmp.ae_eq_comp (hw0_ae j)] with y hy
  dsimp only [Function.comp_apply] at hy
  rw [hy, smul_add, Finset.smul_sum, inner_add_left, sum_inner]

/-- Local ball `L^{10/3}` bound for spatial mollification:
`∫_{B_R(0)} ‖J_δ u(x)‖^{10/3} dx ≤ ∫_{B_{R + δ}(0)} ‖u(y)‖^{10/3} dy`. -/
lemma integral_ball_mollify_rpow_le (ker : MollifierKernel) {δ R : ℝ} (hδ : 0 < δ) (_hR : 0 < R)
    {u : Space3 → Space3} (hu2 : MemLp u 2 volume)
    (hu103 : IntegrableOn (fun y : Space3 => ‖u y‖ ^ ((10 : ℝ) / 3)) (Metric.ball (0 : Space3) (R + δ))) :
    ∫ x in Metric.ball (0 : Space3) R, ‖mollify ker δ u x‖ ^ ((10 : ℝ) / 3) ≤
      ∫ y in Metric.ball (0 : Space3) (R + δ), ‖u y‖ ^ ((10 : ℝ) / 3) := by
  let K : Space3 → ℝ := fun z => δ ^ (-(3 : ℝ)) * ker.j (δ⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hδ.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul δ⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) δ)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hδ) Metric.ball_subset_closedBall)
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hK_one : ∫ z : Space3, K z = 1 := mollifier_kernel_integral_one ker hδ
  -- Replace `u` by `u_cut = 1_{B_{R + δ}} u` so the `10/3` power is globally integrable on `ℝ³`!
  let u_cut : Space3 → Space3 := (Metric.ball (0 : Space3) (R + δ)).indicator u
  have hu_cut_eq : ∀ x ∈ Metric.ball (0 : Space3) R, mollify ker δ u x = mollify ker δ u_cut x := by
    intro x hx
    unfold mollify
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hK0 : K (x - y) = 0
    · dsimp only; dsimp [K] at hK0; rw [hK0, zero_smul, zero_smul]
    · have hmem_z := mollifier_kernel_support_subset ker hδ hK0
      have hxy : ‖x - y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hmem_z
      have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hy_mem : y ∈ Metric.ball (0 : Space3) (R + δ) := by
        rw [Metric.mem_ball, dist_zero_right]
        have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          simpa [norm_sub_rev] using norm_add_le x (y - x)
        linarith
      simp [u_cut, Set.indicator_of_mem hy_mem]
  have hu_cut_2 : MemLp u_cut 2 volume :=
    hu2.norm.mono' (hu2.aestronglyMeasurable.indicator measurableSet_ball) (Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ Metric.ball (0 : Space3) (R + δ) <;> simp [u_cut, hy])
  have hu_cut_103 : Integrable (fun y : Space3 => ‖u_cut y‖ ^ ((10 : ℝ) / 3)) volume := by
    have hrew : (fun y : Space3 => ‖u_cut y‖ ^ ((10 : ℝ) / 3)) =
        (Metric.ball (0 : Space3) (R + δ)).indicator (fun y => ‖u y‖ ^ ((10 : ℝ) / 3)) := by
      funext y; by_cases hy : y ∈ Metric.ball (0 : Space3) (R + δ) <;> simp [u_cut, hy]
    rw [hrew]; exact (integrable_indicator_iff measurableSet_ball).mpr hu103
  have hpt : ∀ x : Space3, ‖mollify ker δ u_cut x‖ ^ ((10 : ℝ) / 3) ≤
      ∫ z : Space3, K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3) := by
    intro x
    have hsq := norm_mollify_sq_le ker hδ hu_cut_2 x
    let I : ℝ := ∫ z : Space3, K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)
    have hI_nn : 0 ≤ I := integral_nonneg fun z => mul_nonneg (hK_nn z) (Real.rpow_nonneg (norm_nonneg _) _)
    have hu_sq_shift : Integrable (fun z : Space3 => ‖u_cut (x - z)‖ ^ 2) volume :=
      (hu_cut_2.norm.integrable_sq).comp_sub_left x
    obtain ⟨MK, hMK⟩ := hK_supp.isCompact.exists_bound_of_continuousOn hK_cont.continuousOn
    have hK_le : ∀ z : Space3, K z ≤ max MK 0 := fun z => by
      by_cases hz : z ∈ tsupport K
      · exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMK z hz)).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz]; exact le_max_right _ _
    have hK_sq_int : Integrable (fun z : Space3 => K z * ‖u_cut (x - z)‖ ^ 2) volume :=
      (hu_sq_shift.const_mul (max MK 0)).mono' (hK_cont.aestronglyMeasurable.mul hu_sq_shift.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hK_le z) (sq_nonneg _))
    have hK_103_int : Integrable (fun z : Space3 => K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) volume :=
      ((hu_cut_103.comp_sub_left x).const_mul (max MK 0)).mono'
        (hK_cont.aestronglyMeasurable.mul (hu_cut_103.comp_sub_left x).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (Real.rpow_nonneg (norm_nonneg _) _))]
          exact mul_le_mul_of_nonneg_right (hK_le z) (Real.rpow_nonneg (norm_nonneg _) _))
    -- Pointwise Young inequality: for every `c > 0`, `‖u‖² ≤ (3/5) c^{-2/3} ‖u‖^{10/3} + (2/5) c`
    have hjensen : ∫ z : Space3, K z * ‖u_cut (x - z)‖ ^ 2 ≤ I ^ ((3 : ℝ) / 5) := by
      by_cases hI0 : I = 0
      · -- For every `ε > 0`, `∫ K ‖u‖² ≤ (2/5) ε`, hence `≤ 0`
        rw [hI0, Real.zero_rpow (by norm_num)]
        by_contra hpos
        push Not at hpos
        let c0 : ℝ := ∫ z : Space3, K z * ‖u_cut (x - z)‖ ^ 2
        have hc0 : 0 < c0 := hpos
        have hyoung : ∀ z : Space3, K z * ‖u_cut (x - z)‖ ^ 2 ≤
            (3 / 5 : ℝ) * c0 ^ (-(2 : ℝ) / 3) * (K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) + (2 / 5 : ℝ) * c0 * K z := by
          intro z
          have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (3 : ℝ) / 5) (w₂ := (2 : ℝ) / 5)
            (p₁ := c0 ^ (-(2 : ℝ) / 3) * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) (p₂ := c0)
            (by norm_num) (by norm_num) (by positivity) hc0.le (by norm_num)
          have hlhs : (c0 ^ (-(2 : ℝ) / 3) * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5) * c0 ^ ((2 : ℝ) / 5) =
              ‖u_cut (x - z)‖ ^ 2 := by
            rw [Real.mul_rpow (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul hc0.le, ← Real.rpow_mul (norm_nonneg _),
              show (-(2 : ℝ) / 3) * ((3 : ℝ) / 5) = -(2 : ℝ) / 5 by ring,
              show ((10 : ℝ) / 3) * ((3 : ℝ) / 5) = (2 : ℝ) by ring,
              mul_comm (c0 ^ _), mul_assoc, ← Real.rpow_add hc0,
              show -(2 : ℝ) / 5 + (2 : ℝ) / 5 = 0 by ring, Real.rpow_zero, mul_one,
              Real.rpow_two]
          rw [hlhs] at hgm
          have hmul := mul_le_mul_of_nonneg_left hgm (hK_nn z)
          linarith
        have hdom_a : Integrable (fun z : Space3 => (3 / 5 : ℝ) * c0 ^ (-(2 : ℝ) / 3) * (K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3))) volume :=
          hK_103_int.const_mul _
        have hdom_b : Integrable (fun z : Space3 => (2 / 5 : ℝ) * c0 * K z) volume := hK_int.const_mul _
        have hdom_ab : Integrable (fun z : Space3 => (3 / 5 : ℝ) * c0 ^ (-(2 : ℝ) / 3) * (K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) +
            (2 / 5 : ℝ) * c0 * K z) volume := hdom_a.add hdom_b
        have hle := integral_mono hK_sq_int hdom_ab hyoung
        rw [integral_add hdom_a hdom_b, integral_const_mul, integral_const_mul, hK_one, mul_one] at hle
        change c0 ≤ (3 / 5 : ℝ) * c0 ^ (-(2 : ℝ) / 3) * I + (2 / 5 : ℝ) * c0 at hle
        rw [hI0, mul_zero, zero_add] at hle
        linarith
      · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
        let c0 : ℝ := I ^ ((3 : ℝ) / 5)
        have hc0 : 0 < c0 := Real.rpow_pos_of_pos hI_pos _
        have hyoung : ∀ z : Space3, K z * ‖u_cut (x - z)‖ ^ 2 ≤
            (3 / 5 : ℝ) * c0 ^ (-(2 : ℝ) / 3) * (K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) + (2 / 5 : ℝ) * c0 * K z := by
          intro z
          have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (3 : ℝ) / 5) (w₂ := (2 : ℝ) / 5)
            (p₁ := c0 ^ (-(2 : ℝ) / 3) * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) (p₂ := c0)
            (by norm_num) (by norm_num) (by positivity) hc0.le (by norm_num)
          have hlhs : (c0 ^ (-(2 : ℝ) / 3) * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 5) * c0 ^ ((2 : ℝ) / 5) =
              ‖u_cut (x - z)‖ ^ 2 := by
            rw [Real.mul_rpow (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul hc0.le, ← Real.rpow_mul (norm_nonneg _),
              show (-(2 : ℝ) / 3) * ((3 : ℝ) / 5) = -(2 : ℝ) / 5 by ring,
              show ((10 : ℝ) / 3) * ((3 : ℝ) / 5) = (2 : ℝ) by ring,
              mul_comm (c0 ^ _), mul_assoc, ← Real.rpow_add hc0,
              show -(2 : ℝ) / 5 + (2 : ℝ) / 5 = 0 by ring, Real.rpow_zero, mul_one,
              Real.rpow_two]
          rw [hlhs] at hgm
          have hmul := mul_le_mul_of_nonneg_left hgm (hK_nn z)
          linarith
        have hdom_a : Integrable (fun z : Space3 => (3 / 5 : ℝ) * c0 ^ (-(2 : ℝ) / 3) * (K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3))) volume :=
          hK_103_int.const_mul _
        have hdom_b : Integrable (fun z : Space3 => (2 / 5 : ℝ) * c0 * K z) volume := hK_int.const_mul _
        have hdom_ab : Integrable (fun z : Space3 => (3 / 5 : ℝ) * c0 ^ (-(2 : ℝ) / 3) * (K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)) +
            (2 / 5 : ℝ) * c0 * K z) volume := hdom_a.add hdom_b
        have hle := integral_mono hK_sq_int hdom_ab hyoung
        rw [integral_add hdom_a hdom_b, integral_const_mul, integral_const_mul, hK_one, mul_one] at hle
        have hsimpl : c0 ^ (-(2 : ℝ) / 3) * I = c0 := by
          dsimp [c0]
          rw [← Real.rpow_mul hI_pos.le, show ((3 : ℝ) / 5) * (-(2 : ℝ) / 3) = -(2 : ℝ) / 5 by ring,
            ← Real.rpow_add_one hI_pos.ne']
          congr 1; ring
        have hle' : ∫ z : Space3, K z * ‖u_cut (x - z)‖ ^ 2 ≤ (3 / 5 : ℝ) * c0 + (2 / 5 : ℝ) * c0 := by
          calc ∫ z : Space3, K z * ‖u_cut (x - z)‖ ^ 2
              ≤ (3 / 5 : ℝ) * c0 ^ (-(2 : ℝ) / 3) * I + (2 / 5 : ℝ) * c0 := hle
            _ = (3 / 5 : ℝ) * (c0 ^ (-(2 : ℝ) / 3) * I) + (2 / 5 : ℝ) * c0 := by ring
            _ = (3 / 5 : ℝ) * c0 + (2 / 5 : ℝ) * c0 := by rw [hsimpl]
        linarith
    have hpow := Real.rpow_le_rpow (sq_nonneg _) (hsq.trans hjensen) (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 3)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hI_nn,
      show ((2 : ℕ) : ℝ) * ((5 : ℝ) / 3) = (10 : ℝ) / 3 by norm_num,
      show ((3 : ℝ) / 5) * ((5 : ℝ) / 3) = 1 by ring, Real.rpow_one] at hpow
    exact hpow
  -- Fubini on `ℝ³ × ℝ³`!
  have hprod_int : Integrable (fun p : Space3 × Space3 => K p.2 * ‖u_cut (p.1 - p.2)‖ ^ ((10 : ℝ) / 3))
      ((volume : Measure Space3).prod (volume : Measure Space3)) := by
    have hqmp : QuasiMeasurePreserving (fun p : Space3 × Space3 => p.1 - p.2) (volume.prod volume) volume := by
      have hsub_meas : Measurable (fun p : Space3 × Space3 => p.1 - p.2) :=
        continuous_fst.measurable.sub continuous_snd.measurable
      refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
      have hsec : ∀ x : Space3, volume {y : Space3 | x - y ∈ s} = 0 := fun x => by
        have h1 := (Measure.measurePreserving_sub_left (volume : Measure Space3) x).measure_preimage hs.nullMeasurableSet
        simpa [Set.preimage, h0] using h1
      change ∫⁻ x : Space3, volume {y : Space3 | x - y ∈ s} = 0
      simp [hsec]
    have hmeas : AEStronglyMeasurable (fun p : Space3 × Space3 => K p.2 * ‖u_cut (p.1 - p.2)‖ ^ ((10 : ℝ) / 3))
        (volume.prod volume) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul
        (hu_cut_103.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun z =>
      (hu_cut_103.comp_sub_right z).const_mul (K z), ?_⟩
    have hfn : (fun z : Space3 => ∫ x : Space3, ‖K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)‖) =
        fun z => (∫ y : Space3, ‖u_cut y‖ ^ ((10 : ℝ) / 3)) * K z := by
      funext z
      have hpt0 : (fun x : Space3 => ‖K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3)‖) =
          fun x => K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3) := by
        funext x; exact Real.norm_of_nonneg (mul_nonneg (hK_nn z) (Real.rpow_nonneg (norm_nonneg _) _))
      rw [hpt0, integral_const_mul, integral_sub_right_eq_self (fun y => ‖u_cut y‖ ^ ((10 : ℝ) / 3)) z, mul_comm]
    rw [hfn]; exact hK_int.const_mul _
  have hmoll_int : Integrable (fun x : Space3 => ‖mollify ker δ u_cut x‖ ^ ((10 : ℝ) / 3)) volume := by
    have hm_c : Continuous (fun x : Space3 => mollify ker δ u_cut x) := by
      have hcongr : (fun x : Space3 => mollify ker δ u_cut x) = fun x => mollify ker δ (hu_cut_2.toLp u_cut) x := by
        funext x; exact mollify_congr_ae ker δ hu_cut_2.coeFn_toLp.symm x
      rw [hcongr]; exact continuous_mollify ker hδ (hu_cut_2.toLp u_cut)
    refine hprod_int.integral_prod_left.mono'
      ((hm_c.norm.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt x)
  have hrew_lhs : ∫ x in Metric.ball (0 : Space3) R, ‖mollify ker δ u x‖ ^ ((10 : ℝ) / 3) =
      ∫ x in Metric.ball (0 : Space3) R, ‖mollify ker δ u_cut x‖ ^ ((10 : ℝ) / 3) :=
    setIntegral_congr_fun measurableSet_ball fun x hx => by rw [hu_cut_eq x hx]
  have hrew_rhs : ∫ y : Space3, ‖u_cut y‖ ^ ((10 : ℝ) / 3) =
      ∫ y in Metric.ball (0 : Space3) (R + δ), ‖u y‖ ^ ((10 : ℝ) / 3) := by
    have h1 : (fun y : Space3 => ‖u_cut y‖ ^ ((10 : ℝ) / 3)) =
        (Metric.ball (0 : Space3) (R + δ)).indicator (fun y => ‖u y‖ ^ ((10 : ℝ) / 3)) := by
      funext y; by_cases hy : y ∈ Metric.ball (0 : Space3) (R + δ) <;> simp [u_cut, hy]
    rw [h1, integral_indicator measurableSet_ball]
  rw [hrew_lhs, ← hrew_rhs]
  calc ∫ x in Metric.ball (0 : Space3) R, ‖mollify ker δ u_cut x‖ ^ ((10 : ℝ) / 3)
      ≤ ∫ x : Space3, ‖mollify ker δ u_cut x‖ ^ ((10 : ℝ) / 3) :=
        setIntegral_le_integral hmoll_int (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ ∫ x : Space3, ∫ z : Space3, K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3) :=
        integral_mono hmoll_int hprod_int.integral_prod_left hpt
    _ = ∫ z : Space3, ∫ x : Space3, K z * ‖u_cut (x - z)‖ ^ ((10 : ℝ) / 3) :=
        integral_integral_swap hprod_int
    _ = ∫ z : Space3, K z * ∫ y : Space3, ‖u_cut y‖ ^ ((10 : ℝ) / 3) := by
        congr 1; funext z; rw [integral_const_mul, integral_sub_right_eq_self (fun y => ‖u_cut y‖ ^ ((10 : ℝ) / 3)) z]
    _ = ∫ y : Space3, ‖u_cut y‖ ^ ((10 : ℝ) / 3) := by rw [integral_mul_const, hK_one, one_mul]

/-- Global `L²(ℝ³)` membership and uniform `C_V / √t` pointwise bound on `multiApproxProfile`. -/
lemma multiApproxProfile_memLp2_and_bdd (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) :
    ∃ C_V : ℝ, 0 < C_V ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (t : ℝ), 0 < t → t ≤ 1 →
        MemLp (multiApproxProfile c θ cfg b t) 2 volume ∧
        (∀ x : Space3, ‖multiApproxProfile c θ cfg b t x‖ ≤ C_V / Real.sqrt t) := by
  choose Ck hCk_pos hCk using fun k : Fin m => approxProfile_pointwise_bound c θ (cfg.radii_pos k)
  let C_V : ℝ := (∑ k : Fin m, Ck k) + 1
  refine ⟨C_V, by
    have hnn : 0 ≤ ∑ k : Fin m, Ck k := Finset.sum_nonneg fun k _ => (hCk_pos k).le
    positivity, fun b t ht ht1 => ?_⟩
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  constructor
  · unfold multiApproxProfile
    refine memLp_finsetSum _ fun k _ => ?_
    -- Show `approxProfile c (θ.dilate ρ) b_k t ∈ L²(ℝ³)`, then translate by `cfg.centers k`
    have hsingle : MemLp (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t) 2 volume := by
      -- Outside `closedBall 0 (cfg.radii k)`, `cutoffTail = c.U0`, so `approxProfile = (uStar - U0) + XMode`!
      have hu_diff : MemLp (fun z : Space3 => uStar c t z - c.U0 z) 2 volume := by
        have h1 : MemLp (fun z : Space3 => (Real.sqrt t)⁻¹ • (c.U ((Real.sqrt t)⁻¹ • z) - c.U0 ((Real.sqrt t)⁻¹ • z))) 2 volume := by
          have hmem0 := c.diff_memLp2
          have h2 := (memLp_comp_add_smul (hmem0.toLp _) 0 (inv_pos.mpr hsq_pos)).const_smul (Real.sqrt t)⁻¹
          refine h2.ae_eq ?_
          have hqmp : QuasiMeasurePreserving (fun y : Space3 => (Real.sqrt t)⁻¹ • y) volume volume := by
            let e : Space3 ≃ₜ Space3 := Homeomorph.smulOfNeZero (Real.sqrt t)⁻¹ (inv_ne_zero hsq_pos.ne')
            have hfun : (fun y : Space3 => (Real.sqrt t)⁻¹ • y) = ⇑e := by funext y; rfl
            rw [hfun]; refine ⟨e.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
            rw [Measure.map_apply e.measurable hs]
            have hpre : e ⁻¹' s = (Real.sqrt t) • s := by
              ext y; simp [e, Set.mem_smul_set_iff_inv_smul_mem₀ hsq_pos.ne']
            change volume (e ⁻¹' s) = 0; rw [hpre, Measure.addHaar_smul, h0, mul_zero]
          filter_upwards [hqmp.ae_eq_comp hmem0.coeFn_toLp] with z hz
          dsimp only [Function.comp_apply] at hz
          change (Real.sqrt t)⁻¹ • (hmem0.toLp _ : Space3 → Space3) (0 + (Real.sqrt t)⁻¹ • z) = _
          rw [zero_add, hz]
        refine h1.ae_eq ?_
        have hne0 : ∀ᵐ z : Space3, z ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [hne0] with z hz
        have hhom := c.U0_homog_neg_one (Real.sqrt t)⁻¹ (inv_pos.mpr hsq_pos) z hz
        rw [smul_sub, hhom, inv_inv, inv_smul_smul₀ hsq_pos.ne']; rfl
      have hX_mem : MemLp (XMode c (b k).1 t) 2 volume := by
        have hmem0 := c.Phi_memLp2
        have h2 := (memLp_comp_add_smul (hmem0.toLp _) 0 (inv_pos.mpr hsq_pos)).const_smul ((b k).1 * t ^ (c.lam - (1 / 2 : ℝ)))
        refine h2.ae_eq ?_
        have hqmp : QuasiMeasurePreserving (fun y : Space3 => (Real.sqrt t)⁻¹ • y) volume volume := by
          let e : Space3 ≃ₜ Space3 := Homeomorph.smulOfNeZero (Real.sqrt t)⁻¹ (inv_ne_zero hsq_pos.ne')
          have hfun : (fun y : Space3 => (Real.sqrt t)⁻¹ • y) = ⇑e := by funext y; rfl
          rw [hfun]; refine ⟨e.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
          rw [Measure.map_apply e.measurable hs]
          have hpre : e ⁻¹' s = (Real.sqrt t) • s := by
            ext y; simp [e, Set.mem_smul_set_iff_inv_smul_mem₀ hsq_pos.ne']
          change volume (e ⁻¹' s) = 0; rw [hpre, Measure.addHaar_smul, h0, mul_zero]
        filter_upwards [hqmp.ae_eq_comp hmem0.coeFn_toLp] with z hz
        dsimp only [Function.comp_apply] at hz
        change ((b k).1 * t ^ (c.lam - (1 / 2 : ℝ))) • (hmem0.toLp _ : Space3 → Space3) (0 + (Real.sqrt t)⁻¹ • z) = _
        rw [zero_add, hz]; rfl
      -- Inside `closedBall 0 (cfg.radii k)`, `approxProfile` is bounded by `Ck k / √t`; outside, `cutoffTail = c.U0`!
      have houter_eq : ∀ z : Space3, cfg.radii k < ‖z‖ →
          approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t z = (uStar c t z - c.U0 z) + XMode c (b k).1 t z := by
        intro z hz
        have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith [cfg.radii_pos k]
        have hcut : cutoffTail c.U0 (θ.dilate (cfg.radii k)) z = c.U0 z := by
          have hopen : IsOpen {y : Space3 | cfg.radii k < ‖y‖} := isOpen_lt continuous_const continuous_norm
          have heq : (fun y : Space3 => θ.dilate (cfg.radii k) y • cross3 (c.U0 y) y) =ᶠ[𝓝 z]
              fun y => cross3 (c.U0 y) y := by
            filter_upwards [hopen.mem_nhds hz] with y hy
            have hge : 1 ≤ ‖(cfg.radii k)⁻¹ • y‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (cfg.radii_pos k).le),
                le_inv_mul_iff₀ (cfg.radii_pos k)]; linarith
            simp [SmoothRadialCutoff.dilate, θ.one_outer _ hge]
          have hpart : ∀ (k0 j0 : Fin 3),
              partialDerivScalar k0 (fun y => θ.dilate (cfg.radii k) y * cross3 (c.U0 y) y j0) z =
                partialDerivScalar k0 (fun y => cross3 (c.U0 y) y j0) z := by
            intro k0 j0
            have heqj : (fun y => θ.dilate (cfg.radii k) y * cross3 (c.U0 y) y j0) =ᶠ[𝓝 z]
                fun y => cross3 (c.U0 y) y j0 := by
              filter_upwards [heq] with y hy
              simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : Space3 => v j0) hy
            unfold partialDerivScalar; rw [heqj.fderiv_eq]
          have hcurl : cutoffTail c.U0 (θ.dilate (cfg.radii k)) z = curlVec (fun y => cross3 (c.U0 y) y) z := by
            ext i0; fin_cases i0 <;> simp [cutoffTail, curlVec, hpart]
          rw [hcurl]; exact sec2_curl_cross_eq_self_proof c.U0 c.U0_smooth_off_zero c.U0_div_free_off_zero c.U0_homog_neg_one z hz0
        unfold approxProfile; rw [hcut]; abel
      have hmeas : AEStronglyMeasurable (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t) volume :=
        ((continuousOn_approxProfile c θ (cfg.radii_pos k) ht (b k).1).comp_continuous
          (continuous_const.prodMk continuous_id) fun x => ⟨⟨le_rfl, ht1⟩, Set.mem_univ x⟩).aestronglyMeasurable
      have hball_mem : MemLp ((Metric.closedBall (0 : Space3) (cfg.radii k)).indicator
          (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t)) 2 volume := by
        have hfin_cb : volume (Metric.closedBall (0 : Space3) (cfg.radii k)) < ⊤ := measure_closedBall_lt_top
        have hbd_int : Integrable (fun z : Space3 => ‖(Metric.closedBall (0 : Space3) (cfg.radii k)).indicator
            (fun _ : Space3 => Ck k / Real.sqrt t) z‖ ^ 2) volume := by
          have h1 : IntegrableOn (fun _ : Space3 => (Ck k / Real.sqrt t) ^ 2) (Metric.closedBall (0 : Space3) (cfg.radii k)) :=
            integrableOn_const (hs := hfin_cb.ne)
          refine ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr h1).congr
            (Filter.Eventually.of_forall fun z => ?_)
          by_cases hz : z ∈ Metric.closedBall (0 : Space3) (cfg.radii k)
          · simp [Set.indicator_of_mem hz, Real.norm_of_nonneg (div_nonneg (hCk_pos k).le hsq_pos.le)]
          · simp [Set.indicator_of_notMem hz]
        have hbd_c : MemLp ((Metric.closedBall (0 : Space3) (cfg.radii k)).indicator (fun _ : Space3 => Ck k / Real.sqrt t)) 2 volume :=
          (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_const.indicator Metric.isClosed_closedBall.measurableSet)).mpr hbd_int
        refine hbd_c.mono' (hmeas.indicator Metric.isClosed_closedBall.measurableSet)
          (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ Metric.closedBall (0 : Space3) (cfg.radii k)
        · simp only [Set.indicator_of_mem hz]
          have hb_abs : |(b k).1| ≤ 1 := abs_le.mpr (b k).2
          exact (hCk k (b k).1 hb_abs t ht ht1 z).trans (div_le_div_of_nonneg_left (hCk_pos k).le hsq_pos (by linarith [norm_nonneg z]))
        · simp [Set.indicator_of_notMem hz]
      have hcompl_mem : MemLp ((Metric.closedBall (0 : Space3) (cfg.radii k))ᶜ.indicator
          (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t)) 2 volume := by
        have h1 : MemLp ((Metric.closedBall (0 : Space3) (cfg.radii k))ᶜ.indicator (fun z => (uStar c t z - c.U0 z) + XMode c (b k).1 t z)) 2 volume :=
          (hu_diff.add hX_mem).norm.mono' ((hu_diff.add hX_mem).aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet.compl)
            (Filter.Eventually.of_forall fun z => by
              by_cases hz : z ∈ (Metric.closedBall (0 : Space3) (cfg.radii k))ᶜ <;> simp [hz])
        refine h1.ae_eq ?_
        filter_upwards with z
        by_cases hz : z ∈ (Metric.closedBall (0 : Space3) (cfg.radii k))ᶜ
        · have hgt : cfg.radii k < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          simp [Set.indicator_of_mem hz, houter_eq z hgt]
        · simp [Set.indicator_of_notMem hz]
      have hsum_eq : approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t =
          (Metric.closedBall (0 : Space3) (cfg.radii k)).indicator (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t) +
          (Metric.closedBall (0 : Space3) (cfg.radii k))ᶜ.indicator (approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t) := by
        funext z; by_cases hz : z ∈ Metric.closedBall (0 : Space3) (cfg.radii k) <;> simp [hz]
      rw [hsum_eq]; exact hball_mem.add hcompl_mem
    exact hsingle.comp_measurePreserving (measurePreserving_sub_right volume (cfg.centers k))
  · intro x
    unfold multiApproxProfile
    have htri : ‖∑ k : Fin m, approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ≤
        ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ :=
      norm_sum_le _ _
    have hsum_le : ∑ k : Fin m, ‖approxProfile c (θ.dilate (cfg.radii k)) (b k).1 t (x - cfg.centers k)‖ ≤
        ∑ k : Fin m, Ck k / Real.sqrt t :=
      Finset.sum_le_sum fun k _ =>
        (hCk k (b k).1 (abs_le.mpr (b k).2) t ht ht1 (x - cfg.centers k)).trans
          (div_le_div_of_nonneg_left (hCk_pos k).le hsq_pos (by linarith [norm_nonneg (x - cfg.centers k)]))
    rw [← Finset.sum_div] at hsum_le
    exact (htri.trans hsum_le).trans (div_le_div_of_nonneg_right (by dsimp [C_V]; linarith) hsq_pos.le)

set_option maxHeartbeats 800000 in
/-- Jointly measurable rescaled solution `(zH, z_meas, g_res, F_res, p_res)` on `[ε / t, 1]`
satisfying weak gradient compatibility, `L²` space-time flux/pressure bounds, distributional PDE,
and Riesz pressure identity `p_res s =ᵐ ns.rieszPressure (F_res s)`. -/
lemma rescaled_sol_properties
    (c : CIJPProfileData) (hf : HeatAndFredholmFacts)
    (ns : MollifiedNSFacts)
    {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (i : Fin m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1)
    {ε h t M : ℝ} (hε : 0 < ε) (hεt : ε < t) (ht1 : t ≤ 1)
    (hh : 0 < h) (_hh_le : h ≤ Real.sqrt ε) (hM : 0 < M)
    {w0 : EnergySpace} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b)
      (multiDefectTensor c θ cfg b) w0 ε h w gradW p)
    (hE : supCenteredEnergy w gradW (cfg.centers i) a ε t ≤ M ^ 2) :
    let r := Real.sqrt t
    let σ := ε / t
    let V := multiApproxProfile c θ cfg b
    let D := multiDefectTensor c θ cfg b
    let g_res : ℝ → Space3 → Fin 3 → Space3 := fun s y k =>
      r ^ (2 - 2 * a) • gradW (t * s) (cfg.centers i + r • y) k
    let p_res : ℝ → Space3 → ℝ := fun s y =>
      r ^ (2 - 2 * a) * p (t * s) (cfg.centers i + r • y)
    ∃ (zH : ℝ → EnergySpace) (z_meas : ℝ → Space3 → Space3),
      ContinuousOn zH (Set.Icc σ 1) ∧
      AEStronglyMeasurable (fun sy : ℝ × Space3 => z_meas sy.1 sy.2)
        ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) ∧
      (∀ s ∈ Set.Icc σ 1, z_meas s =ᵐ[volume] fun y => r ^ (1 - 2 * a) • (w (t * s)).1 (cfg.centers i + r • y)) ∧
      (∀ s ∈ Set.Icc σ 1, ((zH s).1 : Space3 → Space3) =ᵐ[volume] z_meas s) ∧
      (∀ k : Fin 3, MemLp (fun sy : ℝ × Space3 => g_res sy.1 sy.2 k) 2
        ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3))) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo σ 1)),
        ∀ k : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ y : Space3, inner ℝ (g_res s y k) (η y) =
            -(∫ y : Space3, inner ℝ (z_meas s y) (partialDerivVec k η y))) ∧
      (let F_res : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y r0 k0 =>
          t ^ a * outerProd (z_meas s y) (mollify ker (h / r) (z_meas s) y) r0 k0
          + outerProd (z_meas s y) (r • V (t * s) (cfg.centers i + r • y)) r0 k0
          + outerProd (r • V (t * s) (cfg.centers i + r • y)) (z_meas s y) r0 k0
          + t ^ (1 - a) * D (t * s) (cfg.centers i + r • y) r0 k0;
        (∀ r0 k0 : Fin 3, MemLp (fun sy : ℝ × Space3 => F_res sy.1 sy.2 r0 k0) 2
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3))) ∧
        MemLp (fun sy : ℝ × Space3 => p_res sy.1 sy.2) 2
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) ∧
        (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3) →
          ∫ s in Set.Ioo σ 1, ∫ y : Space3,
            (-inner ℝ (z_meas s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
             - ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η (s, u) r0) y
             - p_res s y * divVec (fun u => η (s, u)) y) = 0) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioo σ 1)), p_res s =ᵐ[volume] ns.rieszPressure (F_res s))) := by
  intro r σ V D g_res p_res
  have ha_pos : 0 < a := lt_trans (by linarith [c.lam_bounds.1]) ha1
  have ht_pos : 0 < t := lt_trans hε hεt
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ht_pos
  have hσ_pos : 0 < σ := div_pos hε ht_pos
  have hσ_lt1 : σ < 1 := (div_lt_one ht_pos).mpr hεt
  have hd_pos : 0 < (1 : ℝ) / 2 + 2 * a := by positivity
  have hd_lt1 : (1 : ℝ) / 2 + 2 * a < 1 := by linarith
  have hts_mem : ∀ s ∈ Set.Icc σ 1, t * s ∈ Set.Icc ε t := fun s hs => by
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hs.1 ht_pos.le
      rwa [mul_div_cancel₀ _ ht_pos.ne'] at h1
    · nlinarith [hs.2]
  -- 1. Build `zH : ℝ → EnergySpace` via `dilateH` and `tauH`
  let zH : ℝ → EnergySpace := fun s =>
    (r ^ (-(2 : ℝ) * a)) • LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) (tauH (-cfg.centers i) (w (t * s)))
  have hzH_cont : ContinuousOn zH (Set.Icc σ 1) := by
    have hw_ts : ContinuousOn (fun s : ℝ => w (t * s)) (Set.Icc σ 1) :=
      hreg.continuous_H.comp (continuous_const.mul continuous_id).continuousOn fun s hs =>
        ⟨(hts_mem s hs).1, (hts_mem s hs).2.trans ht1⟩
    rw [Metric.continuousOn_iff]
    intro s0 hs0 δ hδ
    have hc_pos : 0 < r ^ (-(2 : ℝ) * a) * Real.sqrt r⁻¹ :=
      mul_pos (Real.rpow_pos_of_pos hr_pos _) (Real.sqrt_pos.mpr (inv_pos.mpr hr_pos))
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousOn_iff.mp hw_ts s0 hs0 (δ / (r ^ (-(2 : ℝ) * a) * Real.sqrt r⁻¹)) (by positivity)
    refine ⟨δ1, hδ1_pos, fun s hs hds => ?_⟩
    rw [dist_eq_norm]
    have hdiff : zH s - zH s0 =
        (r ^ (-(2 : ℝ) * a)) • LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) (tauH (-cfg.centers i) (w (t * s) - w (t * s0))) := by
      have hsub_tau : tauH (-cfg.centers i) (w (t * s) - w (t * s0)) =
          tauH (-cfg.centers i) (w (t * s)) - tauH (-cfg.centers i) (w (t * s0)) := by
        apply Subtype.ext; apply Lp.ext
        filter_upwards [tauL2_ae (-cfg.centers i) (w (t * s) - w (t * s0)).1,
          Lp.coeFn_sub (tauH (-cfg.centers i) (w (t * s))).1 (tauH (-cfg.centers i) (w (t * s0))).1,
          tauL2_ae (-cfg.centers i) (w (t * s)).1,
          tauL2_ae (-cfg.centers i) (w (t * s0)).1,
          (measurePreserving_sub_right (volume : Measure Space3) (-cfg.centers i)).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_sub (w (t * s)).1 (w (t * s0)).1)] with y hy1 hy2 hy3 hy4 hy5
        change (tauL2 (-cfg.centers i) (w (t * s) - w (t * s0)).1 : Space3 → Space3) y =
          (((tauH (-cfg.centers i) (w (t * s))).1 - (tauH (-cfg.centers i) (w (t * s0))).1 : Lp Space3 2 volume) : Space3 → Space3) y
        rw [hy1, hy2, Pi.sub_apply]
        change _ = (tauL2 (-cfg.centers i) (w (t * s)).1 : Space3 → Space3) y - (tauL2 (-cfg.centers i) (w (t * s0)).1 : Space3 → Space3) y
        rw [hy3, hy4]; exact hy5
      have hsub_dil : ∀ u1 u2 : EnergySpace,
          LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) (u1 - u2) =
            LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) u1 - LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) u2 := fun u1 u2 => by
        apply Subtype.ext; apply Lp.ext
        have hqmp : QuasiMeasurePreserving (fun y : Space3 => r • y) volume volume := by
          let e : Space3 ≃ₜ Space3 := Homeomorph.smulOfNeZero r hr_pos.ne'
          have hfun : (fun y : Space3 => r • y) = ⇑e := by funext y; rfl
          rw [hfun]; refine ⟨e.measurable, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
          rw [Measure.map_apply e.measurable hS]
          have hpre : e ⁻¹' S = r⁻¹ • S := by ext y; simp [e, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr_pos.ne')]
          change volume (e ⁻¹' S) = 0; rw [hpre, Measure.addHaar_smul, h0, mul_zero]
        filter_upwards [LaneA.dilateL2_ae (inv_pos.mpr hr_pos) (u1 - u2).1,
          Lp.coeFn_sub (LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) u1).1 (LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) u2).1,
          LaneA.dilateL2_ae (inv_pos.mpr hr_pos) u1.1,
          LaneA.dilateL2_ae (inv_pos.mpr hr_pos) u2.1,
          hqmp.ae_eq_comp (Lp.coeFn_sub u1.1 u2.1)] with y hy1 hy2 hy3 hy4 hy5
        change (LaneA.dilateL2 r⁻¹ (inv_pos.mpr hr_pos) (u1 - u2).1 : Space3 → Space3) y =
          (((LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) u1).1 - (LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) u2).1 : Lp Space3 2 volume) : Space3 → Space3) y
        rw [hy1, hy2, Pi.sub_apply]
        change _ = (LaneA.dilateL2 r⁻¹ (inv_pos.mpr hr_pos) u1.1 : Space3 → Space3) y -
          (LaneA.dilateL2 r⁻¹ (inv_pos.mpr hr_pos) u2.1 : Space3 → Space3) y
        dsimp only [Function.comp_apply, Pi.sub_apply] at hy5
        rw [hy3, hy4, inv_inv, ← smul_sub]
        exact congrArg (r • ·) hy5
      dsimp [zH]; rw [hsub_tau, hsub_dil, smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
      LaneA.norm_dilateH (inv_pos.mpr hr_pos), norm_tauH, ← mul_assoc]
    have hw_lt : ‖w (t * s) - w (t * s0)‖ < δ / (r ^ (-(2 : ℝ) * a) * Real.sqrt r⁻¹) := by
      simpa [dist_eq_norm] using hδ1 s hs hds
    calc r ^ (-(2 : ℝ) * a) * Real.sqrt r⁻¹ * ‖w (t * s) - w (t * s0)‖
        < r ^ (-(2 : ℝ) * a) * Real.sqrt r⁻¹ * (δ / (r ^ (-(2 : ℝ) * a) * Real.sqrt r⁻¹)) :=
          mul_lt_mul_of_pos_left hw_lt hc_pos
      _ = δ := mul_div_cancel₀ _ hc_pos.ne'
  have hzH_ae : ∀ s ∈ Set.Icc σ 1, ((zH s).1 : Space3 → Space3) =ᵐ[volume]
      fun y => r ^ (1 - 2 * a) • (w (t * s)).1 (cfg.centers i + r • y) := by
    intro s _
    have hqmp : QuasiMeasurePreserving (fun y : Space3 => r • y) volume volume := by
      let e : Space3 ≃ₜ Space3 := Homeomorph.smulOfNeZero r hr_pos.ne'
      have hfun : (fun y : Space3 => r • y) = ⇑e := by funext y; rfl
      rw [hfun]; refine ⟨e.measurable, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
      rw [Measure.map_apply e.measurable hS]
      have hpre : e ⁻¹' S = r⁻¹ • S := by ext y; simp [e, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr_pos.ne')]
      change volume (e ⁻¹' S) = 0; rw [hpre, Measure.addHaar_smul, h0, mul_zero]
    filter_upwards [Lp.coeFn_smul (r ^ (-(2 : ℝ) * a)) (LaneA.dilateH r⁻¹ (inv_pos.mpr hr_pos) (tauH (-cfg.centers i) (w (t * s)))).1,
      LaneA.dilateL2_ae (inv_pos.mpr hr_pos) (tauH (-cfg.centers i) (w (t * s))).1,
      hqmp.ae_eq_comp (tauL2_ae (-cfg.centers i) (w (t * s)).1)] with y hy1 hy2 hy3
    dsimp only [Function.comp_apply] at hy3
    have h1 : ((zH s).1 : Space3 → Space3) y =
        (r ^ (-(2 : ℝ) * a)) • (LaneA.dilateL2 r⁻¹ (inv_pos.mpr hr_pos) (tauH (-cfg.centers i) (w (t * s))).1 : Space3 → Space3) y := hy1
    rw [h1, hy2, inv_inv]
    change (r ^ (-(2 : ℝ) * a)) • r • (tauL2 (-cfg.centers i) (w (t * s)).1 : Space3 → Space3) (r • y) = _
    rw [hy3, smul_smul, sub_neg_eq_add, add_comm (r • y)]
    congr 1
    rw [← Real.rpow_add_one hr_pos.ne']; congr 1; ring
  -- 2. Apply `hf.weyl_liouville_joint_measurable` to get jointly measurable `z_meas`!
  let z_raw : ℝ → Space3 → Space3 := fun s y => r ^ (1 - 2 * a) • (w (t * s)).1 (cfg.centers i + r • y)
  have hres_ball := rescaled_ball_energy_le_of_supCenteredEnergy ha_pos hε hεt.le ht1 hM hreg.continuous_H
    hreg.grad_memLp2 (cfg.centers i) hE
  have hz_raw_pow : ∀ s y, z_raw s y = t ^ ((1 : ℝ) / 2 - a) • (w (t * s)).1 (cfg.centers i + Real.sqrt t • y) := by
    intro s y; dsimp [z_raw, r]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  obtain ⟨z_meas, hz_meas_asm, hz_meas_ae⟩ := hf.weyl_liouville_joint_measurable σ 1 ((1 : ℝ) / 2 + 2 * a) M z_raw
    hσ_pos.le hσ_lt1 hd_pos hd_lt1 hM.le
    (fun s _ R _ => (show MemLp (z_raw s) 2 volume from
      (memLp_comp_add_smul (w (t * s)).1 (cfg.centers i) hr_pos).const_smul (r ^ (1 - 2 * a))).restrict (s := Metric.ball 0 R))
    (fun s hs φ hφ => by
      have hcongr : (fun y : Space3 => inner ℝ (z_raw s y) (gradScalar φ y)) =ᵐ[volume]
          fun y => inner ℝ ((zH s).1 y) (gradScalar φ y) := by
        filter_upwards [hzH_ae s hs] with y hy; rw [hy]
      rw [integral_congr_ae hcongr]; exact (zH s).2 φ hφ)
    (fun s hs R hR => by
      have h1 : ∀ R' : ℝ, 1 ≤ R' → ∫ y in Metric.ball (0 : Space3) R', ‖z_raw s y‖ ^ 2 ≤
          (M * R' ^ ((1 : ℝ) / 2 + 2 * a)) ^ 2 := fun R' hR' => by
        simp_rw [hz_raw_pow]; exact hres_ball.1 (t * s) (hts_mem s hs) R' hR'
      by_cases hR1 : 1 ≤ R
      · refine (h1 R hR1).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
        have : R ^ ((1 : ℝ) / 2 + 2 * a) ≤ 1 + R ^ ((1 : ℝ) / 2 + 2 * a) := by linarith
        exact mul_le_mul_of_nonneg_left this hM.le
      · push Not at hR1
        have hsub : ∫ y in Metric.ball (0 : Space3) R, ‖z_raw s y‖ ^ 2 ≤
            ∫ y in Metric.ball (0 : Space3) 1, ‖z_raw s y‖ ^ 2 :=
          setIntegral_mono_set ((show MemLp (z_raw s) 2 volume from
            (memLp_comp_add_smul (w (t * s)).1 (cfg.centers i) hr_pos).const_smul (r ^ (1 - 2 * a))).norm.integrable_sq).integrableOn
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall (Metric.ball_subset_ball hR1.le))
        refine (hsub.trans (h1 1 le_rfl)).trans ?_
        rw [Real.one_rpow, mul_one]
        exact pow_le_pow_left₀ hM.le (by nlinarith [Real.rpow_nonneg hR.le ((1 : ℝ) / 2 + 2 * a)]) 2)
    (fun η hη => by
      have hcont_zH : ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ ((zH s).1 y) (η y)) (Set.Icc σ 1) := by
        have hη_mem : MemLp η 2 volume := hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2
        have hcont_in : ContinuousOn (fun s : ℝ => inner ℝ (zH s).1 (hη_mem.toLp η)) (Set.Icc σ 1) :=
          (continuous_subtype_val.comp_continuousOn hzH_cont).inner continuousOn_const
        refine hcont_in.congr fun s _ => ?_
        dsimp only
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hη_mem.coeFn_toLp] with y hy; rw [hy]
      refine hcont_zH.congr fun s hs => ?_
      refine integral_congr_ae ?_
      filter_upwards [hzH_ae s hs] with y hy; rw [hy])
  have hqmp1 : QuasiMeasurePreserving (fun s : ℝ => t * s) (volume.restrict (Set.Ioo σ 1)) (volume.restrict (Set.Ioo ε 1)) := by
    refine ⟨measurable_const_mul t, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
    rw [Measure.map_apply (measurable_const_mul t) hS,
      Measure.restrict_apply (hS.preimage (measurable_const_mul t))]
    have hsub : (fun s : ℝ => t * s) ⁻¹' S ∩ Set.Ioo σ 1 ⊆ (fun s : ℝ => t * s) ⁻¹' (S ∩ Set.Ioo ε 1) := by
      intro s ⟨hs1, hs2⟩
      refine ⟨hs1, ?_, ?_⟩
      · have h1 := mul_lt_mul_of_pos_left hs2.1 ht_pos
        rwa [mul_div_cancel₀ _ ht_pos.ne'] at h1
      · exact lt_of_lt_of_le (by nlinarith [hs2.2]) ht1
    have h0' : volume (S ∩ Set.Ioo ε 1) = 0 := by rwa [Measure.restrict_apply hS] at h0
    have hpre0 : volume ((fun s : ℝ => t * s) ⁻¹' (S ∩ Set.Ioo ε 1)) = 0 := by
      have heq : (fun s : ℝ => t * s) ⁻¹' (S ∩ Set.Ioo ε 1) = t⁻¹ • (S ∩ Set.Ioo ε 1) := by
        ext s; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht_pos.ne')]
      rw [heq, Measure.addHaar_smul, h0', mul_zero]
    exact measure_mono_null hsub hpre0
  have hqmp2 : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i + r • y) volume volume := by
    let e : Space3 ≃ₜ Space3 := (Homeomorph.smulOfNeZero r hr_pos.ne').trans (Homeomorph.addLeft (cfg.centers i))
    have hfun : (fun y : Space3 => cfg.centers i + r • y) = ⇑e := by funext y; rfl
    rw [hfun]; refine ⟨e.measurable, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
    rw [Measure.map_apply e.measurable hS]
    have hpre : e ⁻¹' S = r⁻¹ • ((fun u => cfg.centers i + u) ⁻¹' S) := by
      ext y; simp [e, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr_pos.ne')]
    change volume (e ⁻¹' S) = 0
    rw [hpre, Measure.addHaar_smul, finrank_euclideanSpace_fin]
    have hsh := (measurePreserving_add_left (volume : Measure Space3) (cfg.centers i)).measure_preimage hS.nullMeasurableSet
    rw [hsh, h0, mul_zero]
  refine ⟨zH, z_meas, hzH_cont, hz_meas_asm, hz_meas_ae, fun s hs => (hzH_ae s hs).trans (hz_meas_ae s hs).symm, ?_, ?_, ?_⟩
  · -- `g_res` is in `L²((σ, 1) × ℝ³)` by affine change of variables `(q, x) = (t * s, x_i + r • y)`
    intro k
    have hmp_prod := hqmp1.prodMap hqmp2
    have hmeas : AEStronglyMeasurable (fun sy : ℝ × Space3 => g_res sy.1 sy.2 k)
        ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
      change AEStronglyMeasurable
        (r ^ (2 - 2 * a) • ((fun tx : ℝ × Space3 => gradW tx.1 tx.2 k) ∘ fun sy => (t * sy.1, cfg.centers i + r • sy.2)))
        ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3))
      exact ((hreg.grad_memLp2 k).aestronglyMeasurable.comp_quasiMeasurePreserving hmp_prod).const_smul _
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hint_orig : Integrable (fun qx : ℝ × Space3 => ‖gradW qx.1 qx.2 k‖ ^ 2)
        ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) :=
      (hreg.grad_memLp2 k).norm.integrable_sq
    refine (integrable_prod_iff (hmeas.norm.pow 2)).mpr ⟨?_, ?_⟩
    · have hae_q := hint_orig.prod_right_ae
      filter_upwards [hqmp1.ae hae_q] with s hs_int
      have h1 := ((hs_int.comp_add_left (cfg.centers i)).comp_smul hr_pos.ne').const_mul ((r ^ (2 - 2 * a)) ^ 2)
      refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp [g_res]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), mul_pow]
    · have hfn : (fun s : ℝ => ∫ y : Space3, ‖‖g_res s y k‖ ^ 2‖) =
          fun s => ((r ^ (2 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ))) * ∫ x : Space3, ‖gradW (t * s) x k‖ ^ 2 := by
        funext s
        have hpt : (fun y : Space3 => ‖‖g_res s y k‖ ^ 2‖) =
            fun y => (r ^ (2 - 2 * a)) ^ 2 * ‖gradW (t * s) (cfg.centers i + r • y) k‖ ^ 2 := by
          funext y; rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [g_res]
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), mul_pow]
        rw [hpt, integral_const_mul,
          integral_comp_add_smul_space3 (cfg.centers i) hr_pos (fun x => ‖gradW (t * s) x k‖ ^ 2), smul_eq_mul, mul_assoc]
      change Integrable (fun s : ℝ => ∫ y : Space3, ‖‖g_res s y k‖ ^ 2‖) (volume.restrict (Set.Ioo σ 1))
      rw [hfn]
      have houter : IntegrableOn (fun q : ℝ => ∫ x : Space3, ‖gradW q x k‖ ^ 2) (Set.Ioo ε 1) :=
        hint_orig.integral_prod_left
      have hcomp_s : IntegrableOn (fun s : ℝ => ∫ x : Space3, ‖gradW (t * s) x k‖ ^ 2) (Set.Ioo σ 1) := by
        have hsub : (fun s : ℝ => t * s) '' Set.Ioo σ 1 ⊆ Set.Ioo ε 1 := by
          rintro _ ⟨s, hs, rfl⟩
          refine ⟨?_, lt_of_lt_of_le (by nlinarith [hs.2]) ht1⟩
          have h1 := mul_lt_mul_of_pos_left hs.1 ht_pos; rwa [mul_div_cancel₀ _ ht_pos.ne'] at h1
        have hind : Integrable (fun q : ℝ => (Set.Ioo ε 1).indicator (fun q => ∫ x : Space3, ‖gradW q x k‖ ^ 2) q) volume :=
          (integrable_indicator_iff measurableSet_Ioo).mpr houter
        have hcomp0 := hind.comp_mul_left' ht_pos.ne'
        refine (hcomp0.integrableOn (s := Set.Ioo σ 1)).congr_fun (fun s hs => ?_) measurableSet_Ioo
        have hmem : t * s ∈ Set.Ioo ε 1 := hsub ⟨s, hs, rfl⟩
        simp [Set.indicator_of_mem hmem]
      exact hcomp_s.const_mul _
  · -- Weak spatial gradient compatibility for `(z_meas, g_res)` on `(σ, 1)`
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hqmp1.ae hreg.weak_grad] with s hs hwg
    intro k η hη
    let η_orig : Space3 → Space3 := fun x => η (r⁻¹ • (x - cfg.centers i))
    have hηo_sc : IsSmoothCompactVec η_orig := by
      have haff : ContDiff ℝ ∞ (fun x : Space3 => r⁻¹ • (x - cfg.centers i)) :=
        (contDiff_const (c := r⁻¹)).smul ((contDiff_id (E := Space3)).sub contDiff_const)
      refine ⟨hη.1.comp haff, ?_⟩
      let e : Space3 ≃ₜ Space3 := (Homeomorph.subRight (cfg.centers i)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne'))
      have heq : η_orig = η ∘ e := by funext x; rfl
      rw [heq]; exact hη.2.comp_homeomorph e
    have hpart_orig : ∀ x : Space3, partialDerivVec k η_orig x = r⁻¹ • partialDerivVec k η (r⁻¹ • (x - cfg.centers i)) := by
      intro x
      have haff : HasFDerivAt (fun y : Space3 => r⁻¹ • (y - cfg.centers i))
          (r⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (cfg.centers i)).const_smul r⁻¹
      have hcomp := (hη.1.differentiable (by simp) _).hasFDerivAt.comp x haff
      unfold partialDerivVec
      change fderiv ℝ (η ∘ fun y => r⁻¹ • (y - cfg.centers i)) x (basis3 k) = _
      rw [hcomp.fderiv]; simp
    have hwg_s := hwg k η_orig hηo_sc
    have hLHS : ∫ y : Space3, inner ℝ (g_res s y k) (η y) =
        r ^ (2 - 2 * a) * r ^ (-(3 : ℝ)) * ∫ x : Space3, inner ℝ (gradW (t * s) x k) (η_orig x) := by
      have h1 : (fun y : Space3 => inner ℝ (g_res s y k) (η y)) =
          fun y => r ^ (2 - 2 * a) * inner ℝ (gradW (t * s) (cfg.centers i + r • y) k) (η_orig (cfg.centers i + r • y)) := by
        funext y; dsimp [g_res, η_orig]
        rw [add_sub_cancel_left, inv_smul_smul₀ hr_pos.ne', real_inner_smul_left]
      rw [h1, integral_const_mul,
        integral_comp_add_smul_space3 (cfg.centers i) hr_pos (fun x => inner ℝ (gradW (t * s) x k) (η_orig x)),
        smul_eq_mul, mul_assoc]
    have hRHS : ∫ y : Space3, inner ℝ (z_meas s y) (partialDerivVec k η y) =
        r ^ (1 - 2 * a) * r ^ (-(3 : ℝ)) * r * ∫ x : Space3, inner ℝ ((w (t * s)).1 x) (partialDerivVec k η_orig x) := by
      have hcongr : ∫ y : Space3, inner ℝ (z_meas s y) (partialDerivVec k η y) =
          ∫ y : Space3, inner ℝ (r ^ (1 - 2 * a) • (w (t * s)).1 (cfg.centers i + r • y)) (partialDerivVec k η y) := by
        refine integral_congr_ae ?_
        filter_upwards [hz_meas_ae s ⟨hs.1.le, hs.2.le⟩] with y hy; rw [hy]
      rw [hcongr]
      have h1 : (fun y : Space3 => inner ℝ (r ^ (1 - 2 * a) • (w (t * s)).1 (cfg.centers i + r • y)) (partialDerivVec k η y)) =
          fun y => (r ^ (1 - 2 * a) * r) * inner ℝ ((w (t * s)).1 (cfg.centers i + r • y))
            (partialDerivVec k η_orig (cfg.centers i + r • y)) := by
        funext y
        rw [hpart_orig, add_sub_cancel_left, inv_smul_smul₀ hr_pos.ne',
          real_inner_smul_left, real_inner_smul_right]
        field_simp [hr_pos.ne']
      rw [h1, integral_const_mul,
        integral_comp_add_smul_space3 (cfg.centers i) hr_pos (fun x => inner ℝ ((w (t * s)).1 x) (partialDerivVec k η_orig x)),
        smul_eq_mul]
      ring
    have hexp_eq : r ^ (2 - 2 * a) * r ^ (-(3 : ℝ)) = r ^ (1 - 2 * a) * r ^ (-(3 : ℝ)) * r := by
      rw [mul_comm (r ^ (1 - 2 * a)), mul_assoc, ← Real.rpow_add_one hr_pos.ne', mul_comm]
      congr 2; ring
    rw [hLHS, hRHS, hwg_s, hexp_eq]; ring
  · -- Remaining 4 goals: `MemLp F_res 2`, `MemLp p_res 2`, distributional PDE, and `ns.pressure_eq_riesz`
    intro F_res
    -- Step A: `MemLp F_res 2`
    have hF_mem : ∀ r0 k0 : Fin 3, MemLp (fun sy : ℝ × Space3 => F_res sy.1 sy.2 r0 k0) 2
        ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
      -- Uniform `L²(ℝ³)` bound on `zH s` over `[σ, 1]`
      obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hzH_cont
      let Mz' : ℝ := max Mz 0 + 1
      have hz_mem_prod : MemLp (fun sy : ℝ × Space3 => z_meas sy.1 sy.2) 2
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
        refine (memLp_two_iff_integrable_sq_norm hz_meas_asm).mpr ?_
        refine (integrable_prod_iff (hz_meas_asm.norm.pow 2)).mpr ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have h1 : MemLp (z_meas s) 2 volume :=
            (Lp.memLp (zH s).1).ae_eq ((hzH_ae s ⟨hs.1.le, hs.2.le⟩).trans (hz_meas_ae s ⟨hs.1.le, hs.2.le⟩).symm)
          exact h1.norm.integrable_sq
        · have hbd_s : ∀ s ∈ Set.Ioo σ 1, ‖∫ y : Space3, ‖‖z_meas s y‖ ^ 2‖‖ ≤ Mz' ^ 2 := by
            intro s hs
            have hcongr : ∫ y : Space3, ‖‖z_meas s y‖ ^ 2‖ = ∫ y : Space3, ‖(zH s).1 y‖ ^ 2 := by
              refine integral_congr_ae ?_
              filter_upwards [(hzH_ae s ⟨hs.1.le, hs.2.le⟩).trans (hz_meas_ae s ⟨hs.1.le, hs.2.le⟩).symm] with y hy
              rw [Real.norm_of_nonneg (sq_nonneg _), hy]
            rw [hcongr, LaneA.integral_norm_sq_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
            have hle : ‖(zH s).1‖ ≤ Mz' := by
              have h : ‖(zH s).1‖ ≤ Mz := hMz s ⟨hs.1.le, hs.2.le⟩
              dsimp [Mz']; linarith [le_max_left Mz 0]
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
          refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Mz' ^ 2)).mono'
            ((hz_meas_asm.norm.pow 2).norm.integral_prod_right') ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact hbd_s s hs
      have hae_s : ∀ᵐ sy : ℝ × Space3 ∂((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)),
          sy.1 ∈ Set.Ioo σ 1 := by
        rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with sy hsy
        exact hsy.1
      have hδ_pos : 0 < h / r := div_pos hh hr_pos
      rcases norm_mollify_le_const_mul_norm ker hδ_pos with ⟨CK, hCK, hCK_bd⟩
      rcases multiApproxProfile_memLp2_and_bdd c θ cfg with ⟨CV, hCV, hCV_bd⟩
      rcases multiDefectTensor_uniform_L2_bound c θ cfg with ⟨CD, hCD, hCD_bd⟩
      intro r0 k0
      -- 1. Nonlinear term bounded by `t^a * CK * Mz' * ‖z_meas‖`
      have hnl_mem : MemLp (fun sy : ℝ × Space3 =>
          t ^ a * outerProd (z_meas sy.1 sy.2) (mollify ker (h / r) (z_meas sy.1) sy.2) r0 k0) 2
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
        have hmoll_asm : AEStronglyMeasurable (fun sy : ℝ × Space3 => mollify ker (h / r) (z_meas sy.1) sy.2)
            ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
          let K : Space3 → ℝ := fun z => (h / r) ^ (-(3 : ℝ)) * ker.j ((h / r)⁻¹ • z)
          have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul _))
          have h3 : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => K (p.1.2 - p.2) • z_meas p.1.1 p.2)
              (((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)).prod (volume : Measure Space3)) := by
            have hK3 : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => K (p.1.2 - p.2))
                (((volume.restrict (Set.Ioo σ 1)).prod volume).prod volume) :=
              (hK_c.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable
            have hz3 : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => z_meas p.1.1 p.2)
                (((volume.restrict (Set.Ioo σ 1)).prod volume).prod volume) := by
              obtain ⟨f, hf_sm, hf_ae⟩ := hz_meas_asm
              refine ⟨fun p => f (p.1.1, p.2),
                hf_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd), ?_⟩
              obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hf_ae
              have hN_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ 1)),
                  (volume : Measure Space3) {y : Space3 | (s, y) ∈ N} = 0 := by
                rw [Measure.prod_apply hN_meas,
                  lintegral_eq_zero_iff (measurable_measure_prodMk_left hN_meas)] at hN_zero
                filter_upwards [hN_zero] with s hs; exact hs
              let N3 : Set ((ℝ × Space3) × Space3) := (fun p => (p.1.1, p.2)) ⁻¹' N
              have hN3_meas : MeasurableSet N3 :=
                hN_meas.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
              have hN3_zero : (((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)).prod (volume : Measure Space3)) N3 = 0 := by
                rw [Measure.prod_apply hN3_meas,
                  MeasureTheory.lintegral_prod _ (measurable_measure_prodMk_left hN3_meas).aemeasurable]
                refine (lintegral_congr_ae ?_).trans lintegral_zero
                filter_upwards [hN_s] with s hs
                change ∫⁻ x : Space3, (volume : Measure Space3) {y : Space3 | (s, y) ∈ N} = 0
                simp [hs]
              exact measure_mono_null (fun p hp => hN_sub hp) hN3_zero
            exact hK3.smul hz3
          exact h3.integral_prod_right'
        have hMz'_pos : 0 < Mz' := by dsimp [Mz']; linarith [le_max_right Mz 0]
        refine ((hz_mem_prod.norm.const_mul (t ^ a * (CK * Mz')))).mono'
          (aestronglyMeasurable_const.mul
            (((EuclideanSpace.proj (𝕜 := ℝ) r0).continuous.comp_aestronglyMeasurable hz_meas_asm).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) k0).continuous.comp_aestronglyMeasurable hmoll_asm))) ?_
        filter_upwards [hae_s] with sy hsy
        have hm_eq : mollify ker (h / r) (z_meas sy.1) sy.2 = mollify ker (h / r) (zH sy.1).1 sy.2 :=
          mollify_congr_ae ker (h / r) ((hzH_ae sy.1 ⟨hsy.1.le, hsy.2.le⟩).trans
            (hz_meas_ae sy.1 ⟨hsy.1.le, hsy.2.le⟩).symm).symm sy.2
        have hm_bd : ‖mollify ker (h / r) (z_meas sy.1) sy.2‖ ≤ CK * Mz' := by
          rw [hm_eq]
          have h1 := hCK_bd (zH sy.1).1 sy.2
          have h2 : ‖(zH sy.1).1‖ ≤ Mz' := by
            have h : ‖(zH sy.1).1‖ ≤ Mz := hMz sy.1 ⟨hsy.1.le, hsy.2.le⟩
            dsimp [Mz']; linarith [le_max_left Mz 0]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hCK.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos a), outerProd, abs_mul]
        have h1 : |z_meas sy.1 sy.2 r0| ≤ ‖z_meas sy.1 sy.2‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas sy.1 sy.2) r0
        have h2 : |mollify ker (h / r) (z_meas sy.1) sy.2 k0| ≤ CK * Mz' :=
          le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mollify ker (h / r) (z_meas sy.1) sy.2) k0) hm_bd
        calc t ^ a * (|z_meas sy.1 sy.2 r0| * |mollify ker (h / r) (z_meas sy.1) sy.2 k0|)
            ≤ t ^ a * (‖z_meas sy.1 sy.2‖ * (CK * Mz')) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg ht_pos.le _)
          _ = t ^ a * (CK * Mz') * ‖z_meas sy.1 sy.2‖ := by ring
      -- 2. Drift terms bounded by `(CV / √σ) * ‖z_meas‖`
      have hV_c : ContinuousOn (fun sy : ℝ × Space3 => r • V (t * sy.1) (cfg.centers i + r • sy.2))
          (Set.Icc σ 1 ×ˢ Set.univ) :=
        ((continuousOn_multiApproxProfile c θ cfg b hε).comp
          (f := fun sy : ℝ × Space3 => (t * sy.1, cfg.centers i + r • sy.2))
          ((continuous_const.mul continuous_fst).prodMk (continuous_const.add (continuous_const_smul r |>.comp continuous_snd))).continuousOn
          fun (sy : ℝ × Space3) (hsy : sy ∈ Set.Icc σ 1 ×ˢ (Set.univ : Set Space3)) =>
            ⟨⟨(hts_mem sy.1 hsy.1).1, (hts_mem sy.1 hsy.1).2.trans ht1⟩, Set.mem_univ _⟩).const_smul r
      have hV_asm : AEStronglyMeasurable (fun sy : ℝ × Space3 => r • V (t * sy.1) (cfg.centers i + r • sy.2))
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
        have hsub : Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3) ⊆ Set.Icc σ 1 ×ˢ Set.univ :=
          Set.prod_mono Set.Ioo_subset_Icc_self le_rfl
        have hm := (hV_c.mono hsub).aestronglyMeasurable
          (μ := (volume : Measure ℝ).prod (volume : Measure Space3)) (measurableSet_Ioo.prod MeasurableSet.univ)
        rwa [← Measure.restrict_prod_eq_prod_univ] at hm
      have hV_unif : ∀ sy : ℝ × Space3, sy.1 ∈ Set.Ioo σ 1 →
          ‖r • V (t * sy.1) (cfg.centers i + r • sy.2)‖ ≤ CV / Real.sqrt σ := by
        intro sy hsy
        have hts_pos : 0 < t * sy.1 := mul_pos ht_pos (lt_trans hσ_pos hsy.1)
        have hts_le1 : t * sy.1 ≤ 1 := (hts_mem sy.1 ⟨hsy.1.le, hsy.2.le⟩).2.trans ht1
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        have hbd := (hCV_bd b (t * sy.1) hts_pos hts_le1).2 (cfg.centers i + r • sy.2)
        have hsq : Real.sqrt (t * sy.1) = r * Real.sqrt sy.1 := Real.sqrt_mul ht_pos.le sy.1
        rw [hsq] at hbd
        calc r * ‖V (t * sy.1) (cfg.centers i + r • sy.2)‖
            ≤ r * (CV / (r * Real.sqrt sy.1)) := mul_le_mul_of_nonneg_left hbd hr_pos.le
          _ = CV / Real.sqrt sy.1 := by field_simp [hr_pos.ne']
          _ ≤ CV / Real.sqrt σ := div_le_div_of_nonneg_left hCV.le (Real.sqrt_pos.mpr hσ_pos)
              (Real.sqrt_le_sqrt hsy.1.le)
      have hd1_mem : MemLp (fun sy : ℝ × Space3 =>
          outerProd (z_meas sy.1 sy.2) (r • V (t * sy.1) (cfg.centers i + r • sy.2)) r0 k0) 2
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
        refine (hz_mem_prod.norm.const_mul (CV / Real.sqrt σ)).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) r0).continuous.comp_aestronglyMeasurable hz_meas_asm).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k0).continuous.comp_aestronglyMeasurable hV_asm)) ?_
        filter_upwards [hae_s] with sy hsy
        rw [Real.norm_eq_abs, outerProd, abs_mul]
        have h1 : |z_meas sy.1 sy.2 r0| ≤ ‖z_meas sy.1 sy.2‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas sy.1 sy.2) r0
        have h2 : |(r • V (t * sy.1) (cfg.centers i + r • sy.2)) k0| ≤ CV / Real.sqrt σ :=
          le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r • V (t * sy.1) (cfg.centers i + r • sy.2)) k0) (hV_unif sy hsy)
        calc |z_meas sy.1 sy.2 r0| * |(r • V (t * sy.1) (cfg.centers i + r • sy.2)) k0|
            ≤ ‖z_meas sy.1 sy.2‖ * (CV / Real.sqrt σ) := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          _ = CV / Real.sqrt σ * ‖z_meas sy.1 sy.2‖ := mul_comm _ _
      have hd2_mem : MemLp (fun sy : ℝ × Space3 =>
          outerProd (r • V (t * sy.1) (cfg.centers i + r • sy.2)) (z_meas sy.1 sy.2) r0 k0) 2
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
        refine (hz_mem_prod.norm.const_mul (CV / Real.sqrt σ)).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) r0).continuous.comp_aestronglyMeasurable hV_asm).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k0).continuous.comp_aestronglyMeasurable hz_meas_asm)) ?_
        filter_upwards [hae_s] with sy hsy
        rw [Real.norm_eq_abs, outerProd, abs_mul]
        have h1 : |(r • V (t * sy.1) (cfg.centers i + r • sy.2)) r0| ≤ CV / Real.sqrt σ :=
          le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r • V (t * sy.1) (cfg.centers i + r • sy.2)) r0) (hV_unif sy hsy)
        have h2 : |z_meas sy.1 sy.2 k0| ≤ ‖z_meas sy.1 sy.2‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_meas sy.1 sy.2) k0
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      -- 3. Defect term `t^(1-a) * D` in `L²((σ, 1) × ℝ³)`
      have hdef_mem : MemLp (fun sy : ℝ × Space3 =>
          t ^ (1 - a) * D (t * sy.1) (cfg.centers i + r • sy.2) r0 k0) 2
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
        have hD_c : ContinuousOn (fun sy : ℝ × Space3 => t ^ (1 - a) * D (t * sy.1) (cfg.centers i + r • sy.2) r0 k0)
            (Set.Icc σ 1 ×ˢ Set.univ) :=
          continuousOn_const.mul ((continuousOn_multiDefectTensor c θ cfg b hε r0 k0).comp
            (f := fun sy : ℝ × Space3 => (t * sy.1, cfg.centers i + r • sy.2))
            ((continuous_const.mul continuous_fst).prodMk (continuous_const.add (continuous_const_smul r |>.comp continuous_snd))).continuousOn
            fun sy hsy => ⟨⟨(hts_mem sy.1 hsy.1).1, (hts_mem sy.1 hsy.1).2.trans ht1⟩, Set.mem_univ _⟩)
        have hD_asm : AEStronglyMeasurable (fun sy : ℝ × Space3 => t ^ (1 - a) * D (t * sy.1) (cfg.centers i + r • sy.2) r0 k0)
            ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
          have hm := (hD_c.mono (Set.prod_mono Set.Ioo_subset_Icc_self le_rfl)).aestronglyMeasurable
            (μ := (volume : Measure ℝ).prod (volume : Measure Space3)) (measurableSet_Ioo.prod MeasurableSet.univ)
          rwa [← Measure.restrict_prod_eq_prod_univ] at hm
        refine (memLp_two_iff_integrable_sq_norm hD_asm).mpr ?_
        refine (integrable_prod_iff (hD_asm.norm.pow 2)).mpr ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts_pos : 0 < t * s := mul_pos ht_pos (lt_trans hσ_pos hs.1)
          have hts_le1 : t * s ≤ 1 := (hts_mem s ⟨hs.1.le, hs.2.le⟩).2.trans ht1
          have hmem0 := (hCD_bd b (t * s) hts_pos hts_le1).1 r0 k0
          have h1 := ((hmem0.norm.integrable_sq.comp_add_left (cfg.centers i)).comp_smul hr_pos.ne').const_mul ((t ^ (1 - a)) ^ 2)
          refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
          change (t ^ (1 - a)) ^ 2 * ‖D (t * s) (cfg.centers i + r • y) r0 k0‖ ^ 2 =
            ‖t ^ (1 - a) * D (t * s) (cfg.centers i + r • y) r0 k0‖ ^ 2
          simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _), mul_pow]
        · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (t ^ (1 - a)) ^ 2 * (r ^ (-(3 : ℝ)) * CD))).mono'
            ((hD_asm.norm.pow 2).norm.integral_prod_right') ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts_pos : 0 < t * s := mul_pos ht_pos (lt_trans hσ_pos hs.1)
          have hts_le1 : t * s ≤ 1 := (hts_mem s ⟨hs.1.le, hs.2.le⟩).2.trans ht1
          rcases hCD_bd b (t * s) hts_pos hts_le1 with ⟨hD_m, hD_int⟩
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          change ∫ y : Space3, ‖‖t ^ (1 - a) * D (t * s) (cfg.centers i + r • y) r0 k0‖ ^ 2‖ ≤ _
          have hpt : (fun y : Space3 => ‖‖t ^ (1 - a) * D (t * s) (cfg.centers i + r • y) r0 k0‖ ^ 2‖) =
              fun y => (t ^ (1 - a)) ^ 2 * (D (t * s) (cfg.centers i + r • y) r0 k0) ^ 2 := by
            funext y
            rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos ht_pos _), mul_pow, sq_abs]
          rw [hpt, integral_const_mul,
            integral_comp_add_smul_space3 (cfg.centers i) hr_pos (fun x => (D (t * s) x r0 k0) ^ 2), smul_eq_mul]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le _)) (sq_nonneg _)
          refine (integral_mono ((hD_m r0 k0).norm.integrable_sq.congr (Filter.Eventually.of_forall fun x => by
            change ‖D (t * s) x r0 k0‖ ^ 2 = (D (t * s) x r0 k0) ^ 2
            rw [Real.norm_eq_abs, sq_abs])) (integrable_finsetSum _ fun p0 _ => integrable_finsetSum _ fun q0 _ =>
              (hD_m p0 q0).norm.integrable_sq.congr (Filter.Eventually.of_forall fun x => by
                change ‖D (t * s) x p0 q0‖ ^ 2 = (D (t * s) x p0 q0) ^ 2
                rw [Real.norm_eq_abs, sq_abs])) fun x => ?_).trans hD_int
          exact le_trans (Finset.single_le_sum (fun q0 _ => sq_nonneg _) (Finset.mem_univ k0))
            (Finset.single_le_sum (fun p0 _ => Finset.sum_nonneg fun q0 _ => sq_nonneg _) (Finset.mem_univ r0))
      exact ((hnl_mem.add hd1_mem).add hd2_mem).add hdef_mem
    -- Step B: `MemLp p_res 2` (same affine change of variables as `g_res`)
    have hp_mem : MemLp (fun sy : ℝ × Space3 => p_res sy.1 sy.2) 2
        ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) := by
      have hmeas : AEStronglyMeasurable (fun sy : ℝ × Space3 => p_res sy.1 sy.2)
          ((volume.restrict (Set.Ioo σ 1)).prod (volume : Measure Space3)) :=
        aestronglyMeasurable_const.mul (hreg.pressure_memLp2.aestronglyMeasurable.comp_quasiMeasurePreserving (hqmp1.prodMap hqmp2))
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
      have hint_orig : Integrable (fun qx : ℝ × Space3 => ‖p qx.1 qx.2‖ ^ 2)
          ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) := hreg.pressure_memLp2.norm.integrable_sq
      refine (integrable_prod_iff (hmeas.norm.pow 2)).mpr ⟨?_, ?_⟩
      · filter_upwards [hqmp1.ae hint_orig.prod_right_ae] with s hs_int
        have h1 := ((hs_int.comp_add_left (cfg.centers i)).comp_smul hr_pos.ne').const_mul ((r ^ (2 - 2 * a)) ^ 2)
        refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
        dsimp [p_res]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _), mul_pow]
      · have hfn : (fun s : ℝ => ∫ y : Space3, ‖‖p_res s y‖ ^ 2‖) =
            fun s => ((r ^ (2 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ))) * ∫ x : Space3, ‖p (t * s) x‖ ^ 2 := by
          funext s
          have hpt : (fun y : Space3 => ‖‖p_res s y‖ ^ 2‖) =
              fun y => (r ^ (2 - 2 * a)) ^ 2 * ‖p (t * s) (cfg.centers i + r • y)‖ ^ 2 := by
            funext y; rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [p_res]
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _), mul_pow]
          rw [hpt, integral_const_mul,
            integral_comp_add_smul_space3 (cfg.centers i) hr_pos (fun x => ‖p (t * s) x‖ ^ 2), smul_eq_mul, mul_assoc]
        change Integrable (fun s : ℝ => ∫ y : Space3, ‖‖p_res s y‖ ^ 2‖) (volume.restrict (Set.Ioo σ 1))
        rw [hfn]
        have houter : IntegrableOn (fun q : ℝ => ∫ x : Space3, ‖p q x‖ ^ 2) (Set.Ioo ε 1) := hint_orig.integral_prod_left
        have hcomp_s : IntegrableOn (fun s : ℝ => ∫ x : Space3, ‖p (t * s) x‖ ^ 2) (Set.Ioo σ 1) := by
          have hind : Integrable (fun q : ℝ => (Set.Ioo ε 1).indicator (fun q => ∫ x : Space3, ‖p q x‖ ^ 2) q) volume :=
            (integrable_indicator_iff measurableSet_Ioo).mpr houter
          refine ((hind.comp_mul_left' ht_pos.ne').integrableOn (s := Set.Ioo σ 1)).congr_fun (fun s hs => ?_) measurableSet_Ioo
          have hmem : t * s ∈ Set.Ioo ε 1 := ⟨by have h1 := mul_lt_mul_of_pos_left hs.1 ht_pos; rwa [mul_div_cancel₀ _ ht_pos.ne'] at h1,
            lt_of_lt_of_le (by nlinarith [hs.2]) ht1⟩
          simp [Set.indicator_of_mem hmem]
        exact hcomp_s.const_mul _
    -- Step C: Distributional PDE on `(σ, 1) × ℝ³`
    have hdist_res : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo σ 1 ×ˢ (Set.univ : Set Space3) →
        ∫ s in Set.Ioo σ 1, ∫ y : Space3,
          (-inner ℝ (z_meas s y) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
           - ∑ r0 : Fin 3, ∑ k0 : Fin 3, F_res s y r0 k0 * partialDerivScalar k0 (fun u => η (s, u) r0) y
           - p_res s y * divVec (fun u => η (s, u)) y) = 0 := by
      intro η hη_cd hη_supp hη_sub
      let η_orig : ℝ × Space3 → Space3 := fun qx => η (t⁻¹ * qx.1, r⁻¹ • (qx.2 - cfg.centers i))
      have hηo_cd : ContDiff ℝ ∞ η_orig :=
        hη_cd.comp ((contDiff_const.mul contDiff_fst).prodMk
          ((contDiff_const (c := r⁻¹)).smul (contDiff_snd.sub contDiff_const)))
      let e_prod : (ℝ × Space3) ≃ₜ (ℝ × Space3) :=
        (Homeomorph.mulLeft₀ t⁻¹ (inv_ne_zero ht_pos.ne')).prodCongr
          ((Homeomorph.subRight (cfg.centers i)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne')))
      have hηo_eq : η_orig = η ∘ e_prod := by funext qx; rfl
      have hηo_supp : HasCompactSupport η_orig := by rw [hηo_eq]; exact hη_supp.comp_homeomorph e_prod
      have hηo_sub : tsupport η_orig ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) := by
        rw [hηo_eq, tsupport_comp_eq_preimage (g := η) e_prod]
        intro qx hqx
        have hmem := hη_sub hqx
        refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
        · have h1 : σ < t⁻¹ * qx.1 := hmem.1.1
          have h2 := mul_lt_mul_of_pos_left h1 ht_pos
          rwa [mul_div_cancel₀ _ ht_pos.ne', mul_inv_cancel_left₀ ht_pos.ne'] at h2
        · have h1 : t⁻¹ * qx.1 < 1 := hmem.1.2
          have h2 := mul_lt_mul_of_pos_left h1 ht_pos
          rw [mul_inv_cancel_left₀ ht_pos.ne', mul_one] at h2
          exact lt_of_lt_of_le h2 ht1
      have horig := hreg.distributional_eq η_orig hηo_cd hηo_supp hηo_sub
      -- Restrict outer integral of `horig` from `Ioo ε 1` to `Ioo ε t` (since `η_orig` vanishes for `q ≥ t`)!
      have hzero_ge_t : ∀ q ∈ Set.Ioo ε 1, q ∉ Set.Ioo ε t →
          ∫ x : Space3, (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun u => η_orig (q, u)) x)
            - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r0 k0
                 + outerProd ((w q).1 x) (V q x) r0 k0
                 + outerProd (V q x) ((w q).1 x) r0 k0
                 + D q x r0 k0) * partialDerivScalar k0 (fun u => η_orig (q, u) r0) x
            - p q x * divVec (fun u => η_orig (q, u)) x) = 0 := by
        intro q hq hnot
        have hqt : t ≤ q := by by_contra hlt; exact hnot ⟨hq.1, not_le.mp hlt⟩
        have hslice0 : ∀ x : Space3, η_orig =ᶠ[𝓝 (q, x)] (fun _ => (0 : Space3)) := fun x => by
          have hopen : IsOpen (tsupport η_orig)ᶜ := (isClosed_tsupport η_orig).isOpen_compl
          have hnot_mem : (q, x) ∉ tsupport η_orig := by
            rw [hηo_eq, tsupport_comp_eq_preimage (g := η) e_prod]
            intro hmem
            have hlt1 : t⁻¹ * q < 1 := (hη_sub hmem).1.2
            have h2 := mul_lt_mul_of_pos_left hlt1 ht_pos
            rw [mul_inv_cancel_left₀ ht_pos.ne', mul_one] at h2; linarith
          filter_upwards [hopen.mem_nhds hnot_mem] with p0 hp0
          exact image_eq_zero_of_notMem_tsupport hp0
        have hint0 : ∀ x : Space3,
            (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun u => η_orig (q, u)) x)
            - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r0 k0
                 + outerProd ((w q).1 x) (V q x) r0 k0
                 + outerProd (V q x) ((w q).1 x) r0 k0
                 + D q x r0 k0) * partialDerivScalar k0 (fun u => η_orig (q, u) r0) x
            - p q x * divVec (fun u => η_orig (q, u)) x) = 0 := fun x => by
          have hdt0 : timeDerivVec η_orig q x = 0 := by
            have h1 : (fun s : ℝ => η_orig (s, x)) =ᶠ[𝓝 q] fun _ => (0 : Space3) :=
              (continuous_id.prodMk continuous_const).continuousAt.eventually (hslice0 x)
            unfold timeDerivVec; rw [h1.deriv_eq, deriv_const]
          have hsp0 : (fun u : Space3 => η_orig (q, u)) =ᶠ[𝓝 x] fun _ => (0 : Space3) :=
            (continuous_const.prodMk continuous_id).continuousAt.eventually (hslice0 x)
          have hpart0 : ∀ r0 k0 : Fin 3, partialDerivScalar k0 (fun u => η_orig (q, u) r0) x = 0 := fun r0 k0 => by
            have h1 : (fun u : Space3 => η_orig (q, u) r0) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              filter_upwards [hsp0] with u hu; simp [hu]
            unfold partialDerivScalar; rw [h1.fderiv_eq, fderiv_const_apply]; simp
          have hdiv0 : divVec (fun u => η_orig (q, u)) x = 0 := by
            unfold divVec; exact Finset.sum_eq_zero fun k0 _ => hpart0 k0 k0
          have hlap0 : laplacianVec (fun u => η_orig (q, u)) x = 0 := by
            ext r0
            change ∑ k0 : Fin 3, partialDerivScalar k0 (fun y => partialDerivScalar k0 (fun u => η_orig (q, u) r0) y) x = 0
            refine Finset.sum_eq_zero fun k0 _ => ?_
            have hpk0 : (fun y : Space3 => partialDerivScalar k0 (fun u => η_orig (q, u) r0) y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              filter_upwards [((isClosed_tsupport η_orig).isOpen_compl.preimage
                (continuous_const.prodMk continuous_id)).mem_nhds (by
                  rw [Set.mem_preimage, Set.mem_compl_iff, hηo_eq, tsupport_comp_eq_preimage (g := η) e_prod]
                  intro hmem
                  have hlt1 : t⁻¹ * q < 1 := (hη_sub hmem).1.2
                  have h2 := mul_lt_mul_of_pos_left hlt1 ht_pos
                  rw [mul_inv_cancel_left₀ ht_pos.ne', mul_one] at h2; linarith)] with y hy
              have h1 : (fun u : Space3 => η_orig (q, u) r0) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
                have hy' : (q, y) ∈ (tsupport η_orig)ᶜ := hy
                filter_upwards [((isClosed_tsupport η_orig).isOpen_compl.preimage
                  (continuous_const.prodMk continuous_id)).mem_nhds hy'] with u hu
                have hu' : (q, u) ∉ tsupport η_orig := hu
                rw [image_eq_zero_of_notMem_tsupport hu']; rfl
              unfold partialDerivScalar; rw [h1.fderiv_eq, fderiv_const_apply]; simp
            change fderiv ℝ (fun y => partialDerivScalar k0 (fun u => η_orig (q, u) r0) y) x (basis3 k0) = 0
            rw [hpk0.fderiv_eq, fderiv_const_apply]; simp
          simp [hdt0, hlap0, hpart0, hdiv0]
        simp_rw [hint0]; simp
      have hhorig_t : ∫ q in Set.Ioo ε t, ∫ x : Space3,
          (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun u => η_orig (q, u)) x)
            - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r0 k0
                 + outerProd ((w q).1 x) (V q x) r0 k0
                 + outerProd (V q x) ((w q).1 x) r0 k0
                 + D q x r0 k0) * partialDerivScalar k0 (fun u => η_orig (q, u) r0) x
            - p q x * divVec (fun u => η_orig (q, u)) x) = 0 := by
        rw [← horig, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        congr 1; funext q
        by_cases hqt : q ∈ Set.Ioo ε t
        · rw [Set.indicator_of_mem hqt, Set.indicator_of_mem (Set.Ioo_subset_Ioo_right ht1 hqt)]
        · by_cases hq1 : q ∈ Set.Ioo ε 1
          · rw [Set.indicator_of_notMem hqt, Set.indicator_of_mem hq1, hzero_ge_t q hq1 hqt]
          · rw [Set.indicator_of_notMem hqt, Set.indicator_of_notMem hq1]
      -- Change variable `q = t * s` on `Ioo ε t` -> `Ioo σ 1`, and `x = x_i + r • y` on `Space3`!
      have hchg_t : ∫ s in Set.Ioo σ 1, ∫ x : Space3,
          (-inner ℝ ((w (t * s)).1 x) (timeDerivVec η_orig (t * s) x + laplacianVec (fun u => η_orig (t * s, u)) x)
            - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                (outerProd ((w (t * s)).1 x) (mollify ker h (w (t * s)).1 x) r0 k0
                 + outerProd ((w (t * s)).1 x) (V (t * s) x) r0 k0
                 + outerProd (V (t * s) x) ((w (t * s)).1 x) r0 k0
                 + D (t * s) x r0 k0) * partialDerivScalar k0 (fun u => η_orig (t * s, u) r0) x
            - p (t * s) x * divVec (fun u => η_orig (t * s, u)) x) = 0 := by
        let G : ℝ → ℝ := fun q =>
          ∫ x : Space3, (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun u => η_orig (q, u)) x)
            - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r0 k0
                 + outerProd ((w q).1 x) (V q x) r0 k0
                 + outerProd (V q x) ((w q).1 x) r0 k0
                 + D q x r0 k0) * partialDerivScalar k0 (fun u => η_orig (q, u) r0) x
            - p q x * divVec (fun u => η_orig (q, u)) x)
        have hcomp : t * ∫ s in σ..1, G (t * s) = ∫ q in (t * σ)..(t * 1), G q :=
          intervalIntegral.mul_integral_comp_mul_left t
        have hleft : t * σ = ε := mul_div_cancel₀ _ ht_pos.ne'
        rw [hleft, mul_one, intervalIntegral.integral_of_le hεt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le hσ_lt1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcomp
        have h0 : t * ∫ s in Set.Ioo σ 1, G (t * s) = 0 := hcomp.trans hhorig_t
        exact (mul_eq_zero.mp h0).resolve_left ht_pos.ne'
      have hmul0 : r ^ (-(2 : ℝ) * a) * ∫ s in Set.Ioo σ 1, ∫ x : Space3,
          (-inner ℝ ((w (t * s)).1 x) (timeDerivVec η_orig (t * s) x + laplacianVec (fun u => η_orig (t * s, u)) x)
            - ∑ r0 : Fin 3, ∑ k0 : Fin 3,
                (outerProd ((w (t * s)).1 x) (mollify ker h (w (t * s)).1 x) r0 k0
                 + outerProd ((w (t * s)).1 x) (V (t * s) x) r0 k0
                 + outerProd (V (t * s) x) ((w (t * s)).1 x) r0 k0
                 + D (t * s) x r0 k0) * partialDerivScalar k0 (fun u => η_orig (t * s, u) r0) x
            - p (t * s) x * divVec (fun u => η_orig (t * s, u)) x) = 0 := by
        rw [hchg_t, mul_zero]
      rw [← hmul0, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      conv_rhs => rw [integral_eq_rpow_smul_comp_add_smul (cfg.centers i) hr_pos]
      rw [smul_eq_mul, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hz_meas_ae s ⟨hs.1.le, hs.2.le⟩] with y hy
      -- Derivatives of `η_orig` at `(t * s, x_i + r • y)`
      have hdt_o : timeDerivVec η_orig (t * s) (cfg.centers i + r • y) = r ^ (-(2 : ℝ)) • timeDerivVec η s y := by
        unfold timeDerivVec
        have hd1 : HasDerivAt (fun q : ℝ => η (t⁻¹ * q, y)) (t⁻¹ • deriv (fun s' => η (s', y)) s) (t * s) := by
          have hcd_s : ContDiff ℝ ∞ (fun s' : ℝ => η (s', y)) := hη_cd.comp (contDiff_id.prodMk contDiff_const)
          have hs_eq : t⁻¹ * (t * s) = s := inv_mul_cancel_left₀ ht_pos.ne' s
          have hd_outer : HasDerivAt (fun s' : ℝ => η (s', y)) (deriv (fun s' => η (s', y)) s) (t⁻¹ * (t * s)) := by
            rw [hs_eq]; exact (hcd_s.differentiable (by simp) s).hasDerivAt
          have h1 := hd_outer.scomp (t * s) (by simpa using (hasDerivAt_id (t * s)).const_mul t⁻¹)
          exact h1
        have heq_f : (fun q : ℝ => η_orig (q, cfg.centers i + r • y)) = fun q => η (t⁻¹ * q, y) := by
          funext q; dsimp [η_orig]; rw [add_sub_cancel_left, inv_smul_smul₀ hr_pos.ne']
        rw [heq_f, hd1.deriv]
        congr 1; rw [Real.rpow_neg hr_pos.le, Real.rpow_two, Real.sq_sqrt ht_pos.le]
      have hslice_o : (fun u : Space3 => η_orig (t * s, u)) =
          fun u => (1 : ℝ) • (fun z => η (s, z)) (r⁻¹ • (u - cfg.centers i)) := by
        funext u; dsimp [η_orig]; rw [inv_mul_cancel_left₀ ht_pos.ne', one_smul]
      have hηs_cd : ContDiff ℝ ∞ (fun z : Space3 => η (s, z)) := hη_cd.comp (contDiff_const.prodMk contDiff_id)
      have hlap_o : laplacianVec (fun u => η_orig (t * s, u)) (cfg.centers i + r • y) =
          r ^ (-(2 : ℝ)) • laplacianVec (fun z => η (s, z)) y := by
        rw [hslice_o, laplacianVec_rescaled hηs_cd, add_sub_cancel_left, inv_smul_smul₀ hr_pos.ne',
          one_mul, inv_pow, Real.rpow_neg hr_pos.le, Real.rpow_two]
      have hdiv_o : divVec (fun u => η_orig (t * s, u)) (cfg.centers i + r • y) =
          r⁻¹ * divVec (fun z => η (s, z)) y := by
        rw [hslice_o, divVec_rescaled hηs_cd, add_sub_cancel_left, inv_smul_smul₀ hr_pos.ne', one_mul]
      have hpart_o : ∀ r0 k0 : Fin 3, partialDerivScalar k0 (fun u => η_orig (t * s, u) r0) (cfg.centers i + r • y) =
          r⁻¹ * partialDerivScalar k0 (fun z => η (s, z) r0) y := fun r0 k0 => by
        have hsr : (fun u : Space3 => η_orig (t * s, u) r0) =
            fun u => ((1 : ℝ) • (fun z => η (s, z)) (r⁻¹ • (u - cfg.centers i))) r0 := by
          funext u; exact congrArg (fun f : Space3 → Space3 => (f u).ofLp r0) hslice_o
        rw [hsr, partialDerivScalar_rescaled hηs_cd, add_sub_cancel_left, inv_smul_smul₀ hr_pos.ne', one_mul]
      have hmoll_eq_y : mollify ker (h / r) (z_meas s) y =
          r ^ (1 - 2 * a) • mollify ker h (w (t * s)).1 (cfg.centers i + r • y) := by
        rw [mollify_congr_ae ker (h / r) (hz_meas_ae s ⟨hs.1.le, hs.2.le⟩) y,
          mollify_const_smul, ← mollify_rescale ker hh hr_pos (w (t * s)).1 (cfg.centers i) y]
      have hc1 : r ^ (-(2 : ℝ) * a) * r ^ (3 : ℝ) * r ^ (-(2 : ℝ)) = r ^ (1 - 2 * a) := by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
      have hc2 : r ^ (-(2 : ℝ) * a) * r ^ (3 : ℝ) * r⁻¹ = r ^ (2 - 2 * a) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
      have hF_eq : ∀ r0 k0 : Fin 3,
          F_res s y r0 k0 = r ^ (2 - 2 * a) *
            (outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (mollify ker h (w (t * s)).1 (cfg.centers i + r • y)) r0 k0
             + outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (V (t * s) (cfg.centers i + r • y)) r0 k0
             + outerProd (V (t * s) (cfg.centers i + r • y)) ((w (t * s)).1 (cfg.centers i + r • y)) r0 k0
             + D (t * s) (cfg.centers i + r • y) r0 k0) := by
        intro r0 k0
        dsimp [F_res]; rw [hy, hmoll_eq_y]
        simp only [outerProd, PiLp.smul_apply, smul_eq_mul]
        have hta : t ^ a * (r ^ (1 - 2 * a) * r ^ (1 - 2 * a)) = r ^ (2 - 2 * a) := by
          have ht_r2 : t ^ a = r ^ (2 * a) := by
            dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
          rw [ht_r2, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
        have htr : r ^ (1 - 2 * a) * r = r ^ (2 - 2 * a) := by
          rw [← Real.rpow_add_one hr_pos.ne']; congr 1; ring
        have ht1a : t ^ (1 - a) = r ^ (2 - 2 * a) := by
          dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
        set wx := (w (t * s)).1 (cfg.centers i + r • y)
        set mx := mollify ker h (w (t * s)).1 (cfg.centers i + r • y)
        set vx := V (t * s) (cfg.centers i + r • y)
        set dx := D (t * s) (cfg.centers i + r • y) r0 k0
        calc t ^ a * (r ^ (1 - 2 * a) * wx r0 * (r ^ (1 - 2 * a) * mx k0))
              + r ^ (1 - 2 * a) * wx r0 * (r * vx k0)
              + r * vx r0 * (r ^ (1 - 2 * a) * wx k0)
              + t ^ (1 - a) * dx
            = (t ^ a * (r ^ (1 - 2 * a) * r ^ (1 - 2 * a))) * (wx r0 * mx k0)
              + (r ^ (1 - 2 * a) * r) * (wx r0 * vx k0)
              + (r ^ (1 - 2 * a) * r) * (vx r0 * wx k0)
              + t ^ (1 - a) * dx := by ring
          _ = r ^ (2 - 2 * a) * (wx r0 * mx k0 + wx r0 * vx k0 + vx r0 * wx k0 + dx) := by
              rw [hta, htr, ht1a]; ring
      rw [hdt_o, hlap_o, hdiv_o, ← smul_add, real_inner_smul_right, hy, real_inner_smul_left]
      simp_rw [hpart_o, hF_eq]
      dsimp [p_res]
      have hsum_f : (r ^ (-(2 : ℝ) * a) * r ^ (3 : ℝ)) *
          ∑ r0 : Fin 3, ∑ k0 : Fin 3,
            (outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (mollify ker h (w (t * s)).1 (cfg.centers i + r • y)) r0 k0
             + outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (V (t * s) (cfg.centers i + r • y)) r0 k0
             + outerProd (V (t * s) (cfg.centers i + r • y)) ((w (t * s)).1 (cfg.centers i + r • y)) r0 k0
             + D (t * s) (cfg.centers i + r • y) r0 k0) *
            (r⁻¹ * partialDerivScalar k0 (fun z => η (s, z) r0) y) =
          ∑ r0 : Fin 3, ∑ k0 : Fin 3,
            r ^ (2 - 2 * a) *
              (outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (mollify ker h (w (t * s)).1 (cfg.centers i + r • y)) r0 k0
               + outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (V (t * s) (cfg.centers i + r • y)) r0 k0
               + outerProd (V (t * s) (cfg.centers i + r • y)) ((w (t * s)).1 (cfg.centers i + r • y)) r0 k0
               + D (t * s) (cfg.centers i + r • y) r0 k0) *
              partialDerivScalar k0 (fun z => η (s, z) r0) y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r0 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k0 _ => ?_
        rw [← hc2]; ring
      set I0 := inner ℝ ((w (t * s)).1 (cfg.centers i + r • y)) (timeDerivVec η s y + laplacianVec (fun u => η (s, u)) y)
      set S0 := ∑ r0 : Fin 3, ∑ k0 : Fin 3,
        (outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (mollify ker h (w (t * s)).1 (cfg.centers i + r • y)) r0 k0
         + outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (V (t * s) (cfg.centers i + r • y)) r0 k0
         + outerProd (V (t * s) (cfg.centers i + r • y)) ((w (t * s)).1 (cfg.centers i + r • y)) r0 k0
         + D (t * s) (cfg.centers i + r • y) r0 k0) *
        (r⁻¹ * partialDerivScalar k0 (fun z => η (s, z) r0) y)
      set D0 := p (t * s) (cfg.centers i + r • y) * divVec (fun z => η (s, z)) y
      calc -(r ^ (1 - 2 * a) * I0) -
            ∑ r0 : Fin 3, ∑ k0 : Fin 3,
              r ^ (2 - 2 * a) *
                (outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (mollify ker h (w (t * s)).1 (cfg.centers i + r • y)) r0 k0
                 + outerProd ((w (t * s)).1 (cfg.centers i + r • y)) (V (t * s) (cfg.centers i + r • y)) r0 k0
                 + outerProd (V (t * s) (cfg.centers i + r • y)) ((w (t * s)).1 (cfg.centers i + r • y)) r0 k0
                 + D (t * s) (cfg.centers i + r • y) r0 k0) *
                partialDerivScalar k0 (fun z => η (s, z) r0) y -
            r ^ (2 - 2 * a) * p (t * s) (cfg.centers i + r • y) * divVec (fun z => η (s, z)) y
          = -(r ^ (-(2 : ℝ) * a) * r ^ (3 : ℝ) * r ^ (-(2 : ℝ)) * I0)
            - (r ^ (-(2 : ℝ) * a) * r ^ (3 : ℝ)) * S0
            - (r ^ (-(2 : ℝ) * a) * r ^ (3 : ℝ) * r⁻¹) * D0 := by rw [hc1, hsum_f, hc2]; ring
        _ = (r ^ (-(2 : ℝ) * a) * r ^ (3 : ℝ)) * (-(r ^ (-(2 : ℝ)) * I0) - S0 - p (t * s) (cfg.centers i + r • y) * (r⁻¹ * divVec (fun z => η (s, z)) y)) := by
            dsimp [D0]; ring
    -- Step D: Apply `ns.pressure_eq_riesz` to `(zH, F_res, p_res)` on `(σ, 1)`!
    have hp_riesz : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ 1)), p_res s =ᵐ[volume] ns.rieszPressure (F_res s) := by
      refine ns.pressure_eq_riesz σ 1 zH F_res p_res hσ_lt1 hF_mem hp_mem ?_
      intro η hη_cd hη_supp hη_sub
      rw [← hdist_res η hη_cd hη_supp hη_sub]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      refine integral_congr_ae ?_
      filter_upwards [(hzH_ae s ⟨hs.1.le, hs.2.le⟩).trans (hz_meas_ae s ⟨hs.1.le, hs.2.le⟩).symm] with y hy
      rw [hy]
    exact ⟨hF_mem, hp_mem, hdist_res, hp_riesz⟩

end Section4PartB

end NavierStokesPrevalence
