-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The Volterra equation and its semigroup -/

/-! ## Completeness of `EnergySpace` -/

private noncomputable def gradScalarLp (φ : Space3 → ℝ) (hφ : IsSmoothCompactScalar φ) : L2Field :=
  ((continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport
    (hasCompactSupport_gradScalar hφ)).toLp (gradScalar φ)

private lemma inner_gradScalarLp_eq (u : L2Field) {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) :
    inner ℝ u (gradScalarLp φ hφ) = ∫ x : Space3, inner ℝ (u x) (gradScalar φ x) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have hcoe : (gradScalarLp φ hφ : Space3 → Space3) =ᵐ[volume] gradScalar φ :=
    MemLp.coeFn_toLp ((continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport
      (hasCompactSupport_gradScalar hφ))
  filter_upwards [hcoe] with x hx
  rw [hx]

private lemma isClosed_solenoidalSubmodule : IsClosed (SolenoidalSubmodule : Set L2Field) := by
  have heq : (SolenoidalSubmodule : Set L2Field) =
      ⋂ (φ : Space3 → ℝ) (hφ : IsSmoothCompactScalar φ),
        { u : L2Field | inner ℝ u (gradScalarLp φ hφ) = 0 } := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    change (∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ x : Space3, inner ℝ (u x) (gradScalar φ x) = 0) ↔ _
    refine ⟨fun h φ hφ => ?_, fun h φ hφ => ?_⟩
    · rw [inner_gradScalarLp_eq u hφ]
      exact h φ hφ
    · rw [← inner_gradScalarLp_eq u hφ]
      exact h φ hφ
  rw [heq]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => ?_
  exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

private lemma completeSpace_energySpace : CompleteSpace EnergySpace :=
  isClosed_solenoidalSubmodule.completeSpace_coe

/-! ## Elementary kernel and set-integral estimates -/

private lemma kernel_norm_le_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hK_norm : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2))
    {h : ℝ} (hh : 0 < h) :
    ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2) := by
  have hexp1 : Real.exp (-h / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp2 : h ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
  have hrpow : (Real.exp h - 1) ^ (-(1 : ℝ) / 2) ≤ h ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hh hexp2 (by norm_num)
  have hpos_rpow : 0 ≤ (Real.exp h - 1) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_nonneg (by linarith) _
  calc ‖K h‖
      ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2) := hK_norm h hh
    _ ≤ C_K * 1 * (Real.exp h - 1) ^ (-(1 : ℝ) / 2) := by gcongr
    _ = C_K * (Real.exp h - 1) ^ (-(1 : ℝ) / 2) := by ring
    _ ≤ C_K * h ^ (-(1 : ℝ) / 2) := by gcongr

private lemma integrableOn_inv_sqrt_Ioo {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun h : ℝ => h ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 t) volume := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact (intervalIntegral.integrableOn_Ioo_rpow_iff ht_pos).mpr (by norm_num)

private lemma setIntegral_inv_sqrt_Ioo {t : ℝ} (ht : 0 ≤ t) :
    ∫ h in Set.Ioo (0 : ℝ) t, h ^ (-(1 : ℝ) / 2) = 2 * t ^ ((1 : ℝ) / 2) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  rw [integral_rpow (Or.inl (by norm_num))]
  have h1 : (-(1 : ℝ) / 2) + 1 = (1 : ℝ) / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num)]
  ring

private lemma setIntegral_sub_left_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) (f : ℝ → E) :
    ∫ r in Set.Ioo (0 : ℝ) τ, f r = ∫ h in Set.Ioo (0 : ℝ) τ, f (τ - h) := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  rw [← integral_sub_left_eq_self (fun r => (Set.Ioo (0 : ℝ) τ).indicator f r) volume τ]
  congr 1 with h
  by_cases hh : h ∈ Set.Ioo (0 : ℝ) τ
  · have hsub : τ - h ∈ Set.Ioo (0 : ℝ) τ := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    simp [Set.indicator_of_mem hh, Set.indicator_of_mem hsub]
  · have hsub : τ - h ∉ Set.Ioo (0 : ℝ) τ := fun hmem =>
      hh ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    simp [Set.indicator_of_notMem hh, Set.indicator_of_notMem hsub]

private lemma setIntegral_add_right_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ τ₂ : ℝ) (f : ℝ → E) :
    ∫ s in Set.Ioo τ₂ (τ + τ₂), f s = ∫ r in Set.Ioo (0 : ℝ) τ, f (r + τ₂) := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  rw [← integral_add_right_eq_self (fun s => (Set.Ioo τ₂ (τ + τ₂)).indicator f s) τ₂]
  congr 1 with r
  by_cases hr : r ∈ Set.Ioo (0 : ℝ) τ
  · have hadd : r + τ₂ ∈ Set.Ioo τ₂ (τ + τ₂) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simp [Set.indicator_of_mem hr, Set.indicator_of_mem hadd]
  · have hadd : r + τ₂ ∉ Set.Ioo τ₂ (τ + τ₂) := fun hmem =>
      hr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hadd]

private lemma setIntegral_Ioo_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioo a c) volume) :
    ∫ x in Set.Ioo a c, f x = (∫ x in Set.Ioo a b, f x) + ∫ x in Set.Ioo b c, f x := by
  have hf_ioc : IntegrableOn f (Set.Ioc a c) volume := by
    unfold IntegrableOn at hf ⊢
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hunion : Set.Ioc a b ∪ Set.Ioc b c = Set.Ioc a c := Set.Ioc_union_Ioc_eq_Ioc hab hbc
  have h1 : IntegrableOn f (Set.Ioc a b) volume :=
    hf_ioc.mono_set (hunion ▸ Set.subset_union_left)
  have h2 : IntegrableOn f (Set.Ioc b c) volume :=
    hf_ioc.mono_set (hunion ▸ Set.subset_union_right)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hunion,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_exp_neg_mul_le {Λ a b : ℝ} (hΛ : 0 < Λ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ h in Set.Ioo a b, Real.exp (-Λ * h) ≤ 1 / Λ := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun h => -Real.exp (-Λ * h) / Λ
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-Λ * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun h : ℝ => -Λ * h) (-Λ) x := by
      simpa using (hasDerivAt_id x).const_mul (-Λ)
    have h2 : HasDerivAt (fun h : ℝ => Real.exp (-Λ * h)) (Real.exp (-Λ * x) * (-Λ)) x :=
      h1.exp
    have h3 : HasDerivAt F (-(Real.exp (-Λ * x) * (-Λ)) / Λ) x :=
      (h2.neg).div_const Λ
    convert h3 using 1
    field_simp [hΛ.ne']
  have hint : IntervalIntegrable (fun h => Real.exp (-Λ * h)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hexpa : Real.exp (-Λ * a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexpb : 0 ≤ Real.exp (-Λ * b) := (Real.exp_pos _).le
  have hnum : -Real.exp (-Λ * b) / Λ - -Real.exp (-Λ * a) / Λ =
      (Real.exp (-Λ * a) - Real.exp (-Λ * b)) / Λ := by ring
  rw [hnum]
  exact div_le_div_of_nonneg_right (by linarith) hΛ.le

private lemma weighted_inv_sqrt_integral_le {C_K : ℝ} (hCK : 0 < C_K) (τ : ℝ) (hτ : 0 ≤ τ) :
    let Λ : ℝ := 32 * C_K ^ 2
    IntegrableOn (fun h : ℝ => C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2))
      (Set.Ioo 0 τ) volume ∧
    ∫ h in Set.Ioo (0 : ℝ) τ, C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2) ≤ 1 / 2 := by
  intro Λ
  have hΛ : 0 < Λ := by positivity
  have hmeas : AEStronglyMeasurable
      (fun h : ℝ => C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2))
      (volume.restrict (Set.Ioo 0 τ)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn).mul ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl hx.1.ne'
  have hint_dom : IntegrableOn (fun h : ℝ => C_K * h ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 τ) volume :=
    (integrableOn_inv_sqrt_Ioo hτ).const_mul C_K
  have hint : IntegrableOn (fun h : ℝ => C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2))
      (Set.Ioo 0 τ) volume := by
    refine hint_dom.mono' hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun h hh => ?_
    have hexp : Real.exp (-Λ * h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hh.1])
    have hrpow : 0 ≤ h ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hh.1.le _
    rw [Real.norm_of_nonneg (by positivity)]
    calc C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)
        ≤ C_K * 1 * h ^ (-(1 : ℝ) / 2) := by gcongr
      _ = C_K * h ^ (-(1 : ℝ) / 2) := by ring
  refine ⟨hint, ?_⟩
  let r : ℝ := 1 / (8 * C_K)
  have hr : 0 < r := by positivity
  let δ : ℝ := r ^ 2
  have hδ : 0 < δ := by positivity
  have hδ_sqrt : δ ^ ((1 : ℝ) / 2) = r := by
    change (r ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have hδ_inv_sqrt : δ ^ (-(1 : ℝ) / 2) = 8 * C_K := by
    change (r ^ (2 : ℕ)) ^ (-(1 : ℝ) / 2) = 8 * C_K
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    have hpow : ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 := by norm_num
    rw [hpow, Real.rpow_neg_one]
    dsimp [r]
    field_simp [hCK.ne']
  by_cases hτδ : τ ≤ δ
  · calc ∫ h in Set.Ioo (0 : ℝ) τ, C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)
        ≤ ∫ h in Set.Ioo (0 : ℝ) τ, C_K * h ^ (-(1 : ℝ) / 2) := by
          refine setIntegral_mono_on hint hint_dom measurableSet_Ioo fun h hh => ?_
          have hexp : Real.exp (-Λ * h) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hh.1])
          have hrpow : 0 ≤ h ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hh.1.le _
          calc C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)
              ≤ C_K * 1 * h ^ (-(1 : ℝ) / 2) := by gcongr
            _ = C_K * h ^ (-(1 : ℝ) / 2) := by ring
      _ = C_K * ∫ h in Set.Ioo (0 : ℝ) τ, h ^ (-(1 : ℝ) / 2) := integral_const_mul _ _
      _ = C_K * (2 * τ ^ ((1 : ℝ) / 2)) := by rw [setIntegral_inv_sqrt_Ioo hτ]
      _ ≤ C_K * (2 * δ ^ ((1 : ℝ) / 2)) := by
          gcongr
      _ = C_K * (2 * r) := by rw [hδ_sqrt]
      _ ≤ 1 / 2 := by
          dsimp [r]
          field_simp [hCK.ne']
          norm_num
  · have hτδ' : δ < τ := lt_of_not_ge hτδ
    rw [setIntegral_Ioo_split hδ.le hτδ'.le hint]
    have hfirst : ∫ h in Set.Ioo (0 : ℝ) δ, C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2) ≤ 1 / 4 := by
      have hint1 : IntegrableOn (fun h : ℝ => C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2))
          (Set.Ioo 0 δ) volume := hint.mono_set (Set.Ioo_subset_Ioo_right hτδ'.le)
      have hdom1 : IntegrableOn (fun h : ℝ => C_K * h ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 δ) volume :=
        (integrableOn_inv_sqrt_Ioo hδ.le).const_mul C_K
      calc ∫ h in Set.Ioo (0 : ℝ) δ, C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)
          ≤ ∫ h in Set.Ioo (0 : ℝ) δ, C_K * h ^ (-(1 : ℝ) / 2) := by
            refine setIntegral_mono_on hint1 hdom1 measurableSet_Ioo fun h hh => ?_
            have hexp : Real.exp (-Λ * h) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hh.1])
            have hrpow : 0 ≤ h ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hh.1.le _
            calc C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)
                ≤ C_K * 1 * h ^ (-(1 : ℝ) / 2) := by gcongr
              _ = C_K * h ^ (-(1 : ℝ) / 2) := by ring
        _ = C_K * ∫ h in Set.Ioo (0 : ℝ) δ, h ^ (-(1 : ℝ) / 2) := integral_const_mul _ _
        _ = C_K * (2 * δ ^ ((1 : ℝ) / 2)) := by rw [setIntegral_inv_sqrt_Ioo hδ.le]
        _ = C_K * (2 * r) := by rw [hδ_sqrt]
        _ = 1 / 4 := by
            dsimp [r]
            field_simp [hCK.ne']
            ring
    have hsecond : ∫ h in Set.Ioo δ τ, C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2) ≤ 1 / 4 := by
      have hint2 : IntegrableOn (fun h : ℝ => C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2))
          (Set.Ioo δ τ) volume := hint.mono_set (Set.Ioo_subset_Ioo_left hδ.le)
      have hdom2 : IntegrableOn (fun h : ℝ => (C_K * (8 * C_K)) * Real.exp (-Λ * h))
          (Set.Ioo δ τ) volume :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      calc ∫ h in Set.Ioo δ τ, C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)
          ≤ ∫ h in Set.Ioo δ τ, (C_K * (8 * C_K)) * Real.exp (-Λ * h) := by
            refine setIntegral_mono_on hint2 hdom2 measurableSet_Ioo fun h hh => ?_
            have hrpow : h ^ (-(1 : ℝ) / 2) ≤ δ ^ (-(1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos hδ hh.1.le (by norm_num)
            rw [hδ_inv_sqrt] at hrpow
            have hexp_pos : 0 ≤ Real.exp (-Λ * h) := (Real.exp_pos _).le
            calc C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)
                ≤ C_K * Real.exp (-Λ * h) * (8 * C_K) := by gcongr
              _ = (C_K * (8 * C_K)) * Real.exp (-Λ * h) := by ring
        _ = (C_K * (8 * C_K)) * ∫ h in Set.Ioo δ τ, Real.exp (-Λ * h) := integral_const_mul _ _
        _ ≤ (C_K * (8 * C_K)) * (1 / Λ) := by
            gcongr
            exact setIntegral_exp_neg_mul_le hΛ hδ.le hτδ'.le
        _ = 1 / 4 := by
            dsimp [Λ]
            field_simp [hCK.ne']
            ring
    linarith

/-! ## Integrability and continuity of the Volterra integral operator -/

private lemma exists_norm_bound_on_Icc {E : Type*} [NormedAddCommGroup E]
    {N : ℝ} (hN : 0 ≤ N) {x : ℝ → E} (hx : ContinuousOn x (Set.Icc 0 N)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc 0 N, ‖x r‖ ≤ M := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hN) hx.norm
  exact ⟨‖x t₀‖, norm_nonneg _, fun r hr => hmax hr⟩

private lemma integrableOn_volterra_shifted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K) (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {N : ℝ} (hN : 0 ≤ N) {x : ℝ → E} (hx : ContinuousOn x (Set.Icc 0 N))
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 N) :
    IntegrableOn (fun h : ℝ => K h (x (τ - h))) (Set.Ioo 0 τ) volume := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_on_Icc hN hx
  have hcont : ContinuousOn (fun h : ℝ => K h (x (τ - h))) (Set.Ioo 0 τ) := by
    have hK_sub : ContinuousOn K (Set.Ioo 0 τ) :=
      hK_cont.mono fun h hh => hh.1
    have hx_sub : ContinuousOn (fun h : ℝ => x (τ - h)) (Set.Ioo 0 τ) := by
      refine hx.comp (continuousOn_const.sub continuousOn_id) ?_
      intro h hh
      exact ⟨by linarith [hh.2], by linarith [hh.1, hτ.2]⟩
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (hK_sub.prodMk hx_sub)
  have hmeas : AEStronglyMeasurable (fun h : ℝ => K h (x (τ - h)))
      (volume.restrict (Set.Ioo 0 τ)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hdom : IntegrableOn (fun h : ℝ => (C_K * M) * h ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 τ) volume :=
    (integrableOn_inv_sqrt_Ioo hτ.1).const_mul (C_K * M)
  refine hdom.mono' hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun h hh => ?_
  have hmem : τ - h ∈ Set.Icc 0 N := ⟨by linarith [hh.2], by linarith [hh.1, hτ.2]⟩
  calc ‖K h (x (τ - h))‖
      ≤ ‖K h‖ * ‖x (τ - h)‖ := ContinuousLinearMap.le_opNorm (K h) (x (τ - h))
    _ ≤ (C_K * h ^ (-(1 : ℝ) / 2)) * M :=
        mul_le_mul (hK_rpow h hh.1) (hM (τ - h) hmem) (norm_nonneg _)
          (mul_nonneg hCK.le (Real.rpow_nonneg hh.1.le _))
    _ = (C_K * M) * h ^ (-(1 : ℝ) / 2) := by ring

private lemma integrableOn_volterra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K) (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {N : ℝ} (hN : 0 ≤ N) {x : ℝ → E} (hx : ContinuousOn x (Set.Icc 0 N))
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 N) :
    IntegrableOn (fun r : ℝ => K (τ - r) (x r)) (Set.Ioo 0 τ) volume := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_on_Icc hN hx
  have hcont : ContinuousOn (fun r : ℝ => K (τ - r) (x r)) (Set.Ioo 0 τ) := by
    have hK_sub : ContinuousOn (fun r : ℝ => K (τ - r)) (Set.Ioo 0 τ) :=
      hK_cont.comp (continuousOn_const.sub continuousOn_id) fun r hr => by
        change 0 < τ - r
        linarith [hr.2]
    have hx_sub : ContinuousOn x (Set.Ioo 0 τ) :=
      hx.mono fun r hr => ⟨hr.1.le, hr.2.le.trans hτ.2⟩
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (hK_sub.prodMk hx_sub)
  have hmeas : AEStronglyMeasurable (fun r : ℝ => K (τ - r) (x r))
      (volume.restrict (Set.Ioo 0 τ)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hdom_shift : IntegrableOn (fun h : ℝ => (C_K * M) * h ^ (-(1 : ℝ) / 2))
      (Set.Ioo 0 τ) volume :=
    (integrableOn_inv_sqrt_Ioo hτ.1).const_mul (C_K * M)
  have hdom : IntegrableOn (fun r : ℝ => (C_K * M) * (τ - r) ^ (-(1 : ℝ) / 2))
      (Set.Ioo 0 τ) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioo] at hdom_shift ⊢
    have hcomp := (volume.measurePreserving_sub_left τ).integrable_comp_of_integrable hdom_shift
    refine hcomp.congr (Eventually.of_forall fun r => ?_)
    dsimp [Function.comp]
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) τ
    · have hsub : τ - r ∈ Set.Ioo (0 : ℝ) τ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simp [Set.indicator_of_mem hr, Set.indicator_of_mem hsub]
    · have hsub : τ - r ∉ Set.Ioo (0 : ℝ) τ := fun hmem =>
        hr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hsub]
  refine hdom.mono' hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
  have hmem : r ∈ Set.Icc 0 N := ⟨hr.1.le, hr.2.le.trans hτ.2⟩
  have hpos : 0 < τ - r := by linarith [hr.2]
  calc ‖K (τ - r) (x r)‖
      ≤ ‖K (τ - r)‖ * ‖x r‖ := ContinuousLinearMap.le_opNorm (K (τ - r)) (x r)
    _ ≤ (C_K * (τ - r) ^ (-(1 : ℝ) / 2)) * M :=
        mul_le_mul (hK_rpow (τ - r) hpos) (hM r hmem) (norm_nonneg _) (by positivity)
    _ = (C_K * M) * (τ - r) ^ (-(1 : ℝ) / 2) := by ring

private lemma continuousOn_volterraIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K) (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {N : ℝ} (hN : 0 ≤ N) {x : ℝ → E} (hx : ContinuousOn x (Set.Icc 0 N)) :
    ContinuousOn (fun τ : ℝ => ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (x r)) (Set.Icc 0 N) := by
  let G : ℝ → E := fun τ => ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (x r)
  change ContinuousOn G (Set.Icc 0 N)
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_on_Icc hN hx
  have huc : UniformContinuousOn x (Set.Icc 0 N) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hx
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  let A : ℝ := 2 * C_K * N ^ ((1 : ℝ) / 2) + 1
  have hA : 0 < A := by positivity
  let B : ℝ := 2 * C_K * M + 1
  have hB : 0 < B := by positivity
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * A)) (by positivity)
  let δ₂ : ℝ := (ε / (2 * B)) ^ 2
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨min η₁ δ₂, lt_min hη₁_pos hδ₂_pos, ?_⟩
  have hbound_ord : ∀ τ₁ ∈ Set.Icc 0 N, ∀ τ₂ ∈ Set.Icc 0 N,
      τ₁ ≤ τ₂ → τ₂ - τ₁ < min η₁ δ₂ → ‖G τ₂ - G τ₁‖ < ε := by
    intro τ₁ hτ₁ τ₂ hτ₂ hle hdiff
    have hdiff_η₁ : τ₂ - τ₁ < η₁ := lt_of_lt_of_le hdiff (min_le_left _ _)
    have hdiff_δ₂ : τ₂ - τ₁ < δ₂ := lt_of_lt_of_le hdiff (min_le_right _ _)
    have hG1 : G τ₁ = ∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₁ - h)) :=
      setIntegral_sub_left_Ioo τ₁ (fun r => K (τ₁ - r) (x r)) |> Eq.trans <| by
        congr 1 with h; rw [sub_sub_cancel]
    have hG2 : G τ₂ = ∫ h in Set.Ioo (0 : ℝ) τ₂, K h (x (τ₂ - h)) :=
      setIntegral_sub_left_Ioo τ₂ (fun r => K (τ₂ - r) (x r)) |> Eq.trans <| by
        congr 1 with h; rw [sub_sub_cancel]
    have hint1 : IntegrableOn (fun h : ℝ => K h (x (τ₁ - h))) (Set.Ioo 0 τ₁) volume :=
      integrableOn_volterra_shifted hCK hK_cont hK_rpow hN hx hτ₁
    have hint2 : IntegrableOn (fun h : ℝ => K h (x (τ₂ - h))) (Set.Ioo 0 τ₂) volume :=
      integrableOn_volterra_shifted hCK hK_cont hK_rpow hN hx hτ₂
    have hint2_left : IntegrableOn (fun h : ℝ => K h (x (τ₂ - h))) (Set.Ioo 0 τ₁) volume :=
      hint2.mono_set (Set.Ioo_subset_Ioo_right hle)
    rw [hG2, hG1, setIntegral_Ioo_split hτ₁.1 hle hint2]
    have hrew : ((∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h))) +
        ∫ h in Set.Ioo τ₁ τ₂, K h (x (τ₂ - h))) -
        ∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₁ - h)) =
        (∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h) - x (τ₁ - h))) +
        ∫ h in Set.Ioo τ₁ τ₂, K h (x (τ₂ - h)) := by
      have hsub_int : (∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h))) -
          ∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₁ - h)) =
          ∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h) - x (τ₁ - h)) := by
        rw [← integral_sub hint2_left hint1]
        congr 1 with h
        rw [map_sub]
      rw [add_sub_right_comm, hsub_int]
    rw [hrew]
    have hterm1 : ‖∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h) - x (τ₁ - h))‖ < ε / 2 := by
      have hdom1 : IntegrableOn (fun h : ℝ => (C_K * (ε / (2 * A))) * h ^ (-(1 : ℝ) / 2))
          (Set.Ioo 0 τ₁) volume :=
        (integrableOn_inv_sqrt_Ioo hτ₁.1).const_mul (C_K * (ε / (2 * A)))
      have hle1 : ‖∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h) - x (τ₁ - h))‖ ≤
          ∫ h in Set.Ioo (0 : ℝ) τ₁, (C_K * (ε / (2 * A))) * h ^ (-(1 : ℝ) / 2) := by
        refine norm_integral_le_of_norm_le hdom1 ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun h hh => ?_
        have hm2 : τ₂ - h ∈ Set.Icc 0 N :=
          ⟨by linarith [hh.2, hle], by linarith [hh.1, hτ₂.2]⟩
        have hm1 : τ₁ - h ∈ Set.Icc 0 N :=
          ⟨by linarith [hh.2], by linarith [hh.1, hτ₁.2]⟩
        have hdist : dist (τ₂ - h) (τ₁ - h) < η₁ := by
          rw [Real.dist_eq, show (τ₂ - h) - (τ₁ - h) = τ₂ - τ₁ by ring,
              abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hdiff_η₁
        have hxdiff : ‖x (τ₂ - h) - x (τ₁ - h)‖ ≤ ε / (2 * A) := by
          rw [← dist_eq_norm]
          exact (hη₁ (τ₂ - h) hm2 (τ₁ - h) hm1 hdist).le
        calc ‖K h (x (τ₂ - h) - x (τ₁ - h))‖
            ≤ ‖K h‖ * ‖x (τ₂ - h) - x (τ₁ - h)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C_K * h ^ (-(1 : ℝ) / 2)) * (ε / (2 * A)) :=
              mul_le_mul (hK_rpow h hh.1) hxdiff (norm_nonneg _)
                (mul_nonneg hCK.le (Real.rpow_nonneg hh.1.le _))
          _ = (C_K * (ε / (2 * A))) * h ^ (-(1 : ℝ) / 2) := by ring
      calc ‖∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h) - x (τ₁ - h))‖
          ≤ ∫ h in Set.Ioo (0 : ℝ) τ₁, (C_K * (ε / (2 * A))) * h ^ (-(1 : ℝ) / 2) := hle1
        _ = (C_K * (ε / (2 * A))) * ∫ h in Set.Ioo (0 : ℝ) τ₁, h ^ (-(1 : ℝ) / 2) :=
            integral_const_mul _ _
        _ = (C_K * (ε / (2 * A))) * (2 * τ₁ ^ ((1 : ℝ) / 2)) := by
            rw [setIntegral_inv_sqrt_Ioo hτ₁.1]
        _ ≤ (C_K * (ε / (2 * A))) * (2 * N ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ₁.1 hτ₁.2 (by norm_num)) zero_le_two)
              (by positivity)
        _ = (2 * C_K * N ^ ((1 : ℝ) / 2)) * (ε / (2 * A)) := by ring
        _ < A * (ε / (2 * A)) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            dsimp [A]
            linarith
        _ = ε / 2 := by
            field_simp [hA.ne']
    have hterm2 : ‖∫ h in Set.Ioo τ₁ τ₂, K h (x (τ₂ - h))‖ < ε / 2 := by
      have hshift_eq : ∫ h in Set.Ioo τ₁ τ₂, K h (x (τ₂ - h)) =
          ∫ u in Set.Ioo (0 : ℝ) (τ₂ - τ₁), K (u + τ₁) (x (τ₂ - (u + τ₁))) := by
        have h1 := setIntegral_add_right_Ioo (τ₂ - τ₁) τ₁ (fun h => K h (x (τ₂ - h)))
        rwa [sub_add_cancel] at h1
      rw [hshift_eq]
      have hdom2 : IntegrableOn (fun u : ℝ => (C_K * M) * u ^ (-(1 : ℝ) / 2))
          (Set.Ioo 0 (τ₂ - τ₁)) volume :=
        (integrableOn_inv_sqrt_Ioo (sub_nonneg.mpr hle)).const_mul (C_K * M)
      have hle2 : ‖∫ u in Set.Ioo (0 : ℝ) (τ₂ - τ₁), K (u + τ₁) (x (τ₂ - (u + τ₁)))‖ ≤
          ∫ u in Set.Ioo (0 : ℝ) (τ₂ - τ₁), (C_K * M) * u ^ (-(1 : ℝ) / 2) := by
        refine norm_integral_le_of_norm_le hdom2 ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
        have hm : τ₂ - (u + τ₁) ∈ Set.Icc 0 N :=
          ⟨by linarith [hu.2], by linarith [hu.1, hτ₁.1, hτ₂.2]⟩
        have hrpow : (u + τ₁) ^ (-(1 : ℝ) / 2) ≤ u ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos hu.1 (by linarith [hτ₁.1]) (by norm_num)
        calc ‖K (u + τ₁) (x (τ₂ - (u + τ₁)))‖
            ≤ ‖K (u + τ₁)‖ * ‖x (τ₂ - (u + τ₁))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C_K * (u + τ₁) ^ (-(1 : ℝ) / 2)) * M :=
              mul_le_mul (hK_rpow (u + τ₁) (by linarith [hu.1, hτ₁.1])) (hM _ hm)
                (norm_nonneg _)
                (mul_nonneg hCK.le (Real.rpow_nonneg (by linarith [hu.1, hτ₁.1]) _))
          _ ≤ (C_K * u ^ (-(1 : ℝ) / 2)) * M := by gcongr
          _ = (C_K * M) * u ^ (-(1 : ℝ) / 2) := by ring
      have hsqrt_lt : (τ₂ - τ₁) ^ ((1 : ℝ) / 2) ≤ ε / (2 * B) := by
        have h1 : (τ₂ - τ₁) ^ ((1 : ℝ) / 2) ≤ δ₂ ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hle) hdiff_δ₂.le (by norm_num)
        have h2 : δ₂ ^ ((1 : ℝ) / 2) = ε / (2 * B) := by
          change ((ε / (2 * B)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = ε / (2 * B)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        exact h1.trans_eq h2
      calc ‖∫ u in Set.Ioo (0 : ℝ) (τ₂ - τ₁), K (u + τ₁) (x (τ₂ - (u + τ₁)))‖
          ≤ ∫ u in Set.Ioo (0 : ℝ) (τ₂ - τ₁), (C_K * M) * u ^ (-(1 : ℝ) / 2) := hle2
        _ = (C_K * M) * ∫ u in Set.Ioo (0 : ℝ) (τ₂ - τ₁), u ^ (-(1 : ℝ) / 2) :=
            integral_const_mul _ _
        _ = (2 * C_K * M) * (τ₂ - τ₁) ^ ((1 : ℝ) / 2) := by
            rw [setIntegral_inv_sqrt_Ioo (sub_nonneg.mpr hle)]
            ring
        _ ≤ (2 * C_K * M) * (ε / (2 * B)) := by gcongr
        _ < B * (ε / (2 * B)) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            dsimp [B]
            linarith
        _ = ε / 2 := by
            field_simp [hB.ne']
    calc ‖(∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h) - x (τ₁ - h))) +
            ∫ h in Set.Ioo τ₁ τ₂, K h (x (τ₂ - h))‖
        ≤ ‖∫ h in Set.Ioo (0 : ℝ) τ₁, K h (x (τ₂ - h) - x (τ₁ - h))‖ +
            ‖∫ h in Set.Ioo τ₁ τ₂, K h (x (τ₂ - h))‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε
  intro τ hτ hdist
  rw [Real.dist_eq] at hdist
  rcases le_total τ₀ τ with hle | hle
  · rw [dist_eq_norm]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    exact hbound_ord τ₀ hτ₀ τ hτ hle hdist
  · rw [dist_eq_norm, norm_sub_rev]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdist
    exact hbound_ord τ hτ τ₀ hτ₀ hle hdist

/-! ## Weighted contraction fixed point and uniqueness on `[0, N]` -/

private noncomputable def unweightExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ N : ℝ) (hN : 0 ≤ N) (y : C(Set.Icc (0 : ℝ) N, E)) (r : ℝ) : E :=
  Real.exp (Λ * r) • y (Set.projIcc 0 N hN r)

private lemma continuous_unweightExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ N : ℝ) (hN : 0 ≤ N) (y : C(Set.Icc (0 : ℝ) N, E)) :
    Continuous (unweightExt Λ N hN y) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (y.continuous.comp continuous_projIcc)

private lemma continuous_weightedVolterraStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K) (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (Λ N : ℝ) (hN : 0 ≤ N) {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 N))
    (y : C(Set.Icc (0 : ℝ) N, E)) :
    Continuous (fun t : Set.Icc (0 : ℝ) N =>
      Real.exp (-Λ * t.1) •
        (g t.1 - ∫ r in Set.Ioo (0 : ℝ) t.1, K (t.1 - r) (unweightExt Λ N hN y r))) := by
  have hv : ContinuousOn
      (fun τ : ℝ => ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (unweightExt Λ N hN y r))
      (Set.Icc 0 N) :=
    continuousOn_volterraIntegral hCK hK_cont hK_rpow hN
      (continuous_unweightExt Λ N hN y).continuousOn
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
    ((hg.sub hv).comp_continuous continuous_subtype_val fun t => t.2)

private noncomputable def weightedVolterraMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K) (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (Λ N : ℝ) (hN : 0 ≤ N) {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 N))
    (y : C(Set.Icc (0 : ℝ) N, E)) : C(Set.Icc (0 : ℝ) N, E) :=
  ⟨fun t => Real.exp (-Λ * t.1) •
      (g t.1 - ∫ r in Set.Ioo (0 : ℝ) t.1, K (t.1 - r) (unweightExt Λ N hN y r)),
    continuous_weightedVolterraStep hCK hK_cont hK_rpow Λ N hN hg y⟩

private lemma contractingWith_weightedVolterraMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K) (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {N : ℝ} (hN : 0 ≤ N) {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 N)) :
    ContractingWith (1 / 2 : NNReal)
      (weightedVolterraMap hCK hK_cont hK_rpow (32 * C_K ^ 2) N hN hg) := by
  let Λ : ℝ := 32 * C_K ^ 2
  let Φ := weightedVolterraMap hCK hK_cont hK_rpow Λ N hN hg
  have hhalf : (1 / 2 : NNReal) < 1 := by norm_num
  refine ⟨hhalf, LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖Φ y₁ t - Φ y₂ t‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖
  dsimp [Φ, weightedVolterraMap]
  have hint1 : IntegrableOn (fun r : ℝ => K (t.1 - r) (unweightExt Λ N hN y₁ r))
      (Set.Ioo 0 t.1) volume :=
    integrableOn_volterra hCK hK_cont hK_rpow hN (continuous_unweightExt Λ N hN y₁).continuousOn t.2
  have hint2 : IntegrableOn (fun r : ℝ => K (t.1 - r) (unweightExt Λ N hN y₂ r))
      (Set.Ioo 0 t.1) volume :=
    integrableOn_volterra hCK hK_cont hK_rpow hN (continuous_unweightExt Λ N hN y₂).continuousOn t.2
  have hdiff : Real.exp (-Λ * t.1) •
        (g t.1 - ∫ r in Set.Ioo (0 : ℝ) t.1, K (t.1 - r) (unweightExt Λ N hN y₁ r)) -
      Real.exp (-Λ * t.1) •
        (g t.1 - ∫ r in Set.Ioo (0 : ℝ) t.1, K (t.1 - r) (unweightExt Λ N hN y₂ r)) =
      -(Real.exp (-Λ * t.1) • ∫ r in Set.Ioo (0 : ℝ) t.1,
        K (t.1 - r) (unweightExt Λ N hN y₁ r - unweightExt Λ N hN y₂ r)) := by
    rw [← smul_sub, sub_sub_sub_cancel_left, ← neg_sub, smul_neg, ← integral_sub hint1 hint2]
    congr 3 with r
    rw [map_sub]
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hshift : ∫ r in Set.Ioo (0 : ℝ) t.1,
        K (t.1 - r) (unweightExt Λ N hN y₁ r - unweightExt Λ N hN y₂ r) =
      ∫ h in Set.Ioo (0 : ℝ) t.1,
        K h (unweightExt Λ N hN y₁ (t.1 - h) - unweightExt Λ N hN y₂ (t.1 - h)) := by
    refine (setIntegral_sub_left_Ioo t.1 _).trans ?_
    congr 1 with h
    rw [sub_sub_cancel]
  rw [hshift]
  obtain ⟨hw_int, hw_le⟩ := weighted_inv_sqrt_integral_le hCK t.1 t.2.1
  have hdom : IntegrableOn
      (fun h : ℝ => (C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)) * (Real.exp (Λ * t.1) * ‖y₁ - y₂‖))
      (Set.Ioo 0 t.1) volume :=
    hw_int.mul_const (Real.exp (Λ * t.1) * ‖y₁ - y₂‖)
  have hle : ‖∫ h in Set.Ioo (0 : ℝ) t.1,
        K h (unweightExt Λ N hN y₁ (t.1 - h) - unweightExt Λ N hN y₂ (t.1 - h))‖ ≤
      ∫ h in Set.Ioo (0 : ℝ) t.1,
        (C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)) * (Real.exp (Λ * t.1) * ‖y₁ - y₂‖) := by
    refine norm_integral_le_of_norm_le hdom ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun h hh => ?_
    dsimp [unweightExt]
    rw [← smul_sub]
    have hynorm : ‖y₁ (Set.projIcc 0 N hN (t.1 - h)) - y₂ (Set.projIcc 0 N hN (t.1 - h))‖ ≤
        ‖y₁ - y₂‖ :=
      ContinuousMap.norm_coe_le_norm (y₁ - y₂) (Set.projIcc 0 N hN (t.1 - h))
    have hexp_split : Real.exp (Λ * (t.1 - h)) = Real.exp (-Λ * h) * Real.exp (Λ * t.1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖K h (Real.exp (Λ * (t.1 - h)) •
            (y₁ (Set.projIcc 0 N hN (t.1 - h)) - y₂ (Set.projIcc 0 N hN (t.1 - h))))‖
        ≤ ‖K h‖ * ‖Real.exp (Λ * (t.1 - h)) •
            (y₁ (Set.projIcc 0 N hN (t.1 - h)) - y₂ (Set.projIcc 0 N hN (t.1 - h)))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖K h‖ * (Real.exp (Λ * (t.1 - h)) *
            ‖y₁ (Set.projIcc 0 N hN (t.1 - h)) - y₂ (Set.projIcc 0 N hN (t.1 - h))‖) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ (C_K * h ^ (-(1 : ℝ) / 2)) * (Real.exp (Λ * (t.1 - h)) * ‖y₁ - y₂‖) := by
          refine mul_le_mul (hK_rpow h hh.1) ?_
            (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
            (mul_nonneg hCK.le (Real.rpow_nonneg hh.1.le _))
          exact mul_le_mul_of_nonneg_left hynorm (Real.exp_pos _).le
      _ = (C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)) * (Real.exp (Λ * t.1) * ‖y₁ - y₂‖) := by
          rw [hexp_split]
          ring
  calc Real.exp (-Λ * t.1) * ‖∫ h in Set.Ioo (0 : ℝ) t.1,
          K h (unweightExt Λ N hN y₁ (t.1 - h) - unweightExt Λ N hN y₂ (t.1 - h))‖
      ≤ Real.exp (-Λ * t.1) * ∫ h in Set.Ioo (0 : ℝ) t.1,
          (C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)) * (Real.exp (Λ * t.1) * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-Λ * t.1) * ((∫ h in Set.Ioo (0 : ℝ) t.1,
          C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)) * (Real.exp (Λ * t.1) * ‖y₁ - y₂‖)) := by
        rw [integral_mul_const]
    _ = (Real.exp (-Λ * t.1) * Real.exp (Λ * t.1)) *
          (∫ h in Set.Ioo (0 : ℝ) t.1, C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)) *
          ‖y₁ - y₂‖ := by ring
    _ = 1 * (∫ h in Set.Ioo (0 : ℝ) t.1, C_K * Real.exp (-Λ * h) * h ^ (-(1 : ℝ) / 2)) *
          ‖y₁ - y₂‖ := by
        rw [← Real.exp_add, show -Λ * t.1 + Λ * t.1 = 0 by ring, Real.exp_zero]
    _ ≤ 1 * (1 / 2) * ‖y₁ - y₂‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by ring

private lemma volterra_exists_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {N : ℝ} (hN : 0 ≤ N) {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 N)) :
    ∃ x : ℝ → E, ContinuousOn x (Set.Icc 0 N) ∧
      (∀ τ ∈ Set.Icc 0 N, x τ = g τ - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (x r)) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ τ ∈ Set.Icc 0 N, ‖g τ‖ ≤ M) →
        ∀ τ ∈ Set.Icc 0 N, ‖x τ‖ ≤ 2 * Real.exp ((32 * C_K ^ 2) * τ) * M) := by
  let Λ : ℝ := 32 * C_K ^ 2
  let Φ := weightedVolterraMap hCK hK_cont hK_rpow Λ N hN hg
  have hΦ : ContractingWith (1 / 2 : NNReal) Φ :=
    contractingWith_weightedVolterraMap hCK hK_cont hK_rpow hN hg
  let y := ContractingWith.fixedPoint Φ hΦ
  have hy_fix : Φ y = y := hΦ.fixedPoint_isFixedPt
  let x : ℝ → E := unweightExt Λ N hN y
  refine ⟨x, (continuous_unweightExt Λ N hN y).continuousOn, ?_, ?_⟩
  · intro τ hτ
    have ht : y ⟨τ, hτ⟩ = Φ y ⟨τ, hτ⟩ := congrFun (congrArg DFunLike.coe hy_fix.symm) ⟨τ, hτ⟩
    dsimp [Φ, weightedVolterraMap] at ht
    have hxτ : x τ = Real.exp (Λ * τ) • y ⟨τ, hτ⟩ := by
      dsimp [x, unweightExt]
      rw [Set.projIcc_of_mem hN hτ]
    rw [hxτ, ht, smul_smul, ← Real.exp_add, show Λ * τ + -Λ * τ = 0 by ring, Real.exp_zero,
        one_smul]
  · intro M hM0 hgM τ hτ
    have hdist : dist (0 : C(Set.Icc (0 : ℝ) N, E)) y ≤
        dist (0 : C(Set.Icc (0 : ℝ) N, E)) (Φ 0) / (1 - ((1 / 2 : NNReal) : ℝ)) :=
      hΦ.dist_fixedPoint_le 0
    rw [dist_zero_left, dist_zero_left] at hdist
    have hΦ0 : ‖Φ 0‖ ≤ M := by
      refine (ContinuousMap.norm_le _ hM0).mpr fun t => ?_
      change ‖Real.exp (-Λ * t.1) •
        (g t.1 - ∫ r in Set.Ioo (0 : ℝ) t.1, K (t.1 - r) (unweightExt Λ N hN 0 r))‖ ≤ M
      have hzero_int : (∫ r in Set.Ioo (0 : ℝ) t.1,
          K (t.1 - r) (unweightExt Λ N hN 0 r)) = 0 := by
        simp [unweightExt]
      rw [hzero_int, sub_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-Λ * t.1) ≤ 1 := by
        have hΛ0 : 0 ≤ Λ := by positivity
        exact Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
      calc Real.exp (-Λ * t.1) * ‖g t.1‖
          ≤ 1 * M := mul_le_mul hexp (hgM t.1 t.2) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hy_norm : ‖y‖ ≤ 2 * M := by
      have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [hcoe] at hdist
      have hdiv : ‖Φ 0‖ / (1 - (1 / 2 : ℝ)) = 2 * ‖Φ 0‖ := by ring
      rw [hdiv] at hdist
      linarith
    have hxτ : x τ = Real.exp (Λ * τ) • y ⟨τ, hτ⟩ := by
      dsimp [x, unweightExt]
      rw [Set.projIcc_of_mem hN hτ]
    rw [hxτ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hyt : ‖y ⟨τ, hτ⟩‖ ≤ 2 * M := (ContinuousMap.norm_coe_le_norm y ⟨τ, hτ⟩).trans hy_norm
    calc Real.exp (Λ * τ) * ‖y ⟨τ, hτ⟩‖
        ≤ Real.exp (Λ * τ) * (2 * M) :=
          mul_le_mul_of_nonneg_left hyt (Real.exp_pos _).le
      _ = 2 * Real.exp (Λ * τ) * M := by ring

private lemma volterra_unique_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K) (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {N : ℝ} (hN : 0 ≤ N) {g x₁ x₂ : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 N))
    (hx₁ : ContinuousOn x₁ (Set.Icc 0 N)) (hx₂ : ContinuousOn x₂ (Set.Icc 0 N))
    (heq₁ : ∀ τ ∈ Set.Icc 0 N, x₁ τ = g τ - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (x₁ r))
    (heq₂ : ∀ τ ∈ Set.Icc 0 N, x₂ τ = g τ - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (x₂ r)) :
    ∀ τ ∈ Set.Icc 0 N, x₁ τ = x₂ τ := by
  let Λ : ℝ := 32 * C_K ^ 2
  let Φ := weightedVolterraMap hCK hK_cont hK_rpow Λ N hN hg
  have hΦ : ContractingWith (1 / 2 : NNReal) Φ :=
    contractingWith_weightedVolterraMap hCK hK_cont hK_rpow hN hg
  have hmk_fix : ∀ x : ℝ → E, ContinuousOn x (Set.Icc 0 N) →
      (∀ τ ∈ Set.Icc 0 N, x τ = g τ - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (x r)) →
      ∃ y : C(Set.Icc (0 : ℝ) N, E), Function.IsFixedPt Φ y ∧
        ∀ τ : Set.Icc (0 : ℝ) N, x τ.1 = Real.exp (Λ * τ.1) • y τ := by
    intro x hx heq
    have hy_cont : Continuous (fun t : Set.Icc (0 : ℝ) N => Real.exp (-Λ * t.1) • x t.1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        (hx.comp_continuous continuous_subtype_val fun t => t.2)
    let y : C(Set.Icc (0 : ℝ) N, E) := ⟨fun t => Real.exp (-Λ * t.1) • x t.1, hy_cont⟩
    refine ⟨y, ?_, ?_⟩
    · ext t
      dsimp [Φ, weightedVolterraMap, y]
      have hint_eq : ∫ r in Set.Ioo (0 : ℝ) t.1, K (t.1 - r) (unweightExt Λ N hN y r) =
          ∫ r in Set.Ioo (0 : ℝ) t.1, K (t.1 - r) (x r) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hrmem : r ∈ Set.Icc 0 N := ⟨hr.1.le, hr.2.le.trans t.2.2⟩
        dsimp [unweightExt, y]
        rw [Set.projIcc_of_mem hN hrmem, smul_smul, ← Real.exp_add,
            show Λ * r + -Λ * r = 0 by ring, Real.exp_zero, one_smul]
      rw [hint_eq, ← heq t.1 t.2]
    · intro t
      dsimp [y]
      rw [smul_smul, ← Real.exp_add, show Λ * t.1 + -Λ * t.1 = 0 by ring,
          Real.exp_zero, one_smul]
  obtain ⟨y₁, hy₁_fix, hy₁_eq⟩ := hmk_fix x₁ hx₁ heq₁
  obtain ⟨y₂, hy₂_fix, hy₂_eq⟩ := hmk_fix x₂ hx₂ heq₂
  have hy_eq : y₁ = y₂ := hΦ.fixedPoint_unique' hy₁_fix hy₂_fix
  intro τ hτ
  rw [hy₁_eq ⟨τ, hτ⟩, hy₂_eq ⟨τ, hτ⟩, hy_eq]

/-! ## Global Volterra operator family, linearity, strong continuity, and semigroup law -/

private noncomputable def volterraCurveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (N : ℝ) (hN : 0 ≤ N) (u : E) : ℝ → E :=
  Classical.choose (volterra_exists_on_Icc hCK hK_cont hK_rpow hN
    ((hT0_cont u).mono fun _ hs => hs.1))

private noncomputable def volterraRaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (τ : ℝ) (u : E) : E :=
  if hτ : 0 ≤ τ then volterraCurveOn hCK hT0_cont hK_cont hK_rpow τ hτ u τ else u

private lemma volterraRaw_eq_curveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {N : ℝ} (hN : 0 ≤ N) (u : E) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 N) :
    volterraRaw hCK hT0_cont hK_cont hK_rpow τ u =
      volterraCurveOn hCK hT0_cont hK_cont hK_rpow N hN u τ := by
  dsimp [volterraRaw]
  simp only [hτ.1, ↓reduceDIte]
  have hspec_τ := Classical.choose_spec (volterra_exists_on_Icc hCK hK_cont hK_rpow hτ.1
    ((hT0_cont u).mono fun _ hs => hs.1))
  have hspec_N := Classical.choose_spec (volterra_exists_on_Icc hCK hK_cont hK_rpow hN
    ((hT0_cont u).mono fun _ hs => hs.1))
  have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 N := Set.Icc_subset_Icc_right hτ.2
  exact volterra_unique_on_Icc hCK hK_cont hK_rpow hτ.1
    ((hT0_cont u).mono fun _ hs => hs.1)
    hspec_τ.1 (hspec_N.1.mono hsub) hspec_τ.2.1
    (fun s hs => hspec_N.2.1 s (hsub hs)) τ ⟨hτ.1, le_rfl⟩

private lemma volterraRaw_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_zero : T0 0 = ContinuousLinearMap.id ℝ E)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (u : E) :
    volterraRaw hCK hT0_cont hK_cont hK_rpow 0 u = u := by
  dsimp [volterraRaw]
  simp only [le_refl, ↓reduceDIte]
  have hspec := Classical.choose_spec (volterra_exists_on_Icc hCK hK_cont hK_rpow
    (le_rfl : (0 : ℝ) ≤ 0) ((hT0_cont u).mono fun _ hs => hs.1))
  have heq := hspec.2.1 0 ⟨le_rfl, le_rfl⟩
  change volterraCurveOn hCK hT0_cont hK_cont hK_rpow 0 le_rfl u 0 = _ at heq
  rw [heq, hT0_zero, ContinuousLinearMap.id_apply, Set.Ioo_self, Measure.restrict_empty,
      integral_zero_measure, sub_zero]

private lemma continuousOn_volterraRaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (u : E) :
    ContinuousOn (fun τ : ℝ => volterraRaw hCK hT0_cont hK_cont hK_rpow τ u) (Set.Ici 0) := by
  intro τ₀ hτ₀
  have hτ₀_nn : 0 ≤ τ₀ := hτ₀
  let N : ℝ := τ₀ + 1
  have hN : 0 ≤ N := by linarith
  have hτ₀_mem : τ₀ ∈ Set.Icc 0 N := ⟨hτ₀_nn, by dsimp [N]; linarith⟩
  have hspec_N := Classical.choose_spec (volterra_exists_on_Icc hCK hK_cont hK_rpow hN
    ((hT0_cont u).mono fun _ hs => hs.1))
  have hc_cont : ContinuousWithinAt
      (volterraCurveOn hCK hT0_cont hK_cont hK_rpow N hN u) (Set.Icc 0 N) τ₀ :=
    hspec_N.1 τ₀ hτ₀_mem
  rw [Metric.continuousWithinAt_iff] at hc_cont ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hc_cont ε hε
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun s hs hdist => ?_⟩
  have hs_nn : 0 ≤ s := hs
  have hs_lt_1 : dist s τ₀ < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hs_lt_δ : dist s τ₀ < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  rw [Real.dist_eq] at hs_lt_1
  have hs_le_N : s ≤ N := by
    dsimp [N]
    linarith [(abs_lt.mp hs_lt_1).2]
  have hs_mem : s ∈ Set.Icc 0 N := ⟨hs_nn, hs_le_N⟩
  rw [volterraRaw_eq_curveOn hCK hT0_cont hK_cont hK_rpow hN u hs_mem,
      volterraRaw_eq_curveOn hCK hT0_cont hK_cont hK_rpow hN u hτ₀_mem]
  exact hδ hs_mem hs_lt_δ

private lemma volterraRaw_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {τ : ℝ} (hτ : 0 ≤ τ) (u : E) :
    volterraRaw hCK hT0_cont hK_cont hK_rpow τ u =
      T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ,
        K (τ - r) (volterraRaw hCK hT0_cont hK_cont hK_rpow r u) := by
  have hspec := Classical.choose_spec (volterra_exists_on_Icc hCK hK_cont hK_rpow hτ
    ((hT0_cont u).mono fun _ hs => hs.1))
  rw [volterraRaw_eq_curveOn hCK hT0_cont hK_cont hK_rpow hτ u ⟨hτ, le_rfl⟩]
  have heq := hspec.2.1 τ ⟨hτ, le_rfl⟩
  change volterraCurveOn hCK hT0_cont hK_cont hK_rpow τ hτ u τ = _ at heq
  rw [heq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [volterraRaw_eq_curveOn hCK hT0_cont hK_cont hK_rpow hτ u ⟨hr.1.le, hr.2.le⟩]
  rfl

private lemma volterraRaw_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hT0_norm : ∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {τ : ℝ} (hτ : 0 ≤ τ) (u : E) :
    ‖volterraRaw hCK hT0_cont hK_cont hK_rpow τ u‖ ≤
      2 * Real.exp ((32 * C_K ^ 2) * τ) * ‖u‖ := by
  rw [volterraRaw_eq_curveOn hCK hT0_cont hK_cont hK_rpow hτ u ⟨hτ, le_rfl⟩]
  have hspec := Classical.choose_spec (volterra_exists_on_Icc hCK hK_cont hK_rpow hτ
    ((hT0_cont u).mono fun _ hs => hs.1))
  refine hspec.2.2 ‖u‖ (norm_nonneg u) (fun s hs => ?_) τ ⟨hτ, le_rfl⟩
  have hexp : Real.exp (-s / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
  calc ‖T0 s u‖
      ≤ ‖T0 s‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (T0 s) u
    _ ≤ Real.exp (-s / 4) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (hT0_norm s hs.1) (norm_nonneg u)
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg u)
    _ = ‖u‖ := one_mul ‖u‖

private lemma volterraRaw_bound_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hT0_norm : ∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (τ : ℝ) (u : E) :
    ‖volterraRaw hCK hT0_cont hK_cont hK_rpow τ u‖ ≤
      (if 0 ≤ τ then 2 * Real.exp ((32 * C_K ^ 2) * τ) else 1) * ‖u‖ := by
  by_cases hτ : 0 ≤ τ
  · simp only [hτ, ↓reduceIte]
    exact volterraRaw_norm_le hCK hT0_cont hT0_norm hK_cont hK_rpow hτ u
  · simp only [hτ, ↓reduceIte, one_mul, volterraRaw, ↓reduceDIte, le_refl]

private lemma volterraRaw_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (τ : ℝ) (u₁ u₂ : E) :
    volterraRaw hCK hT0_cont hK_cont hK_rpow τ (u₁ + u₂) =
      volterraRaw hCK hT0_cont hK_cont hK_rpow τ u₁ +
        volterraRaw hCK hT0_cont hK_cont hK_rpow τ u₂ := by
  let S := volterraRaw hCK hT0_cont hK_cont hK_rpow
  change S τ (u₁ + u₂) = S τ u₁ + S τ u₂
  by_cases hτ : 0 ≤ τ
  · have hc_sum : ContinuousOn (fun s : ℝ => S s (u₁ + u₂)) (Set.Icc 0 τ) :=
      (continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow (u₁ + u₂)).mono fun _ hs => hs.1
    have hc_1 : ContinuousOn (fun s : ℝ => S s u₁) (Set.Icc 0 τ) :=
      (continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow u₁).mono fun _ hs => hs.1
    have hc_2 : ContinuousOn (fun s : ℝ => S s u₂) (Set.Icc 0 τ) :=
      (continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow u₂).mono fun _ hs => hs.1
    refine volterra_unique_on_Icc hCK hK_cont hK_rpow hτ
      ((hT0_cont (u₁ + u₂)).mono fun _ hs => hs.1) hc_sum (hc_1.add hc_2)
      (fun s hs => volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hs.1 (u₁ + u₂))
      (fun s hs => ?_) τ ⟨hτ, le_rfl⟩
    have hint1 : IntegrableOn (fun r : ℝ => K (s - r) (S r u₁)) (Set.Ioo 0 s) volume :=
      integrableOn_volterra hCK hK_cont hK_rpow hτ hc_1 hs
    have hint2 : IntegrableOn (fun r : ℝ => K (s - r) (S r u₂)) (Set.Ioo 0 s) volume :=
      integrableOn_volterra hCK hK_cont hK_rpow hτ hc_2 hs
    have h1 := volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hs.1 u₁
    have h2 := volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hs.1 u₂
    change S s u₁ = (T0 s) u₁ - ∫ r in Set.Ioo (0 : ℝ) s, K (s - r) (S r u₁) at h1
    change S s u₂ = (T0 s) u₂ - ∫ r in Set.Ioo (0 : ℝ) s, K (s - r) (S r u₂) at h2
    dsimp only [Pi.add_apply]
    rw [h1, h2, map_add]
    have hint_add : (∫ r in Set.Ioo (0 : ℝ) s, K (s - r) (S r u₁ + S r u₂)) =
        (∫ r in Set.Ioo (0 : ℝ) s, K (s - r) (S r u₁)) +
          ∫ r in Set.Ioo (0 : ℝ) s, K (s - r) (S r u₂) := by
      rw [← integral_add hint1 hint2]
      congr 1 with r
      rw [map_add]
    rw [hint_add]
    abel
  · simp only [S, volterraRaw, hτ, ↓reduceDIte]

private lemma volterraRaw_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (τ : ℝ) (c : ℝ) (u : E) :
    volterraRaw hCK hT0_cont hK_cont hK_rpow τ (c • u) =
      c • volterraRaw hCK hT0_cont hK_cont hK_rpow τ u := by
  let S := volterraRaw hCK hT0_cont hK_cont hK_rpow
  change S τ (c • u) = c • S τ u
  by_cases hτ : 0 ≤ τ
  · have hc_smul : ContinuousOn (fun s : ℝ => S s (c • u)) (Set.Icc 0 τ) :=
      (continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow (c • u)).mono fun _ hs => hs.1
    have hc_u : ContinuousOn (fun s : ℝ => S s u) (Set.Icc 0 τ) :=
      (continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow u).mono fun _ hs => hs.1
    refine volterra_unique_on_Icc hCK hK_cont hK_rpow hτ
      ((hT0_cont (c • u)).mono fun _ hs => hs.1) hc_smul (continuousOn_const.smul hc_u)
      (fun s hs => volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hs.1 (c • u))
      (fun s hs => ?_) τ ⟨hτ, le_rfl⟩
    have h1 := volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hs.1 u
    change S s u = (T0 s) u - ∫ r in Set.Ioo (0 : ℝ) s, K (s - r) (S r u) at h1
    change c • S s u = (T0 s) (c • u) - ∫ r in Set.Ioo (0 : ℝ) s, K (s - r) (c • S r u)
    rw [h1, smul_sub, map_smul]
    congr 1
    rw [← integral_smul c (fun r : ℝ => K (s - r) (S r u))]
    congr 1 with r
    rw [map_smul]
  · simp only [S, volterraRaw, hτ, ↓reduceDIte]

private noncomputable def volterraLinearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (τ : ℝ) : E →ₗ[ℝ] E where
  toFun := volterraRaw hCK hT0_cont hK_cont hK_rpow τ
  map_add' := volterraRaw_add hCK hT0_cont hK_cont hK_rpow τ
  map_smul' := volterraRaw_smul hCK hT0_cont hK_cont hK_rpow τ

private noncomputable def volterraOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hT0_norm : ∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (τ : ℝ) : E →L[ℝ] E :=
  (volterraLinearMap hCK hT0_cont hK_cont hK_rpow τ).mkContinuous
    (if 0 ≤ τ then 2 * Real.exp ((32 * C_K ^ 2) * τ) else 1)
    (volterraRaw_bound_all hCK hT0_cont hT0_norm hK_cont hK_rpow τ)

private lemma volterraOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hT0_norm : ∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (τ : ℝ) (u : E) :
    volterraOp hCK hT0_cont hT0_norm hK_cont hK_rpow τ u =
      volterraRaw hCK hT0_cont hK_cont hK_rpow τ u :=
  rfl

private lemma volterraOp_semigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hT0_semi : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T0 (τ₁ + τ₂) = (T0 τ₁).comp (T0 τ₂))
    (hT0_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0))
    (hT0_norm : ∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_comp : ∀ s t : ℝ, 0 ≤ s → 0 < t → K (s + t) = (T0 s).comp (K t))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    volterraOp hCK hT0_cont hT0_norm hK_cont hK_rpow (τ₁ + τ₂) =
      (volterraOp hCK hT0_cont hT0_norm hK_cont hK_rpow τ₁).comp
        (volterraOp hCK hT0_cont hT0_norm hK_cont hK_rpow τ₂) := by
  let S := volterraRaw hCK hT0_cont hK_cont hK_rpow
  ext u
  change S (τ₁ + τ₂) u = S τ₁ (S τ₂ u)
  let x₁ : ℝ → E := fun s => S (s + τ₂) u
  let x₂ : ℝ → E := fun s => S s (S τ₂ u)
  have hx₁_cont : ContinuousOn x₁ (Set.Icc 0 τ₁) :=
    (continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow u).comp
      (continuousOn_id.add continuousOn_const) fun s hs => by
        change 0 ≤ s + τ₂
        linarith [hs.1]
  have hx₂_cont : ContinuousOn x₂ (Set.Icc 0 τ₁) :=
    (continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow (S τ₂ u)).mono fun _ hs => hs.1
  refine volterra_unique_on_Icc hCK hK_cont hK_rpow hτ₁
    ((hT0_cont (S τ₂ u)).mono fun _ hs => hs.1) hx₁_cont hx₂_cont
    (fun s hs => ?_)
    (fun s hs => volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hs.1 (S τ₂ u))
    τ₁ ⟨hτ₁, le_rfl⟩
  dsimp [x₁]
  have hsτ₂ : 0 ≤ s + τ₂ := by linarith [hs.1]
  have heq_sum := volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hsτ₂ u
  change S (s + τ₂) u = _ at heq_sum
  rw [heq_sum]
  have hint_full : IntegrableOn (fun q : ℝ => K (s + τ₂ - q) (S q u))
      (Set.Ioo 0 (s + τ₂)) volume :=
    integrableOn_volterra hCK hK_cont hK_rpow hsτ₂
      ((continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow u).mono fun _ hq => hq.1)
      ⟨hsτ₂, le_rfl⟩
  rw [setIntegral_Ioo_split hτ₂ (by linarith [hs.1] : τ₂ ≤ s + τ₂) hint_full]
  have hfirst_eq : ∫ q in Set.Ioo (0 : ℝ) τ₂, K (s + τ₂ - q) (S q u) =
      T0 s (∫ q in Set.Ioo (0 : ℝ) τ₂, K (τ₂ - q) (S q u)) := by
    have hcongr : ∫ q in Set.Ioo (0 : ℝ) τ₂, K (s + τ₂ - q) (S q u) =
        ∫ q in Set.Ioo (0 : ℝ) τ₂, T0 s (K (τ₂ - q) (S q u)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
      have hpos : 0 < τ₂ - q := by linarith [hq.2]
      have hadd : s + τ₂ - q = s + (τ₂ - q) := by ring
      rw [hadd, hK_comp s (τ₂ - q) hs.1 hpos, ContinuousLinearMap.comp_apply]
    rw [hcongr]
    have hint_τ₂ : IntegrableOn (fun q : ℝ => K (τ₂ - q) (S q u)) (Set.Ioo 0 τ₂) volume :=
      integrableOn_volterra hCK hK_cont hK_rpow hτ₂
        ((continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow u).mono fun _ hq => hq.1)
        ⟨hτ₂, le_rfl⟩
    exact (T0 s).integral_comp_comm hint_τ₂
  have hsecond_eq : ∫ q in Set.Ioo τ₂ (s + τ₂), K (s + τ₂ - q) (S q u) =
      ∫ r in Set.Ioo (0 : ℝ) s, K (s - r) (S (r + τ₂) u) := by
    rw [setIntegral_add_right_Ioo s τ₂]
    congr 1 with r
    rw [add_sub_add_right_eq_sub]
  rw [hfirst_eq, hsecond_eq, hT0_semi s τ₂ hs.1 hτ₂, ContinuousLinearMap.comp_apply]
  have heq_τ₂ := volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hτ₂ u
  change S τ₂ u = _ at heq_τ₂
  rw [heq_τ₂, map_sub]
  abel

/-! ## Compactness of `T(1) - T_0(1)` -/

private lemma setIntegral_Ioo_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → ℝ) (ha : ∀ k : ℕ, a k ≤ a (k + 1)) {f : ℝ → E} :
    ∀ m : ℕ, IntegrableOn f (Set.Ioo (a 0) (a m)) volume →
      ∫ h in Set.Ioo (a 0) (a m), f h =
        ∑ k ∈ Finset.range m, ∫ h in Set.Ioo (a k) (a (k + 1)), f h := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [Finset.range_zero, Finset.sum_empty, Set.Ioo_self, Measure.restrict_empty,
        integral_zero_measure]
  | succ m ih =>
    intro hf
    have ha0m : a 0 ≤ a m := by
      clear hf ih
      induction m with
      | zero => exact le_rfl
      | succ j ihj => exact ihj.trans (ha j)
    rw [setIntegral_Ioo_split ha0m (ha m) hf, Finset.sum_range_succ,
        ih (hf.mono_set (Set.Ioo_subset_Ioo_right (ha m)))]

private noncomputable def clampedOneSub (h : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - h)).1

private lemma clampedOneSub_mem (h : ℝ) : clampedOneSub h ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - h)).2

private lemma continuous_clampedOneSub : Continuous clampedOneSub :=
  continuous_subtype_val.comp (continuous_projIcc.comp (continuous_const.sub continuous_id))

private lemma clampedOneSub_eq {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    clampedOneSub h = 1 - h :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith [hh.2], by linarith [hh.1]⟩)

private lemma integrableOn_clampedSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E →L[ℝ] E} (hT_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))
    (α β : ℝ) (u : E) :
    IntegrableOn (fun h : ℝ => T (clampedOneSub h) u) (Set.Ioo α β) volume := by
  have hc : Continuous (fun h : ℝ => T (clampedOneSub h) u) :=
    (hT_cont u).comp_continuous continuous_clampedOneSub fun h => (clampedOneSub_mem h).1
  exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private noncomputable def sliceIntegralRaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → E →L[ℝ] E) (α β : ℝ) (u : E) : E :=
  ∫ h in Set.Ioo α β, T (clampedOneSub h) u

private lemma sliceIntegralRaw_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E →L[ℝ] E} (hT_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))
    (α β : ℝ) (u₁ u₂ : E) :
    sliceIntegralRaw T α β (u₁ + u₂) = sliceIntegralRaw T α β u₁ + sliceIntegralRaw T α β u₂ := by
  dsimp [sliceIntegralRaw]
  rw [← integral_add (integrableOn_clampedSlice hT_cont α β u₁)
      (integrableOn_clampedSlice hT_cont α β u₂)]
  congr 1 with h
  exact (T (clampedOneSub h)).map_add u₁ u₂

private lemma sliceIntegralRaw_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → E →L[ℝ] E) (α β : ℝ) (c : ℝ) (u : E) :
    sliceIntegralRaw T α β (c • u) = c • sliceIntegralRaw T α β u := by
  dsimp [sliceIntegralRaw]
  rw [← integral_smul c (fun h : ℝ => T (clampedOneSub h) u)]
  congr 1 with h
  exact (T (clampedOneSub h)).map_smul c u

private lemma sliceIntegralRaw_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E →L[ℝ] E} {M_T : ℝ}
    (hT_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u : E, ‖T τ u‖ ≤ M_T * ‖u‖)
    (α β : ℝ) (u : E) :
    ‖sliceIntegralRaw T α β u‖ ≤ (volume.real (Set.Ioo α β) * M_T) * ‖u‖ := by
  dsimp [sliceIntegralRaw]
  have hfin : volume (Set.Ioo α β) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  calc ‖∫ h in Set.Ioo α β, T (clampedOneSub h) u‖
      ≤ (M_T * ‖u‖) * volume.real (Set.Ioo α β) :=
        norm_setIntegral_le_of_norm_le_const hfin fun h _ =>
          hT_bound (clampedOneSub h) (clampedOneSub_mem h) u
    _ = (volume.real (Set.Ioo α β) * M_T) * ‖u‖ := by ring

private noncomputable def sliceIntegralLinearMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ → E →L[ℝ] E}
    (hT_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))
    (α β : ℝ) : E →ₗ[ℝ] E where
  toFun := sliceIntegralRaw T α β
  map_add' := sliceIntegralRaw_add hT_cont α β
  map_smul' := sliceIntegralRaw_smul T α β

private noncomputable def sliceIntegralOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E →L[ℝ] E} {M_T : ℝ}
    (hT_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))
    (hT_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u : E, ‖T τ u‖ ≤ M_T * ‖u‖)
    (α β : ℝ) : E →L[ℝ] E :=
  (sliceIntegralLinearMap hT_cont α β).mkContinuous
    (volume.real (Set.Ioo α β) * M_T)
    (sliceIntegralRaw_bound hT_bound α β)

private lemma sliceIntegralOp_apply_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E →L[ℝ] E} {M_T : ℝ}
    (hT_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))
    (hT_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u : E, ‖T τ u‖ ≤ M_T * ‖u‖)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (u : E) :
    sliceIntegralOp hT_cont hT_bound α β u = ∫ h in Set.Ioo α β, T (1 - h) u := by
  change sliceIntegralRaw T α β u = ∫ h in Set.Ioo α β, T (1 - h) u
  dsimp [sliceIntegralRaw]
  refine setIntegral_congr_fun measurableSet_Ioo fun h hh => ?_
  rw [clampedOneSub_eq ⟨hα.trans hh.1.le, hh.2.le.trans hβ⟩]

private lemma isCompactOperator_volterraDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T0 K T : ℝ → E →L[ℝ] E} {C_K : ℝ} (hCK : 0 < C_K)
    (hK_cpt : ∀ h : ℝ, 0 < h → IsCompactOperator (K h))
    (hK_cont : ContinuousOn K (Set.Ioi 0))
    (hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2))
    (hT_cont : ∀ u : E, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))
    (hT_eq : ∀ τ : ℝ, 0 ≤ τ → ∀ u : E,
      T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u))
    {M_T : ℝ} (hMT : 0 < M_T)
    (hT_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u : E, ‖T τ u‖ ≤ M_T * ‖u‖) :
    IsCompactOperator (T 1 - T0 1) := by
  let L : E →L[ℝ] E := T0 1 - T 1
  have hL_apply : ∀ u : E, L u = ∫ h in Set.Ioo (0 : ℝ) 1, K h (T (1 - h) u) := by
    intro u
    change T0 1 u - T 1 u = _
    rw [hT_eq 1 zero_le_one u, sub_sub_cancel]
    refine (setIntegral_sub_left_Ioo 1 (fun r : ℝ => K (1 - r) (T r u))).trans ?_
    congr 1 with h
    rw [sub_sub_cancel]
  have hL_cpt : IsCompactOperator L := by
    have hclosed : IsClosed { f : E →L[ℝ] E | IsCompactOperator f } :=
      isClosed_setOfPred_isCompactOperator
    change L ∈ { f : E →L[ℝ] E | IsCompactOperator f }
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) ((ε / (6 * C_K * M_T)) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt1 : δ < 1 := by linarith
    have hδ_sqrt : δ ^ ((1 : ℝ) / 2) ≤ ε / (6 * C_K * M_T) := by
      have h1 : δ ^ ((1 : ℝ) / 2) ≤ ((ε / (6 * C_K * M_T)) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by norm_num)
      have h2 : (((ε / (6 * C_K * M_T)) ^ (2 : ℕ)) : ℝ) ^ ((1 : ℝ) / 2) = ε / (6 * C_K * M_T) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      exact h1.trans_eq h2
    have hK_uc : UniformContinuousOn K (Set.Icc δ 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hK_cont.mono fun h hh => lt_of_lt_of_le hδ_pos hh.1)
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.uniformContinuousOn_iff.mp hK_uc (ε / (3 * M_T)) (by positivity)
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((1 - δ) / η)
    let n : ℕ := n₀ + 1
    have hn_pos : 0 < (n : ℝ) := by positivity
    have hstep_pos : 0 < (1 - δ) / (n : ℝ) := by
      have h1δ : 0 < 1 - δ := by linarith
      positivity
    have hstep_lt_η : (1 - δ) / (n : ℝ) < η := by
      have hlt_n : (1 - δ) / η < (n : ℝ) := by
        have hn_gt : (n₀ : ℝ) < (n : ℝ) := by
          dsimp [n]
          push_cast
          linarith
        exact hn₀.trans hn_gt
      have hmul : 1 - δ < (n : ℝ) * η := (div_lt_iff₀ hη_pos).mp hlt_n
      exact (div_lt_iff₀ hn_pos).mpr (by linarith)
    let a : ℕ → ℝ := fun k => δ + (k : ℝ) * ((1 - δ) / (n : ℝ))
    have ha0 : a 0 = δ := by
      dsimp [a]
      ring
    have han : a n = 1 := by
      dsimp [a]
      field_simp [hn_pos.ne']
      ring
    have ha_diff : ∀ k : ℕ, a (k + 1) - a k = (1 - δ) / (n : ℝ) := by
      intro k
      dsimp [a]
      push_cast
      ring
    have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k => by
      linarith [ha_diff k, hstep_pos]
    have ha_ge_δ : ∀ k : ℕ, δ ≤ a k := fun k => by
      dsimp [a]
      have hk_nn : 0 ≤ (k : ℝ) * ((1 - δ) / (n : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg k) hstep_pos.le
      linarith
    have ha_le_1 : ∀ k ∈ Finset.range n, a (k + 1) ≤ 1 := by
      intro k hk
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      calc a (k + 1)
          = δ + ((k + 1 : ℕ) : ℝ) * ((1 - δ) / (n : ℝ)) := rfl
        _ ≤ δ + (n : ℝ) * ((1 - δ) / (n : ℝ)) :=
            add_le_add_right (mul_le_mul_of_nonneg_right hk1 hstep_pos.le) δ
        _ = a n := rfl
        _ = 1 := han
    let A : E →L[ℝ] E := ∑ k ∈ Finset.range n,
      (K (a (k + 1))).comp (sliceIntegralOp hT_cont hT_bound (a k) (a (k + 1)))
    have hA_cpt : IsCompactOperator A := by
      change A ∈ compactOperator (RingHom.id ℝ) E E
      refine (compactOperator (RingHom.id ℝ) E E).sum_mem fun k _ => ?_
      have hak1_pos : 0 < a (k + 1) := lt_of_lt_of_le hδ_pos (ha_ge_δ (k + 1))
      exact (hK_cpt (a (k + 1)) hak1_pos).comp_clm _
    refine ⟨A, hA_cpt, ?_⟩
    rw [dist_eq_norm]
    have hop_le : ‖L - A‖ ≤ 2 * ε / 3 := by
      refine ContinuousLinearMap.opNorm_le_bound (L - A) (by positivity) fun u => ?_
      have hint_01 : IntegrableOn (fun h : ℝ => K h (T (1 - h) u)) (Set.Ioo 0 1) volume :=
        integrableOn_volterra_shifted hCK hK_cont hK_rpow zero_le_one
          ((hT_cont u).mono fun _ hs => hs.1) ⟨zero_le_one, le_rfl⟩
      have hL_split : L u = (∫ h in Set.Ioo (0 : ℝ) δ, K h (T (1 - h) u)) +
          ∑ k ∈ Finset.range n, ∫ h in Set.Ioo (a k) (a (k + 1)), K h (T (1 - h) u) := by
        rw [hL_apply u, setIntegral_Ioo_split hδ_pos.le hδ_lt1.le hint_01]
        congr 1
        have hint_δ1 : IntegrableOn (fun h : ℝ => K h (T (1 - h) u)) (Set.Ioo (a 0) (a n)) volume := by
          rw [ha0, han]
          exact hint_01.mono_set (Set.Ioo_subset_Ioo_left hδ_pos.le)
        have hpart := setIntegral_Ioo_partition a ha_mono n hint_δ1
        rwa [ha0, han] at hpart
      have hA_sum : A u =
          ∑ k ∈ Finset.range n, ∫ h in Set.Ioo (a k) (a (k + 1)), K (a (k + 1)) (T (1 - h) u) := by
        dsimp [A]
        rw [sum_apply]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ContinuousLinearMap.comp_apply,
            sliceIntegralOp_apply_sub hT_cont hT_bound (hδ_pos.le.trans (ha_ge_δ k))
              (ha_le_1 k hk) u]
        have hint_slice : IntegrableOn (fun h : ℝ => T (1 - h) u)
            (Set.Ioo (a k) (a (k + 1))) volume := by
          refine (integrableOn_clampedSlice hT_cont (a k) (a (k + 1)) u).congr_fun
            (fun h hh => ?_) measurableSet_Ioo
          dsimp only
          rw [clampedOneSub_eq ⟨(hδ_pos.le.trans (ha_ge_δ k)).trans hh.1.le,
              hh.2.le.trans (ha_le_1 k hk)⟩]
        exact ((K (a (k + 1))).integral_comp_comm hint_slice).symm
      have hLA_eq : (L - A) u = (∫ h in Set.Ioo (0 : ℝ) δ, K h (T (1 - h) u)) +
          ∑ k ∈ Finset.range n,
            ∫ h in Set.Ioo (a k) (a (k + 1)), (K h - K (a (k + 1))) (T (1 - h) u) := by
        change L u - A u = _
        rw [hL_split, hA_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hint_k1 : IntegrableOn (fun h : ℝ => K h (T (1 - h) u))
            (Set.Ioo (a k) (a (k + 1))) volume :=
          hint_01.mono_set (Set.Ioo_subset_Ioo (hδ_pos.le.trans (ha_ge_δ k)) (ha_le_1 k hk))
        have hint_k2 : IntegrableOn (fun h : ℝ => K (a (k + 1)) (T (1 - h) u))
            (Set.Ioo (a k) (a (k + 1))) volume := by
          have hint_slice : IntegrableOn (fun h : ℝ => T (1 - h) u)
              (Set.Ioo (a k) (a (k + 1))) volume := by
            refine (integrableOn_clampedSlice hT_cont (a k) (a (k + 1)) u).congr_fun
              (fun h hh => ?_) measurableSet_Ioo
            dsimp only
            rw [clampedOneSub_eq ⟨(hδ_pos.le.trans (ha_ge_δ k)).trans hh.1.le,
                hh.2.le.trans (ha_le_1 k hk)⟩]
          exact (K (a (k + 1))).integrable_comp hint_slice
        rw [← integral_sub hint_k1 hint_k2]
        rfl
      rw [hLA_eq]
      have htail : ‖∫ h in Set.Ioo (0 : ℝ) δ, K h (T (1 - h) u)‖ ≤ (ε / 3) * ‖u‖ := by
        have hdom_tail : IntegrableOn
            (fun h : ℝ => (C_K * (M_T * ‖u‖)) * h ^ (-(1 : ℝ) / 2))
            (Set.Ioo 0 δ) volume :=
          (integrableOn_inv_sqrt_Ioo hδ_pos.le).const_mul (C_K * (M_T * ‖u‖))
        have hle_tail : ‖∫ h in Set.Ioo (0 : ℝ) δ, K h (T (1 - h) u)‖ ≤
            ∫ h in Set.Ioo (0 : ℝ) δ, (C_K * (M_T * ‖u‖)) * h ^ (-(1 : ℝ) / 2) := by
          refine norm_integral_le_of_norm_le hdom_tail ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioo fun h hh => ?_
          have h1h : 1 - h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
          calc ‖K h (T (1 - h) u)‖
              ≤ ‖K h‖ * ‖T (1 - h) u‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (C_K * h ^ (-(1 : ℝ) / 2)) * (M_T * ‖u‖) :=
                mul_le_mul (hK_rpow h hh.1) (hT_bound (1 - h) h1h u) (norm_nonneg _)
                  (mul_nonneg hCK.le (Real.rpow_nonneg hh.1.le _))
            _ = (C_K * (M_T * ‖u‖)) * h ^ (-(1 : ℝ) / 2) := by ring
        calc ‖∫ h in Set.Ioo (0 : ℝ) δ, K h (T (1 - h) u)‖
            ≤ ∫ h in Set.Ioo (0 : ℝ) δ, (C_K * (M_T * ‖u‖)) * h ^ (-(1 : ℝ) / 2) := hle_tail
          _ = (C_K * (M_T * ‖u‖)) * ∫ h in Set.Ioo (0 : ℝ) δ, h ^ (-(1 : ℝ) / 2) :=
              integral_const_mul _ _
          _ = (2 * C_K * M_T * δ ^ ((1 : ℝ) / 2)) * ‖u‖ := by
              rw [setIntegral_inv_sqrt_Ioo hδ_pos.le]
              ring
          _ ≤ (2 * C_K * M_T * (ε / (6 * C_K * M_T))) * ‖u‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
              exact mul_le_mul_of_nonneg_left hδ_sqrt (by positivity)
          _ = (ε / 3) * ‖u‖ := by
              field_simp [hCK.ne', hMT.ne']
              ring
      have hbody : ‖∑ k ∈ Finset.range n,
          ∫ h in Set.Ioo (a k) (a (k + 1)), (K h - K (a (k + 1))) (T (1 - h) u)‖ ≤
            (ε / 3) * ‖u‖ := by
        have hpiece : ∀ k ∈ Finset.range n,
            ‖∫ h in Set.Ioo (a k) (a (k + 1)), (K h - K (a (k + 1))) (T (1 - h) u)‖ ≤
              ((ε / 3) * ‖u‖) * ((1 - δ) / (n : ℝ)) := by
          intro k hk
          have hfin : volume (Set.Ioo (a k) (a (k + 1))) < ⊤ := by
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_lt_top
          have hvol : volume.real (Set.Ioo (a k) (a (k + 1))) = (1 - δ) / (n : ℝ) := by
            rw [Real.volume_real_Ioo_of_le (ha_mono k), ha_diff k]
          rw [← hvol]
          refine norm_setIntegral_le_of_norm_le_const hfin fun h hh => ?_
          have hh_mem : h ∈ Set.Icc δ 1 :=
            ⟨(ha_ge_δ k).trans hh.1.le, hh.2.le.trans (ha_le_1 k hk)⟩
          have hak1_mem : a (k + 1) ∈ Set.Icc δ 1 :=
            ⟨ha_ge_δ (k + 1), ha_le_1 k hk⟩
          have hdist : dist h (a (k + 1)) < η := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hh.2), neg_sub]
            have hlt_step : a (k + 1) - h < a (k + 1) - a k := by linarith [hh.1]
            rw [ha_diff k] at hlt_step
            exact hlt_step.trans hstep_lt_η
          have hK_diff : ‖K h - K (a (k + 1))‖ ≤ ε / (3 * M_T) := by
            rw [← dist_eq_norm]
            exact (hη h hh_mem (a (k + 1)) hak1_mem hdist).le
          have h1h : 1 - h ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by linarith [hh_mem.2], by linarith [hδ_pos, hh_mem.1]⟩
          calc ‖(K h - K (a (k + 1))) (T (1 - h) u)‖
              ≤ ‖K h - K (a (k + 1))‖ * ‖T (1 - h) u‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (ε / (3 * M_T)) * (M_T * ‖u‖) :=
                mul_le_mul hK_diff (hT_bound (1 - h) h1h u) (norm_nonneg _) (by positivity)
            _ = (ε / 3) * ‖u‖ := by
                field_simp [hMT.ne']
        calc ‖∑ k ∈ Finset.range n,
                ∫ h in Set.Ioo (a k) (a (k + 1)), (K h - K (a (k + 1))) (T (1 - h) u)‖
            ≤ ∑ k ∈ Finset.range n,
                ‖∫ h in Set.Ioo (a k) (a (k + 1)), (K h - K (a (k + 1))) (T (1 - h) u)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range n, ((ε / 3) * ‖u‖) * ((1 - δ) / (n : ℝ)) :=
              Finset.sum_le_sum hpiece
          _ = (n : ℝ) * (((ε / 3) * ‖u‖) * ((1 - δ) / (n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = (1 - δ) * ((ε / 3) * ‖u‖) := by
              field_simp [hn_pos.ne']
          _ ≤ 1 * ((ε / 3) * ‖u‖) :=
              mul_le_mul_of_nonneg_right (by linarith [hδ_pos]) (by positivity)
          _ = (ε / 3) * ‖u‖ := one_mul _
      calc ‖(∫ h in Set.Ioo (0 : ℝ) δ, K h (T (1 - h) u)) +
              ∑ k ∈ Finset.range n,
                ∫ h in Set.Ioo (a k) (a (k + 1)), (K h - K (a (k + 1))) (T (1 - h) u)‖
          ≤ ‖∫ h in Set.Ioo (0 : ℝ) δ, K h (T (1 - h) u)‖ +
              ‖∑ k ∈ Finset.range n,
                ∫ h in Set.Ioo (a k) (a (k + 1)), (K h - K (a (k + 1))) (T (1 - h) u)‖ :=
            norm_add_le _ _
        _ ≤ (ε / 3) * ‖u‖ + (ε / 3) * ‖u‖ := add_le_add htail hbody
        _ = (2 * ε / 3) * ‖u‖ := by ring
    linarith
  have hneg : -L ∈ compactOperator (RingHom.id ℝ) E E :=
    (compactOperator (RingHom.id ℝ) E E).neg_mem hL_cpt
  have hneg_eq : -L = T 1 - T0 1 := neg_sub (T0 1) (T 1)
  rw [hneg_eq] at hneg
  exact hneg

/-- Volterra equation on `H`: its solution is a strongly continuous semigroup `T(τ)` with `T(1) - T_0(1)` compact. -/
theorem volterra_compact_semigroup_proved : ∀ (T0 K : ℝ → EnergySpace →L[ℝ] EnergySpace) (C_K : ℝ), 0 < C_K → T0 0 = ContinuousLinearMap.id ℝ EnergySpace →
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T0 (τ₁ + τ₂) = (T0 τ₁).comp (T0 τ₂)) → (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T0 τ u) (Set.Ici 0)) →
      (∀ τ : ℝ, 0 ≤ τ → ‖T0 τ‖ ≤ Real.exp (-τ / 4)) → (∀ h : ℝ, 0 < h → IsCompactOperator (K h)) → ContinuousOn K (Set.Ioi 0) →
      (∀ s t : ℝ, 0 ≤ s → 0 < t → K (s + t) = (T0 s).comp (K t)) →
      (∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2)) → ∃ T : ℝ → EnergySpace →L[ℝ] EnergySpace,
        T 0 = ContinuousLinearMap.id ℝ EnergySpace ∧ (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂)) ∧
        (∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0)) ∧ (∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
          T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u)) ∧
        IsCompactOperator (T 1 - T0 1) := by
  intro T0 K C_K hCK hT0_zero hT0_semi hT0_cont hT0_norm hK_cpt hK_cont hK_comp hK_norm
  have : CompleteSpace EnergySpace := completeSpace_energySpace
  have hK_rpow : ∀ h : ℝ, 0 < h → ‖K h‖ ≤ C_K * h ^ (-(1 : ℝ) / 2) :=
    fun h hh => kernel_norm_le_rpow hCK hK_norm hh
  let T : ℝ → EnergySpace →L[ℝ] EnergySpace :=
    volterraOp hCK hT0_cont hT0_norm hK_cont hK_rpow
  have hT_zero : T 0 = ContinuousLinearMap.id ℝ EnergySpace :=
    ContinuousLinearMap.ext fun u => volterraRaw_zero hCK hT0_zero hT0_cont hK_cont hK_rpow u
  have hT_semi : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → T (τ₁ + τ₂) = (T τ₁).comp (T τ₂) :=
    fun τ₁ τ₂ hτ₁ hτ₂ =>
      volterraOp_semigroup hCK hT0_semi hT0_cont hT0_norm hK_cont hK_comp hK_rpow hτ₁ hτ₂
  have hT_cont : ∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0) :=
    fun u => continuousOn_volterraRaw hCK hT0_cont hK_cont hK_rpow u
  have hT_eq : ∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
      T τ u = T0 τ u - ∫ r in Set.Ioo (0 : ℝ) τ, K (τ - r) (T r u) :=
    fun τ hτ u => volterraRaw_eq hCK hT0_cont hK_cont hK_rpow hτ u
  have hT_cpt : IsCompactOperator (T 1 - T0 1) := by
    let M_T : ℝ := 2 * Real.exp (32 * C_K ^ 2)
    have hMT : 0 < M_T := by positivity
    have hT_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u : EnergySpace, ‖T τ u‖ ≤ M_T * ‖u‖ := by
      intro τ hτ u
      have h1 := volterraRaw_norm_le hCK hT0_cont hT0_norm hK_cont hK_rpow hτ.1 u
      have hexp : Real.exp ((32 * C_K ^ 2) * τ) ≤ Real.exp (32 * C_K ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hτ.2])
      calc ‖T τ u‖
          ≤ 2 * Real.exp ((32 * C_K ^ 2) * τ) * ‖u‖ := h1
        _ ≤ 2 * Real.exp (32 * C_K ^ 2) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp zero_le_two) (norm_nonneg u)
    exact isCompactOperator_volterraDiff hCK hK_cpt hK_cont hK_rpow hT_cont hT_eq hMT hT_bound
  exact ⟨T, hT_zero, hT_semi, hT_cont, hT_eq, hT_cpt⟩

end NavierStokesPrevalence
