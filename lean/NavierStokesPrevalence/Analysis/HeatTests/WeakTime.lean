-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatTests

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # A continuous function with a continuous weak derivative is differentiable -/

/-- A smooth function supported in `(a, b)` with mean zero is the derivative of such a function. -/
lemma exists_primitive {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a' b' : ℝ} (ha : a < a')
    (hab : a' ≤ b') (hb : b' < b) (hsupp : ∀ t, t ∉ Set.Icc a' b' → f t = 0) (hint : ∫ t, f t = 0) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Set.Ioo a b ∧ deriv ρ = f := by
  let ρ : ℝ → ℝ := fun s => ∫ t in a..s, f t
  have hd : ∀ s, HasDerivAt ρ (f s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have hderiv : deriv ρ = f := funext fun s => (hd s).deriv
  have hzero : ∀ s, s ∉ Set.Icc a' b' → ρ s = 0 := by
    intro s hs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · change ∫ t in a..s, f t = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t htt
        have h1 : t ≤ max a s := by
          rw [Set.uIcc, Set.mem_Icc] at htt
          exact htt.2
        exact hsupp t fun h => by linarith [h.1, max_lt ha hs]
    · change ∫ t in a..s, f t = 0
      rw [intervalIntegral.integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero, hint]
      intro t htt
      refine hsupp t fun h => htt ⟨by linarith [h.1], by linarith [h.2]⟩
  have hts : tsupport ρ ⊆ Set.Icc a' b' :=
    closure_minimal (fun s hs => by_contra fun h => hs (hzero s h)) isClosed_Icc
  refine ⟨ρ, ?_, HasCompactSupport.intro isCompact_Icc hzero, fun s hs => ?_, hderiv⟩
  · rw [contDiff_infty_iff_deriv, hderiv]
    exact ⟨fun s => (hd s).differentiableAt, hf⟩
  · have := hts hs
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma exists_Icc_of_compact {a b : ℝ} {T : Set ℝ} (hT : IsCompact T) (hne : T.Nonempty) (hsub : T ⊆ Set.Ioo a b) :
    ∃ a' b' : ℝ, a < a' ∧ a' ≤ b' ∧ b' < b ∧ T ⊆ Set.Icc a' b' := by
  refine ⟨sInf T, sSup T, (hsub (hT.sInf_mem hne)).1, ?_, (hsub (hT.sSup_mem hne)).2, fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ := hne
    exact (csInf_le hT.bddBelow ht).trans (le_csSup hT.bddAbove ht)
  · exact ⟨csInf_le hT.bddBelow ht, le_csSup hT.bddAbove ht⟩

/-- A continuous function on `ℝ` that is orthogonal to all derivatives of tests in `(a, b)` is constant there. -/
lemma const_of_orthogonal_deriv {a b : ℝ} (hab : a < b) {H : ℝ → ℝ} (hH : Continuous H)
    (h : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ Set.Ioo a b →
      ∫ s, deriv ρ s * H s = 0) :
    ∃ c : ℝ, ∀ s ∈ Set.Ioo a b, H s = c := by
  let bump : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  let θ : ℝ → ℝ := bump.normed volume
  have hθs : ContDiff ℝ ∞ θ := bump.contDiff_normed
  have hθc : HasCompactSupport θ := bump.hasCompactSupport_normed
  have hθt : tsupport θ ⊆ Set.Ioo a b := by
    rw [show tsupport θ = Metric.closedBall ((a + b) / 2) ((b - a) / 4) from bump.tsupport_normed_eq,
      Real.closedBall_eq_Icc]
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hθ1 : ∫ s, θ s = 1 := bump.integral_normed
  have hθne : (tsupport θ).Nonempty := by
    rw [show tsupport θ = Metric.closedBall ((a + b) / 2) ((b - a) / 4) from bump.tsupport_normed_eq]
    exact Metric.nonempty_closedBall.2 (by linarith)
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ s, θ s * H s := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Ioo a b → H s - c = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hH.sub continuous_const).locallyIntegrable.locallyIntegrableOn _) fun ψ hψs hψc hψt => ?_
    obtain ⟨a', b', h1, h2, h3, h4⟩ := exists_Icc_of_compact (hψc.isCompact.union hθc.isCompact)
      (hθne.mono Set.subset_union_right) (Set.union_subset hψt hθt)
    have hψi : Integrable ψ := hψs.continuous.integrable_of_hasCompactSupport hψc
    have hθi : Integrable θ := hθs.continuous.integrable_of_hasCompactSupport hθc
    have hψH : Integrable fun s => ψ s * H s :=
      (hψs.continuous.mul hH).integrable_of_hasCompactSupport hψc.mul_right
    have hθH : Integrable fun s => θ s * H s :=
      (hθs.continuous.mul hH).integrable_of_hasCompactSupport hθc.mul_right
    obtain ⟨ρ, hρs, hρc, hρt, hρd⟩ := exists_primitive (f := fun s => ψ s - (∫ t, ψ t) * θ s)
      (hψs.sub (contDiff_const.mul hθs)) h1 h2 h3
      (fun t ht => by
        have h5 : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (h4 (Or.inl h))
        have h6 : θ t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (h4 (Or.inr h))
        simp only [h5, h6, mul_zero, sub_zero])
      (by rw [integral_sub hψi (hθi.const_mul _), integral_const_mul, hθ1, mul_one, sub_self])
    have h7 := h ρ hρs hρc hρt
    rw [hρd] at h7
    have h8 : ∫ s, (ψ s - (∫ t, ψ t) * θ s) * H s = (∫ s, ψ s * H s) - (∫ t, ψ t) * c := by
      rw [hc, ← integral_const_mul, ← integral_sub hψH (hθH.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun s => by ring)
    have h9 : ∫ s, ψ s • (H s - c) = (∫ s, ψ s * H s) - (∫ t, ψ t) * c := by
      rw [← integral_mul_const, ← integral_sub hψH (hψi.mul_const _)]
      exact integral_congr_ae (Eventually.of_forall fun s => by simp only [smul_eq_mul]; ring)
    rw [h9, ← h8, h7]
  have hEq : Set.EqOn H (fun _ => c) (Set.Ioo a b) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo hH.continuousOn continuousOn_const
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with s hs hsI
    linarith [hs hsI]
  exact fun s hs => hEq hs

/-- If `F` and `Q` are continuous on `[a, b]` and `F' = Q` weakly in `(a, b)`, then `F' = Q` classically. -/
lemma hasDerivAt_of_weak {a b : ℝ} (hab : a < b) {F Q : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b))
    (hQ : ContinuousOn Q (Set.Icc a b))
    (h : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ Set.Ioo a b →
      ∫ s in Set.Ioo a b, (deriv ρ s * F s + ρ s * Q s) = 0) :
    ∀ s ∈ Set.Ioo a b, HasDerivAt F (Q s) s := by
  let F' : ℝ → ℝ := Set.IccExtend hab.le ((Set.Icc a b).domRestrict F)
  let Q' : ℝ → ℝ := Set.IccExtend hab.le ((Set.Icc a b).domRestrict Q)
  have hF' : Continuous F' := (continuousOn_iff_continuous_domRestrict.1 hF).Icc_extend'
  have hQ' : Continuous Q' := (continuousOn_iff_continuous_domRestrict.1 hQ).Icc_extend'
  have hFe : ∀ s ∈ Set.Icc a b, F' s = F s := fun s hs => Set.IccExtend_of_mem hab.le _ hs
  have hQe : ∀ s ∈ Set.Icc a b, Q' s = Q s := fun s hs => Set.IccExtend_of_mem hab.le _ hs
  let P : ℝ → ℝ := fun s => ∫ t in a..s, Q' t
  have hP : ∀ s, HasDerivAt P (Q' s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hQ'.intervalIntegrable _ _)
      (hQ'.stronglyMeasurableAtFilter _ _) hQ'.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun s => (hP s).continuousAt
  obtain ⟨c, hc⟩ := const_of_orthogonal_deriv hab (H := fun s => F' s - P s) (hF'.sub hPc)
    fun ρ hρs hρc hρt => by
      have hρ' : Continuous (deriv ρ) := hρs.continuous_deriv (by simp)
      have hρ'c : HasCompactSupport (deriv ρ) := hρc.deriv
      have h1 : ∫ s, (deriv ρ s * F' s + ρ s * Q' s) = 0 := by
        rw [← h ρ hρs hρc hρt, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo a b)]
        · refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          simp only [hFe s (Set.Ioo_subset_Icc_self hs), hQe s (Set.Ioo_subset_Icc_self hs)]
        · intro s hs
          have h2 : ρ s = 0 := image_eq_zero_of_notMem_tsupport fun h => hs (hρt h)
          have h3 : deriv ρ s = 0 := by
            by_contra h3
            exact hs (hρt (support_deriv_subset h3))
          rw [h2, h3]
          simp
      have hi1 : Integrable fun s => deriv ρ s * F' s :=
        (hρ'.mul hF').integrable_of_hasCompactSupport hρ'c.mul_right
      have hi2 : Integrable fun s => deriv ρ s * P s :=
        (hρ'.mul hPc).integrable_of_hasCompactSupport hρ'c.mul_right
      have hi3 : Integrable fun s => ρ s * Q' s :=
        (hρs.continuous.mul hQ').integrable_of_hasCompactSupport hρc.mul_right
      have hi4 : Integrable fun s => ρ s * P s :=
        (hρs.continuous.mul hPc).integrable_of_hasCompactSupport hρc.mul_right
      have h4 : ∫ s, (deriv ρ s * P s + ρ s * Q' s) = 0 :=
        integral_eq_zero_of_hasDerivAt_of_integrable
          (fun s => ((hρs.differentiable (by simp) s).hasDerivAt.mul (hP s))) (hi2.add hi3) hi4
      have h5 : ∫ s, deriv ρ s * (F' s - P s) =
          ∫ s, ((deriv ρ s * F' s + ρ s * Q' s) - (deriv ρ s * P s + ρ s * Q' s)) :=
        integral_congr_ae (Eventually.of_forall fun s => by ring)
      have hi5 : Integrable fun s => deriv ρ s * F' s + ρ s * Q' s := hi1.add hi3
      have hi6 : Integrable fun s => deriv ρ s * P s + ρ s * Q' s := hi2.add hi3
      rw [h5, integral_sub hi5 hi6, h1, h4, sub_zero]
  intro s hs
  have h1 : F =ᶠ[𝓝 s] fun t => c + P t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have := hc t ht
    simp only [hFe t (Set.Ioo_subset_Icc_self ht)] at this
    linarith
  rw [← hQe s (Set.Ioo_subset_Icc_self hs)]
  exact ((hP s).const_add c).congr_of_eventuallyEq h1

end NavierStokesPrevalence.HeatTests
