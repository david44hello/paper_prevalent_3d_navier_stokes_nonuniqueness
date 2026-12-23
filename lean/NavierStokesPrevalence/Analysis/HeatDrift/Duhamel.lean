-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.HeatDrift.Operators
public import NavierStokesPrevalence.Analysis.HeatDrift.Slices
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatDrift

open scoped BigOperators ContDiff ENNReal ComplexConjugate
open MeasureTheory Filter Topology

/-! # The heat flow tested with functions of space and time -/

/-! ## The heat flow for nonnegative times, extended by the identity -/

/-- The operator `e^{t⁺ Δ}`. -/
noncomputable def heatP (t : ℝ) : L2Scalar →L[ℝ] L2Scalar := mult (heatSym (max t 0))

theorem heatP_of_nonneg {t : ℝ} (ht : 0 ≤ t) : heatP t = mult (heatSym t) := by rw [heatP, max_eq_left ht]

theorem norm_heatP_le (t : ℝ) : ‖heatP t‖ ≤ 1 := norm_mult_le (isSymbol_heatSym (le_max_right _ _))

theorem tendsto_heatP {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {t : ι → ℝ} {t₀ : ℝ} {v : ι → L2Scalar}
    {v₀ : L2Scalar} (h : Tendsto t l (𝓝 t₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun j => heatP (t j) (v j)) l (𝓝 (heatP t₀ v₀)) := by
  refine tendsto_clm_apply_of_bdd (M := 1) (Eventually.of_forall fun j => norm_heatP_le _) ?_ hv
  exact tendsto_mult_heatSym (Eventually.of_forall fun j => le_max_right _ _) (le_max_right _ _)
    (h.max tendsto_const_nhds) v₀

theorem continuous_heatP {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {t : X → ℝ} {v : X → L2Scalar}
    (ht : Continuous t) (hv : Continuous v) : Continuous fun x => heatP (t x) (v x) :=
  continuous_iff_continuousAt.2 fun x => tendsto_heatP (ht.tendsto x) (hv.tendsto x)

theorem continuous_dil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {c : X → ℝ} {v : X → Lp E 2 (volume : Measure Space3)} (hc : Continuous c)
    (hpos : ∀ x, 0 < c x) (hv : Continuous v) : Continuous fun x => dil (c x) (v x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx := hpos x
  refine tendsto_clm_apply_of_bdd (M := Real.sqrt (c x / 2)⁻¹) ?_ (tendsto_dil hx (hc.tendsto x) (v x)) (hv.tendsto x)
  filter_upwards [(hc.tendsto x).eventually_const_lt (show c x / 2 < c x by linarith)] with y hy
  refine (norm_dil_le _).trans (Real.sqrt_le_sqrt ?_)
  rw [abs_of_pos (hpos y)]
  exact inv_anti₀ (by positivity) hy.le

/-! ## The derivative of `e^{(s-ρ)Δ} θ(s)` -/

theorem hasDerivWithinAt_heat_test {θ : ℝ × Space3 → ℝ} (h : IsTest θ) {ρ s : ℝ} (hs : ρ ≤ s) :
    HasDerivWithinAt (fun r => heatP (r - ρ) (sl θ r)) (heatP (s - ρ) (sl (heatOp θ) s)) (Set.Ioi s) s := by
  have h2 : ∀ k, IsTest (dirD (dirX k) (dirD (dirX k) θ)) := fun k => (h.dirD _).dirD _
  set lap : ℝ × Space3 → ℝ := fun p => (dirD (dirX 0) (dirD (dirX 0) θ) p + dirD (dirX 1) (dirD (dirX 1) θ) p)
      + dirD (dirX 2) (dirD (dirX 2) θ) p with hlap
  have hsum : sl (heatOp θ) s = sl (dirD dirT θ) s + sl lap s :=
    sl_add (h.dirD dirT) (((h2 0).add (h2 1)).add (h2 2)) s
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), hsum, map_add]
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun r => heatP (r - ρ) (slope (sl θ) s r)) (𝓝[>] s) (𝓝 (heatP (s - ρ) (sl (dirD dirT θ) s))) := by
    refine tendsto_heatP (hid.sub_const ρ) ?_
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (hasDerivAt_sl h s).hasDerivWithinAt
  have t2 : Tendsto (fun r => heatP (s - ρ) ((r - s)⁻¹ • (mult (heatSym (r - s)) (sl θ s) - sl θ s))) (𝓝[>] s)
      (𝓝 (heatP (s - ρ) (sl lap s))) := by
    refine ((heatP (s - ρ)).continuous.tendsto _).comp ?_
    have hsub : Tendsto (fun r : ℝ => r - s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hid.sub_const s, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact Set.mem_Ioi.2 (sub_pos.2 hr)
    exact (tendsto_heat_slope (hatL2_sl_lap h s)).comp hsub
  refine (t1.add t2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : s < r := hr
  rw [slope_def_module, slope_def_module, heatP_of_nonneg (show 0 ≤ r - ρ by linarith),
    heatP_of_nonneg (show 0 ≤ s - ρ by linarith)]
  simp only [map_smul, map_sub]
  rw [← mult_heatSym_add (show 0 ≤ s - ρ by linarith) (show 0 ≤ r - s by linarith),
    show s - ρ + (r - s) = r - ρ by ring]
  module

/-- `∫_ρ^S ⟨f, e^{(s-ρ)Δ} (∂_s + Δ) θ(s)⟩ ds = -⟨f, θ(ρ)⟩` if `θ(S) = 0`. -/
theorem integral_heat_test {θ : ℝ × Space3 → ℝ} (h : IsTest θ) {ρ S : ℝ} (hρ : ρ ≤ S) (h0 : ∀ x, θ (S, x) = 0)
    (f : L2Scalar) :
    ∫ s in Set.Ioo ρ S, inner ℝ f (heatP (s - ρ) (sl (heatOp θ) s)) = -inner ℝ f (sl θ ρ) := by
  have hc1 : Continuous fun s => inner ℝ f (heatP (s - ρ) (sl θ s)) :=
    continuous_const.inner (continuous_heatP (continuous_id.sub continuous_const) (continuous_sl h))
  have hc2 : Continuous fun s => inner ℝ f (heatP (s - ρ) (sl (heatOp θ) s)) :=
    continuous_const.inner (continuous_heatP (continuous_id.sub continuous_const) (continuous_sl h.heatOp))
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hρ hc1.continuousOn (fun s hs =>
    (innerSL ℝ f).hasFDerivAt.comp_hasDerivWithinAt s (hasDerivWithinAt_heat_test h hs.1.le))
    (hc2.intervalIntegrable ρ S)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ]
  refine key.trans ?_
  rw [sl_eq_zero h h0, map_zero, inner_zero_right, sub_self, heatP_of_nonneg le_rfl, heatSym_zero, mult_one]
  simp

/-! ## The adjoint of the drift -/

theorem isSymbol_conj {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) : IsSymbol (fun ξ => conj (m ξ)) B where
  measurable := Complex.continuous_conj.measurable.comp hm.measurable
  bound ξ := by rw [RCLike.norm_conj]; exact hm.bound ξ
  herm ξ := by rw [hm.herm]

/-- The Leray projection fixes solenoidal fields. -/
theorem sum_mult_leraySym {Ψ : L2Field} (hΨ : IsWeaklyDivFree Ψ) (j : Fin 3) :
    ∑ i, mult (leraySym i j) (compL2 i Ψ) = compL2 j Ψ := by
  refine hatL2_injective ?_
  rw [Fin.sum_univ_three, hatL2_add, hatL2_add]
  refine Lp.ext ?_
  filter_upwards [(isWeaklyDivFree_iff Ψ).1 hΨ, hatL2_mult (isSymbol_leraySym 0 j) (compL2 0 Ψ),
    hatL2_mult (isSymbol_leraySym 1 j) (compL2 1 Ψ), hatL2_mult (isSymbol_leraySym 2 j) (compL2 2 Ψ),
    Lp.coeFn_add (hatL2 (mult (leraySym 0 j) (compL2 0 Ψ)) + hatL2 (mult (leraySym 1 j) (compL2 1 Ψ)))
      (hatL2 (mult (leraySym 2 j) (compL2 2 Ψ))),
    Lp.coeFn_add (hatL2 (mult (leraySym 0 j) (compL2 0 Ψ))) (hatL2 (mult (leraySym 1 j) (compL2 1 Ψ)))]
    with ξ h h0 h1 h2 h3 h4
  rw [h3, Pi.add_apply, h4, Pi.add_apply, h0, h1, h2]
  rw [Fin.sum_univ_three] at h
  have key : ∀ i, leraySym i j ξ = (if i = j then 1 else 0) - (ξ i : ℂ) * ((ξ j : ℂ) / (‖ξ‖ : ℂ) ^ 2) := fun i => by
    unfold leraySym; split_ifs <;> push_cast <;> ring
  generalize (ξ j : ℂ) / (‖ξ‖ : ℂ) ^ 2 = c at key
  rw [key, key, key]
  fin_cases j <;> simp <;> linear_combination (-c) * h

theorem conj_leraySym (i j : Fin 3) : (fun ξ => conj (leraySym i j ξ)) = leraySym i j := by
  funext ξ; unfold leraySym; exact Complex.conj_ofReal _

theorem conj_heatSym (t : ℝ) : (fun ξ => conj (heatSym t ξ)) = heatSym t := by
  funext ξ; unfold heatSym; exact Complex.conj_ofReal _

theorem inner_mult_heatSym {t : ℝ} (ht : 0 ≤ t) (f g : L2Scalar) :
    inner ℝ (mult (heatSym t) f) g = inner ℝ f (mult (heatSym t) g) := by
  rw [inner_mult (isSymbol_heatSym ht), conj_heatSym]

/-- The adjoint of `g ↦ e^{tΔ} ℙ ∂_k (g e_j)` on a solenoidal field is `-e^{tΔ} ∂_k Ψ_j`. -/
theorem inner_driftJK {t : ℝ} (ht : 0 < t) (j k : Fin 3) (g : L2Scalar) {Ψ : L2Field} (hΨ : IsWeaklyDivFree Ψ)
    {D : L2Scalar} (hD : hatL2 D =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 (compL2 j Ψ) ξ) :
    inner ℝ (driftJK t j k g) Ψ = -inner ℝ g (mult (heatSym t) D) := by
  have hs := isSymbol_heat_deriv ht k
  have e1 : ∀ i, compL2 i (driftJK t j k g) =
      mult (leraySym i j) (mult (fun ξ => heatSym t ξ * derivSym k ξ) g) := fun i => by
    rw [compL2_driftJK]
    have : driftSym t i j k = fun ξ => leraySym i j ξ * (heatSym t ξ * derivSym k ξ) := by
      funext ξ; unfold driftSym; ring
    rw [this, mult_mul (isSymbol_leraySym i j) hs]; rfl
  have e2 : mult (fun ξ => conj (heatSym t ξ * derivSym k ξ)) (compL2 j Ψ) = -mult (heatSym t) D := by
    refine hatL2_injective ?_
    have hneg : hatL2 (-mult (heatSym t) D) = -hatL2 (mult (heatSym t) D) := map_neg hatIso _
    rw [hneg]
    refine Lp.ext ?_
    filter_upwards [hatL2_mult (isSymbol_conj hs) (compL2 j Ψ), hatL2_mult (isSymbol_heatSym ht.le) D, hD,
      Lp.coeFn_neg (hatL2 (mult (heatSym t) D))] with ξ h1 h2 h3 h4
    have h5 : conj (heatSym t ξ) = heatSym t ξ := congrFun (conj_heatSym t) ξ
    have h6 : conj (derivSym k ξ) = -derivSym k ξ := by
      unfold derivSym
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
      ring
    rw [h1, h4, Pi.neg_apply, h2, h3, map_mul, h5, h6]; ring
  rw [inner_eq_sum_compL2]
  simp only [e1]
  simp only [inner_mult (isSymbol_leraySym _ j), conj_leraySym]
  rw [← inner_sum, sum_mult_leraySym hΨ, inner_mult hs, e2, inner_neg_right]

/-! ## Two facts about integrals -/

/-- Fubini's theorem on the region `1 < s < S`, `0 < r < log s`. -/
theorem integral_triangle {F : ℝ × ℝ → ℝ} (hF : Continuous F) (S : ℝ) :
    ∫ s in Set.Ioo 1 S, ∫ r in Set.Ioo 0 (Real.log s), F (s, r) =
      ∫ r in Set.Ioo 0 (Real.log S), ∫ s in Set.Ioo (Real.exp r) S, F (s, r) := by
  set A : Set (ℝ × ℝ) := {p | (1 < p.1 ∧ p.1 < S) ∧ 0 < p.2 ∧ p.2 < Real.log p.1} with hA
  have hAm : MeasurableSet A := by
    refine ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_const)).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (Real.measurable_log.comp measurable_fst)))
  have hAsub : A ⊆ Set.Icc 1 S ×ˢ Set.Icc 0 (Real.log S) := by
    rintro ⟨s, r⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1.le, h2.le⟩, h3.le, h4.le.trans (Real.log_le_log (by linarith) h2.le)⟩
  have hint : Integrable (A.indicator F) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [integrable_indicator_iff hAm]
    exact (hF.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set hAsub
  have hswap := integral_integral_swap (f := fun s r => A.indicator F (s, r)) hint
  have e1 : ∀ s, ∫ r, A.indicator F (s, r) =
      (Set.Ioo 1 S).indicator (fun s => ∫ r in Set.Ioo 0 (Real.log s), F (s, r)) s := fun s => by
    by_cases hs : s ∈ Set.Ioo 1 S
    · rw [Set.indicator_of_mem hs, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      by_cases hr : r ∈ Set.Ioo 0 (Real.log s)
      · simp only [Set.indicator_of_mem hr]; exact Set.indicator_of_mem (show (s, r) ∈ A from ⟨hs, hr⟩) F
      · simp only [Set.indicator_of_notMem hr]
        exact Set.indicator_of_notMem (show (s, r) ∉ A from fun h => hr h.2) F
    · rw [Set.indicator_of_notMem hs]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
      exact Set.indicator_of_notMem (show (s, r) ∉ A from fun h => hs h.1) F
  have e2 : ∀ r, ∫ s, A.indicator F (s, r) =
      (Set.Ioo 0 (Real.log S)).indicator (fun r => ∫ s in Set.Ioo (Real.exp r) S, F (s, r)) r := fun r => by
    by_cases hr : r ∈ Set.Ioo 0 (Real.log S)
    · rw [Set.indicator_of_mem hr, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Ioo (Real.exp r) S
      · have hs0 : 0 < s := (Real.exp_pos r).trans hs.1
        have hmem : (s, r) ∈ A := ⟨⟨(Real.one_lt_exp_iff.2 hr.1).trans hs.1, hs.2⟩, hr.1, (Real.lt_log_iff_exp_lt hs0).2 hs.1⟩
        simp only [Set.indicator_of_mem hs]; exact Set.indicator_of_mem hmem F
      · simp only [Set.indicator_of_notMem hs]
        refine Set.indicator_of_notMem (fun h => hs ⟨?_, h.1.2⟩) F
        exact (Real.lt_log_iff_exp_lt (lt_trans one_pos h.1.1)).1 h.2.2
    · rw [Set.indicator_of_notMem hr]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
      refine Set.indicator_of_notMem (fun h => hr ⟨h.2.1, h.2.2.trans ?_⟩) F
      exact Real.log_lt_log (lt_trans one_pos h.1.1) h.1.2
  simp only [e1, e2] at hswap
  rwa [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo] at hswap

/-- The substitution `s = e^r`. -/
theorem integral_exp_subst {H : ℝ → ℝ} (hH : Continuous H) {S : ℝ} (hS : 1 < S) :
    ∫ r in Set.Ioo 0 (Real.log S), Real.exp r * H (Real.exp r) = ∫ s in Set.Ioo 1 S, H s := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.log S) (f := Real.exp) (f' := Real.exp) (g := H)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hH
  rw [Real.exp_zero, Real.exp_log (by linarith), intervalIntegral.integral_of_le (Real.log_nonneg hS.le),
    intervalIntegral.integral_of_le hS.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)

end NavierStokesPrevalence.HeatDrift
