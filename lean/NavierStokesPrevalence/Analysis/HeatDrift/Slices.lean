-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.HeatDrift.Compact
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatDrift

open scoped BigOperators ContDiff ENNReal ComplexConjugate
open MeasureTheory Filter Topology

/-! # Test functions in space-time as curves in `L²(ℝ³)` -/

/-- Smooth compactly supported scalar functions in space-time. -/
structure IsTest (θ : ℝ × Space3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  supp : HasCompactSupport θ

/-- The derivative in the direction `v`. -/
noncomputable def dirD (v : ℝ × Space3) (θ : ℝ × Space3 → ℝ) (p : ℝ × Space3) : ℝ := fderiv ℝ θ p v

theorem IsTest.dirD {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (v : ℝ × Space3) : IsTest (dirD v θ) where
  smooth := (h.smooth.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const
  supp := h.supp.fderiv_apply (𝕜 := ℝ) v

theorem IsTest.add {θ κ : ℝ × Space3 → ℝ} (h : IsTest θ) (k : IsTest κ) : IsTest (fun p => θ p + κ p) :=
  ⟨h.smooth.add k.smooth, h.supp.add k.supp⟩

theorem dirD_add {θ κ : ℝ × Space3 → ℝ} (h : IsTest θ) (k : IsTest κ) (v : ℝ × Space3) :
    dirD v (fun p => θ p + κ p) = fun p => dirD v θ p + dirD v κ p := by
  funext p
  unfold HeatDrift.dirD
  rw [fderiv_fun_add (h.smooth.differentiable (by norm_num) p) (k.smooth.differentiable (by norm_num) p)]; rfl

theorem dirD_comm {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (v w : ℝ × Space3) :
    dirD v (dirD w θ) = dirD w (dirD v θ) := by
  funext p
  have hd : DifferentiableAt ℝ (fderiv ℝ θ) p :=
    (h.smooth.fderiv_right (m := ∞) (by norm_num)).differentiable (by norm_num) p
  have e : ∀ a b : ℝ × Space3, dirD a (dirD b θ) p = fderiv ℝ (fderiv ℝ θ) p a b := fun a b => by
    change fderiv ℝ (fun q => fderiv ℝ θ q b) p a = _
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [e, e]
  exact (h.smooth.contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-- The time direction. -/
noncomputable def dirT : ℝ × Space3 := (1, 0)
/-- The space directions. -/
noncomputable def dirX (k : Fin 3) : ℝ × Space3 := (0, basis3 k)

/-- The backward heat operator `∂_s + Δ`. -/
noncomputable def heatOp (θ : ℝ × Space3 → ℝ) (p : ℝ × Space3) : ℝ :=
  dirD dirT θ p + ((dirD (dirX 0) (dirD (dirX 0) θ) p + dirD (dirX 1) (dirD (dirX 1) θ) p)
    + dirD (dirX 2) (dirD (dirX 2) θ) p)

theorem IsTest.heatOp {θ : ℝ × Space3 → ℝ} (h : IsTest θ) : IsTest (heatOp θ) :=
  (h.dirD _).add ((((h.dirD _).dirD _).add ((h.dirD _).dirD _)).add ((h.dirD _).dirD _))

theorem dirD_heatOp {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (v : ℝ × Space3) :
    dirD v (heatOp θ) = heatOp (dirD v θ) := by
  have h2 : ∀ k, IsTest (dirD (dirX k) (dirD (dirX k) θ)) := fun k => (h.dirD _).dirD _
  have e2 : ∀ k, dirD v (dirD (dirX k) (dirD (dirX k) θ)) = dirD (dirX k) (dirD (dirX k) (dirD v θ)) := fun k => by
    rw [dirD_comm (h.dirD _), dirD_comm h]
  have e : heatOp θ = fun p => dirD dirT θ p + ((dirD (dirX 0) (dirD (dirX 0) θ) p +
    dirD (dirX 1) (dirD (dirX 1) θ) p) + dirD (dirX 2) (dirD (dirX 2) θ) p) := rfl
  rw [e, dirD_add (h.dirD _) (((h2 0).add (h2 1)).add (h2 2)), dirD_add ((h2 0).add (h2 1)) (h2 2),
    dirD_add (h2 0) (h2 1), e2, e2, e2, dirD_comm h]
  rfl

/-! ## Slices -/

theorem IsTest.slice {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (s : ℝ) : IsSmoothCompactScalar fun x => θ (s, x) := by
  refine ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (h.supp.isCompact.image continuous_snd) fun x hx => ?_
  exact ⟨(s, x), subset_tsupport _ hx, rfl⟩

theorem IsTest.memLp_slice {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (s : ℝ) :
    MemLp (fun x => θ (s, x)) 2 (volume : Measure Space3) :=
  (h.slice s).1.continuous.memLp_of_hasCompactSupport (h.slice s).2

open Classical in
/-- The slice `θ(s, ·)` as an element of `L²(ℝ³)`. -/
noncomputable def sl (θ : ℝ × Space3 → ℝ) (s : ℝ) : L2Scalar :=
  if h : MemLp (fun x => θ (s, x)) 2 (volume : Measure Space3) then h.toLp _ else 0

theorem sl_ae {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (s : ℝ) : sl θ s =ᵐ[volume] fun x => θ (s, x) := by
  rw [sl, dite_eq_left (h.memLp_slice s)]; exact (h.memLp_slice s).coeFn_toLp

theorem sl_add {θ κ : ℝ × Space3 → ℝ} (h : IsTest θ) (k : IsTest κ) (s : ℝ) :
    sl (fun p => θ p + κ p) s = sl θ s + sl κ s := by
  refine Lp.ext ?_
  filter_upwards [sl_ae (h.add k) s, sl_ae h s, sl_ae k s, Lp.coeFn_add (sl θ s) (sl κ s)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]

theorem sl_eq_zero {θ : ℝ × Space3 → ℝ} (h : IsTest θ) {s : ℝ} (h0 : ∀ x, θ (s, x) = 0) : sl θ s = 0 := by
  refine Lp.ext ?_
  filter_upwards [sl_ae h s, Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x h1 h2
  rw [h1, h2, h0]; rfl

/-- A test function is bounded by a square-integrable function of `x`, uniformly in `s`. -/
theorem IsTest.exists_dom {θ : ℝ × Space3 → ℝ} (h : IsTest θ) :
    ∃ g : Space3 → ℝ, MemLp g 2 (volume : Measure Space3) ∧ ∀ s x, ‖θ (s, x)‖ ≤ g x := by
  obtain ⟨M, hM⟩ := h.supp.exists_bound_of_continuous h.smooth.continuous
  set Q : Set Space3 := Prod.snd '' tsupport θ
  have hQ : IsCompact Q := h.supp.isCompact.image continuous_snd
  refine ⟨Q.indicator fun _ => M, memLp_indicator_const 2 hQ.isClosed.measurableSet.nullMeasurableSet M
    (Or.inr hQ.measure_lt_top.ne), fun s x => ?_⟩
  by_cases hx : x ∈ Q
  · rw [Set.indicator_of_mem hx]; exact hM _
  · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hx' => hx ⟨(s, x), hx', rfl⟩, norm_zero]

theorem continuous_sl {θ : ℝ × Space3 → ℝ} (h : IsTest θ) : Continuous (sl θ) := by
  obtain ⟨g, hg, hgb⟩ := h.exists_dom
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  exact tendsto_Lp_two_of_dominated hg (Eventually.of_forall fun s => sl_ae h s) (sl_ae h s₀)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => hgb s x) (Eventually.of_forall fun x => hgb s₀ x)
    (Eventually.of_forall fun x =>
      (h.smooth.continuous.comp (continuous_id.prodMk continuous_const)).tendsto s₀)

theorem hasDerivAt_time {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (s : ℝ) (x : Space3) :
    HasDerivAt (fun r => θ (r, x)) (dirD dirT θ (s, x)) s := by
  have h1 : HasFDerivAt θ (fderiv ℝ θ (s, x)) (s, x) := (h.smooth.differentiable (by norm_num) _).hasFDerivAt
  exact h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))

theorem hasDerivAt_sl {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (s : ℝ) :
    HasDerivAt (sl θ) (sl (dirD dirT θ) s) s := by
  obtain ⟨g, hg, hgb⟩ := (h.dirD dirT).exists_dom
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_Lp_two_of_dominated (G := fun r x => slope (fun r => θ (r, x)) s r) hg
    (Eventually.of_forall fun r => ?_) (sl_ae (h.dirD dirT) s) (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => hgb s x)
    (Eventually.of_forall fun x => hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_time h s x))
  · filter_upwards [sl_ae h r, sl_ae h s, Lp.coeFn_smul (r - s)⁻¹ (sl θ r - sl θ s), Lp.coeFn_sub (sl θ r) (sl θ s)]
      with x h1 h2 h3 h4
    rw [slope_def_module, h3, Pi.smul_apply, h4, Pi.sub_apply, h1, h2, slope_def_module]
  · have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => θ (r, x)) (s := Set.univ)
      (fun r _ => (hasDerivAt_time h r x).hasDerivWithinAt) (fun r _ => hgb r x) convex_univ (Set.mem_univ s)
      (Set.mem_univ r)
    rw [slope_def_module, norm_smul, norm_inv]
    rcases eq_or_ne r s with rfl | hrs
    · simpa using (norm_nonneg _).trans (hgb r x)
    · have h0 : 0 < ‖r - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hrs)
      rw [inv_mul_le_iff₀ h0, mul_comm]
      exact hb

theorem partialDerivScalar_slice {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (k : Fin 3) (s : ℝ) (x : Space3) :
    partialDerivScalar k (fun y => θ (s, y)) x = dirD (dirX k) θ (s, x) := by
  have h1 : HasFDerivAt θ (fderiv ℝ θ (s, x)) (s, x) := (h.smooth.differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Space3 => (s, y)) (ContinuousLinearMap.inr ℝ ℝ Space3) x := hasFDerivAt_prodMk_right s x
  have h3 := h1.comp x h2
  unfold partialDerivScalar
  rw [show fderiv ℝ (fun y => θ (s, y)) x = _ from h3.fderiv]
  rfl

theorem hatL2_sl_dirX {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (k : Fin 3) (s : ℝ) :
    hatL2 (sl (dirD (dirX k) θ) s) =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 (sl θ s) ξ := by
  refine (weakDeriv_iff _ _ k).1 fun φ hφ => ?_
  have e1 : ∫ x, sl (dirD (dirX k) θ) s x * φ x = ∫ x, fderiv ℝ (fun y => θ (s, y)) x (basis3 k) * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [sl_ae (h.dirD (dirX k)) s] with x hx
    rw [hx, ← partialDerivScalar_slice h]; rfl
  have e2 : ∫ x, sl θ s x * partialDerivScalar k φ x = ∫ x, θ (s, x) * fderiv ℝ φ x (basis3 k) := by
    refine integral_congr_ae ?_
    filter_upwards [sl_ae h s] with x hx
    rw [hx]; rfl
  rw [e1, e2]
  have hs := h.slice s
  have hc1 : Continuous fun x => fderiv ℝ (fun y => θ (s, y)) x (basis3 k) :=
    (hs.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc2 : Continuous fun x => fderiv ℝ φ x (basis3 k) :=
    (hφ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3)) (𝕜 := ℝ)
    (f := fun y => θ (s, y)) (g := φ) (v := basis3 k)
    ((hc1.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left)
    ((hs.1.continuous.mul hc2).integrable_of_hasCompactSupport hs.2.mul_right)
    ((hs.1.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left)
    (fun x _ => hs.1.differentiable (by norm_num) x) (fun x _ => hφ.1.differentiable (by norm_num) x)
  rw [this, neg_neg]

theorem hatL2_sl_lap {θ : ℝ × Space3 → ℝ} (h : IsTest θ) (s : ℝ) :
    hatL2 (sl (fun p => (dirD (dirX 0) (dirD (dirX 0) θ) p + dirD (dirX 1) (dirD (dirX 1) θ) p)
      + dirD (dirX 2) (dirD (dirX 2) θ) p) s) =ᵐ[volume]
      fun ξ => -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * hatL2 (sl θ s) ξ := by
  have h2 : ∀ k, IsTest (dirD (dirX k) (dirD (dirX k) θ)) := fun k => (h.dirD _).dirD _
  rw [sl_add ((h2 0).add (h2 1)) (h2 2), sl_add (h2 0) (h2 1), hatL2_add, hatL2_add]
  have hk : ∀ k, hatL2 (sl (dirD (dirX k) (dirD (dirX k) θ)) s) =ᵐ[volume]
      fun ξ => derivSym k ξ * (derivSym k ξ * hatL2 (sl θ s) ξ) := fun k => by
    filter_upwards [hatL2_sl_dirX (h.dirD (dirX k)) k s, hatL2_sl_dirX h k s] with ξ h1 h2
    rw [h1, h2]
  filter_upwards [hk 0, hk 1, hk 2, Lp.coeFn_add (hatL2 (sl (dirD (dirX 0) (dirD (dirX 0) θ)) s) +
    hatL2 (sl (dirD (dirX 1) (dirD (dirX 1) θ)) s)) (hatL2 (sl (dirD (dirX 2) (dirD (dirX 2) θ)) s)),
    Lp.coeFn_add (hatL2 (sl (dirD (dirX 0) (dirD (dirX 0) θ)) s))
    (hatL2 (sl (dirD (dirX 1) (dirD (dirX 1) θ)) s))] with ξ h0 h1 h2 h3 h4
  rw [h3, Pi.add_apply, h4, Pi.add_apply, h0, h1, h2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  unfold derivSym
  push_cast
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2) * hatL2 (sl θ s) ξ) * Complex.I_sq

/-! ## The heat flow of a test function -/

/-- The function `(1 - e^{-x}) / x`, equal to `1` at `0`. -/
noncomputable def phiOne (x : ℝ) : ℝ := -dslope (fun y => Real.exp (-y)) 0 x

theorem mul_phiOne (x : ℝ) : x * phiOne x = 1 - Real.exp (-x) := by
  have h := sub_smul_dslope (fun y => Real.exp (-y)) 0 x
  simp only [sub_zero, smul_eq_mul, neg_zero, Real.exp_zero] at h
  unfold phiOne; linarith

theorem deriv_exp_neg_zero : deriv (fun y : ℝ => Real.exp (-y)) 0 = -1 := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-0) * -1) 0 := (hasDerivAt_neg 0).exp
  rw [h.deriv]; simp

theorem phiOne_zero : phiOne 0 = 1 := by
  unfold phiOne; rw [dslope_same, deriv_exp_neg_zero, neg_neg]

theorem continuous_phiOne : Continuous phiOne := by
  have hd : Differentiable ℝ fun y : ℝ => Real.exp (-y) := by fun_prop
  refine Continuous.neg (continuousOn_univ.1 ?_)
  exact (continuousOn_dslope univ_mem).2 ⟨hd.continuous.continuousOn, hd 0⟩

theorem abs_phiOne_le {x : ℝ} (hx : 0 ≤ x) : |phiOne x| ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [phiOne_zero, abs_one]
  · have h := mul_phiOne x
    have h1 : phiOne x = (1 - Real.exp (-x)) / x := by rw [← h]; field_simp
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    rw [h1, abs_of_nonneg (div_nonneg (by linarith) hx.le), div_le_one hx]
    linarith

/-- The symbol of `(1/t) ∫_0^t e^{rΔ} dr`. -/
noncomputable def avgSym (t : ℝ) (ξ : Space3) : ℂ := (phiOne (4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ)

theorem isSymbol_avgSym {t : ℝ} (ht : 0 ≤ t) : IsSymbol (avgSym t) 1 where
  measurable := by
    unfold avgSym
    exact (Complex.continuous_ofReal.comp (continuous_phiOne.comp (by fun_prop))).measurable
  bound ξ := by
    rw [avgSym, Complex.norm_real, Real.norm_eq_abs]
    exact abs_phiOne_le (by positivity)
  herm ξ := by rw [avgSym, avgSym, norm_neg, Complex.conj_ofReal]

/-- The heat flow has the right derivative `Δ f` at time `0`. -/
theorem tendsto_heat_slope {f g : L2Scalar}
    (h : hatL2 g =ᵐ[volume] fun ξ => -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * hatL2 f ξ) :
    Tendsto (fun t : ℝ => t⁻¹ • (mult (heatSym t) f - f)) (𝓝[>] 0) (𝓝 g) := by
  have h1 : Tendsto (fun t : ℝ => mult (avgSym t) g) (𝓝[>] 0) (𝓝 (mult (fun _ => 1) g)) := by
    refine tendsto_mult (B := 1) ?_ ⟨measurable_const, fun ξ => by simp, fun ξ => by simp⟩
      (Eventually.of_forall fun ξ => ?_) g
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact isSymbol_avgSym (le_of_lt ht)
    · have hc : Continuous fun t : ℝ => avgSym t ξ := by
        unfold avgSym
        exact Complex.continuous_ofReal.comp (continuous_phiOne.comp (by fun_prop))
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [avgSym, phiOne_zero] using this
  rw [mult_one] at h1
  refine Tendsto.congr' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [eq_inv_smul_iff₀ ht'.ne']
  refine hatL2_injective ?_
  have hsub : hatL2 (mult (heatSym t) f - f) = hatL2 (mult (heatSym t) f) - hatL2 f := map_sub hatIso _ _
  rw [hatL2_smul, hsub]
  refine Lp.ext ?_
  filter_upwards [hatL2_mult (isSymbol_avgSym ht'.le) g, hatL2_mult (isSymbol_heatSym ht'.le) f, h,
    Lp.coeFn_smul (t : ℂ) (hatL2 (mult (avgSym t) g)), Lp.coeFn_sub (hatL2 (mult (heatSym t) f)) (hatL2 f)]
    with ξ h1 h2 h3 h4 h5
  rw [h4, h5, Pi.smul_apply, Pi.sub_apply, h1, h2, h3, smul_eq_mul]
  have h6 := mul_phiOne (4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)
  have h7 : ((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) * avgSym t ξ = 1 - heatSym t ξ := by
    unfold avgSym heatSym; exact_mod_cast h6
  push_cast at h7 ⊢
  linear_combination (-hatL2 f ξ) * h7

end NavierStokesPrevalence.HeatDrift
