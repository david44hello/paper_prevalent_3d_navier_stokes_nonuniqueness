-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.HeatDrift.Duhamel
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatDrift

open scoped BigOperators ContDiff ENNReal ComplexConjugate
open MeasureTheory Filter Topology

/-! # The Volterra solution solves the linearized equation in physical variables -/

/-! ## The Volterra integral -/

theorem exp_sub_one_rpow_le {h : ℝ} (hh : 0 < h) : (Real.exp h - 1) ^ (-(1 : ℝ) / 2) ≤ h ^ (-(1 / 2) : ℝ) := by
  rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring]
  exact Real.rpow_le_rpow_of_nonpos hh (by linarith [Real.add_one_le_exp h]) (by norm_num)

theorem integrableOn_volterra {U : Space3 → Space3} (hU : ContDiff ℝ ∞ U) {C : ℝ} (hC : 0 < C)
    (hUC : ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖)) {v : ℝ → EnergySpace} (hv : ContinuousOn v (Set.Ici 0)) {τ : ℝ}
    (hτ : 0 < τ) : IntegrableOn (fun r => driftK U (τ - r) (v r)) (Set.Ioo 0 τ) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
    (hv.mono fun r hr => Set.mem_Ici.2 hr.1)
  have hpow : IntegrableOn (fun r => (τ - r) ^ (-(1 / 2) : ℝ)) (Set.Ioo 0 τ) := by
    have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 τ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := (h1.comp_sub_left τ).symm
    simp only [sub_self, sub_zero] at h2
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le] at h2
    exact h2
  refine Integrable.mono' (hpow.const_mul (108 * C * M)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioo
    have h1 : ContinuousWithinAt (fun r => driftK U (τ - r)) (Set.Ioo 0 τ) r :=
      ((continuousOn_driftK hU hC hUC).comp (continuous_const.sub continuous_id).continuousOn
        (fun r hr => Set.mem_Ioi.2 (sub_pos.2 hr.2))) r hr
    exact h1.clm_apply ((hv.mono fun r hr => Set.mem_Ici.2 hr.1.le) r hr)
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_)
    have hpos : 0 < τ - r := sub_pos.2 hr.2
    have hMr := hM r ⟨hr.1.le, hr.2.le⟩
    have hp : 0 ≤ (τ - r) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hpos.le _
    have hK : ‖driftK U (τ - r)‖ ≤ 108 * C * (τ - r) ^ (-(1 / 2) : ℝ) := by
      refine (norm_driftK_le hU hC hUC hpos).trans ?_
      have h1 : Real.exp (-(τ - r) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : 0 ≤ (Real.exp (τ - r) - 1) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (exp_sub_one_pos hpos).le _
      calc 108 * C * Real.exp (-(τ - r) / 4) * (Real.exp (τ - r) - 1) ^ (-(1 : ℝ) / 2)
          ≤ 108 * C * 1 * (τ - r) ^ (-(1 / 2) : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (exp_sub_one_rpow_le hpos) h2 (by positivity)
        _ = _ := by ring
    calc ‖driftK U (τ - r) (v r)‖ ≤ 108 * C * (τ - r) ^ (-(1 / 2) : ℝ) * M :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hK hMr (norm_nonneg _) (by positivity))
      _ = _ := by ring

/-! ## The solution in physical variables -/

section Solution

variable (U : Space3 → Space3) (v : ℝ → L2Field)

/-- The tensor `e^{r/2} dil(e^{-r/2}) (U ⊗ v + v ⊗ U)(r)`. -/
noncomputable def wP (p : Fin 3 × Fin 3) (r : ℝ) : L2Scalar :=
  Real.exp (r / 2) • dil (Real.exp (-(r / 2))) (fluxJK U p.1 p.2 (v r))

variable {v}

theorem continuous_wP (hv : Continuous v) (p : Fin 3 × Fin 3) : Continuous (wP U v p) :=
  (Real.continuous_exp.comp (continuous_id.div_const 2)).smul
    (continuous_dil (Real.continuous_exp.comp (continuous_id.div_const 2).neg) (fun _ => Real.exp_pos _)
      ((fluxJK U p.1 p.2).continuous.comp hv))

theorem inv_sqrt_exp (r : ℝ) : (Real.sqrt (Real.exp r))⁻¹ = Real.exp (-(r / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]; congr 1; ring

/-- One layer of the Duhamel integral paired with a solenoidal field. -/
theorem inner_layer {s r : ℝ} (hs : 0 < s) (hr : r < Real.log s) (w : L2Field) {Ψ : L2Field}
    (hΨ : IsWeaklyDivFree Ψ) {D : Fin 3 → Fin 3 → L2Scalar}
    (hD : ∀ j k, hatL2 (D j k) =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 (compL2 j Ψ) ξ) :
    inner ℝ (dil (Real.sqrt s)⁻¹ (dil (Real.exp ((Real.log s - r) / 2)) (driftV U (Real.exp (Real.log s - r) - 1) w))) Ψ
      = -∑ p : Fin 3 × Fin 3, inner ℝ (Real.exp (r / 2) • dil (Real.exp (-(r / 2))) (fluxJK U p.1 p.2 w))
          (heatP (s - Real.exp r) (D p.1 p.2)) := by
  have hrs : 0 < s - Real.exp r := sub_pos.2 ((Real.lt_log_iff_exp_lt hs).1 hr)
  have hcpos := Real.exp_pos (-(r / 2))
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hc : (Real.sqrt s)⁻¹ * Real.exp ((Real.log s - r) / 2) = Real.exp (-(r / 2)) := by
    have h1 := inv_sqrt_exp (Real.log s)
    rw [Real.exp_log hs] at h1
    rw [h1, ← Real.exp_add]; congr 1; ring
  have ht : Real.exp (Real.log s - r) - 1 = Real.exp (-(r / 2)) ^ 2 * (s - Real.exp r) := by
    rw [← Real.exp_nat_mul, mul_sub, ← Real.exp_add, Real.exp_sub, Real.exp_log hs]
    rw [show ((2 : ℕ) : ℝ) * -(r / 2) = -r by push_cast; ring, neg_add_cancel, Real.exp_zero, Real.exp_neg]
    ring
  rw [dil_dil (inv_ne_zero hsq.ne'), hc, ht, driftV_apply]
  simp only [map_sum, sum_inner]
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 := driftJK_dil hrs hcpos j k (fluxJK U j k w)
  have e2 : dil (Real.exp (-(r / 2))) (driftJK (Real.exp (-(r / 2)) ^ 2 * (s - Real.exp r)) j k (fluxJK U j k w)) =
      Real.exp (r / 2) • driftJK (s - Real.exp r) j k (dil (Real.exp (-(r / 2))) (fluxJK U j k w)) := by
    rw [e1, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [e2, ← map_smul, inner_driftJK hrs j k _ hΨ (hD j k), heatP_of_nonneg hrs.le]

variable {U} (hU : ContDiff ℝ ∞ U) {C : ℝ} (hC : 0 < C) (hUC : ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖))
  {T : ℝ → EnergySpace →L[ℝ] EnergySpace} (hT : ∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))
  (hV : ∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace, T τ u = freeT τ u - ∫ r in Set.Ioo (0 : ℝ) τ, driftK U (τ - r) (T r u))
include hU hC hUC hT hV

/-- The Duhamel formula in physical variables, paired with a solenoidal field. -/
theorem duhamel_pair (u : EnergySpace) {s : ℝ} (hs : 1 < s) {Ψ : L2Field} (hΨ : IsWeaklyDivFree Ψ)
    {D : Fin 3 → Fin 3 → L2Scalar}
    (hD : ∀ j k, hatL2 (D j k) =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 (compL2 j Ψ) ξ) :
    inner ℝ (dil (Real.sqrt s)⁻¹ (T (Real.log s) u).1) Ψ = inner ℝ (heatV (s - 1) u.1) Ψ +
      ∫ r in Set.Ioo 0 (Real.log s), ∑ p : Fin 3 × Fin 3,
        inner ℝ (wP U (fun r => (T r u).1) p r) (heatP (s - Real.exp r) (D p.1 p.2)) := by
  have := completeSpace_energySpace
  have hs0 : 0 < s := by linarith
  have hlog : 0 < Real.log s := Real.log_pos hs
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  set L : EnergySpace →L[ℝ] ℝ :=
    (innerSL ℝ Ψ).comp ((dil (Real.sqrt s)⁻¹).comp SolenoidalSubmodule.subtypeL) with hL
  have hLx : ∀ w : EnergySpace, L w = inner ℝ (dil (Real.sqrt s)⁻¹ w.1) Ψ := fun w => by
    change inner ℝ Ψ (dil (Real.sqrt s)⁻¹ w.1) = _
    exact real_inner_comm _ _
  rw [← hLx, hV _ hlog.le u, map_sub, ← L.integral_comp_comm (integrableOn_volterra hU hC hUC (hT u) hlog), hLx,
    freeT_coe hlog.le, dil_dil (inv_ne_zero hsq.ne')]
  have h1 : (Real.sqrt s)⁻¹ * Real.exp (Real.log s / 2) = 1 := by
    have h1 := inv_sqrt_exp (Real.log s)
    rw [Real.exp_log hs0] at h1
    rw [h1, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1, dil_one, Real.exp_log hs0, sub_eq_add_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  beta_reduce
  rw [hLx, driftK_coe U (sub_pos.2 hr.2), inner_layer U hs0 hr.2 _ hΨ hD, neg_neg]
  rfl

end Solution

/-! ## Vector tests -/

/-- A smooth compactly supported field in space-time has test components. -/
theorem isTest_comp {η : ℝ × Space3 → Space3} (h1 : ContDiff ℝ ∞ η) (h2 : HasCompactSupport η) (i : Fin 3) :
    IsTest fun p => η p i where
  smooth := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp h1
  supp := h2.comp_left (g := fun x : Space3 => x i) rfl

theorem heatOp_add {θ κ : ℝ × Space3 → ℝ} (h : IsTest θ) (k : IsTest κ) :
    heatOp (fun p => θ p + κ p) = fun p => heatOp θ p + heatOp κ p := by
  have e : ∀ l, dirD (dirX l) (dirD (dirX l) fun p => θ p + κ p) =
      fun p => dirD (dirX l) (dirD (dirX l) θ) p + dirD (dirX l) (dirD (dirX l) κ) p := fun l => by
    rw [dirD_add h k, dirD_add (h.dirD _) (k.dirD _)]
  funext p
  unfold heatOp
  rw [e, e, e, dirD_add h k]
  ring

theorem heatOp_zero : heatOp (fun _ => 0) = fun _ => 0 := by
  have e : ∀ v, dirD v (fun _ : ℝ × Space3 => (0 : ℝ)) = fun _ => 0 := fun v => by
    funext p; unfold dirD; rw [fderiv_fun_const]; rfl
  funext p
  unfold heatOp
  simp only [e, add_zero]

theorem divFree_sl {θ : Fin 3 → ℝ × Space3 → ℝ} (h : ∀ i, IsTest (θ i))
    (h0 : (fun p => (dirD (dirX 0) (θ 0) p + dirD (dirX 1) (θ 1) p) + dirD (dirX 2) (θ 2) p) = fun _ => 0) (s : ℝ) :
    IsWeaklyDivFree (ofComp fun i => sl (θ i) s) := by
  rw [isWeaklyDivFree_iff]
  simp only [compL2_ofComp]
  have hd : ∀ i, IsTest (dirD (dirX i) (θ i)) := fun i => (h i).dirD _
  have hsum : hatL2 (sl (dirD (dirX 0) (θ 0)) s) + hatL2 (sl (dirD (dirX 1) (θ 1)) s) +
      hatL2 (sl (dirD (dirX 2) (θ 2)) s) = 0 := by
    rw [← hatL2_add, ← hatL2_add, ← sl_add (hd 0) (hd 1), ← sl_add ((hd 0).add (hd 1)) (hd 2),
      sl_eq_zero (((hd 0).add (hd 1)).add (hd 2)) fun x => congrFun h0 (s, x)]
    exact map_zero hatIso
  filter_upwards [hatL2_sl_dirX (h 0) 0 s, hatL2_sl_dirX (h 1) 1 s, hatL2_sl_dirX (h 2) 2 s,
    Lp.coeFn_add (hatL2 (sl (dirD (dirX 0) (θ 0)) s) + hatL2 (sl (dirD (dirX 1) (θ 1)) s))
      (hatL2 (sl (dirD (dirX 2) (θ 2)) s)),
    Lp.coeFn_add (hatL2 (sl (dirD (dirX 0) (θ 0)) s)) (hatL2 (sl (dirD (dirX 1) (θ 1)) s)),
    Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with ξ h1 h2 h3 h4 h5 h6
  rw [hsum, h6, Pi.add_apply, h5, Pi.add_apply, h1, h2, h3, Pi.zero_apply] at h4
  rw [Fin.sum_univ_three]
  unfold derivSym at h4
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  refine (mul_eq_zero.1 (?_ : (2 * Real.pi * Complex.I : ℂ) * _ = 0)).resolve_left hpi
  linear_combination -h4

section Tests
variable {η : ℝ × Space3 → Space3} (h1 : ContDiff ℝ ∞ η) (h2 : HasCompactSupport η)
include h1 h2

theorem timeDeriv_add_laplacian (s : ℝ) (y : Space3) (i : Fin 3) :
    (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) i = heatOp (fun p => η p i) (s, y) := by
  have h := isTest_comp h1 h2 i
  have ht : (timeDerivVec η s y) i = dirD dirT (fun p => η p i) (s, y) := by
    have hd : DifferentiableAt ℝ (fun r => η (r, y)) s :=
      ((h1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)) s
    have h3 := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
    exact h3.unique (hasDerivAt_time h s y)
  have hl : (laplacianVec (fun x => η (s, x)) y) i = ∑ k, dirD (dirX k) (dirD (dirX k) fun p => η p i) (s, y) := by
    change ∑ k : Fin 3, partialDerivScalar k (fun x => partialDerivScalar k (fun z => η (s, z) i) x) y = _
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (fun x => partialDerivScalar k (fun z => η (s, z) i) x) = fun x => dirD (dirX k) (fun p => η p i) (s, x) :=
      funext fun x => partialDerivScalar_slice h k s x
    rw [this, partialDerivScalar_slice (h.dirD _)]
  rw [PiLp.add_apply, ht, hl, Fin.sum_univ_three]
  rfl

theorem sum_dirX_eq_zero (hdiv : ∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) :
    (fun p => (dirD (dirX 0) (fun p => η p 0) p + dirD (dirX 1) (fun p => η p 1) p)
      + dirD (dirX 2) (fun p => η p 2) p) = fun _ => 0 := by
  funext p
  obtain ⟨s, y⟩ := p
  have h := hdiv s y
  unfold divVec at h
  rw [Fin.sum_univ_three, partialDerivScalar_slice (isTest_comp h1 h2 0), partialDerivScalar_slice (isTest_comp h1 h2 1),
    partialDerivScalar_slice (isTest_comp h1 h2 2)] at h
  exact h

/-- The field `(∂_s + Δ) η(s)`. -/
theorem divFree_heatOp (hdiv : ∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) (s : ℝ) :
    IsWeaklyDivFree (ofComp fun i => sl (heatOp fun p => η p i) s) := by
  have h := isTest_comp h1 h2
  refine divFree_sl (θ := fun i => heatOp fun p => η p i) (fun i => (h i).heatOp) ?_ s
  simp only [dirD_heatOp (h _)]
  have e1 := heatOp_add ((h 0).dirD (dirX 0)) ((h 1).dirD (dirX 1))
  have e2 := heatOp_add (((h 0).dirD (dirX 0)).add ((h 1).dirD (dirX 1))) ((h 2).dirD (dirX 2))
  rw [sum_dirX_eq_zero h1 h2 hdiv, heatOp_zero, e1] at e2
  exact e2.symm

end Tests

/-! ## The spatial integral at a fixed time -/

theorem inner_real_mul (a b : ℝ) : inner ℝ a b = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The spatial integral of the weak equation at a fixed time. -/
theorem integral_slice {U : Space3 → Space3} (hU : ContDiff ℝ ∞ U) {C : ℝ} (hC : 0 < C)
    (hUC : ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖)) {η : ℝ × Space3 → Space3} (h1 : ContDiff ℝ ∞ η)
    (h2 : HasCompactSupport η) {a : ℝ} (ha : 0 < a) (w : L2Field) (s : ℝ) :
    ∫ y : Space3, (-inner ℝ (a • w (a • y)) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) -
      ∑ i : Fin 3, ∑ k : Fin 3, (outerProd (a • U (a • y)) (a • w (a • y)) i k +
        outerProd (a • w (a • y)) (a • U (a • y)) i k) * partialDerivScalar k (fun x => η (s, x) i) y) =
      -inner ℝ (dil a w) (ofComp fun i => sl (heatOp fun p => η p i) s) - ∑ p : Fin 3 × Fin 3,
        inner ℝ (a • dil a (fluxJK U p.1 p.2 w)) (sl (dirD (dirX p.2) fun q => η q p.1) s) := by
  have h := isTest_comp h1 h2
  set Ψ : L2Field := ofComp fun i => sl (heatOp fun p => η p i) s with hΨ
  have hΨae : ∀ᵐ y : Space3, Ψ y = timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y := by
    have hc : ∀ i, ∀ᵐ y : Space3, (Ψ y) i = heatOp (fun p => η p i) (s, y) := fun i => by
      have e : compL2 i Ψ = sl (heatOp fun p => η p i) s := compL2_ofComp _ i
      filter_upwards [compL2_ae i Ψ, sl_ae (h i).heatOp s] with y e1 e2
      rw [← e1, e, e2]
    filter_upwards [eventually_all.2 hc] with y hy
    ext i
    rw [hy i, timeDeriv_add_laplacian h1 h2]
  have hG : ∀ p : Fin 3 × Fin 3, ∀ᵐ y : Space3, (a • dil a (fluxJK U p.1 p.2 w) : L2Scalar) y =
      outerProd (a • U (a • y)) (a • w (a • y)) p.1 p.2 + outerProd (a • w (a • y)) (a • U (a • y)) p.1 p.2 := fun p => by
    have hf : (fluxJK U p.1 p.2 w : Space3 → ℝ) =ᵐ[volume] fun y => U y p.1 * w y p.2 + U y p.2 * w y p.1 := by
      have e : fluxJK U p.1 p.2 w = mulB (fun y => U y p.1) (compL2 p.2 w) + mulB (fun y => U y p.2) (compL2 p.1 w) := rfl
      rw [e]
      filter_upwards [Lp.coeFn_add (mulB (fun y => U y p.1) (compL2 p.2 w)) (mulB (fun y => U y p.2) (compL2 p.1 w)),
        mulB_ae (isBddMeas_drift hU hC hUC p.1) (compL2 p.2 w), mulB_ae (isBddMeas_drift hU hC hUC p.2) (compL2 p.1 w),
        compL2_ae p.1 w, compL2_ae p.2 w] with y e1 e2 e3 e4 e5
      rw [e1, Pi.add_apply, e2, e3, e4, e5]
    filter_upwards [Lp.coeFn_smul a (dil a (fluxJK U p.1 p.2 w)), dil_ae a (fluxJK U p.1 p.2 w),
      ae_comp_smul ha.ne' hf] with y e1 e2 e3
    rw [e1, Pi.smul_apply, e2, e3]
    simp only [outerProd, PiLp.smul_apply, smul_eq_mul]
    ring
  have hpt : ∀ᵐ y : Space3, (-inner ℝ (a • w (a • y)) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) -
      ∑ i : Fin 3, ∑ k : Fin 3, (outerProd (a • U (a • y)) (a • w (a • y)) i k +
        outerProd (a • w (a • y)) (a • U (a • y)) i k) * partialDerivScalar k (fun x => η (s, x) i) y) =
      -inner ℝ (dil a w y) (Ψ y) - ∑ p : Fin 3 × Fin 3,
        inner ℝ ((a • dil a (fluxJK U p.1 p.2 w) : L2Scalar) y) (sl (dirD (dirX p.2) fun q => η q p.1) s y) := by
    filter_upwards [hΨae, dil_ae a w, eventually_all.2 hG, eventually_all.2 fun p : Fin 3 × Fin 3 =>
      sl_ae ((h p.1).dirD (dirX p.2)) s] with y e1 e2 e3 e4
    rw [e1, e2, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [e3 (i, k), e4 (i, k), partialDerivScalar_slice (h i), inner_real_mul]
  refine (integral_congr_ae hpt).trans ?_
  have hi : ∀ p : Fin 3 × Fin 3, Integrable fun y : Space3 => inner ℝ ((a • dil a (fluxJK U p.1 p.2 w) : L2Scalar) y)
      (sl (dirD (dirX p.2) fun q => η q p.1) s y) := fun p => L2.integrable_inner _ _
  have hi0 : Integrable fun y : Space3 => -inner ℝ (dil a w y) (Ψ y) := (L2.integrable_inner (dil a w) Ψ).neg
  rw [integral_sub hi0 (integrable_finsetSum _ fun p _ => hi p), integral_neg,
    integral_finsetSum _ fun p _ => hi p]
  simp only [L2.inner_def]

/-! ## The weak equation -/

section Equation

variable {U : Space3 → Space3} (hU : ContDiff ℝ ∞ U) {C : ℝ} (hC : 0 < C) (hUC : ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖))
  {T : ℝ → EnergySpace →L[ℝ] EnergySpace} (hT : ∀ u : EnergySpace, ContinuousOn (fun τ : ℝ => T τ u) (Set.Ici 0))

/-- The entry `(j, k)` of the drift tensor in physical variables, continued constantly to `s < 1`. -/
noncomputable def gP (U : Space3 → Space3) (v : ℝ → L2Field) (p : Fin 3 × Fin 3) (s : ℝ) : L2Scalar :=
  (Real.sqrt (max s 1))⁻¹ • dil (Real.sqrt (max s 1))⁻¹ (fluxJK U p.1 p.2 (v (Real.log (max s 1))))

theorem continuous_inv_sqrt_max : Continuous fun s : ℝ => (Real.sqrt (max s 1))⁻¹ :=
  (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).inv₀ fun s =>
    (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_right s 1))).ne'

theorem inv_sqrt_max_pos (s : ℝ) : 0 < (Real.sqrt (max s 1))⁻¹ :=
  inv_pos.2 (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_right s 1)))

theorem continuous_log_max : Continuous fun s : ℝ => Real.log (max s 1) :=
  (continuous_id.max continuous_const).log fun s => (lt_of_lt_of_le one_pos (le_max_right s 1)).ne'

theorem continuous_gP (U : Space3 → Space3) {v : ℝ → L2Field} (hv : Continuous v) (p : Fin 3 × Fin 3) :
    Continuous (gP U v p) :=
  continuous_inv_sqrt_max.smul (continuous_dil continuous_inv_sqrt_max inv_sqrt_max_pos
    ((fluxJK U p.1 p.2).continuous.comp (hv.comp continuous_log_max)))

theorem wP_eq_gP (U : Space3 → Space3) (v : ℝ → L2Field) (p : Fin 3 × Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    wP U v p r = Real.exp r • gP U v p (Real.exp r) := by
  unfold wP gP
  rw [max_eq_left (Real.one_le_exp hr), Real.log_exp, inv_sqrt_exp, smul_smul, ← Real.exp_add]
  congr 2; ring

include hT in
theorem continuous_state (u : EnergySpace) : Continuous fun r : ℝ => (T (max r 0) u).1 :=
  continuous_subtype_val.comp ((hT u).comp_continuous (continuous_id.max continuous_const) fun r =>
    Set.mem_Ici.2 (le_max_right r 0))

variable (hV : ∀ τ : ℝ, 0 ≤ τ → ∀ u : EnergySpace,
    T τ u = freeT τ u - ∫ r in Set.Ioo (0 : ℝ) τ, driftK U (τ - r) (T r u))
include hU hC hUC hT hV

/-- The weak equation in terms of pairings in `L²(ℝ³)`. -/
theorem integral_pairing (u : EnergySpace) {S : ℝ} (hS : 1 < S) {η : ℝ × Space3 → Space3} (h1 : ContDiff ℝ ∞ η)
    (h2 : HasCompactSupport η) (h1S : ∀ x, η (1, x) = 0) (hSS : ∀ x, η (S, x) = 0)
    (hdiv : ∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) :
    ∫ s in Set.Ioo 1 S, inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (T (max (Real.log (max s 1)) 0) u).1)
        (ofComp fun i => sl (heatOp fun p => η p i) s) =
      -∫ s in Set.Ioo 1 S, ∑ p : Fin 3 × Fin 3, inner ℝ (gP U (fun r => (T (max r 0) u).1) p s)
        (sl (dirD (dirX p.2) fun q => η q p.1) s) := by
  have h := isTest_comp h1 h2
  set v : ℝ → L2Field := fun r => (T (max r 0) u).1 with hvdef
  have hv : Continuous v := continuous_state hT u
  set Ψ : ℝ → L2Field := fun s => ofComp fun i => sl (heatOp fun p => η p i) s with hΨ
  set D : Fin 3 × Fin 3 → ℝ → L2Scalar := fun p s => sl (heatOp (dirD (dirX p.2) fun q => η q p.1)) s with hDdef
  have hDc : ∀ p, Continuous (D p) := fun p => continuous_sl ((h p.1).dirD _).heatOp
  have hD : ∀ s j k, hatL2 (D (j, k) s) =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 (compL2 j (Ψ s)) ξ := fun s j k => by
    simp only [hDdef, hΨ, compL2_ofComp]
    rw [← dirD_heatOp (h j)]
    exact hatL2_sl_dirX (h j).heatOp k s
  set F : ℝ × ℝ → ℝ := fun q => ∑ p : Fin 3 × Fin 3,
    inner ℝ (wP U v p q.2) (heatP (q.1 - Real.exp q.2) (D p q.1)) with hF
  have hFc : Continuous F := continuous_finsetSum _ fun p _ =>
    ((continuous_wP U hv p).comp continuous_snd).inner (continuous_heatP
      (continuous_fst.sub (Real.continuous_exp.comp continuous_snd)) ((hDc p).comp continuous_fst))
  set A : ℝ → ℝ := fun s => ∑ i, inner ℝ (compL2 i u.1) (heatP (s - 1) (sl (heatOp fun p => η p i) s)) with hA
  have hAi : ∀ i : Fin 3, Continuous fun s =>
      inner ℝ (compL2 i u.1) (heatP (s - 1) (sl (heatOp fun p => η p i) s)) := fun i =>
    continuous_const.inner (continuous_heatP (continuous_id.sub continuous_const) (continuous_sl (h i).heatOp))
  have hbdd : ∀ {f : ℝ → ℝ} (a b : ℝ), Continuous f → IntegrableOn f (Set.Ioo a b) := fun a b hf =>
    (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hIc : Continuous fun s => inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1)))) (Ψ s) := by
    simp only [inner_eq_sum_compL2, hΨ, compL2_ofComp]
    exact continuous_finsetSum _ fun i _ => ((compL2 i).continuous.comp (continuous_dil continuous_inv_sqrt_max
      inv_sqrt_max_pos (hv.comp continuous_log_max))).inner (continuous_sl (h i).heatOp)
  -- the Duhamel formula
  have hduh : ∀ s ∈ Set.Ioo 1 S, inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1)))) (Ψ s) - A s =
      ∫ r in Set.Ioo 0 (Real.log s), F (s, r) := fun s hs => by
    have hlog : 0 < Real.log s := Real.log_pos hs.1
    have e1 := duhamel_pair hU hC hUC hT hV u hs.1 (divFree_heatOp h1 h2 hdiv s) (D := fun j k => D (j, k) s) (hD s)
    have e2 : inner ℝ (heatV (s - 1) u.1) (Ψ s) = A s := by
      rw [inner_eq_sum_compL2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [compL2_heatV, inner_mult_heatSym (by linarith [hs.1]), heatP_of_nonneg (by linarith [hs.1])]
      simp only [hΨ, compL2_ofComp]
    have e3 : v (Real.log (max s 1)) = (T (Real.log s) u).1 := by
      rw [hvdef]; simp only; rw [max_eq_left hs.1.le, max_eq_left hlog.le]
    rw [e3, max_eq_left hs.1.le, e1, e2, add_sub_cancel_left]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [hF]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    simp only [wP, hvdef]
    rw [max_eq_left hr.1.le]
  -- the free part vanishes
  have hA0 : ∫ s in Set.Ioo 1 S, A s = 0 := by
    simp only [hA]
    rw [integral_finsetSum _ fun i _ => hbdd 1 S (hAi i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_heat_test (h i) hS.le (fun x => by rw [hSS]; rfl), sl_eq_zero (h i) (fun x => by rw [h1S]; rfl),
      inner_zero_right, neg_zero]
  -- the inner integral in the drift part
  have hin : ∀ r ∈ Set.Ioo 0 (Real.log S), ∫ s in Set.Ioo (Real.exp r) S, F (s, r) =
      -(Real.exp r * ∑ p : Fin 3 × Fin 3, inner ℝ (gP U v p (Real.exp r))
        (sl (dirD (dirX p.2) fun q => η q p.1) (Real.exp r))) := fun r hr => by
    have hrS : Real.exp r ≤ S := ((Real.lt_log_iff_exp_lt (by linarith)).1 hr.2).le
    have hFi : ∀ p : Fin 3 × Fin 3, Continuous fun s =>
        inner ℝ (wP U v p r) (heatP (s - Real.exp r) (D p s)) := fun p =>
      continuous_const.inner (continuous_heatP (continuous_id.sub continuous_const) (hDc p))
    simp only [hF]
    rw [integral_finsetSum _ fun p _ => hbdd _ S (hFi p), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hz : ∀ x, dirD (dirX p.2) (fun q => η q p.1) (S, x) = 0 := fun x => by
      rw [← partialDerivScalar_slice (h p.1)]
      have : (fun y => η (S, y) p.1) = fun _ => 0 := funext fun y => by rw [hSS]; rfl
      rw [this]; unfold partialDerivScalar; rw [fderiv_fun_const]; rfl
    refine (integral_heat_test ((h p.1).dirD (dirX p.2)) hrS hz (wP U v p r)).trans ?_
    rw [wP_eq_gP U v p hr.1.le, real_inner_smul_left]
  have hHc : Continuous fun s => ∑ p : Fin 3 × Fin 3, inner ℝ (gP U v p s) (sl (dirD (dirX p.2) fun q => η q p.1) s) :=
    continuous_finsetSum _ fun p _ => (continuous_gP U hv p).inner (continuous_sl ((h p.1).dirD _))
  have hsub : ∫ s in Set.Ioo 1 S, (inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1)))) (Ψ s) - A s) =
      ∫ s in Set.Ioo 1 S, inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1)))) (Ψ s) := by
    rw [integral_sub (hbdd 1 S hIc) (hbdd 1 S (continuous_finsetSum _ fun i _ => hAi i)), hA0, sub_zero]
  change ∫ s in Set.Ioo 1 S, inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1)))) (Ψ s) = _
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioo hduh, integral_triangle hFc S,
    setIntegral_congr_fun measurableSet_Ioo hin, integral_neg, integral_exp_subst hHc hS]

/-- The Volterra solution solves the linearized equation in physical variables. -/
theorem satisfiesForcedHeatEq_volterra (u : EnergySpace) (S : ℝ) (hS : 1 < S) :
    SatisfiesForcedHeatEq 1 S (fun s y i k =>
        outerProd ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) i k +
        outerProd ((Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • y)) ((Real.sqrt s)⁻¹ • U ((Real.sqrt s)⁻¹ • y)) i k)
      (fun s x => (Real.sqrt s)⁻¹ • (T (Real.log s) u).1 ((Real.sqrt s)⁻¹ • x)) := by
  have hpos : ∀ s ∈ Set.Icc 1 S, 0 < (Real.sqrt s)⁻¹ := fun s hs =>
    inv_pos.2 (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hs.1))
  refine ⟨fun s _ R _ => (memLp_dil (Real.sqrt s)⁻¹ (T (Real.log s) u).1).restrict _, fun s hs φ hφ => ?_, ?_⟩
  · rw [← isWeaklyDivFree_dil (hpos s hs) (T (Real.log s) u).2 φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [dil_ae (Real.sqrt s)⁻¹ (T (Real.log s) u).1] with y hy
    rw [hy]
  intro η h1 h2 hsupp hdiv
  have hout : ∀ s, s ∉ Set.Ioo 1 S → ∀ x, η (s, x) = 0 := fun s hs x =>
    image_eq_zero_of_notMem_tsupport fun hx => hs (hsupp hx).1
  have h := isTest_comp h1 h2
  set v : ℝ → L2Field := fun r => (T (max r 0) u).1 with hvdef
  have hv : Continuous v := continuous_state hT u
  have key := integral_pairing hU hC hUC hT hV u hS h1 h2 (hout 1 (by simp)) (hout S (by simp)) hdiv
  have hbdd : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f (Set.Ioo 1 S) := fun hf =>
    (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hIc : Continuous fun s => inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1))))
      (ofComp fun i => sl (heatOp fun p => η p i) s) := by
    simp only [inner_eq_sum_compL2, compL2_ofComp]
    exact continuous_finsetSum _ fun i _ => ((compL2 i).continuous.comp (continuous_dil continuous_inv_sqrt_max
      inv_sqrt_max_pos (hv.comp continuous_log_max))).inner (continuous_sl (h i).heatOp)
  have hHc : Continuous fun s => ∑ p : Fin 3 × Fin 3, inner ℝ (gP U v p s) (sl (dirD (dirX p.2) fun q => η q p.1) s) :=
    continuous_finsetSum _ fun p _ => (continuous_gP U hv p).inner (continuous_sl ((h p.1).dirD _))
  have hIn : Continuous fun s => -inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1))))
      (ofComp fun i => sl (heatOp fun p => η p i) s) := hIc.neg
  rw [setIntegral_congr_fun (g := fun s => -inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1))))
      (ofComp fun i => sl (heatOp fun p => η p i) s) -
      ∑ p : Fin 3 × Fin 3, inner ℝ (gP U v p s) (sl (dirD (dirX p.2) fun q => η q p.1) s)) measurableSet_Ioo,
    integral_sub (hbdd hIn) (hbdd hHc), integral_neg]
  · have key' : ∫ s in Set.Ioo 1 S, inner ℝ (dil (Real.sqrt (max s 1))⁻¹ (v (Real.log (max s 1))))
      (ofComp fun i => sl (heatOp fun p => η p i) s) = _ := key
    rw [key', neg_neg, sub_self]
  intro s hs
  have hlog : 0 < Real.log s := Real.log_pos hs.1
  have hs' : 0 < (Real.sqrt s)⁻¹ := hpos s ⟨hs.1.le, hs.2.le⟩
  have hvs : v (Real.log s) = (T (Real.log s) u).1 := by rw [hvdef]; simp only; rw [max_eq_left hlog.le]
  simp only [gP]
  rw [max_eq_left hs.1.le, hvs]
  set a : ℝ := (Real.sqrt s)⁻¹ with ha
  set w : L2Field := (T (Real.log s) u).1 with hw
  exact integral_slice hU hC hUC h1 h2 hs' w s

end Equation

end NavierStokesPrevalence.HeatDrift
