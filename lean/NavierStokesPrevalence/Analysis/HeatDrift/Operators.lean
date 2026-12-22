-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.HeatDrift.Compact
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatDrift

open scoped BigOperators ContDiff ENNReal ComplexConjugate
open MeasureTheory Filter Topology

/-! # The free semigroup and the drift kernel on `L²(ℝ³; ℝ³)` -/

/-! ## Vector fields from components -/

theorem L2Field_ext {u v : L2Field} (h : ∀ i, compL2 i u = compL2 i v) : u = v := by
  rw [← ofComp_compL2 u, ← ofComp_compL2 v, funext h]

/-- The vector field `f e_i`. -/
noncomputable def injL2 (i : Fin 3) : L2Scalar →L[ℝ] L2Field :=
  (ContinuousLinearMap.toSpanSingleton ℝ (basis3 i)).compLpL 2 volume

theorem compL2_injL2 (i j : Fin 3) (f : L2Scalar) : compL2 i (injL2 j f) = if i = j then f else 0 := by
  refine Lp.ext ?_
  filter_upwards [compL2_ae i (injL2 j f),
    ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton ℝ (basis3 j)) f,
    Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x h1 h2 h3
  rw [h1]
  change (((ContinuousLinearMap.toSpanSingleton ℝ (basis3 j)).compLp f : L2Field) x) i = _
  rw [h2, ContinuousLinearMap.toSpanSingleton_apply, PiLp.smul_apply, basis3]
  split_ifs with h
  · simp [h]
  · rw [h3]; simp [h]

/-- The operator with the scalar components `A i`. -/
noncomputable def colOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Fin 3 → X →L[ℝ] L2Scalar) :
    X →L[ℝ] L2Field := ∑ i, (injL2 i).comp (A i)

section colOp
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Fin 3 → X →L[ℝ] L2Scalar)

theorem compL2_colOp (i : Fin 3) (u : X) : compL2 i (colOp A u) = A i u := by
  rw [colOp, sum_apply, map_sum]
  simp only [ContinuousLinearMap.comp_apply, compL2_injL2]
  simp

theorem norm_sq_colOp (u : X) : ‖colOp A u‖ ^ 2 = ∑ i, ‖A i u‖ ^ 2 := by
  rw [norm_sq_eq_sum_compL2]; simp only [compL2_colOp]

theorem norm_colOp_le {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C) : ‖colOp A‖ ≤ 3 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_colOp]
  have h : ∀ i, ‖A i u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (((A i).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))) 2
  calc ∑ i, ‖A i u‖ ^ 2 ≤ ∑ _i : Fin 3, (C * ‖u‖) ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = 3 * (C * ‖u‖) ^ 2 := by simp
    _ ≤ (3 * C * ‖u‖) ^ 2 := by nlinarith [sq_nonneg (C * ‖u‖)]

theorem isCompactOperator_colOp (h : ∀ i, IsCompactOperator (A i)) : IsCompactOperator (colOp A) := by
  have : (colOp A : X → L2Field) = fun u => ∑ i, injL2 i (A i u) := by
    funext u; rw [colOp, sum_apply]; rfl
  rw [this]
  simp only [Fin.sum_univ_three]
  exact (((h 0).clm_comp (injL2 0)).add ((h 1).clm_comp (injL2 1))).add ((h 2).clm_comp (injL2 2))

theorem tendsto_colOp {ι : Type*} {l : Filter ι} {B : ι → Fin 3 → X →L[ℝ] L2Scalar} {u : X}
    (h : ∀ i, Tendsto (fun j => B j i u) l (𝓝 (A i u))) : Tendsto (fun j => colOp (B j) u) l (𝓝 (colOp A u)) := by
  simp only [colOp, sum_apply, ContinuousLinearMap.comp_apply]
  exact tendsto_finsetSum _ fun i _ => ((injL2 i).continuous.tendsto _).comp (h i)

end colOp

/-! ## The heat semigroup -/

/-- The heat semigroup on vector fields. -/
noncomputable def heatV (t : ℝ) : L2Field →L[ℝ] L2Field := colOp fun i => (mult (heatSym t)).comp (compL2 i)

theorem compL2_heatV (t : ℝ) (i : Fin 3) (u : L2Field) : compL2 i (heatV t u) = mult (heatSym t) (compL2 i u) :=
  compL2_colOp _ i u

theorem heatSym_zero : heatSym 0 = fun _ => 1 := by
  funext ξ; simp [heatSym]

theorem mult_heatSym_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : L2Scalar) :
    mult (heatSym (s + t)) f = mult (heatSym s) (mult (heatSym t) f) := by
  have : heatSym (s + t) = fun ξ => heatSym s ξ * heatSym t ξ := funext (heatSym_add s t)
  rw [this, mult_mul (isSymbol_heatSym hs) (isSymbol_heatSym ht)]; rfl

theorem heatSym_smul (t c : ℝ) : (fun ξ => heatSym t (c • ξ)) = heatSym (c ^ 2 * t) := by
  funext ξ
  unfold heatSym
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 2; ring

theorem heatV_zero (u : L2Field) : heatV 0 u = u := by
  refine L2Field_ext fun i => ?_
  rw [compL2_heatV, heatSym_zero, mult_one]; rfl

theorem heatV_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : L2Field) : heatV (s + t) u = heatV s (heatV t u) := by
  refine L2Field_ext fun i => ?_
  simp only [compL2_heatV, mult_heatSym_add hs ht]

theorem heatV_dil {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (u : L2Field) :
    heatV t (dil c u) = dil c (heatV (c ^ 2 * t) u) := by
  refine L2Field_ext fun i => ?_
  rw [compL2_heatV, compL2_dil i hc.ne', compL2_dil i hc.ne', compL2_heatV, mult_dil (isSymbol_heatSym ht) hc,
    heatSym_smul]

theorem norm_heatV_apply_le {t : ℝ} (ht : 0 ≤ t) (u : L2Field) : ‖heatV t u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq_sum_compL2, norm_sq_eq_sum_compL2 u]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [compL2_heatV]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_mult_le (isSymbol_heatSym ht)) _).trans (one_mul _).le

theorem tendsto_mult_heatSym {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {t : ι → ℝ} {t₀ : ℝ}
    (ht : ∀ᶠ j in l, 0 ≤ t j) (ht₀ : 0 ≤ t₀) (h : Tendsto t l (𝓝 t₀)) (f : L2Scalar) :
    Tendsto (fun j => mult (heatSym (t j)) f) l (𝓝 (mult (heatSym t₀) f)) := by
  refine tendsto_mult (B := 1) (ht.mono fun j hj => isSymbol_heatSym hj) (isSymbol_heatSym ht₀)
    (Eventually.of_forall fun ξ => ?_) f
  have hc : Continuous fun s : ℝ => heatSym s ξ := by unfold heatSym; fun_prop
  exact (hc.tendsto _).comp h

theorem tendsto_heatV {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {t : ι → ℝ} {t₀ : ℝ}
    (ht : ∀ᶠ j in l, 0 ≤ t j) (ht₀ : 0 ≤ t₀) (h : Tendsto t l (𝓝 t₀)) (u : L2Field) :
    Tendsto (fun j => heatV (t j) u) l (𝓝 (heatV t₀ u)) :=
  tendsto_colOp _ fun i => tendsto_mult_heatSym ht ht₀ h (compL2 i u)

/-! ## The drift -/

/-- The vector field `e^{tΔ} ℙ ∂_k (g e_j)`. -/
noncomputable def driftJK (t : ℝ) (j k : Fin 3) : L2Scalar →L[ℝ] L2Field := colOp fun i => mult (driftSym t i j k)

theorem compL2_driftJK (t : ℝ) (i j k : Fin 3) (g : L2Scalar) :
    compL2 i (driftJK t j k g) = mult (driftSym t i j k) g := compL2_colOp _ i g

/-- The entry `U_j u_k + u_j U_k` of the drift tensor. -/
noncomputable def fluxJK (U : Space3 → Space3) (j k : Fin 3) : L2Field →L[ℝ] L2Scalar :=
  (mulB fun y => U y j).comp (compL2 k) + (mulB fun y => U y k).comp (compL2 j)

/-- The operator `u ↦ e^{tΔ} ℙ div (U ⊗ u + u ⊗ U)`. -/
noncomputable def driftV (U : Space3 → Space3) (t : ℝ) : L2Field →L[ℝ] L2Field :=
  ∑ j, ∑ k, (driftJK t j k).comp (fluxJK U j k)

theorem driftV_apply (U : Space3 → Space3) (t : ℝ) (u : L2Field) :
    driftV U t u = ∑ j, ∑ k, driftJK t j k (fluxJK U j k u) := by
  simp only [driftV, sum_apply, ContinuousLinearMap.comp_apply]

theorem heatV_driftJK {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (j k : Fin 3) (g : L2Scalar) :
    heatV s (driftJK t j k g) = driftJK (s + t) j k g := by
  refine L2Field_ext fun i => ?_
  rw [compL2_heatV, compL2_driftJK, compL2_driftJK]
  have : driftSym (s + t) i j k = fun ξ => heatSym s ξ * driftSym t i j k ξ := by
    funext ξ; unfold driftSym; rw [heatSym_add]; ring
  rw [this, mult_mul (isSymbol_heatSym hs) (isSymbol_driftSym ht i j k)]; rfl

theorem heatV_driftV (U : Space3 → Space3) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (u : L2Field) :
    heatV s (driftV U t u) = driftV U (s + t) u := by
  simp only [driftV_apply, map_sum, heatV_driftJK hs ht]

theorem driftSym_smul (t : ℝ) {c : ℝ} (hc : c ≠ 0) (i j k : Fin 3) (ξ : Space3) :
    driftSym t i j k (c • ξ) = c * driftSym (c ^ 2 * t) i j k ξ := by
  have h1 : heatSym t (c • ξ) = heatSym (c ^ 2 * t) ξ := congrFun (heatSym_smul t c) ξ
  have h2 : derivSym k (c • ξ) = c * derivSym k ξ := by
    unfold derivSym; rw [PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  have h3 : leraySym i j (c • ξ) = leraySym i j ξ := by
    unfold leraySym
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 2
    rw [show c * ξ i * (c * ξ j) = c ^ 2 * (ξ i * ξ j) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)
  unfold driftSym
  rw [h1, h2, h3]; ring

theorem driftJK_dil {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (j k : Fin 3) (g : L2Scalar) :
    driftJK t j k (dil c g) = c • dil c (driftJK (c ^ 2 * t) j k g) := by
  have hct : 0 < c ^ 2 * t := by positivity
  refine L2Field_ext fun i => ?_
  rw [compL2_driftJK, map_smul, compL2_dil i hc.ne', compL2_driftJK, mult_dil (isSymbol_driftSym ht i j k) hc,
    ← map_smul]
  congr 1
  refine hatL2_injective (Lp.ext ?_)
  rw [hatL2_smul]
  filter_upwards [hatL2_mult (isSymbol_comp_smul (isSymbol_driftSym ht i j k) c) g,
    hatL2_mult (isSymbol_driftSym hct i j k) g,
    Lp.coeFn_smul (c : ℂ) (hatL2 (mult (driftSym (c ^ 2 * t) i j k) g))] with ξ h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, driftSym_smul t hc.ne', smul_eq_mul, mul_assoc]

/-! ## Bounds and compactness -/

theorem norm_compL2_le (i : Fin 3) (u : L2Field) : ‖compL2 i u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq_sum_compL2 u]
  exact Finset.single_le_sum (f := fun i => ‖compL2 i u‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)

theorem measurable_comp_drift {U : Space3 → Space3} (hU : ContDiff ℝ ∞ U) (j : Fin 3) : Measurable fun y => U y j :=
  ((EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).continuous.comp hU.continuous).measurable

theorem abs_comp_drift_le {U : Space3 → Space3} {C : ℝ} (hUC : ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖)) (j : Fin 3)
    (y : Space3) : |U y j| ≤ C / (1 + ‖y‖) := by
  refine le_trans ?_ (hUC y)
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (U y) j

section Bounds
variable {U : Space3 → Space3} (hU : ContDiff ℝ ∞ U) {C : ℝ} (hC : 0 < C) (hUC : ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖))
include hU hC hUC

theorem isBddMeas_drift (j : Fin 3) : IsBddMeas (fun y => U y j) C :=
  ⟨measurable_comp_drift hU j, fun y => (abs_comp_drift_le hUC j y).trans
    (div_le_self hC.le (by linarith [norm_nonneg y]))⟩

theorem norm_fluxJK_le (j k : Fin 3) : ‖fluxJK U j k‖ ≤ 2 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h : ∀ j k : Fin 3, ‖mulB (fun y => U y j) (compL2 k u)‖ ≤ C * ‖u‖ := fun j k =>
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_mulB_le (isBddMeas_drift hU hC hUC j)) _).trans
      (mul_le_mul_of_nonneg_left (norm_compL2_le k u) hC.le)
  calc ‖fluxJK U j k u‖ ≤ ‖mulB (fun y => U y j) (compL2 k u)‖ + ‖mulB (fun y => U y k) (compL2 j u)‖ := norm_add_le _ _
    _ ≤ 2 * C * ‖u‖ := by linarith [h j k, h k j]

theorem norm_driftV_le {t : ℝ} (ht : 0 < t) : ‖driftV U t‖ ≤ 108 * C * t ^ (-(1 / 2) : ℝ) := by
  have hpos : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht.le _
  have h : ∀ j k : Fin 3, ‖(driftJK t j k).comp (fluxJK U j k)‖ ≤ 12 * C * t ^ (-(1 / 2) : ℝ) := fun j k => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖driftJK t j k‖ * ‖fluxJK U j k‖ ≤ (3 * (t ^ (-(1 / 2) : ℝ) * 2)) * (2 * C) :=
          mul_le_mul (norm_colOp_le _ (by positivity) fun i => norm_mult_le (isSymbol_driftSym ht i j k))
            (norm_fluxJK_le hU hC hUC j k) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc ‖driftV U t‖ ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖(driftJK t j k).comp (fluxJK U j k)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, 12 * C * t ^ (-(1 / 2) : ℝ) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h j k
    _ = _ := by simp; ring

theorem isCompactOperator_driftV {t : ℝ} (ht : 0 < t) : IsCompactOperator (driftV U t) := by
  have hd : ∀ i j k l : Fin 3, IsCompactOperator ((mult (driftSym t i j k)).comp (mulB fun y => U y l)) := fun i j k l =>
    isCompactOperator_drift ht i j k (measurable_comp_drift hU l) hC.le (abs_comp_drift_le hUC l)
  have hjk : ∀ j k : Fin 3, IsCompactOperator ((driftJK t j k).comp (fluxJK U j k)) := fun j k => by
    have e : (driftJK t j k).comp (fluxJK U j k) = colOp fun i => (mult (driftSym t i j k)).comp (fluxJK U j k) := by
      ext1 u
      refine L2Field_ext fun i => ?_
      rw [compL2_colOp, ContinuousLinearMap.comp_apply, compL2_driftJK]; rfl
    rw [e]
    refine isCompactOperator_colOp _ fun i => ?_
    have e2 : ((mult (driftSym t i j k)).comp (fluxJK U j k) : L2Field → L2Scalar) =
        (((mult (driftSym t i j k)).comp (mulB fun y => U y j) : L2Scalar → L2Scalar) ∘ compL2 k) +
        (((mult (driftSym t i j k)).comp (mulB fun y => U y k) : L2Scalar → L2Scalar) ∘ compL2 j) := by
      funext u
      simp only [fluxJK, ContinuousLinearMap.comp_apply, add_apply, map_add, Pi.add_apply, Function.comp_apply]
    rw [e2]
    exact ((hd i j k j).comp_clm (compL2 k)).add ((hd i j k k).comp_clm (compL2 j))
  have e : (driftV U t : L2Field → L2Field) = fun u => ∑ j, ∑ k, ((driftJK t j k).comp (fluxJK U j k)) u := by
    funext u; rw [driftV_apply]; rfl
  rw [e]
  simp only [Fin.sum_univ_three]
  exact ((((hjk 0 0).add (hjk 0 1)).add (hjk 0 2)).add (((hjk 1 0).add (hjk 1 1)).add (hjk 1 2))).add
    (((hjk 2 0).add (hjk 2 1)).add (hjk 2 2))

end Bounds

/-! ## Solenoidal fields -/

theorem isWeaklyDivFree_heatV {t : ℝ} (ht : 0 ≤ t) {u : L2Field} (hu : IsWeaklyDivFree u) :
    IsWeaklyDivFree (heatV t u) := by
  rw [isWeaklyDivFree_iff] at hu ⊢
  have h : ∀ i, hatL2 (compL2 i (heatV t u)) =ᵐ[volume] fun ξ => heatSym t ξ * hatL2 (compL2 i u) ξ := fun i => by
    rw [compL2_heatV]; exact hatL2_mult (isSymbol_heatSym ht) _
  filter_upwards [hu, eventually_all.2 h] with ξ h1 h2
  simp only [h2]
  rw [← mul_zero (heatSym t ξ), ← h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem isWeaklyDivFree_dil {c : ℝ} (hc : 0 < c) {u : L2Field} (hu : IsWeaklyDivFree u) :
    IsWeaklyDivFree (dil c u) := by
  rw [isWeaklyDivFree_iff] at hu ⊢
  have h : ∀ i, hatL2 (compL2 i (dil c u)) =ᵐ[volume] fun ξ => ((c ^ 2)⁻¹ : ℝ) * hatL2 (compL2 i u) (c⁻¹ • ξ) :=
    fun i => by rw [compL2_dil i hc.ne']; exact hatL2_dil hc _
  filter_upwards [ae_comp_smul (inv_ne_zero hc.ne') hu, eventually_all.2 h] with ξ h1 h2
  simp only [h2]
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [← mul_zero (((c ^ 2)⁻¹ : ℝ) * (c : ℂ)), ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul]
  push_cast
  field_simp

theorem sum_mul_leraySym (j : Fin 3) (ξ : Space3) : ∑ i, (ξ i : ℂ) * leraySym i j ξ = 0 := by
  unfold leraySym
  rw [← Complex.ofReal_zero]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  have hn : ‖ξ‖ ^ 2 = ∑ i, ξ i ^ 2 := EuclideanSpace.real_norm_sq_eq ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have h0 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sub_eq_zero]
    have : ∑ i, ξ i * (ξ i * ξ j / ‖ξ‖ ^ 2) = (∑ i, ξ i ^ 2) * (ξ j / ‖ξ‖ ^ 2) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← hn]; field_simp

theorem isWeaklyDivFree_driftJK {t : ℝ} (ht : 0 < t) (j k : Fin 3) (g : L2Scalar) :
    IsWeaklyDivFree (driftJK t j k g) := by
  rw [isWeaklyDivFree_iff]
  have h : ∀ i, hatL2 (compL2 i (driftJK t j k g)) =ᵐ[volume] fun ξ => driftSym t i j k ξ * hatL2 g ξ := fun i => by
    rw [compL2_driftJK]; exact hatL2_mult (isSymbol_driftSym ht i j k) _
  filter_upwards [eventually_all.2 h] with ξ h2
  simp only [h2]
  rw [← mul_zero (heatSym t ξ * derivSym k ξ * hatL2 g ξ), ← sum_mul_leraySym j ξ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold driftSym; ring

theorem isWeaklyDivFree_driftV (U : Space3 → Space3) {t : ℝ} (ht : 0 < t) (u : L2Field) :
    IsWeaklyDivFree (driftV U t u) := by
  rw [driftV_apply]
  exact Submodule.sum_mem SolenoidalSubmodule fun j _ => Submodule.sum_mem SolenoidalSubmodule fun k _ =>
    isWeaklyDivFree_driftJK ht j k _

theorem isClosed_solenoidalSubmodule : IsClosed (SolenoidalSubmodule : Set L2Field) := by
  have : (SolenoidalSubmodule : Set L2Field) =
      ⋂ (φ : Space3 → ℝ) (_ : IsSmoothCompactScalar φ), {u : L2Field | ∫ x : Space3, inner ℝ (u x) (gradScalar φ x) = 0} := by
    ext u; simp only [Set.mem_iInter]; rfl
  rw [this]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => ?_
  have hg : MemLp (gradScalar φ) 2 volume :=
    (continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
  have e : ∀ u : L2Field, ∫ x : Space3, inner ℝ (u x) (gradScalar φ x) = inner ℝ u (hg.toLp _) := fun u => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  simp only [e]
  exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

theorem completeSpace_energySpace : CompleteSpace EnergySpace :=
  isClosed_solenoidalSubmodule.completeSpace_coe

/-! ## The operators on the energy space -/

/-- The restriction of an operator to solenoidal fields. -/
noncomputable def restrH (A : L2Field →L[ℝ] L2Field) (h : ∀ u, IsWeaklyDivFree u → IsWeaklyDivFree (A u)) :
    EnergySpace →L[ℝ] EnergySpace :=
  (A.comp SolenoidalSubmodule.subtypeL).codRestrict SolenoidalSubmodule fun u => h _ u.2

theorem exp_sub_one_nonneg {τ : ℝ} (h : 0 ≤ τ) : 0 ≤ Real.exp τ - 1 := by linarith [Real.one_le_exp h]
theorem exp_sub_one_pos {τ : ℝ} (h : 0 < τ) : 0 < Real.exp τ - 1 := by linarith [Real.one_lt_exp_iff.2 h]

/-- The free similarity semigroup `T₀(τ) f = e^{τ/2} (e^{(e^τ-1)Δ} f)(e^{τ/2} ·)`. -/
noncomputable def freeT (τ : ℝ) : EnergySpace →L[ℝ] EnergySpace :=
  if h : 0 ≤ τ then restrH ((dil (Real.exp (τ / 2))).comp (heatV (Real.exp τ - 1))) fun _ hu =>
    isWeaklyDivFree_dil (Real.exp_pos _) (isWeaklyDivFree_heatV (exp_sub_one_nonneg h) hu) else 0

/-- The drift kernel `K(h) f = T₀(h) ℙ div (U ⊗ f + f ⊗ U)`. -/
noncomputable def driftK (U : Space3 → Space3) (h : ℝ) : EnergySpace →L[ℝ] EnergySpace :=
  if hh : 0 < h then restrH ((dil (Real.exp (h / 2))).comp (driftV U (Real.exp h - 1))) fun u _ =>
    isWeaklyDivFree_dil (Real.exp_pos _) (isWeaklyDivFree_driftV U (exp_sub_one_pos hh) u) else 0

theorem freeT_coe {τ : ℝ} (h : 0 ≤ τ) (u : EnergySpace) :
    (freeT τ u).1 = dil (Real.exp (τ / 2)) (heatV (Real.exp τ - 1) u.1) := by rw [freeT, dite_eq_left h]; rfl

theorem driftK_coe (U : Space3 → Space3) {h : ℝ} (hh : 0 < h) (u : EnergySpace) :
    (driftK U h u).1 = dil (Real.exp (h / 2)) (driftV U (Real.exp h - 1) u.1) := by rw [driftK, dite_eq_left hh]; rfl

theorem freeT_zero : freeT 0 = ContinuousLinearMap.id ℝ EnergySpace := by
  ext1 u
  refine Subtype.ext ?_
  rw [freeT_coe le_rfl]
  simp only [zero_div, Real.exp_zero, sub_self, dil_one, heatV_zero]; rfl

theorem dil_heat_dil {s t : ℝ} (hs : 0 ≤ s) (w : L2Field) :
    dil (Real.exp (s / 2)) (heatV (Real.exp s - 1) (dil (Real.exp (t / 2)) w)) =
      dil (Real.exp ((s + t) / 2)) (heatV (Real.exp t * (Real.exp s - 1)) w) := by
  rw [heatV_dil (exp_sub_one_nonneg hs) (Real.exp_pos _), dil_dil (Real.exp_pos _).ne', ← Real.exp_add, ← add_div]
  congr 3
  rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

theorem freeT_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : freeT (s + t) = (freeT s).comp (freeT t) := by
  ext1 u
  refine Subtype.ext ?_
  rw [ContinuousLinearMap.comp_apply, freeT_coe hs, freeT_coe ht, freeT_coe (add_nonneg hs ht), dil_heat_dil hs,
    ← heatV_add (mul_nonneg (Real.exp_pos _).le (exp_sub_one_nonneg hs)) (exp_sub_one_nonneg ht)]
  congr 3
  rw [Real.exp_add]; ring

theorem driftK_add (U : Space3 → Space3) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    driftK U (s + t) = (freeT s).comp (driftK U t) := by
  ext1 u
  refine Subtype.ext ?_
  rw [ContinuousLinearMap.comp_apply, freeT_coe hs, driftK_coe U ht, driftK_coe U (by linarith), dil_heat_dil hs,
    heatV_driftV U (mul_nonneg (Real.exp_pos _).le (exp_sub_one_nonneg hs)) (exp_sub_one_pos ht)]
  congr 3
  rw [Real.exp_add]; ring

theorem sqrt_abs_exp (τ : ℝ) : Real.sqrt |Real.exp (τ / 2)|⁻¹ = Real.exp (-τ / 4) := by
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_neg, Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1; ring

theorem norm_freeT_le {τ : ℝ} (h : 0 ≤ τ) : ‖freeT τ‖ ≤ Real.exp (-τ / 4) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun u => ?_
  change ‖(freeT τ u).1‖ ≤ _ * ‖u.1‖
  rw [freeT_coe h, norm_dil_apply, sqrt_abs_exp]
  exact mul_le_mul_of_nonneg_left (norm_heatV_apply_le (exp_sub_one_nonneg h) _) (Real.exp_pos _).le

theorem norm_freeT_le_one {τ : ℝ} (h : 0 ≤ τ) : ‖freeT τ‖ ≤ 1 :=
  (norm_freeT_le h).trans (Real.exp_le_one_iff.2 (by linarith))

theorem continuousOn_freeT (u : EnergySpace) : ContinuousOn (fun τ : ℝ => freeT τ u) (Set.Ici 0) := by
  intro τ₀ hτ₀
  have hτ₀' : 0 ≤ τ₀ := hτ₀
  have hmem : ∀ᶠ τ in 𝓝[Set.Ici 0] τ₀, 0 ≤ τ := self_mem_nhdsWithin
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[Set.Ici 0] τ₀) (𝓝 τ₀) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_subtype_rng.2 ?_
  change Tendsto (fun τ => (freeT τ u).1) _ (𝓝 (freeT τ₀ u).1)
  rw [freeT_coe hτ₀']
  have hc1 : Continuous fun τ : ℝ => Real.exp τ - 1 := by fun_prop
  have hc2 : Continuous fun τ : ℝ => Real.exp (τ / 2) := by fun_prop
  have h1 := tendsto_heatV (hmem.mono fun τ hτ => exp_sub_one_nonneg hτ) (exp_sub_one_nonneg hτ₀')
    ((hc1.tendsto τ₀).comp hid) u.1
  have h2 := tendsto_dil (Real.exp_pos (τ₀ / 2)) ((hc2.tendsto τ₀).comp hid) (heatV (Real.exp τ₀ - 1) u.1)
  have h3 := tendsto_clm_apply_of_bdd (M := 1) (A := fun τ : ℝ => (dil (Real.exp (τ / 2)) : L2Field →L[ℝ] L2Field))
    (hmem.mono fun τ hτ => (norm_dil_le _).trans (by
      rw [sqrt_abs_exp]; exact Real.exp_le_one_iff.2 (by linarith))) h2 h1
  exact h3.congr' (hmem.mono fun τ hτ => (freeT_coe hτ u).symm)

section DriftK
variable {U : Space3 → Space3} (hU : ContDiff ℝ ∞ U) {C : ℝ} (hC : 0 < C) (hUC : ∀ y : Space3, ‖U y‖ ≤ C / (1 + ‖y‖))
include hU hC hUC

theorem norm_driftK_le {h : ℝ} (hh : 0 < h) :
    ‖driftK U h‖ ≤ 108 * C * Real.exp (-h / 4) * (Real.exp h - 1) ^ (-(1 : ℝ) / 2) := by
  have hpos := exp_sub_one_pos hh
  have hr : 0 ≤ (Real.exp h - 1) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hpos.le _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖(driftK U h u).1‖ ≤ _ * ‖u.1‖
  rw [driftK_coe U hh, norm_dil_apply, sqrt_abs_exp]
  have h1 := (driftV U (Real.exp h - 1)).le_of_opNorm_le (norm_driftV_le hU hC hUC hpos) u.1
  calc Real.exp (-h / 4) * ‖driftV U (Real.exp h - 1) u.1‖
      ≤ Real.exp (-h / 4) * (108 * C * (Real.exp h - 1) ^ (-(1 / 2) : ℝ) * ‖u.1‖) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring]; ring

theorem isCompactOperator_driftK {h : ℝ} (hh : 0 < h) : IsCompactOperator (driftK U h) := by
  rw [driftK, dite_eq_left hh]
  have h1 : IsCompactOperator (((dil (Real.exp (h / 2))).comp (driftV U (Real.exp h - 1))).comp
      SolenoidalSubmodule.subtypeL) :=
    ((isCompactOperator_driftV hU hC hUC (exp_sub_one_pos hh)).clm_comp (dil (Real.exp (h / 2)))).comp_clm
      SolenoidalSubmodule.subtypeL
  exact h1.codRestrict (V := SolenoidalSubmodule) _ isClosed_solenoidalSubmodule

theorem continuousOn_driftK : ContinuousOn (driftK U) (Set.Ioi 0) := by
  intro h₀ hh₀
  have hpos : 0 < h₀ := hh₀
  refine ContinuousAt.continuousWithinAt ?_
  have hnear : ∀ᶠ h in 𝓝 h₀, h₀ / 2 < h := eventually_gt_nhds (by linarith)
  have e : ∀ h, h₀ / 2 < h → driftK U h = (freeT (h - h₀ / 2)).comp (driftK U (h₀ / 2)) := fun h hh => by
    rw [← driftK_add U (by linarith) (by linarith), sub_add_cancel]
  change Tendsto (driftK U) (𝓝 h₀) (𝓝 (driftK U h₀))
  rw [e h₀ (by linarith)]
  have hsub : Tendsto (fun h : ℝ => h - h₀ / 2) (𝓝 h₀) (𝓝[Set.Ici 0] (h₀ - h₀ / 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_id.sub continuous_const).tendsto _, ?_⟩
    filter_upwards [hnear] with h hh
    exact Set.mem_Ici.2 (by linarith)
  refine Tendsto.congr' (hnear.mono fun h hh => (e h hh).symm) ?_
  refine tendsto_comp_compact (M := 1) (hnear.mono fun h hh => norm_freeT_le_one (by linarith)) (fun y => ?_)
    (isCompactOperator_driftK hU hC hUC (by linarith))
  exact (continuousOn_freeT y (h₀ - h₀ / 2) (Set.mem_Ici.2 (by linarith))).tendsto.comp hsub

end DriftK

end NavierStokesPrevalence.HeatDrift
