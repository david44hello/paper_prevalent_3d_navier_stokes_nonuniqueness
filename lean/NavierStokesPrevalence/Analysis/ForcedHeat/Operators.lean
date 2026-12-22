-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.ForcedHeat.Abstract
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ForcedHeat

open scoped BigOperators ContDiff ENNReal Topology ComplexConjugate
open MeasureTheory Filter

/-! # The gradient on `H` as a system of bounded frequency truncations -/

/-! ## Multipliers on vector fields -/

theorem ext_compL2 {u v : L2Field} (h : ∀ i, compL2 i u = compL2 i v) : u = v := by
  rw [← ofComp_compL2 u, ← ofComp_compL2 v]
  simp_rw [h]

/-- The vector field with the single component `f` in the direction `i`. -/
noncomputable def embL2 (i : Fin 3) : L2Scalar →L[ℝ] L2Field :=
  (ContinuousLinearMap.toSpanSingleton ℝ (basis3 i)).compLpL 2 volume

theorem compL2_embL2 (i j : Fin 3) (f : L2Scalar) : compL2 i (embL2 j f) = if i = j then f else 0 := by
  have h1 : ∀ x : Space3, (ContinuousLinearMap.toSpanSingleton ℝ (basis3 j) (f x)) i = if i = j then f x else 0 := by
    intro x
    simp [basis3]
  refine Lp.ext ?_
  have h2 : (embL2 j f : Space3 → Space3) =ᵐ[volume] fun x =>
      ContinuousLinearMap.toSpanSingleton ℝ (basis3 j) (f x) := ContinuousLinearMap.coeFn_compLpL _ _
  split_ifs with hij
  · filter_upwards [compL2_ae i (embL2 j f), h2] with x h3 h4
    rw [h3, h4, h1, ite_eq_left hij]
  · filter_upwards [compL2_ae i (embL2 j f), h2, Lp.coeFn_zero ℝ 2 (volume : Measure Space3)] with x h3 h4 h5
    rw [h3, h4, h1, ite_eq_right hij, h5, Pi.zero_apply]

/-- The operator on vector fields with a matrix of symbols. -/
noncomputable def matMult (m : Fin 3 → Fin 3 → Space3 → ℂ) : L2Field →L[ℝ] L2Field :=
  ∑ i, ∑ j, (embL2 i).comp ((mult (m i j)).comp (compL2 j))

/-- The operator on vector fields with a scalar symbol. -/
noncomputable def fieldMult (m : Space3 → ℂ) : L2Field →L[ℝ] L2Field :=
  ∑ i, (embL2 i).comp ((mult m).comp (compL2 i))

theorem compL2_matMult (m : Fin 3 → Fin 3 → Space3 → ℂ) (u : L2Field) (i : Fin 3) :
    compL2 i (matMult m u) = ∑ j, mult (m i j) (compL2 j u) := by
  have h : matMult m u = ∑ l, ∑ j, embL2 l (mult (m l j) (compL2 j u)) := by
    simp [matMult]
  rw [h, map_sum]
  simp_rw [map_sum, compL2_embL2]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [hl.symm]
  · simp

theorem compL2_fieldMult (m : Space3 → ℂ) (u : L2Field) (i : Fin 3) :
    compL2 i (fieldMult m u) = mult m (compL2 i u) := by
  have h : fieldMult m u = ∑ l, embL2 l (mult m (compL2 l u)) := by
    simp [fieldMult]
  rw [h, map_sum]
  simp_rw [compL2_embL2]
  simp

theorem mult_mult {m n : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hn : IsSymbol n B') (f : L2Scalar) :
    mult m (mult n f) = mult (fun ξ => m ξ * n ξ) f := by
  rw [mult_mul hm hn]
  rfl

theorem mult_comm_apply {m n : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hn : IsSymbol n B') (f : L2Scalar) :
    mult m (mult n f) = mult n (mult m f) := by
  rw [mult_mult hm hn, mult_mult hn hm]
  simp_rw [mul_comm]

theorem fieldMult_fieldMult {m n : Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B) (hn : IsSymbol n B') (u : L2Field) :
    fieldMult m (fieldMult n u) = fieldMult (fun ξ => m ξ * n ξ) u := by
  refine ext_compL2 fun i => ?_
  rw [compL2_fieldMult, compL2_fieldMult, compL2_fieldMult, mult_mult hm hn]

theorem fieldMult_matMult {m : Space3 → ℂ} {n : Fin 3 → Fin 3 → Space3 → ℂ} {B B' : ℝ} (hm : IsSymbol m B)
    (hn : ∀ i j, IsSymbol (n i j) B') (u : L2Field) :
    fieldMult m (matMult n u) = matMult n (fieldMult m u) := by
  refine ext_compL2 fun i => ?_
  rw [compL2_fieldMult, compL2_matMult, compL2_matMult, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [compL2_fieldMult, mult_comm_apply hm (hn i j)]

theorem inner_fieldMult {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B) (u w : L2Field) :
    inner ℝ (fieldMult m u) w = inner ℝ u (fieldMult (fun ξ => conj (m ξ)) w) := by
  rw [inner_eq_sum_compL2, inner_eq_sum_compL2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [compL2_fieldMult, compL2_fieldMult, inner_mult hm]

theorem norm_fieldMult_le {m : Space3 → ℂ} (hm : IsSymbol m 1) (u : L2Field) : ‖fieldMult m u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq_sum_compL2, norm_sq_eq_sum_compL2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [compL2_fieldMult]
  have h := (mult m).le_of_opNorm_le (norm_mult_le hm) (compL2 i u)
  rw [one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-! ## Transforms of sums, and equality from transforms -/

theorem hatL2_sum_three (f : Fin 3 → L2Scalar) : hatL2 (∑ j, f j) =ᵐ[volume] fun ξ => ∑ j, hatL2 (f j) ξ := by
  rw [Fin.sum_univ_three, hatL2_add, hatL2_add]
  filter_upwards [Lp.coeFn_add (hatL2 (f 0) + hatL2 (f 1)) (hatL2 (f 2)), Lp.coeFn_add (hatL2 (f 0)) (hatL2 (f 1))]
    with ξ h1 h2
  rw [h1, Pi.add_apply, h2, Pi.add_apply, Fin.sum_univ_three]

theorem eq_of_hatL2_ae {f g : L2Scalar} (h : hatL2 f =ᵐ[volume] hatL2 g) : f = g :=
  hatL2_injective (Lp.ext h)

/-! ## The frequency cutoff -/

open Classical in
/-- The symbol of the projection to the frequencies `|ξ| ≤ n`. -/
noncomputable def cutSym (n : ℕ) (ξ : Space3) : ℂ := if ‖ξ‖ ≤ n then 1 else 0

theorem isSymbol_cutSym (n : ℕ) : IsSymbol (cutSym n) 1 := by
  refine ⟨?_, fun ξ => ?_, fun ξ => ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const
  · unfold cutSym
    split_ifs <;> simp
  · unfold cutSym
    rw [norm_neg]
    split_ifs <;> simp

theorem norm_derivSym (k : Fin 3) (ξ : Space3) : ‖derivSym k ξ‖ = 2 * Real.pi * |ξ k| := by
  simp [derivSym, abs_of_pos Real.pi_pos]

theorem measurable_derivSym (k : Fin 3) : Measurable (derivSym k) := by
  unfold derivSym
  fun_prop

theorem derivSym_neg (k : Fin 3) (ξ : Space3) : derivSym k (-ξ) = conj (derivSym k ξ) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [derivSym, h2]

theorem isSymbol_cut_deriv (n : ℕ) (k : Fin 3) :
    IsSymbol (fun ξ => cutSym n ξ * derivSym k ξ) (2 * Real.pi * n) := by
  refine ⟨(isSymbol_cutSym n).measurable.mul (measurable_derivSym k), fun ξ => ?_, fun ξ => ?_⟩
  · rw [norm_mul, norm_derivSym]
    unfold cutSym
    split_ifs with h
    · have h1 : |ξ k| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ k
      rw [norm_one, one_mul]
      exact mul_le_mul_of_nonneg_left (h1.trans h) (by positivity)
    · rw [norm_zero, zero_mul]
      positivity
  · rw [(isSymbol_cutSym n).herm, derivSym_neg, map_mul]

theorem cutSym_mul_of_le {n m : ℕ} (h : n ≤ m) (ξ : Space3) : cutSym n ξ * cutSym m ξ = cutSym n ξ := by
  unfold cutSym
  split_ifs with h1 h2
  · simp
  · exact absurd (h1.trans (by exact_mod_cast h)) h2
  · simp
  · simp

theorem conj_cutSym (n : ℕ) (ξ : Space3) : conj (cutSym n ξ) = cutSym n ξ := by
  unfold cutSym
  split_ifs <;> simp

theorem cutSym_eventually (ξ : Space3) : ∀ᶠ n : ℕ in atTop, cutSym n ξ = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖ξ‖
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ite_eq_left (hN.trans (by exact_mod_cast hn))

theorem tendsto_fieldMult_cutSym (u : L2Field) : Tendsto (fun n => fieldMult (cutSym n) u) atTop (𝓝 u) := by
  have h1 : ∀ f : L2Scalar, Tendsto (fun n => mult (cutSym n) f) atTop (𝓝 f) := by
    intro f
    have h := tendsto_mult (l := atTop) (m := cutSym) (m₀ := fun _ => 1) (B := 1)
      (Eventually.of_forall isSymbol_cutSym) ⟨measurable_const, by simp, by simp⟩
      (ae_of_all _ fun ξ => tendsto_const_nhds.congr' ((cutSym_eventually ξ).mono fun n hn => hn.symm)) f
    rwa [mult_one] at h
  have h2 : ∀ v : L2Field, v = ∑ i, embL2 i (compL2 i v) := fun v => by
    refine ext_compL2 fun i => ?_
    rw [map_sum]
    simp_rw [compL2_embL2]
    simp
  have h3 : ∀ n, fieldMult (cutSym n) u = ∑ i, embL2 i (mult (cutSym n) (compL2 i u)) := fun n => by
    simp [fieldMult]
  simp_rw [h3]
  conv in 𝓝 u => rw [h2 u]
  exact tendsto_finsetSum _ fun i _ => ((embL2 i).continuous.tendsto _).comp (h1 _)

/-! ## Weak derivatives in terms of the truncations -/

/-- `w` is the weak derivative `∂_k u`, in terms of the transforms. -/
def IsDeriv (k : Fin 3) (u w : L2Field) : Prop :=
  ∀ j, hatL2 (compL2 j w) =ᵐ[volume] fun ξ => derivSym k ξ * hatL2 (compL2 j u) ξ

theorem IsDeriv.fieldMult_eq {k : Fin 3} {u w : L2Field} (h : IsDeriv k u w) (n : ℕ) :
    fieldMult (fun ξ => cutSym n ξ * derivSym k ξ) u = fieldMult (cutSym n) w := by
  refine ext_compL2 fun j => eq_of_hatL2_ae ?_
  rw [compL2_fieldMult, compL2_fieldMult]
  filter_upwards [hatL2_mult (isSymbol_cut_deriv n k) (compL2 j u), hatL2_mult (isSymbol_cutSym n) (compL2 j w), h j]
    with ξ h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

theorem isDeriv_of_fieldMult_eq {k : Fin 3} {u w : L2Field}
    (h : ∀ n, fieldMult (fun ξ => cutSym n ξ * derivSym k ξ) u = fieldMult (cutSym n) w) : IsDeriv k u w := by
  intro j
  have h1 := fun n => hatL2_mult (isSymbol_cut_deriv n k) (compL2 j u)
  have h2 := fun n => hatL2_mult (isSymbol_cutSym n) (compL2 j w)
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with ξ h3 h4
  obtain ⟨n, hn⟩ := (cutSym_eventually ξ).exists
  have h5 := h3 n
  rw [← compL2_fieldMult, h n, compL2_fieldMult, h4 n, hn, one_mul, one_mul] at h5
  exact h5

/-! ## The Leray projection -/

theorem leraySym_eq (i j : Fin 3) (ξ : Space3) : leraySym i j ξ = (if i = j then 1 else 0) + rieszSym i j ξ := by
  unfold leraySym rieszSym
  split_ifs <;> push_cast <;> ring

theorem sum_sq_eq_norm_sq (ξ : Space3) : ∑ i, ξ i * ξ i = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

theorem sum_mul_leraySym (j : Fin 3) (ξ : Space3) : ∑ i, (ξ i : ℂ) * leraySym i j ξ = 0 := by
  have h : ∑ i, ξ i * ((if i = j then 1 else 0) - ξ i * ξ j / ‖ξ‖ ^ 2) = 0 := by
    have h1 : ∑ i, ξ i * ((if i = j then 1 else 0) - ξ i * ξ j / ‖ξ‖ ^ 2) =
        ξ j - (∑ i, ξ i * ξ i) * ξ j / ‖ξ‖ ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, sum_sq_eq_norm_sq]
    by_cases h0 : ξ = 0
    · simp [h0]
    · have : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
      field_simp
      ring
  rw [← Complex.ofReal_zero, ← h, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_mul _ _).symm

theorem leraySym_comm (i j : Fin 3) (ξ : Space3) : leraySym i j ξ = leraySym j i ξ := by
  unfold leraySym
  rw [mul_comm (ξ i)]
  simp_rw [eq_comm (a := i)]

theorem conj_leraySym (i j : Fin 3) (ξ : Space3) : conj (leraySym i j ξ) = leraySym i j ξ := by
  unfold leraySym
  exact Complex.conj_ofReal _

theorem conj_rieszSym (i j : Fin 3) (ξ : Space3) : conj (rieszSym i j ξ) = rieszSym i j ξ := by
  unfold rieszSym
  exact Complex.conj_ofReal _

/-- The Leray projection on `L²`. -/
noncomputable def lerayL : L2Field →L[ℝ] L2Field := matMult leraySym

theorem hatL2_lerayL (u : L2Field) (i : Fin 3) :
    hatL2 (compL2 i (lerayL u)) =ᵐ[volume] fun ξ => ∑ j, leraySym i j ξ * hatL2 (compL2 j u) ξ := by
  rw [lerayL, compL2_matMult]
  filter_upwards [hatL2_sum_three fun j => mult (leraySym i j) (compL2 j u),
    ae_all_iff.2 fun j => hatL2_mult (isSymbol_leraySym i j) (compL2 j u)] with ξ h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => h2 j

theorem isWeaklyDivFree_lerayL (u : L2Field) : IsWeaklyDivFree (lerayL u) := by
  rw [isWeaklyDivFree_iff]
  filter_upwards [ae_all_iff.2 (hatL2_lerayL u)] with ξ h
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_mul_leraySym, zero_mul]
  simp

theorem lerayL_eq_self {u : L2Field} (hu : IsWeaklyDivFree u) : lerayL u = u := by
  refine ext_compL2 fun i => eq_of_hatL2_ae ?_
  filter_upwards [hatL2_lerayL u i, (isWeaklyDivFree_iff u).1 hu] with ξ h1 h2
  rw [h1]
  have h3 : ∀ j, leraySym i j ξ * hatL2 (compL2 j u) ξ =
      (if i = j then hatL2 (compL2 j u) ξ else 0) - (ξ i / ‖ξ‖ ^ 2 : ℂ) * ((ξ j : ℂ) * hatL2 (compL2 j u) ξ) := by
    intro j
    unfold leraySym
    split_ifs <;> push_cast <;> ring
  simp_rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, h2]
  simp

theorem inner_lerayL (u w : L2Field) : inner ℝ (lerayL u) w = inner ℝ u (lerayL w) := by
  rw [inner_eq_sum_compL2, inner_eq_sum_compL2]
  simp_rw [lerayL, compL2_matMult, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [inner_mult (isSymbol_leraySym i j)]
  simp_rw [conj_leraySym, leraySym_comm i j]

theorem IsDeriv.lerayL {k : Fin 3} {u w : L2Field} (h : IsDeriv k u w) :
    IsDeriv k (ForcedHeat.lerayL u) (ForcedHeat.lerayL w) := by
  intro i
  filter_upwards [hatL2_lerayL u i, hatL2_lerayL w i, ae_all_iff.2 h] with ξ h1 h2 h3
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3]
  ring

theorem IsDeriv.isWeaklyDivFree {k : Fin 3} {u w : L2Field} (h : IsDeriv k u w) (hu : IsWeaklyDivFree u) :
    IsWeaklyDivFree w := by
  rw [isWeaklyDivFree_iff] at hu ⊢
  filter_upwards [hu, ae_all_iff.2 h] with ξ h1 h2
  have h3 : ∀ i, (ξ i : ℂ) * hatL2 (compL2 i w) ξ = derivSym k ξ * ((ξ i : ℂ) * hatL2 (compL2 i u) ξ) := fun i => by
    rw [h2]
    ring
  simp_rw [h3, ← Finset.mul_sum, h1, mul_zero]

/-! ## The truncated gradient on `H` -/

theorem isClosed_solenoidal : IsClosed (SolenoidalSubmodule : Set L2Field) := by
  have h : (SolenoidalSubmodule : Set L2Field) = {u : L2Field | lerayL u = u} := by
    ext u
    exact ⟨fun hu => lerayL_eq_self hu, fun hu => by
      have h1 : IsWeaklyDivFree (lerayL u) := isWeaklyDivFree_lerayL u
      rw [show lerayL u = u from hu] at h1
      exact h1⟩
  rw [h]
  exact isClosed_eq lerayL.continuous continuous_id

instance completeSpace_energySpace : CompleteSpace EnergySpace :=
  isClosed_solenoidal.completeSpace_coe

/-- The space of square-integrable gradients. -/
abbrev GradSpace : Type := PiLp 2 fun _ : Fin 3 => L2Field

/-- The gradient truncated to the frequencies `|ξ| ≤ n`. -/
noncomputable def gradTrunc (n : ℕ) : EnergySpace →L[ℝ] GradSpace :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => L2Field).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => (fieldMult fun ξ => cutSym n ξ * derivSym k ξ).comp SolenoidalSubmodule.subtypeL)

theorem gradTrunc_apply (n : ℕ) (u : EnergySpace) (k : Fin 3) :
    gradTrunc n u k = fieldMult (fun ξ => cutSym n ξ * derivSym k ξ) u.1 := rfl

/-- The projection of `GradSpace` to the frequencies `|ξ| ≤ n`. -/
noncomputable def cutGrad (n : ℕ) : GradSpace →L[ℝ] GradSpace :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => L2Field).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => (fieldMult (cutSym n)).comp (PiLp.proj 2 (fun _ : Fin 3 => L2Field) k))

theorem cutGrad_apply (n : ℕ) (y : GradSpace) (k : Fin 3) : cutGrad n y k = fieldMult (cutSym n) (y k) := rfl

theorem isWeaklyDivFree_cut (n : ℕ) {u : L2Field} (hu : IsWeaklyDivFree u) :
    IsWeaklyDivFree (fieldMult (cutSym n) u) := by
  rw [← lerayL_eq_self hu, lerayL, fieldMult_matMult (isSymbol_cutSym n) isSymbol_leraySym]
  exact isWeaklyDivFree_lerayL _

/-- The projection of `H` to the frequencies `|ξ| ≤ n`. -/
noncomputable def cutEnergy (n : ℕ) : EnergySpace →L[ℝ] EnergySpace :=
  ((fieldMult (cutSym n)).comp SolenoidalSubmodule.subtypeL).codRestrict SolenoidalSubmodule
    fun u => isWeaklyDivFree_cut n u.2

theorem cutEnergy_coe (n : ℕ) (u : EnergySpace) : (cutEnergy n u).1 = fieldMult (cutSym n) u.1 := rfl

theorem truncSystem : TruncSystem gradTrunc cutEnergy cutGrad where
  D_P n m hnm x := by
    refine PiLp.ext fun k => ?_
    rw [gradTrunc_apply, gradTrunc_apply, cutEnergy_coe,
      fieldMult_fieldMult (isSymbol_cut_deriv m k) (isSymbol_cutSym n)]
    congr 2
    ext ξ
    calc cutSym m ξ * derivSym k ξ * cutSym n ξ = (cutSym n ξ * cutSym m ξ) * derivSym k ξ := by ring
      _ = _ := by rw [cutSym_mul_of_le hnm ξ]
  Q_D n m hnm x := by
    refine PiLp.ext fun k => ?_
    rw [cutGrad_apply, gradTrunc_apply, gradTrunc_apply,
      fieldMult_fieldMult (isSymbol_cutSym n) (isSymbol_cut_deriv m k)]
    congr 2
    ext ξ
    rw [← mul_assoc, cutSym_mul_of_le hnm ξ]
  Q_idem n y := by
    refine PiLp.ext fun k => ?_
    rw [cutGrad_apply, cutGrad_apply, fieldMult_fieldMult (isSymbol_cutSym n) (isSymbol_cutSym n)]
    simp_rw [cutSym_mul_of_le le_rfl]
  P_symm n x y := by
    change inner ℝ (fieldMult (cutSym n) x.1) y.1 = inner ℝ x.1 (fieldMult (cutSym n) y.1)
    rw [inner_fieldMult (isSymbol_cutSym n)]
    simp_rw [conj_cutSym]
  Q_symm n x y := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cutGrad_apply, cutGrad_apply, inner_fieldMult (isSymbol_cutSym n)]
    simp_rw [conj_cutSym]
  Q_norm n y := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun k _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_fieldMult_le (isSymbol_cutSym n) (y k)) 2
  P_tendsto x := tendsto_subtype_rng.2 (tendsto_fieldMult_cutSym x.1)
  Q_tendsto y := by
    have h : Tendsto (fun n => fun k => fieldMult (cutSym n) (y k)) atTop (𝓝 fun k => y k) :=
      tendsto_pi_nhds.2 fun k => tendsto_fieldMult_cutSym (y k)
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => L2Field).symm.continuous.tendsto _).comp h

/-- The graph of the gradient in terms of the truncations. -/
theorem gradTrunc_eq_iff (u : EnergySpace) (y : GradSpace) :
    (∀ n, gradTrunc n u = cutGrad n y) ↔ ∀ k, IsDeriv k u.1 (y k) := by
  constructor
  · intro h k
    refine isDeriv_of_fieldMult_eq fun n => ?_
    have := congrArg (fun z : GradSpace => z k) (h n)
    exact this
  · intro h n
    refine PiLp.ext fun k => ?_
    exact (h k).fieldMult_eq n

/-- The Leray projection as a map to `H`. -/
noncomputable def lerayE : L2Field →L[ℝ] EnergySpace :=
  lerayL.codRestrict SolenoidalSubmodule isWeaklyDivFree_lerayL

theorem lerayE_coe (u : L2Field) : (lerayE u).1 = lerayL u := rfl

theorem inner_lerayE (v : EnergySpace) (u : L2Field) : inner ℝ v (lerayE u) = inner ℝ v.1 u := by
  change inner ℝ v.1 (lerayL u) = _
  rw [← inner_lerayL, lerayL_eq_self v.2]

/-! ## The pressure -/

/-- The gradient part of the test field pairs with the forcing through the pressure. -/
theorem sum_inner_lerayL_deriv (g : Fin 3 → L2Field) (f : L2Field) (df : Fin 3 → L2Field) (hdf : ∀ k, IsDeriv k f (df k)) :
    ∑ k, inner ℝ (g k) (lerayL (df k)) = ∑ k, inner ℝ (g k) (df k) +
      inner ℝ (doubleRiesz fun i k => compL2 i (g k)) (∑ j, compL2 j (df j)) := by
  have hsym : ∀ i j k : Fin 3, mult (rieszSym i j) (compL2 j (df k)) = mult (rieszSym i k) (compL2 j (df j)) := by
    intro i j k
    refine eq_of_hatL2_ae ?_
    filter_upwards [hatL2_mult (isSymbol_rieszSym i j) (compL2 j (df k)),
      hatL2_mult (isSymbol_rieszSym i k) (compL2 j (df j)), hdf k j, hdf j j] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    unfold rieszSym derivSym
    push_cast
    ring
  have hler : ∀ i k, compL2 i (lerayL (df k)) = compL2 i (df k) + ∑ j, mult (rieszSym i j) (compL2 j (df k)) := by
    intro i k
    have h1 : ∀ j, mult (leraySym i j) (compL2 j (df k)) =
        (if i = j then compL2 j (df k) else 0) + mult (rieszSym i j) (compL2 j (df k)) := by
      intro j
      refine eq_of_hatL2_ae ?_
      rw [hatL2_add]
      filter_upwards [hatL2_mult (isSymbol_leraySym i j) (compL2 j (df k)),
        hatL2_mult (isSymbol_rieszSym i j) (compL2 j (df k)),
        Lp.coeFn_add (hatL2 (if i = j then compL2 j (df k) else 0)) (hatL2 (mult (rieszSym i j) (compL2 j (df k)))),
        Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with ξ h1 h2 h3 h4
      rw [h1, h3, Pi.add_apply, h2, leraySym_eq, add_mul]
      congr 1
      split_ifs
      · rw [one_mul]
      · have h0 : hatL2 0 = 0 := by
          have := hatL2_smul 0 (0 : L2Scalar)
          simpa using this
        rw [h0, h4, zero_mul, Pi.zero_apply]
    rw [lerayL, compL2_matMult]
    simp_rw [h1, Finset.sum_add_distrib]
    simp
  have hleft : ∀ k, inner ℝ (g k) (lerayL (df k)) = inner ℝ (g k) (df k) +
      ∑ i, ∑ j, inner ℝ (compL2 i (g k)) (mult (rieszSym i k) (compL2 j (df j))) := by
    intro k
    rw [inner_eq_sum_compL2, inner_eq_sum_compL2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hler, inner_add_right, inner_sum]
    simp_rw [hsym i _ k]
  have hright : inner ℝ (doubleRiesz fun i k => compL2 i (g k)) (∑ j, compL2 j (df j)) =
      ∑ k, ∑ i, ∑ j, inner ℝ (compL2 i (g k)) (mult (rieszSym i k) (compL2 j (df j))) := by
    unfold doubleRiesz
    rw [sum_inner, Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
      (s' := fun _ => Finset.univ) (by simp)]
    simp_rw [sum_inner, inner_sum, inner_mult (isSymbol_rieszSym _ _), conj_rieszSym]
  rw [hright, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => hleft k

end NavierStokesPrevalence.ForcedHeat
