-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.FredholmRiesz

open Filter Topology Metric

/-! # Complexification of a real Hilbert space and its bounded operators -/

/-- The complexification `H ⊕ i H` of a real vector space `H`. -/
@[ext]
structure Complexify (H : Type*) where
  /-- Real part. -/
  re : H
  /-- Imaginary part. -/
  im : H

namespace Complexify

section AddGroup

variable {H : Type*} [AddCommGroup H]

instance instZero : Zero (Complexify H) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (Complexify H) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance instNeg : Neg (Complexify H) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance instSub : Sub (Complexify H) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩

@[simp] lemma zero_re : (0 : Complexify H).re = 0 := rfl
@[simp] lemma zero_im : (0 : Complexify H).im = 0 := rfl
@[simp] lemma add_re (u v : Complexify H) : (u + v).re = u.re + v.re := rfl
@[simp] lemma add_im (u v : Complexify H) : (u + v).im = u.im + v.im := rfl
@[simp] lemma neg_re (u : Complexify H) : (-u).re = -u.re := rfl
@[simp] lemma neg_im (u : Complexify H) : (-u).im = -u.im := rfl
@[simp] lemma sub_re (u v : Complexify H) : (u - v).re = u.re - v.re := rfl
@[simp] lemma sub_im (u v : Complexify H) : (u - v).im = u.im - v.im := rfl

lemma add_assoc_aux (a b c : Complexify H) : a + b + c = a + (b + c) :=
  Complexify.ext (add_assoc _ _ _) (add_assoc _ _ _)

lemma zero_add_aux (a : Complexify H) : 0 + a = a :=
  Complexify.ext (zero_add _) (zero_add _)

lemma add_zero_aux (a : Complexify H) : a + 0 = a :=
  Complexify.ext (add_zero _) (add_zero _)

lemma neg_add_cancel_aux (a : Complexify H) : -a + a = 0 :=
  Complexify.ext (neg_add_cancel _) (neg_add_cancel _)

lemma add_comm_aux (a b : Complexify H) : a + b = b + a :=
  Complexify.ext (add_comm _ _) (add_comm _ _)

lemma sub_eq_add_neg_aux (a b : Complexify H) : a - b = a + -b :=
  Complexify.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instAddCommGroup : AddCommGroup (Complexify H) where
  add_assoc := add_assoc_aux
  zero_add := zero_add_aux
  add_zero := add_zero_aux
  neg_add_cancel := neg_add_cancel_aux
  add_comm := add_comm_aux
  sub_eq_add_neg := sub_eq_add_neg_aux
  nsmul := nsmulRec
  zsmul := zsmulRec

end AddGroup

section Algebraic

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

instance instSMulComplex : SMul ℂ (Complexify H) :=
  ⟨fun z u => ⟨z.re • u.re - z.im • u.im, z.re • u.im + z.im • u.re⟩⟩

@[simp] lemma complex_smul_re (z : ℂ) (u : Complexify H) :
    (z • u).re = z.re • u.re - z.im • u.im := rfl
@[simp] lemma complex_smul_im (z : ℂ) (u : Complexify H) :
    (z • u).im = z.re • u.im + z.im • u.re := rfl

lemma complex_one_smul (u : Complexify H) : (1 : ℂ) • u = u := by
  ext <;> simp

lemma complex_mul_smul (z w : ℂ) (u : Complexify H) : (z * w) • u = z • w • u := by
  ext <;> simp [Complex.mul_re, Complex.mul_im] <;> module

lemma complex_smul_zero (z : ℂ) : z • (0 : Complexify H) = 0 := by
  ext <;> simp

lemma complex_smul_add (z : ℂ) (u v : Complexify H) : z • (u + v) = z • u + z • v := by
  ext <;> simp <;> module

lemma complex_add_smul (z w : ℂ) (u : Complexify H) : (z + w) • u = z • u + w • u := by
  ext <;> simp <;> module

lemma complex_zero_smul (u : Complexify H) : (0 : ℂ) • u = 0 := by
  ext <;> simp

instance instModuleComplex : Module ℂ (Complexify H) where
  one_smul := complex_one_smul
  mul_smul := complex_mul_smul
  smul_zero := complex_smul_zero
  smul_add := complex_smul_add
  add_smul := complex_add_smul
  zero_smul := complex_zero_smul

end Algebraic

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Complex sesquilinear inner product on `Complexify H` (conjugate-linear in the first argument,
linear in the second). -/
noncomputable def cInner (u v : Complexify H) : ℂ :=
  ((inner ℝ u.re v.re + inner ℝ u.im v.im : ℝ) : ℂ) +
    ((inner ℝ u.re v.im - inner ℝ u.im v.re : ℝ) : ℂ) * Complex.I

@[simp] lemma cInner_re (u v : Complexify H) :
    (cInner u v).re = inner ℝ u.re v.re + inner ℝ u.im v.im := by
  simp [cInner]

@[simp] lemma cInner_im (u v : Complexify H) :
    (cInner u v).im = inner ℝ u.re v.im - inner ℝ u.im v.re := by
  simp [cInner]

lemma cInner_conj_symm (u v : Complexify H) :
    starRingEnd ℂ (cInner v u) = cInner u v := by
  apply Complex.ext
  · simp [real_inner_comm]
  · simp [real_inner_comm]

lemma cInner_re_nonneg (u : Complexify H) :
    0 ≤ RCLike.re (cInner u u) := by
  change 0 ≤ (cInner u u).re
  rw [cInner_re]
  exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

lemma cInner_definite (u : Complexify H) (hu : cInner u u = 0) : u = 0 := by
  have hre : (cInner u u).re = 0 := by rw [hu]; rfl
  rw [cInner_re, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hre
  have h1 : ‖u.re‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u.re‖, sq_nonneg ‖u.im‖]
  have h2 : ‖u.im‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u.re‖, sq_nonneg ‖u.im‖]
  ext
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)

lemma cInner_add_left (u v w : Complexify H) :
    cInner (u + v) w = cInner u w + cInner v w := by
  apply Complex.ext <;> simp [inner_add_left] <;> ring

lemma cInner_smul_left (u v : Complexify H) (z : ℂ) :
    cInner (z • u) v = starRingEnd ℂ z * cInner u v := by
  apply Complex.ext <;>
    simp [inner_add_left, inner_sub_left, real_inner_smul_left, Complex.mul_re, Complex.mul_im] <;>
    ring

noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℂ (Complexify H) where
  inner := cInner
  conj_inner_symm := cInner_conj_symm
  re_inner_nonneg := cInner_re_nonneg
  definite := cInner_definite
  add_left := cInner_add_left
  smul_left := cInner_smul_left

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Complexify H) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

noncomputable instance instInnerProductSpaceComplex : InnerProductSpace ℂ (Complexify H) :=
  InnerProductSpace.ofCore _

@[simp] lemma real_smul_re (r : ℝ) (u : Complexify H) : (r • u).re = r • u.re := by
  rw [show r • u = (r : ℂ) • u from rfl, complex_smul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, sub_zero]

@[simp] lemma real_smul_im (r : ℝ) (u : Complexify H) : (r • u).im = r • u.im := by
  rw [show r • u = (r : ℂ) • u from rfl, complex_smul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, add_zero]

lemma norm_sq_eq (u : Complexify H) : ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := by
  have h := @norm_sq_eq_re_inner ℂ (Complexify H) _ _ _ u
  rw [h]
  change (cInner u u).re = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2
  rw [cInner_re, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

lemma norm_re_le (u : Complexify H) : ‖u.re‖ ≤ ‖u‖ := by
  have h : ‖u.re‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]
    linarith [sq_nonneg ‖u.im‖]
  nlinarith [norm_nonneg u.re, norm_nonneg u]

lemma norm_im_le (u : Complexify H) : ‖u.im‖ ≤ ‖u‖ := by
  have h : ‖u.im‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]
    linarith [sq_nonneg ‖u.re‖]
  nlinarith [norm_nonneg u.im, norm_nonneg u]

lemma norm_le_add_re_im (u : Complexify H) : ‖u‖ ≤ ‖u.re‖ + ‖u.im‖ := by
  have h : ‖u‖ ^ 2 ≤ (‖u.re‖ + ‖u.im‖) ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [norm_nonneg u.re, norm_nonneg u.im]
  nlinarith [norm_nonneg u, norm_nonneg u.re, norm_nonneg u.im]

lemma inl_norm_eq (x : H) : ‖(⟨x, 0⟩ : Complexify H)‖ = ‖x‖ := by
  have hsq : ‖(⟨x, 0⟩ : Complexify H)‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [norm_sq_eq]
  nlinarith [norm_nonneg (⟨x, 0⟩ : Complexify H), norm_nonneg x]

lemma inl_map_smul (r : ℝ) (x : H) : (⟨r • x, 0⟩ : Complexify H) = r • ⟨x, 0⟩ := by
  ext <;> simp

/-- Isometric real embedding `x ↦ x + i 0` of `H` into `Complexify H`. -/
noncomputable def inl : H →ₗᵢ[ℝ] Complexify H where
  toFun x := ⟨x, 0⟩
  map_add' _ _ := Complexify.ext rfl (add_zero 0).symm
  map_smul' := inl_map_smul
  norm_map' := inl_norm_eq

@[simp] lemma inl_re (x : H) : (inl x).re = x := rfl
@[simp] lemma inl_im (x : H) : (inl x).im = 0 := rfl

lemma re_one_mul_le (u : Complexify H) : ‖u.re‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  exact norm_re_le u

lemma im_one_mul_le (u : Complexify H) : ‖u.im‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  exact norm_im_le u

/-- Real-part continuous `ℝ`-linear projection `Complexify H →L[ℝ] H`. -/
noncomputable def reCLM : Complexify H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := Complexify.re
      map_add' := fun _ _ => rfl
      map_smul' := real_smul_re }
    1
    re_one_mul_le

/-- Imaginary-part continuous `ℝ`-linear projection `Complexify H →L[ℝ] H`. -/
noncomputable def imCLM : Complexify H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := Complexify.im
      map_add' := fun _ _ => rfl
      map_smul' := real_smul_im }
    1
    im_one_mul_le

@[simp] lemma reCLM_apply (u : Complexify H) : reCLM u = u.re :=
  LinearMap.mkContinuous_apply _ _ _ u

@[simp] lemma imCLM_apply (u : Complexify H) : imCLM u = u.im :=
  LinearMap.mkContinuous_apply _ _ _ u

lemma decomp_inl (u : Complexify H) : u = inl u.re + Complex.I • inl u.im := by
  ext <;> simp

lemma conjH_norm_eq (u : Complexify H) : ‖(⟨u.re, -u.im⟩ : Complexify H)‖ = ‖u‖ := by
  have hsq : ‖(⟨u.re, -u.im⟩ : Complexify H)‖ ^ 2 = ‖u‖ ^ 2 := by
    simp [norm_sq_eq]
  nlinarith [norm_nonneg (⟨u.re, -u.im⟩ : Complexify H), norm_nonneg u]

lemma conjH_map_smul (r : ℝ) (u : Complexify H) :
    (⟨(r • u).re, -(r • u).im⟩ : Complexify H) = r • ⟨u.re, -u.im⟩ := by
  ext <;> simp

/-- Complex conjugation `x + i y ↦ x - i y` on `Complexify H`. -/
noncomputable def conjH : Complexify H →ₗᵢ[ℝ] Complexify H where
  toFun u := ⟨u.re, -u.im⟩
  map_add' u v := Complexify.ext rfl (neg_add u.im v.im)
  map_smul' := conjH_map_smul
  norm_map' := conjH_norm_eq

@[simp] lemma conjH_re (u : Complexify H) : (conjH u).re = u.re := rfl
@[simp] lemma conjH_im (u : Complexify H) : (conjH u).im = -u.im := rfl

@[simp] lemma conjH_conjH (u : Complexify H) : conjH (conjH u) = u :=
  Complexify.ext rfl (neg_neg u.im)

@[simp] lemma conjH_inl (x : H) : conjH (inl x) = inl x :=
  Complexify.ext rfl neg_zero

lemma conjH_complex_smul (z : ℂ) (u : Complexify H) :
    conjH (z • u) = starRingEnd ℂ z • conjH u := by
  apply Complexify.ext
  · simp
  · simp; module

lemma completeSpace_of_complete [CompleteSpace H] : CompleteSpace (Complexify H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hre : CauchySeq (fun n => (u n).re) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hle : dist (u m).re (u n).re ≤ dist (u m) (u n) := by
      simpa [dist_eq_norm] using norm_re_le (u m - u n)
    exact lt_of_le_of_lt hle (hN m hm n hn)
  have him : CauchySeq (fun n => (u n).im) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hle : dist (u m).im (u n).im ≤ dist (u m) (u n) := by
      simpa [dist_eq_norm] using norm_im_le (u m - u n)
    exact lt_of_le_of_lt hle (hN m hm n hn)
  rcases cauchySeq_tendsto_of_complete hre with ⟨x, hx⟩
  rcases cauchySeq_tendsto_of_complete him with ⟨y, hy⟩
  refine ⟨⟨x, y⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rcases Metric.tendsto_atTop.mp hx (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖(u n - ⟨x, y⟩).re‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
  have h2 : ‖(u n - ⟨x, y⟩).im‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
  linarith [norm_le_add_re_im (u n - ⟨x, y⟩)]

instance instCompleteSpace [CompleteSpace H] : CompleteSpace (Complexify H) :=
  completeSpace_of_complete

/-! ## Complexification and conjugation of continuous linear operators -/

lemma complexify_map_smul (T : H →L[ℝ] H) (z : ℂ) (u : Complexify H) :
    (⟨T (z • u).re, T (z • u).im⟩ : Complexify H) = z • ⟨T u.re, T u.im⟩ := by
  ext
  · simp only [complex_smul_re, map_sub, map_smul]
  · simp only [complex_smul_im, map_add, map_smul]

lemma complexify_norm_bound (T : H →L[ℝ] H) (u : Complexify H) :
    ‖(⟨T u.re, T u.im⟩ : Complexify H)‖ ≤ ‖T‖ * ‖u‖ := by
  have hsq : ‖(⟨T u.re, T u.im⟩ : Complexify H)‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 := by
    rw [norm_sq_eq, mul_pow, norm_sq_eq, mul_add]
    have h1 : ‖T u.re‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u.re‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u.re) 2).trans_eq (mul_pow _ _ 2)
    have h2 : ‖T u.im‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u.im‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u.im) 2).trans_eq (mul_pow _ _ 2)
    linarith
  have hnn : 0 ≤ ‖T‖ * ‖u‖ := mul_nonneg (norm_nonneg T) (norm_nonneg u)
  nlinarith [norm_nonneg (⟨T u.re, T u.im⟩ : Complexify H)]

/-- Complexification `T_ℂ (x + i y) = T x + i T y` of a real continuous linear operator. -/
noncomputable def complexifyCLM (T : H →L[ℝ] H) : Complexify H →L[ℂ] Complexify H :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨T u.re, T u.im⟩
      map_add' := fun u v => Complexify.ext (T.map_add u.re v.re) (T.map_add u.im v.im)
      map_smul' := fun z u => complexify_map_smul T z u }
    ‖T‖
    (complexify_norm_bound T)

lemma complexifyCLM_apply (T : H →L[ℝ] H) (u : Complexify H) :
    complexifyCLM T u = ⟨T u.re, T u.im⟩ :=
  LinearMap.mkContinuous_apply _ _ _ u

@[simp] lemma complexifyCLM_re (T : H →L[ℝ] H) (u : Complexify H) :
    (complexifyCLM T u).re = T u.re := by
  rw [complexifyCLM_apply]

@[simp] lemma complexifyCLM_im (T : H →L[ℝ] H) (u : Complexify H) :
    (complexifyCLM T u).im = T u.im := by
  rw [complexifyCLM_apply]

@[simp] lemma complexifyCLM_inl (T : H →L[ℝ] H) (x : H) :
    complexifyCLM T (inl x) = inl (T x) := by
  ext <;> simp

lemma norm_complexifyCLM_le (T : H →L[ℝ] H) : ‖complexifyCLM T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

@[simp] lemma norm_complexifyCLM (T : H →L[ℝ] H) : ‖complexifyCLM T‖ = ‖T‖ := by
  refine le_antisymm (norm_complexifyCLM_le T)
    (T.opNorm_le_bound (norm_nonneg (complexifyCLM T)) fun x => ?_)
  have h1 : ‖T x‖ = ‖complexifyCLM T (inl x)‖ := by
    rw [complexifyCLM_inl, inl.norm_map]
  rw [h1]
  exact (complexifyCLM T).le_opNorm (inl x) |>.trans (by rw [inl.norm_map])

@[simp] lemma complexifyCLM_id :
    complexifyCLM (ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℂ (Complexify H) := by
  ext u <;> simp

@[simp] lemma complexifyCLM_zero :
    complexifyCLM (0 : H →L[ℝ] H) = 0 := by
  ext u <;> simp

lemma complexifyCLM_add (S T : H →L[ℝ] H) :
    complexifyCLM (S + T) = complexifyCLM S + complexifyCLM T := by
  ext u <;> simp

lemma complexifyCLM_sub (S T : H →L[ℝ] H) :
    complexifyCLM (S - T) = complexifyCLM S - complexifyCLM T := by
  ext u <;> simp

lemma complexifyCLM_comp (S T : H →L[ℝ] H) :
    complexifyCLM (S.comp T) = (complexifyCLM S).comp (complexifyCLM T) := by
  ext u <;> simp

lemma complexifyCLM_pow (T : H →L[ℝ] H) (n : ℕ) :
    complexifyCLM (T ^ n) = (complexifyCLM T) ^ n := by
  induction n with
  | zero => exact complexifyCLM_id
  | succ k ih =>
      change complexifyCLM ((T ^ k).comp T) = ((complexifyCLM T) ^ k).comp (complexifyCLM T)
      rw [complexifyCLM_comp, ih]

/-- If `K : H →L[ℝ] H` is a compact operator, so is `complexifyCLM K`. -/
lemma isCompactOperator_complexifyCLM {K : H →L[ℝ] H} (hK : IsCompactOperator K) :
    IsCompactOperator (complexifyCLM K) := by
  have hc1 : IsCompactOperator (K.comp reCLM) := hK.comp_clm reCLM
  have h1 : IsCompactOperator (fun u : Complexify H => inl (K (reCLM u))) :=
    hc1.continuous_comp inl.continuous
  have hc2 : IsCompactOperator (K.comp imCLM) := hK.comp_clm imCLM
  have hci : Continuous (fun y : H => Complex.I • (inl y : Complexify H)) :=
    (continuous_const_smul Complex.I).comp inl.continuous
  have h2 : IsCompactOperator (fun u : Complexify H => Complex.I • inl (K (imCLM u))) :=
    hc2.continuous_comp hci
  have hsum : (complexifyCLM K : Complexify H → Complexify H) =
      (fun u => inl (K (reCLM u))) + (fun u => Complex.I • inl (K (imCLM u))) := by
    funext u
    ext <;> simp
  change IsCompactOperator (complexifyCLM K : Complexify H → Complexify H)
  rw [hsum]
  exact h1.add h2

/-! ## Operator conjugation `B ↦ conjH ∘ B ∘ conjH` -/

lemma conjOp_linear_smul (B : Complexify H →L[ℂ] Complexify H) (z : ℂ) (u : Complexify H) :
    conjH (B (conjH (z • u))) = z • conjH (B (conjH u)) := by
  rw [conjH_complex_smul, B.map_smul, conjH_complex_smul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

lemma conjOp_apply_norm_le (B : Complexify H →L[ℂ] Complexify H) (u : Complexify H) :
    ‖conjH (B (conjH u))‖ ≤ ‖B‖ * ‖u‖ := by
  rw [conjH.norm_map]
  exact (B.le_opNorm (conjH u)).trans (by rw [conjH.norm_map])

/-- The conjugate `ℂ`-linear operator `u ↦ conjH (B (conjH u))`. -/
noncomputable def conjOpAux (B : Complexify H →L[ℂ] Complexify H) :
    Complexify H →L[ℂ] Complexify H :=
  LinearMap.mkContinuous
    { toFun := fun u => conjH (B (conjH u))
      map_add' := fun u v => by rw [conjH.map_add, B.map_add, conjH.map_add]
      map_smul' := fun z u => conjOp_linear_smul B z u }
    ‖B‖
    (conjOp_apply_norm_le B)

@[simp] lemma conjOpAux_apply (B : Complexify H →L[ℂ] Complexify H) (u : Complexify H) :
    conjOpAux B u = conjH (B (conjH u)) :=
  LinearMap.mkContinuous_apply _ _ _ u

lemma conjOpAux_add (A B : Complexify H →L[ℂ] Complexify H) :
    conjOpAux (A + B) = conjOpAux A + conjOpAux B := by
  apply ContinuousLinearMap.ext
  intro u
  simp

lemma conjOpAux_real_smul (r : ℝ) (B : Complexify H →L[ℂ] Complexify H) :
    conjOpAux (r • B) = r • conjOpAux B := by
  apply ContinuousLinearMap.ext
  intro u
  rw [conjOpAux_apply, smul_apply, smul_apply, conjOpAux_apply, conjH.map_smul]

lemma conjOpAux_conjOpAux (B : Complexify H →L[ℂ] Complexify H) :
    conjOpAux (conjOpAux B) = B := by
  apply ContinuousLinearMap.ext
  intro u
  simp

lemma conjOpAux_norm_le (B : Complexify H →L[ℂ] Complexify H) :
    ‖conjOpAux B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

lemma conjOpAux_norm_eq (B : Complexify H →L[ℂ] Complexify H) :
    ‖conjOpAux B‖ = ‖B‖ := by
  refine le_antisymm (conjOpAux_norm_le B) ?_
  have h1 := conjOpAux_norm_le (conjOpAux B)
  rwa [conjOpAux_conjOpAux] at h1

/-- `ℝ`-linear isometric involution `B ↦ conjH ∘ B ∘ conjH` on `Complexify H →L[ℂ] Complexify H`. -/
noncomputable def conjOp :
    (Complexify H →L[ℂ] Complexify H) →ₗᵢ[ℝ] (Complexify H →L[ℂ] Complexify H) where
  toFun := conjOpAux
  map_add' := conjOpAux_add
  map_smul' := conjOpAux_real_smul
  norm_map' := conjOpAux_norm_eq

@[simp] lemma conjOp_apply (B : Complexify H →L[ℂ] Complexify H) (u : Complexify H) :
    conjOp B u = conjH (B (conjH u)) :=
  conjOpAux_apply B u

@[simp] lemma conjOp_conjOp (B : Complexify H →L[ℂ] Complexify H) :
    conjOp (conjOp B) = B := by
  apply ContinuousLinearMap.ext
  intro u
  simp

@[simp] lemma conjOp_one :
    conjOp (1 : Complexify H →L[ℂ] Complexify H) = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  simp [ContinuousLinearMap.one_def]

lemma conjOp_mul (A B : Complexify H →L[ℂ] Complexify H) :
    conjOp (A * B) = conjOp A * conjOp B := by
  apply ContinuousLinearMap.ext
  intro u
  simp [ContinuousLinearMap.mul_def]

lemma conjOp_complex_smul (z : ℂ) (B : Complexify H →L[ℂ] Complexify H) :
    conjOp (z • B) = starRingEnd ℂ z • conjOp B := by
  apply ContinuousLinearMap.ext
  intro u
  simp [conjH_complex_smul]

@[simp] lemma conjOp_complexifyCLM (T : H →L[ℝ] H) :
    conjOp (complexifyCLM T) = complexifyCLM T := by
  apply ContinuousLinearMap.ext
  intro u
  ext <;> simp

/-- Real operator `x ↦ (B (inl x)).re` extracted from `B : Complexify H →L[ℂ] Complexify H`. -/
noncomputable def realPartOp (B : Complexify H →L[ℂ] Complexify H) : H →L[ℝ] H :=
  reCLM.comp ((B.restrictScalars ℝ).comp inl.toContinuousLinearMap)

@[simp] lemma realPartOp_apply (B : Complexify H →L[ℂ] Complexify H) (x : H) :
    realPartOp B x = (B (inl x)).re := by
  simp [realPartOp]

/-- An operator on `Complexify H` invariant under `conjOp` is the complexification of `realPartOp B`. -/
lemma complexifyCLM_realPartOp {B : Complexify H →L[ℂ] Complexify H} (hB : conjOp B = B) :
    complexifyCLM (realPartOp B) = B := by
  have him0 : ∀ x : H, (B (inl x)).im = 0 := by
    intro x
    have h1 : conjOp B (inl x) = B (inl x) := congrArg (fun M => M (inl x)) hB
    simp only [conjOp_apply, conjH_inl] at h1
    have h2 : (conjH (B (inl x))).im = (B (inl x)).im := congrArg Complexify.im h1
    simp only [conjH_im] at h2
    have htwo : (2 : ℝ) • (B (inl x)).im = 0 := by
      rw [two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    have hsm := congrArg ((2 : ℝ)⁻¹ • ·) htwo
    simpa using hsm
  have hinl_eq : ∀ x : H, B (inl x) = inl (realPartOp B x) := by
    intro x
    ext
    · simp
    · simp [him0 x]
  apply ContinuousLinearMap.ext
  intro u
  rw [decomp_inl u, map_add, map_smul, map_add, map_smul, hinl_eq u.re, hinl_eq u.im,
    complexifyCLM_inl, complexifyCLM_inl]

/-- If `B` is compact on `Complexify H`, then `realPartOp B` is compact on `H`. -/
lemma isCompactOperator_realPartOp {B : Complexify H →L[ℂ] Complexify H}
    (hB : IsCompactOperator B) : IsCompactOperator (realPartOp B) := by
  have h1 : IsCompactOperator ((B.restrictScalars ℝ).comp inl.toContinuousLinearMap) :=
    hB.comp_clm inl.toContinuousLinearMap
  exact h1.clm_comp reCLM

end InnerProduct

end Complexify

end NavierStokesPrevalence.FredholmRiesz
