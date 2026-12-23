-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.FredholmRiesz

open Filter Topology Metric

/-! # Discrete spectrum outside the essential radius for `A = T0 + K` -/

section ComplexHilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-! ## Inductive invariant subspaces of distinct eigenvectors -/

private def eigSpanSeq (e : ℕ → X) : ℕ → Submodule ℂ X
  | 0 => ⊥
  | n + 1 => eigSpanSeq e n ⊔ Submodule.span ℂ {e n}

private lemma eigSpanSeq_mono (e : ℕ → X) : Monotone (eigSpanSeq e) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private lemma mem_eigSpanSeq_succ_self (e : ℕ → X) (n : ℕ) :
    e n ∈ eigSpanSeq e (n + 1) := by
  change e n ∈ eigSpanSeq e n ⊔ Submodule.span ℂ {e n}
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (e n))

private lemma eigSpanSeq_finiteDimensional (e : ℕ → X) (n : ℕ) :
    FiniteDimensional ℂ ↥(eigSpanSeq e n) := by
  induction n with
  | zero =>
      change FiniteDimensional ℂ ↥(⊥ : Submodule ℂ X)
      infer_instance
  | succ k ih =>
      change FiniteDimensional ℂ ↥(eigSpanSeq e k ⊔ Submodule.span ℂ {e k})
      have : FiniteDimensional ℂ ↥(eigSpanSeq e k) := ih
      infer_instance

private lemma eigSpanSeq_mapsTo (A : X →L[ℂ] X) (z : ℕ → ℂ) (e : ℕ → X)
    (he : ∀ k : ℕ, A (e k) = z k • e k) (n : ℕ) :
    ∀ u ∈ eigSpanSeq e n, A u ∈ eigSpanSeq e n := by
  induction n with
  | zero =>
      intro u hu
      rw [show eigSpanSeq e 0 = ⊥ from rfl, Submodule.mem_bot] at hu ⊢
      rw [hu, map_zero]
  | succ k ih =>
      have hle : Submodule.span ℂ {e k} ≤ (eigSpanSeq e (k + 1)).comap A.toLinearMap := by
        rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
        change A (e k) ∈ eigSpanSeq e (k + 1)
        rw [he k]
        exact (eigSpanSeq e (k + 1)).smul_mem (z k) (mem_eigSpanSeq_succ_self e k)
      have hle1 : eigSpanSeq e k ≤ (eigSpanSeq e (k + 1)).comap A.toLinearMap := by
        intro u hu
        rw [Submodule.mem_comap]
        exact eigSpanSeq_mono e (Nat.le_succ k) (ih u hu)
      have hsup : eigSpanSeq e (k + 1) ≤ (eigSpanSeq e (k + 1)).comap A.toLinearMap :=
        sup_le hle1 hle
      intro u hu
      exact hsup hu

private lemma eigSpanSeq_shift_into_prev (A : X →L[ℂ] X) (z : ℕ → ℂ) (e : ℕ → X)
    (he : ∀ k : ℕ, A (e k) = z k • e k) (n : ℕ) :
    ∀ u ∈ eigSpanSeq e (n + 1), (A - z n • (1 : X →L[ℂ] X)) u ∈ eigSpanSeq e n := by
  let S : X →L[ℂ] X := A - z n • (1 : X →L[ℂ] X)
  have h1 : eigSpanSeq e n ≤ (eigSpanSeq e n).comap S.toLinearMap := by
    intro u hu
    rw [Submodule.mem_comap]
    change A u - z n • u ∈ eigSpanSeq e n
    exact (eigSpanSeq e n).sub_mem (eigSpanSeq_mapsTo A z e he n u hu)
      ((eigSpanSeq e n).smul_mem (z n) hu)
  have h2 : Submodule.span ℂ {e n} ≤ (eigSpanSeq e n).comap S.toLinearMap := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
    change A (e n) - z n • e n ∈ eigSpanSeq e n
    rw [he n, sub_self]
    exact (eigSpanSeq e n).zero_mem
  exact sup_le h1 h2

private lemma eigvec_notMem_eigSpanSeq (A : X →L[ℂ] X) (z : ℕ → ℂ) (e : ℕ → X)
    (he_ne : ∀ k : ℕ, e k ≠ 0) (he : ∀ k : ℕ, A (e k) = z k • e k)
    (hz : Function.Injective z) :
    ∀ n m : ℕ, (∀ k < n, k ≠ m) → e m ∉ eigSpanSeq e n := by
  intro n
  induction n with
  | zero =>
      intro m _ hmem
      rw [show eigSpanSeq e 0 = ⊥ from rfl, Submodule.mem_bot] at hmem
      exact he_ne m hmem
  | succ k ih =>
      intro m hne hmem
      have hshift : (A - z k • (1 : X →L[ℂ] X)) (e m) ∈ eigSpanSeq e k :=
        eigSpanSeq_shift_into_prev A z e he k (e m) hmem
      have heval : (A - z k • (1 : X →L[ℂ] X)) (e m) = (z m - z k) • e m := by
        change A (e m) - z k • e m = (z m - z k) • e m
        rw [he m, sub_smul]
      rw [heval] at hshift
      have hkm : k ≠ m := hne k (Nat.lt_succ_self k)
      have hdiff_ne : z m - z k ≠ 0 := sub_ne_zero.mpr (fun h => hkm (hz h.symm))
      have hem_in : e m ∈ eigSpanSeq e k := by
        have hsm := (eigSpanSeq e k).smul_mem (z m - z k)⁻¹ hshift
        rwa [smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul] at hsm
      exact ih m (fun j hj => hne j (Nat.lt_succ_of_lt hj)) hem_in

/-- Norm squared of a sum of pairwise orthogonal unit vectors over a `Finset`. -/
private lemma norm_sq_sum_orthonormal {ι : Type*} (s : Finset ι) (v : ι → X)
    (hunit : ∀ i ∈ s, ‖v i‖ = 1)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have horth_sum : inner ℂ (v a) (∑ i ∈ t, v i) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi => horth a (Finset.mem_insert_self a t) i
          (Finset.mem_insert_of_mem hi) ?_
        intro heq
        rw [← heq] at hi
        exact ha hi
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v a) (∑ i ∈ t, v i)
        horth_sum
      rw [sq (‖v a + ∑ i ∈ t, v i‖), hpyth, ← sq ‖v a‖, ← sq (‖∑ i ∈ t, v i‖)]
      rw [hunit a (Finset.mem_insert_self a t), one_pow]
      rw [ih (fun i hi => hunit i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij)]
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

/-! ## Resolvent bounds and Fredholm alternative outside the essential disk -/

variable [CompleteSpace X]

/-- If `‖T0‖ ≤ q < ‖z‖` with `0 ≤ q`, then `z` is in the resolvent set of `T0`. -/
lemma mem_resolventSet_of_norm_lt {T0 : X →L[ℂ] X} {q : ℝ} (hq0 : 0 ≤ q) (hT0 : ‖T0‖ ≤ q)
    {z : ℂ} (hz : q < ‖z‖) :
    z ∈ resolventSet ℂ T0 := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hq0 hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hnorm_lt : ‖z⁻¹ • T0‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc ‖z‖⁻¹ * ‖T0‖ ≤ ‖z‖⁻¹ * q :=
          mul_le_mul_of_nonneg_left hT0 (inv_nonneg.mpr hz_pos.le)
      _ < ‖z‖⁻¹ * ‖z‖ :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr hz_pos)
      _ = 1 := inv_mul_cancel₀ hz_pos.ne'
  have hu1 : IsUnit ((1 : X →L[ℂ] X) - z⁻¹ • T0) :=
    isUnit_one_sub_of_norm_lt_one hnorm_lt
  have heq : algebraMap ℂ (X →L[ℂ] X) z - T0 =
      algebraMap ℂ (X →L[ℂ] X) z * ((1 : X →L[ℂ] X) - z⁻¹ • T0) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
      mul_inv_cancel₀ hz_ne, one_smul]
  rw [spectrum.mem_resolventSet_iff, heq]
  exact ((algebraMap ℂ (X →L[ℂ] X)).isUnit_map hz_ne.isUnit).mul hu1

/-- Norm bound `‖resolvent T0 z‖ ≤ (‖z‖ - q)⁻¹` for `‖T0‖ ≤ q < ‖z‖`. -/
lemma norm_resolvent_le {T0 : X →L[ℂ] X} {q : ℝ} (hq0 : 0 ≤ q) (hT0 : ‖T0‖ ≤ q)
    {z : ℂ} (hz : q < ‖z‖) :
    ‖resolvent T0 z‖ ≤ (‖z‖ - q)⁻¹ := by
  have hres : z ∈ resolventSet ℂ T0 := mem_resolventSet_of_norm_lt hq0 hT0 hz
  have hdiff_pos : 0 < ‖z‖ - q := sub_pos.mpr hz
  refine (resolvent T0 z).opNorm_le_bound (inv_nonneg.mpr hdiff_pos.le) fun v => ?_
  let w : X := resolvent T0 z v
  have hw_eq : (algebraMap ℂ (X →L[ℂ] X) z - T0) w = v := by
    have hmul : (algebraMap ℂ (X →L[ℂ] X) z - T0) * resolvent T0 z = 1 :=
      Ring.mul_inverse_cancel _ hres
    exact congrArg (fun M : X →L[ℂ] X => M v) hmul
  have hzw : z • w = v + T0 w := by
    rw [Algebra.algebraMap_eq_smul_one] at hw_eq
    have h1 : z • w - T0 w = v := hw_eq
    rw [← h1, sub_add_cancel]
  have hnorm_zw : ‖z‖ * ‖w‖ ≤ ‖v‖ + q * ‖w‖ := by
    calc ‖z‖ * ‖w‖ = ‖z • w‖ := (norm_smul z w).symm
      _ = ‖v + T0 w‖ := by rw [hzw]
      _ ≤ ‖v‖ + ‖T0 w‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ‖T0‖ * ‖w‖ := add_le_add_right (T0.le_opNorm w) _
      _ ≤ ‖v‖ + q * ‖w‖ := add_le_add_right (mul_le_mul_of_nonneg_right hT0 (norm_nonneg w)) _
  have hmul_le : (‖z‖ - q) * ‖w‖ ≤ ‖v‖ := by linarith
  exact (le_inv_mul_iff₀ hdiff_pos).mpr hmul_le

/-- Fredholm alternative outside `‖z‖ ≤ q`: every spectral point of `A = T0 + K` with `q < ‖z‖`
is an eigenvalue of `A`. -/
lemma mem_spectrum_iff_exists_eigenvector {A T0 : X →L[ℂ] X} {q : ℝ}
    (hq0 : 0 ≤ q) (hT0 : ‖T0‖ ≤ q) (hK : IsCompactOperator (A - T0))
    {z : ℂ} (hz : q < ‖z‖) :
    z ∈ spectrum ℂ A ↔ ∃ v : X, v ≠ 0 ∧ A v = z • v := by
  let K : X →L[ℂ] X := A - T0
  have hres : z ∈ resolventSet ℂ T0 := mem_resolventSet_of_norm_lt hq0 hT0 hz
  let R0 : X →L[ℂ] X := resolvent T0 z
  have hL : (algebraMap ℂ (X →L[ℂ] X) z - T0) * R0 = 1 := Ring.mul_inverse_cancel _ hres
  have hR : R0 * (algebraMap ℂ (X →L[ℂ] X) z - T0) = 1 := Ring.inverse_mul_cancel _ hres
  have hfac : algebraMap ℂ (X →L[ℂ] X) z - A =
      (algebraMap ℂ (X →L[ℂ] X) z - T0) * ((1 : X →L[ℂ] X) - R0 * K) := by
    rw [mul_sub, mul_one, ← mul_assoc, hL, one_mul]
    dsimp only [K]
    abel
  have hR0K_comp : IsCompactOperator (R0 * K) :=
    hK.clm_comp R0
  have hspec_eq : z ∈ spectrum ℂ A ↔ (1 : ℂ) ∈ spectrum ℂ (R0 * K) := by
    rw [spectrum.mem_iff, spectrum.mem_iff, hfac, map_one]
    have hu : IsUnit (algebraMap ℂ (X →L[ℂ] X) z - T0) := hres
    have hR0_unit : IsUnit R0 := by
      refine ⟨⟨R0, algebraMap ℂ (X →L[ℂ] X) z - T0, hR, hL⟩, rfl⟩
    refine not_congr ⟨fun h => ?_, fun h => hu.mul h⟩
    have h1 := hR0_unit.mul h
    rwa [← mul_assoc, hR, one_mul] at h1
  rw [hspec_eq, ← hR0K_comp.hasEigenvalue_iff_mem_spectrum one_ne_zero]
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv_eig, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv_eig
    refine ⟨v, hv_ne, ?_⟩
    have h1 : ((algebraMap ℂ (X →L[ℂ] X) z - T0) * R0) (K v) =
        (algebraMap ℂ (X →L[ℂ] X) z - T0) v :=
      congrArg (fun u => (algebraMap ℂ (X →L[ℂ] X) z - T0) u) hv_eig
    rw [hL, one_apply_eq_self, Algebra.algebraMap_eq_smul_one] at h1
    change K v = z • v - T0 v at h1
    dsimp only [K] at h1
    have h2 : A v - T0 v = z • v - T0 v := h1
    exact sub_left_inj.mp h2
  · rintro ⟨v, hv_ne, hAv⟩
    refine ⟨v, ?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, one_smul]
    have hKv : K v = (algebraMap ℂ (X →L[ℂ] X) z - T0) v := by
      rw [Algebra.algebraMap_eq_smul_one]
      change A v - T0 v = z • v - T0 v
      rw [hAv]
    change R0 (K v) = v
    rw [hKv]
    exact congrArg (fun M : X →L[ℂ] X => M v) hR

/-- For every `q' > q`, the spectrum of `A = T0 + K` outside the open disk of radius `q'` is
finite. -/
theorem finite_spectrum_ge {A T0 : X →L[ℂ] X} {q q' : ℝ}
    (hq0 : 0 ≤ q) (hqq' : q < q') (hT0 : ‖T0‖ ≤ q) (hK : IsCompactOperator (A - T0)) :
    { z ∈ spectrum ℂ A | q' ≤ ‖z‖ }.Finite := by
  by_contra hinf
  replace hinf : { z ∈ spectrum ℂ A | q' ≤ ‖z‖ }.Infinite := hinf
  let zSub : ℕ ↪ { z ∈ spectrum ℂ A | q' ≤ ‖z‖ } := Set.Infinite.natEmbedding _ hinf
  let z : ℕ → ℂ := fun n => (zSub n).1
  have hz_inj : Function.Injective z := fun m n h => zSub.injective (Subtype.ext h)
  have hz_spec : ∀ n : ℕ, z n ∈ spectrum ℂ A := fun n => (zSub n).2.1
  have hz_norm : ∀ n : ℕ, q' ≤ ‖z n‖ := fun n => (zSub n).2.2
  have he_ex : ∀ n : ℕ, ∃ v : X, v ≠ 0 ∧ A v = z n • v := fun n =>
    (mem_spectrum_iff_exists_eigenvector hq0 hT0 hK (lt_of_lt_of_le hqq' (hz_norm n))).mp
      (hz_spec n)
  choose e he_ne he_eq using he_ex
  have hfd : ∀ n : ℕ, FiniteDimensional ℂ ↥(eigSpanSeq e n) := eigSpanSeq_finiteDimensional e
  have hcomp : ∀ n : ℕ, CompleteSpace ↥(eigSpanSeq e n) := fun n => by
    have := hfd n
    infer_instance
  let v : ℕ → X := fun n =>
    have := hcomp n
    e n - (eigSpanSeq e n).starProjection (e n)
  have hv_ne : ∀ n : ℕ, v n ≠ 0 := by
    intro n hv0
    have := hcomp n
    have hmem : e n ∈ eigSpanSeq e n := by
      rw [sub_eq_zero.mp hv0]
      exact Submodule.starProjection_apply_mem (eigSpanSeq e n) (e n)
    exact eigvec_notMem_eigSpanSeq A z e he_ne he_eq hz_inj n n (fun _ hk => hk.ne) hmem
  let u : ℕ → X := fun n => ((‖v n‖ : ℂ)⁻¹) • v n
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := by
    intro n
    dsimp only [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n))]
  have hu_mem : ∀ n : ℕ, u n ∈ eigSpanSeq e (n + 1) := by
    intro n
    have := hcomp n
    have hproj_mem : (eigSpanSeq e n).starProjection (e n) ∈ eigSpanSeq e (n + 1) :=
      eigSpanSeq_mono e (Nat.le_succ n) (Submodule.starProjection_apply_mem _ _)
    have hv_mem : v n ∈ eigSpanSeq e (n + 1) :=
      (eigSpanSeq e (n + 1)).sub_mem (mem_eigSpanSeq_succ_self e n) hproj_mem
    exact (eigSpanSeq e (n + 1)).smul_mem _ hv_mem
  have hu_orth_sub : ∀ n : ℕ, ∀ w ∈ eigSpanSeq e n, inner ℂ w (u n) = 0 := by
    intro n w hw
    have := hcomp n
    have h1 : inner ℂ (v n) w = 0 := Submodule.starProjection_inner_eq_zero (e n) w hw
    have h2 : inner ℂ w (v n) = 0 := by
      rw [← inner_conj_symm, h1, map_zero]
    dsimp only [u]
    rw [inner_smul_right, h2, mul_zero]
  have hu_orth : ∀ m n : ℕ, m ≠ n → inner ℂ (u m) (u n) = 0 := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hu_orth_sub n (u m) (eigSpanSeq_mono e hlt (hu_mem m))
    · rw [← inner_conj_symm, hu_orth_sub m (u n) (eigSpanSeq_mono e hgt (hu_mem n)), map_zero]
  have hAu_lower : ∀ n : ℕ, q' ≤ ‖A (u n)‖ := by
    intro n
    let w : X := (A - z n • (1 : X →L[ℂ] X)) (u n)
    have hw_mem : w ∈ eigSpanSeq e n :=
      eigSpanSeq_shift_into_prev A z e he_eq n (u n) (hu_mem n)
    have horth_wz : inner ℂ w (z n • u n) = 0 := by
      rw [inner_smul_right, hu_orth_sub n w hw_mem, mul_zero]
    have hsum_Au : A (u n) = w + z n • u n := by
      dsimp only [w]
      change A (u n) = (A (u n) - z n • u n) + z n • u n
      abel
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (z n • u n) horth_wz
    have hsq : q' ^ 2 ≤ ‖A (u n)‖ ^ 2 := by
      rw [hsum_Au, sq (‖w + z n • u n‖), hpyth, ← sq ‖w‖, ← sq (‖z n • u n‖),
        norm_smul, hu_norm n, mul_one]
      have hzn_sq : q' ^ 2 ≤ ‖z n‖ ^ 2 :=
        pow_le_pow_left₀ (lt_of_le_of_lt hq0 hqq').le (hz_norm n) 2
      linarith [sq_nonneg ‖w‖]
    have hq'_pos : 0 ≤ q' := (lt_of_le_of_lt hq0 hqq').le
    nlinarith [norm_nonneg (A (u n))]
  let K : X →L[ℂ] X := A - T0
  rcases hK.image_closedBall_subset_compact 1 with ⟨Cset, hCset, hK_sub⟩
  have hKun_mem : ∀ n : ℕ, K (u n) ∈ Cset := fun n =>
    hK_sub ⟨u n, by simp [Metric.mem_closedBall, hu_norm n], rfl⟩
  rcases hCset.tendsto_subseq hKun_mem with ⟨y, _, φ, hφ_mono, hφ_lim⟩
  let ε : ℝ := (q' - q) / 3
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  rcases Metric.tendsto_atTop.mp hφ_lim ε hε_pos with ⟨k₀, hk₀⟩
  obtain ⟨N, hN_gt⟩ : ∃ N : ℕ, (‖K‖ / ε) ^ 2 + 1 < (N : ℝ) := exists_nat_gt _
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by
    linarith [sq_nonneg (‖K‖ / ε)]
  have hN_ne : N ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hN_pos_real
    exact lt_irrefl 0 hN_pos_real
  let idx : Finset ℕ := Finset.Ico k₀ (k₀ + N)
  have hcard : idx.card = N := by simp [idx]
  let sN : X := ((N : ℂ)⁻¹) • ∑ k ∈ idx, u (φ k)
  have hsN_norm : ‖sN‖ = (Real.sqrt (N : ℝ))⁻¹ := by
    have hsum_sq : ‖∑ k ∈ idx, u (φ k)‖ ^ 2 = (N : ℝ) := by
      rw [← hcard]
      refine norm_sq_sum_orthonormal idx (fun k => u (φ k)) (fun k _ => hu_norm (φ k)) ?_
      intro i _ j _ hij
      exact hu_orth (φ i) (φ j) (hφ_mono.injective.ne hij)
    have hsum_norm : ‖∑ k ∈ idx, u (φ k)‖ = Real.sqrt (N : ℝ) := by
      rw [← hsum_sq, Real.sqrt_sq (norm_nonneg _)]
    dsimp only [sN]
    rw [norm_smul, norm_inv, Complex.norm_natCast, hsum_norm]
    have hsq_sqrt : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt hN_pos_real.le
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos_real
    field_simp [hN_pos_real.ne', hsqrt_pos.ne']
    exact Real.sq_sqrt hN_pos_real.le
  have hKsN_norm : ‖K sN‖ < ε := by
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos_real
    have hlt_sqrt : ‖K‖ / ε < Real.sqrt (N : ℝ) := by
      by_cases hK0 : ‖K‖ = 0
      · rw [hK0, zero_div]
        exact hsqrt_pos
      · have hpos : 0 < ‖K‖ / ε := div_pos (lt_of_le_of_ne (norm_nonneg K) (Ne.symm hK0)) hε_pos
        rw [← Real.sqrt_sq hpos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hdiv_lt : ‖K‖ * (Real.sqrt (N : ℝ))⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hsqrt_pos]
      have := (div_lt_iff₀ hε_pos).mp hlt_sqrt
      linarith
    exact (K.le_opNorm sN).trans_lt (by rwa [hsN_norm])
  have hKsN_diff : ‖K sN - y‖ ≤ ε := by
    have hK_lin : K sN = ((N : ℂ)⁻¹) • ∑ k ∈ idx, K (u (φ k)) := by
      dsimp only [sN]
      rw [K.map_smul, map_sum]
    have hy_avg : y = ((N : ℂ)⁻¹) • ∑ _k ∈ idx, y := by
      rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ N y, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_ne), one_smul]
    have hsub : K sN - y = ((N : ℂ)⁻¹) • ∑ k ∈ idx, (K (u (φ k)) - y) := by
      nth_rw 1 [hK_lin, hy_avg, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, norm_smul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ k ∈ idx, (K (u (φ k)) - y)‖ ≤ ∑ _k ∈ idx, ε := by
      refine (norm_sum_le idx _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk_ge : k₀ ≤ k := (Finset.mem_Ico.mp hk).1
      exact le_of_lt (by simpa [dist_eq_norm] using hk₀ k hk_ge)
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ idx, (K (u (φ k)) - y)‖
        ≤ (N : ℝ)⁻¹ * ∑ _k ∈ idx, ε :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos_real.le)
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * ε) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ε := inv_mul_cancel_left₀ hN_pos_real.ne' ε
  have hy_norm : ‖y‖ < 2 * ε := by
    calc ‖y‖ = ‖K sN - (K sN - y)‖ := by abel_nf
      _ ≤ ‖K sN‖ + ‖K sN - y‖ := norm_sub_le _ _
      _ < ε + ε := add_lt_add_of_lt_of_le hKsN_norm hKsN_diff
      _ = 2 * ε := by ring
  have hKk0 : ‖K (u (φ k₀))‖ < q' - q := by
    have hdist0 : ‖K (u (φ k₀)) - y‖ < ε := by
      simpa [dist_eq_norm] using hk₀ k₀ le_rfl
    calc ‖K (u (φ k₀))‖ = ‖y + (K (u (φ k₀)) - y)‖ := by abel_nf
      _ ≤ ‖y‖ + ‖K (u (φ k₀)) - y‖ := norm_add_le _ _
      _ < 2 * ε + ε := add_lt_add hy_norm hdist0
      _ = q' - q := by dsimp only [ε]; ring
  have hAk0_upper : ‖A (u (φ k₀))‖ < q' := by
    have hAK : A (u (φ k₀)) = T0 (u (φ k₀)) + K (u (φ k₀)) := by
      dsimp only [K]
      change A (u (φ k₀)) = T0 (u (φ k₀)) + (A (u (φ k₀)) - T0 (u (φ k₀)))
      abel
    have h1 : ‖A (u (φ k₀))‖ ≤ ‖T0 (u (φ k₀))‖ + ‖K (u (φ k₀))‖ := by
      rw [hAK]
      exact norm_add_le _ _
    have h2 : ‖T0 (u (φ k₀))‖ ≤ q := by
      calc ‖T0 (u (φ k₀))‖ ≤ ‖T0‖ * ‖u (φ k₀)‖ := T0.le_opNorm _
        _ = ‖T0‖ := by rw [hu_norm, mul_one]
        _ ≤ q := hT0
    linarith
  exact not_lt_of_ge (hAu_lower (φ k₀)) hAk0_upper

/-- The spectrum of `A = T0 + K` outside the closed disk of radius `q` is countable. -/
theorem countable_spectrum_gt {A T0 : X →L[ℂ] X} {q : ℝ}
    (hq0 : 0 ≤ q) (hT0 : ‖T0‖ ≤ q) (hK : IsCompactOperator (A - T0)) :
    { z ∈ spectrum ℂ A | q < ‖z‖ }.Countable := by
  have hunion : { z ∈ spectrum ℂ A | q < ‖z‖ } =
      ⋃ m : ℕ, { z ∈ spectrum ℂ A | q + ((m : ℝ) + 1)⁻¹ ≤ ‖z‖ } := by
    ext z
    simp only [Set.mem_iUnion]
    change (z ∈ spectrum ℂ A ∧ q < ‖z‖) ↔
      ∃ m : ℕ, z ∈ spectrum ℂ A ∧ q + ((m : ℝ) + 1)⁻¹ ≤ ‖z‖
    constructor
    · intro ⟨hzs, hzq⟩
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (‖z‖ - q)⁻¹ ≤ (m : ℝ) + 1 := by
        obtain ⟨m, hm⟩ := exists_nat_ge (‖z‖ - q)⁻¹
        exact ⟨m, hm.trans (by linarith)⟩
      refine ⟨m, hzs, ?_⟩
      have hpos1 : 0 < ‖z‖ - q := sub_pos.mpr hzq
      have hpos2 : 0 < (m : ℝ) + 1 := by positivity
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ ‖z‖ - q :=
        (inv_le_comm₀ hpos2 hpos1).mpr hm
      linarith
    · rintro ⟨m, hzs, hzm⟩
      refine ⟨hzs, ?_⟩
      have hpos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
  rw [hunion]
  refine Set.countable_iUnion fun m => (finite_spectrum_ge hq0 ?_ hT0 hK).countable
  have hpos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- The set of spectral radii `{ ‖z‖ | z ∈ spectrum ℂ A, q < ‖z‖ }` is countable. -/
theorem countable_specRadii {A T0 : X →L[ℂ] X} {q : ℝ}
    (hq0 : 0 ≤ q) (hT0 : ‖T0‖ ≤ q) (hK : IsCompactOperator (A - T0)) :
    ((fun z : ℂ => ‖z‖) '' { z ∈ spectrum ℂ A | q < ‖z‖ }).Countable :=
  (countable_spectrum_gt hq0 hT0 hK).image _

/-- If `q < ρ` and `ρ` is not in the set of spectral radii outside `q`, then there is a closed
annulus `[ρ - δ, ρ + δ]` around `ρ` with `q < ρ - δ` entirely contained in `resolventSet ℂ A`. -/
theorem exists_annulus_resolventSet {A : X →L[ℂ] X} {q ρ : ℝ}
    (hqρ : q < ρ)
    (hρ : ρ ∉ (fun z : ℂ => ‖z‖) '' { z ∈ spectrum ℂ A | q < ‖z‖ }) :
    ∃ δ : ℝ, 0 < δ ∧ q < ρ - δ ∧
      ∀ z : ℂ, ρ - δ ≤ ‖z‖ → ‖z‖ ≤ ρ + δ → z ∈ resolventSet ℂ A := by
  let S : Set ℝ := (fun z : ℂ => ‖z‖) '' spectrum ℂ A
  have hS_closed : IsClosed S :=
    ((spectrum.isCompact A).image continuous_norm).isClosed
  have hρ_notMem : ρ ∉ S := by
    rintro ⟨z, hzs, rfl⟩
    exact hρ ⟨z, ⟨hzs, hqρ⟩, rfl⟩
  rcases Metric.isOpen_iff.mp hS_closed.isOpen_compl ρ hρ_notMem with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) ((ρ - q) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hq_lt : q < ρ - δ := by
    have hle : δ ≤ (ρ - q) / 2 := min_le_right _ _
    linarith
  refine ⟨δ, hδ_pos, hq_lt, fun z hz1 hz2 => ?_⟩
  rw [spectrum.mem_resolventSet_iff]
  by_contra hnu
  have hzs : z ∈ spectrum ℂ A := hnu
  have hdist : dist ‖z‖ ρ < ε := by
    rw [Real.dist_eq, abs_lt]
    have hle : δ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith
  exact hball hdist ⟨z, hzs, rfl⟩

end ComplexHilbert

end NavierStokesPrevalence.FredholmRiesz
