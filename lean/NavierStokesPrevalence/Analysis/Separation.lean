-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.HeatTests
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Separation by solenoidal tests and measurable versions -/

private lemma lp2_integrable_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp Space3 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  have h : (fun x => ‖f x‖ ^ 2) = fun x => inner ℝ (f x) (f x) := by
    ext x
    exact (real_inner_self_eq_norm_sq (f x)).symm
  rw [h]
  exact L2.integrable_inner f f

private lemma lp2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp Space3 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  congr 1
  ext x
  exact real_inner_self_eq_norm_sq (f x)

private lemma memLp2_integrable_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Space3} (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  refine (lp2_integrable_norm_sq (hf.toLp f)).congr ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private lemma memLp2_toLp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Space3} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lp2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Orthogonal-test separation in `H` by smooth compactly supported solenoidal fields. -/
theorem solenoidal_tests_separate_proved : ∀ u : EnergySpace, (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ (u.1 y) (η y) = 0) → u = 0 := by
  intro u horth
  have hgrowth : LocGrowth (1 / 2 : ℝ) ‖u.1‖ (u.1 : Space3 → Space3) := by
    refine ⟨fun R _ => (Lp.memLp u.1).restrict (Metric.ball (0 : Space3) R), fun R hR => ?_⟩
    have hint : Integrable (fun y : Space3 => ‖u.1 y‖ ^ 2) volume := lp2_integrable_norm_sq u.1
    have hle1 : ∫ y in Metric.ball (0 : Space3) R, ‖u.1 y‖ ^ 2 ≤ ∫ y : Space3, ‖u.1 y‖ ^ 2 :=
      setIntegral_le_integral hint (Eventually.of_forall fun y => sq_nonneg ‖u.1 y‖)
    rw [← lp2_norm_sq_eq_integral u.1] at hle1
    have hrpow : 0 ≤ R ^ (1 / 2 : ℝ) := Real.rpow_nonneg hR.le _
    have hbase : ‖u.1‖ ≤ ‖u.1‖ * (1 + R ^ (1 / 2 : ℝ)) := by
      calc ‖u.1‖ = ‖u.1‖ * 1 := (mul_one _).symm
        _ ≤ ‖u.1‖ * (1 + R ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg u.1)
    have hle2 : ‖u.1‖ ^ 2 ≤ (‖u.1‖ * (1 + R ^ (1 / 2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg u.1) hbase 2
    exact hle1.trans hle2
  have hae : (u.1 : Space3 → Space3) =ᵐ[volume] fun _ => (0 : Space3) :=
    solenoidal_liouville (1 / 2 : ℝ) ‖u.1‖ (by norm_num) (by norm_num) (norm_nonneg u.1)
      (u.1 : Space3 → Space3) hgrowth u.2 horth
  apply Subtype.ext
  change u.1 = (0 : L2Field)
  rw [Lp.ext_iff]
  exact hae.trans (Lp.coeFn_zero Space3 2 (volume : Measure Space3)).symm

/-- For weakly divergence-free slices of growth `R^d`, `d < 1`, with continuous pairings: joint a.e. strongly measurable space-time representative agreeing a.e. on every slice `s ∈ [σ, S]`. -/
private def ballN (k : ℕ) : Set Space3 := Metric.ball (0 : Space3) ((k : ℝ) + 1)

private lemma measurableSet_ballN (k : ℕ) : MeasurableSet (ballN k) :=
  Metric.isOpen_ball.measurableSet

private lemma ballN_subset {k m : ℕ} (h : k ≤ m) : ballN k ⊆ ballN m := by
  apply Metric.ball_subset_ball
  have hk : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
  linarith

private lemma mem_ballN_floor (x : Space3) : x ∈ ballN ⌊‖x‖⌋₊ := by
  rw [ballN, Metric.mem_ball, dist_zero_right]
  exact Nat.lt_floor_add_one ‖x‖

private lemma subset_ballN_of_hasCompactSupport {α : Type*} [Zero α] {g : Space3 → α}
    (hg : HasCompactSupport g) : ∃ k : ℕ, tsupport g ⊆ ballN k := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_ball (0 : Space3)
  refine ⟨⌊max 0 R⌋₊, hR.trans (Metric.ball_subset_ball ?_)⟩
  have h1 : R ≤ max 0 R := le_max_right 0 R
  have h2 : max 0 R < (⌊max 0 R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max 0 R)
  linarith

private noncomputable abbrev muBall (k : ℕ) : Measure Space3 := volume.restrict (ballN k)

private noncomputable abbrev HBall (k : ℕ) : Type := Lp Space3 2 (muBall k)

private lemma muBall_restrict {k m : ℕ} (h : k ≤ m) :
    (muBall m).restrict (ballN k) = muBall k := by
  rw [muBall, muBall, Measure.restrict_restrict (measurableSet_ballN k),
    Set.inter_eq_left.mpr (ballN_subset h)]

private lemma memLp_extBall (k : ℕ) (ψ : HBall k) :
    MemLp (Set.indicator (ballN k) (ψ : Space3 → Space3)) 2 (muBall (k + 1)) :=
  ((memLp_indicator_iff_restrict (measurableSet_ballN k).nullMeasurableSet).mpr
    (Lp.memLp ψ)).restrict (ballN (k + 1))

private noncomputable def extBall (k : ℕ) (ψ : HBall k) : HBall (k + 1) :=
  (memLp_extBall k ψ).toLp (Set.indicator (ballN k) (ψ : Space3 → Space3))

private lemma inner_extBall (k : ℕ) (v : HBall (k + 1)) (ψ : HBall k) :
    inner ℝ v (extBall k ψ) = ∫ y in ballN k, inner ℝ (v y) (ψ y) := by
  rw [L2.inner_def]
  have hcongr : (fun y : Space3 => inner ℝ (v y) ((extBall k ψ) y)) =ᵐ[muBall (k + 1)]
      Set.indicator (ballN k) (fun y : Space3 => inner ℝ (v y) (ψ y)) := by
    filter_upwards [(memLp_extBall k ψ).coeFn_toLp] with y hy
    dsimp only [extBall]
    rw [hy]
    by_cases hmem : y ∈ ballN k
    · simp [hmem]
    · simp [hmem]
  rw [integral_congr_ae hcongr, integral_indicator (measurableSet_ballN k),
    muBall_restrict (Nat.le_succ k)]

private lemma ae_eq_of_inner_extBall (k : ℕ) {v : HBall (k + 1)} {u : HBall k}
    (h : ∀ ψ : HBall k, inner ℝ v (extBall k ψ) = inner ℝ u ψ) :
    (v : Space3 → Space3) =ᵐ[muBall k] (u : Space3 → Space3) := by
  have hvm : MemLp (v : Space3 → Space3) 2 (muBall k) := by
    rw [← muBall_restrict (Nat.le_succ k)]
    exact (Lp.memLp v).restrict (ballN k)
  let vk : HBall k := hvm.toLp (v : Space3 → Space3)
  have hvk_eq : vk = u := by
    apply ext_inner_right ℝ
    intro ψ
    rw [← h ψ, inner_extBall, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvm.coeFn_toLp] with y hy
    rw [hy]
  have hae : (vk : Space3 → Space3) =ᵐ[muBall k] (u : Space3 → Space3) := by
    rw [hvk_eq]
  exact hvm.coeFn_toLp.symm.trans hae

private abbrev WeakBallProd : Type := ∀ k : ℕ, WeakDual ℝ (HBall k)

private noncomputable def vOf (α : WeakBallProd) (k : ℕ) : HBall k :=
  (InnerProductSpace.toDual ℝ (HBall k)).symm (WeakDual.toStrongDual (α k))

private lemma inner_vOf (α : WeakBallProd) (k : ℕ) (ψ : HBall k) :
    inner ℝ (vOf α k) ψ = (α k) ψ :=
  InnerProductSpace.toDual_symm_apply

private lemma norm_vOf (α : WeakBallProd) (k : ℕ) :
    ‖vOf α k‖ = ‖WeakDual.toStrongDual (α k)‖ :=
  LinearIsometryEquiv.norm_map _ _

private noncomputable def glueOf (α : WeakBallProd) (x : Space3) : Space3 :=
  (vOf α ⌊‖x‖⌋₊ : Space3 → Space3) x

private lemma vOf_ae_eq_le (α : WeakBallProd)
    (hcoh : ∀ k : ℕ, ∀ ψ : HBall k, (α (k + 1)) (extBall k ψ) = (α k) ψ)
    {k m : ℕ} (hkm : k ≤ m) :
    (vOf α m : Space3 → Space3) =ᵐ[muBall k] (vOf α k : Space3 → Space3) := by
  induction m, hkm using Nat.le_induction with
  | base => exact EventuallyEq.rfl
  | succ m hkm ih =>
    have hstep : (vOf α (m + 1) : Space3 → Space3) =ᵐ[muBall m] (vOf α m : Space3 → Space3) := by
      apply ae_eq_of_inner_extBall m
      intro ψ
      rw [inner_vOf, inner_vOf]
      exact hcoh m ψ
    have hstep_k : (vOf α (m + 1) : Space3 → Space3) =ᵐ[muBall k] (vOf α m : Space3 → Space3) := by
      rw [← muBall_restrict hkm]
      exact ae_restrict_of_ae hstep
    exact hstep_k.trans ih

private lemma glueOf_ae_eq (α : WeakBallProd)
    (hcoh : ∀ k : ℕ, ∀ ψ : HBall k, (α (k + 1)) (extBall k ψ) = (α k) ψ) (k : ℕ) :
    glueOf α =ᵐ[muBall k] (vOf α k : Space3 → Space3) := by
  have hall : ∀ m : ℕ, ∀ᵐ x ∂(muBall k), ⌊‖x‖⌋₊ = m →
      (vOf α m : Space3 → Space3) x = (vOf α k : Space3 → Space3) x := by
    intro m
    by_cases hkm : k ≤ m
    · filter_upwards [vOf_ae_eq_le α hcoh hkm] with x hx _
      exact hx
    · have hmk : m ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hkm)
      have hsub : (vOf α k : Space3 → Space3) =ᵐ[(muBall k).restrict (ballN m)]
          (vOf α m : Space3 → Space3) := by
        rw [muBall_restrict hmk]
        exact vOf_ae_eq_le α hcoh hmk
      rw [EventuallyEq, ae_restrict_iff' (measurableSet_ballN m)] at hsub
      filter_upwards [hsub] with x hx hfloor
      have hmem : x ∈ ballN m := by
        rw [← hfloor]
        exact mem_ballN_floor x
      exact (hx hmem).symm
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with x hx
  exact hx ⌊‖x‖⌋₊ rfl

private lemma rpow_floor_add_one_bound {d R : ℝ} (hd : 0 < d) (hd1 : d < 1) (hR : 0 < R) :
    1 + ((⌊R⌋₊ : ℝ) + 1) ^ d ≤ 3 * (1 + R ^ d) := by
  have hfloor : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR.le
  have hbase_nonneg : 0 ≤ (⌊R⌋₊ : ℝ) + 1 := by positivity
  have hrpow_nonneg : 0 ≤ R ^ d := Real.rpow_nonneg hR.le d
  by_cases hR1 : R ≤ 1
  · have hle2 : (⌊R⌋₊ : ℝ) + 1 ≤ 2 := by linarith
    have hd2 : ((⌊R⌋₊ : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d :=
      Real.rpow_le_rpow hbase_nonneg hle2 hd.le
    have h21 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1.le
    rw [Real.rpow_one] at h21
    linarith
  · have h1R : 1 ≤ R := le_of_not_ge hR1
    have hle2R : (⌊R⌋₊ : ℝ) + 1 ≤ 2 * R := by linarith
    have hd2R : ((⌊R⌋₊ : ℝ) + 1) ^ d ≤ (2 * R) ^ d :=
      Real.rpow_le_rpow hbase_nonneg hle2R hd.le
    rw [Real.mul_rpow (by norm_num) hR.le] at hd2R
    have h21 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1.le
    rw [Real.rpow_one] at h21
    have hmul : (2 : ℝ) ^ d * R ^ d ≤ 2 * R ^ d :=
      mul_le_mul_of_nonneg_right h21 hrpow_nonneg
    linarith

private lemma glueOf_locGrowth {d C_poly : ℝ} (hd : 0 < d) (hd1 : d < 1) (hC : 0 ≤ C_poly)
    (α : WeakBallProd)
    (hnorm : ∀ k : ℕ, ‖WeakDual.toStrongDual (α k)‖ ≤ C_poly * (1 + ((k : ℝ) + 1) ^ d))
    (hcoh : ∀ k : ℕ, ∀ ψ : HBall k, (α (k + 1)) (extBall k ψ) = (α k) ψ) :
    LocGrowth d (3 * C_poly) (glueOf α) := by
  have hmem_k : ∀ k : ℕ, MemLp (glueOf α) 2 (muBall k) := fun k =>
    (Lp.memLp (vOf α k)).ae_eq (glueOf_ae_eq α hcoh k).symm
  refine ⟨?_, ?_⟩
  · intro R hR
    let k : ℕ := ⌊R⌋₊
    have hsub : Metric.ball (0 : Space3) R ⊆ ballN k :=
      Metric.ball_subset_ball (Nat.lt_floor_add_one R).le
    have hres : volume.restrict (Metric.ball (0 : Space3) R) =
        (muBall k).restrict (Metric.ball (0 : Space3) R) := by
      rw [muBall, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hsub]
    rw [hres]
    exact (hmem_k k).restrict (Metric.ball (0 : Space3) R)
  · intro R hR
    let k : ℕ := ⌊R⌋₊
    have hsub : Metric.ball (0 : Space3) R ⊆ ballN k :=
      Metric.ball_subset_ball (Nat.lt_floor_add_one R).le
    have hint_k : Integrable (fun y : Space3 => ‖glueOf α y‖ ^ 2) (muBall k) :=
      memLp2_integrable_norm_sq (hmem_k k)
    have hle1 : ∫ y in Metric.ball (0 : Space3) R, ‖glueOf α y‖ ^ 2 ≤
        ∫ y in ballN k, ‖glueOf α y‖ ^ 2 := by
      have hres : volume.restrict (Metric.ball (0 : Space3) R) =
          (muBall k).restrict (Metric.ball (0 : Space3) R) := by
        rw [muBall, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
          Set.inter_eq_left.mpr hsub]
      change ∫ y, ‖glueOf α y‖ ^ 2 ∂(volume.restrict (Metric.ball (0 : Space3) R)) ≤
        ∫ y, ‖glueOf α y‖ ^ 2 ∂(muBall k)
      rw [hres]
      exact setIntegral_le_integral hint_k (Eventually.of_forall fun y => sq_nonneg _)
    have heq_v : ∫ y in ballN k, ‖glueOf α y‖ ^ 2 = ‖vOf α k‖ ^ 2 := by
      rw [lp2_norm_sq_eq_integral (vOf α k)]
      refine integral_congr_ae ?_
      filter_upwards [glueOf_ae_eq α hcoh k] with y hy
      rw [hy]
    rw [heq_v, norm_vOf] at hle1
    have hbound1 : ‖WeakDual.toStrongDual (α k)‖ ≤ 3 * C_poly * (1 + R ^ d) := by
      calc ‖WeakDual.toStrongDual (α k)‖
          ≤ C_poly * (1 + ((k : ℝ) + 1) ^ d) := hnorm k
        _ ≤ C_poly * (3 * (1 + R ^ d)) :=
          mul_le_mul_of_nonneg_left (rpow_floor_add_one_bound hd hd1 hR) hC
        _ = 3 * C_poly * (1 + R ^ d) := by ring
    exact hle1.trans (pow_le_pow_left₀ (norm_nonneg _) hbound1 2)

private lemma glueOf_integrable_and_integral_eq (α : WeakBallProd)
    (hcoh : ∀ k : ℕ, ∀ ψ : HBall k, (α (k + 1)) (extBall k ψ) = (α k) ψ)
    {g : Space3 → Space3} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (k : ℕ) (hk : tsupport g ⊆ ballN k) :
    Integrable (fun y : Space3 => inner ℝ (glueOf α y) (g y)) volume ∧
      ∫ y : Space3, inner ℝ (glueOf α y) (g y) =
        (α k) (((hg_cont.memLp_of_hasCompactSupport hg_supp).restrict (ballN k)).toLp g) := by
  let hg_lp : MemLp g 2 (muBall k) :=
    (hg_cont.memLp_of_hasCompactSupport hg_supp).restrict (ballN k)
  let g_k : HBall k := hg_lp.toLp g
  have hind : (fun y : Space3 => inner ℝ (glueOf α y) (g y)) =
      Set.indicator (ballN k) (fun y : Space3 => inner ℝ (glueOf α y) (g y)) := by
    ext y
    by_cases hy : y ∈ ballN k
    · simp [hy]
    · have hnot : y ∉ tsupport g := fun h => hy (hk h)
      simp [hy, image_eq_zero_of_notMem_tsupport hnot]
  have hcongr : (fun y : Space3 => inner ℝ (glueOf α y) (g y)) =ᵐ[muBall k]
      fun y : Space3 => inner ℝ ((vOf α k) y) (g_k y) := by
    filter_upwards [glueOf_ae_eq α hcoh k, hg_lp.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2]
  have hint_on : Integrable (fun y : Space3 => inner ℝ (glueOf α y) (g y)) (muBall k) :=
    (L2.integrable_inner (vOf α k) g_k).congr hcongr.symm
  refine ⟨?_, ?_⟩
  · rw [hind, integrable_indicator_iff (measurableSet_ballN k)]
    exact hint_on
  · rw [hind, integral_indicator (measurableSet_ballN k), integral_congr_ae hcongr,
      ← L2.inner_def, inner_vOf]

private def XSet (d C_poly : ℝ) : Set WeakBallProd :=
  { α : WeakBallProd |
    (∀ k : ℕ, WeakDual.toStrongDual (α k) ∈
      Metric.closedBall (0 : StrongDual ℝ (HBall k)) (C_poly * (1 + ((k : ℝ) + 1) ^ d))) ∧
    (∀ k : ℕ, ∀ ψ : HBall k, (α (k + 1)) (extBall k ψ) = (α k) ψ) ∧
    (∀ φ : Space3 → ℝ, ∀ hφ : IsSmoothCompactScalar φ, ∀ k : ℕ,
      tsupport (gradScalar φ) ⊆ ballN k →
      (α k) ((((continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport
        (hasCompactSupport_gradScalar hφ)).restrict (ballN k)).toLp (gradScalar φ)) = 0) }

private lemma isCompact_XSet (d C_poly : ℝ) : IsCompact (XSet d C_poly) := by
  let KSet : Set WeakBallProd := Set.pi Set.univ fun k : ℕ =>
    WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (HBall k)) (C_poly * (1 + ((k : ℝ) + 1) ^ d))
  have hK : IsCompact KSet :=
    isCompact_univ_pi fun k =>
      WeakDual.isCompact_closedBall (0 : StrongDual ℝ (HBall k)) (C_poly * (1 + ((k : ℝ) + 1) ^ d))
  let C1 : Set WeakBallProd :=
    ⋂ (k : ℕ) (ψ : HBall k), { α : WeakBallProd | (α (k + 1)) (extBall k ψ) = (α k) ψ }
  have hC1 : IsClosed C1 :=
    isClosed_iInter fun k => isClosed_iInter fun ψ =>
      isClosed_eq ((WeakDual.eval_continuous (extBall k ψ)).comp (continuous_apply (k + 1)))
        ((WeakDual.eval_continuous ψ).comp (continuous_apply k))
  let C2 : Set WeakBallProd :=
    ⋂ (φ : Space3 → ℝ) (hφ : IsSmoothCompactScalar φ) (k : ℕ)
      (_ : tsupport (gradScalar φ) ⊆ ballN k),
      { α : WeakBallProd |
        (α k) ((((continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport
          (hasCompactSupport_gradScalar hφ)).restrict (ballN k)).toLp (gradScalar φ)) = 0 }
  have hC2 : IsClosed C2 :=
    isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun k =>
      isClosed_iInter fun _ =>
        isClosed_eq ((WeakDual.eval_continuous _).comp (continuous_apply k)) continuous_const
  have heq : XSet d C_poly = KSet ∩ (C1 ∩ C2) := by
    ext α
    simp [XSet, KSet, C1, C2]
  rw [heq]
  exact hK.inter_right (hC1.inter hC2)

private abbrev SolTest : Type :=
  { p : (Space3 → Space3) × ℕ // IsSmoothCompactSolenoidal p.1 ∧ tsupport p.1 ⊆ ballN p.2 }

private noncomputable def evalSolTest {d C_poly : ℝ} (x : XSet d C_poly) (p : SolTest) : ℝ :=
  (x.1 p.1.2) (((p.2.1.1.1.continuous.memLp_of_hasCompactSupport p.2.1.1.2).restrict
    (ballN p.1.2)).toLp p.1.1)

private lemma continuous_evalSolTest (d C_poly : ℝ) :
    Continuous (evalSolTest (d := d) (C_poly := C_poly)) :=
  continuous_pi fun p =>
    (WeakDual.eval_continuous _).comp ((continuous_apply p.1.2).comp continuous_subtype_val)

private lemma injective_evalSolTest {d C_poly : ℝ} (hd : 0 < d) (hd1 : d < 1) (hC : 0 ≤ C_poly) :
    Function.Injective (evalSolTest (d := d) (C_poly := C_poly)) := by
  intro x₁ x₂ hJ
  have hnorm₁ : ∀ k : ℕ, ‖WeakDual.toStrongDual (x₁.1 k)‖ ≤ C_poly * (1 + ((k : ℝ) + 1) ^ d) := by
    intro k
    simpa [Metric.mem_closedBall, dist_zero_right] using x₁.2.1 k
  have hnorm₂ : ∀ k : ℕ, ‖WeakDual.toStrongDual (x₂.1 k)‖ ≤ C_poly * (1 + ((k : ℝ) + 1) ^ d) := by
    intro k
    simpa [Metric.mem_closedBall, dist_zero_right] using x₂.2.1 k
  have hloc₁ : LocGrowth d (3 * C_poly) (glueOf x₁.1) :=
    glueOf_locGrowth hd hd1 hC x₁.1 hnorm₁ x₁.2.2.1
  have hloc₂ : LocGrowth d (3 * C_poly) (glueOf x₂.1) :=
    glueOf_locGrowth hd hd1 hC x₂.1 hnorm₂ x₂.2.2.1
  let w : Space3 → Space3 := fun y => glueOf x₁.1 y - glueOf x₂.1 y
  have hloc_w : LocGrowth d (6 * C_poly) w := by
    refine ⟨fun R hR => (hloc₁.1 R hR).sub (hloc₂.1 R hR), fun R hR => ?_⟩
    have hint₁ : Integrable (fun y : Space3 => ‖glueOf x₁.1 y‖ ^ 2)
        (volume.restrict (Metric.ball (0 : Space3) R)) :=
      memLp2_integrable_norm_sq (hloc₁.1 R hR)
    have hint₂ : Integrable (fun y : Space3 => ‖glueOf x₂.1 y‖ ^ 2)
        (volume.restrict (Metric.ball (0 : Space3) R)) :=
      memLp2_integrable_norm_sq (hloc₂.1 R hR)
    have hint_w : Integrable (fun y : Space3 => ‖w y‖ ^ 2)
        (volume.restrict (Metric.ball (0 : Space3) R)) :=
      memLp2_integrable_norm_sq ((hloc₁.1 R hR).sub (hloc₂.1 R hR))
    have hpt : ∀ y : Space3, ‖w y‖ ^ 2 ≤ 2 * ‖glueOf x₁.1 y‖ ^ 2 + 2 * ‖glueOf x₂.1 y‖ ^ 2 := by
      intro y
      have htri : ‖w y‖ ≤ ‖glueOf x₁.1 y‖ + ‖glueOf x₂.1 y‖ := norm_sub_le _ _
      have hsq : ‖w y‖ ^ 2 ≤ (‖glueOf x₁.1 y‖ + ‖glueOf x₂.1 y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2ab : 0 ≤ (‖glueOf x₁.1 y‖ - ‖glueOf x₂.1 y‖) ^ 2 := sq_nonneg _
      linarith
    have hint_rhs : Integrable (fun y : Space3 =>
        2 * ‖glueOf x₁.1 y‖ ^ 2 + 2 * ‖glueOf x₂.1 y‖ ^ 2)
        (volume.restrict (Metric.ball (0 : Space3) R)) :=
      (hint₁.const_mul 2).add (hint₂.const_mul 2)
    have hle_int : ∫ y in Metric.ball (0 : Space3) R, ‖w y‖ ^ 2 ≤
        ∫ y in Metric.ball (0 : Space3) R,
          (2 * ‖glueOf x₁.1 y‖ ^ 2 + 2 * ‖glueOf x₂.1 y‖ ^ 2) :=
      integral_mono hint_w hint_rhs hpt
    rw [integral_add (hint₁.const_mul 2) (hint₂.const_mul 2),
      integral_const_mul, integral_const_mul] at hle_int
    have hb₁ := hloc₁.2 R hR
    have hb₂ := hloc₂.2 R hR
    linarith
  have hdiv_w : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ y : Space3, inner ℝ (w y) (gradScalar φ y) = 0 := by
    intro φ hφ
    obtain ⟨k, hk⟩ := subset_ballN_of_hasCompactSupport (hasCompactSupport_gradScalar hφ)
    have h1 := glueOf_integrable_and_integral_eq x₁.1 x₁.2.2.1
      (continuous_gradScalar_of_smooth hφ.1) (hasCompactSupport_gradScalar hφ) k hk
    have h2 := glueOf_integrable_and_integral_eq x₂.1 x₂.2.2.1
      (continuous_gradScalar_of_smooth hφ.1) (hasCompactSupport_gradScalar hφ) k hk
    have hsub_eq : (fun y : Space3 => inner ℝ (w y) (gradScalar φ y)) =
        fun y : Space3 => inner ℝ (glueOf x₁.1 y) (gradScalar φ y) -
          inner ℝ (glueOf x₂.1 y) (gradScalar φ y) := by
      ext y
      exact inner_sub_left _ _ _
    rw [hsub_eq, integral_sub h1.1 h2.1, h1.2, h2.2, x₁.2.2.2 φ hφ k hk,
      x₂.2.2.2 φ hφ k hk, sub_self]
  have horth_w : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ∫ y : Space3, inner ℝ (w y) (η y) = 0 := by
    intro η hη
    obtain ⟨k, hk⟩ := subset_ballN_of_hasCompactSupport hη.1.2
    have h1 := glueOf_integrable_and_integral_eq x₁.1 x₁.2.2.1
      hη.1.1.continuous hη.1.2 k hk
    have h2 := glueOf_integrable_and_integral_eq x₂.1 x₂.2.2.1
      hη.1.1.continuous hη.1.2 k hk
    have hsub_eq : (fun y : Space3 => inner ℝ (w y) (η y)) =
        fun y : Space3 => inner ℝ (glueOf x₁.1 y) (η y) -
          inner ℝ (glueOf x₂.1 y) (η y) := by
      ext y
      exact inner_sub_left _ _ _
    have hp : evalSolTest x₁ ⟨(η, k), hη, hk⟩ = evalSolTest x₂ ⟨(η, k), hη, hk⟩ :=
      congr_fun hJ ⟨(η, k), hη, hk⟩
    rw [hsub_eq, integral_sub h1.1 h2.1, h1.2, h2.2]
    exact sub_eq_zero.mpr hp
  have hw0 : w =ᵐ[volume] fun _ => (0 : Space3) :=
    solenoidal_liouville d (6 * C_poly) hd hd1 (by positivity) w hloc_w hdiv_w horth_w
  apply Subtype.ext
  funext k
  have hglue_eq : glueOf x₁.1 =ᵐ[muBall k] glueOf x₂.1 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hw0] with y hy
    exact sub_eq_zero.mp hy
  have hv_ae : (vOf x₁.1 k : Space3 → Space3) =ᵐ[muBall k] (vOf x₂.1 k : Space3 → Space3) :=
    (glueOf_ae_eq x₁.1 x₁.2.2.1 k).symm.trans (hglue_eq.trans (glueOf_ae_eq x₂.1 x₂.2.2.1 k))
  have hv_eq : vOf x₁.1 k = vOf x₂.1 k := Lp.ext_iff.mpr hv_ae
  apply WeakDual.toStrongDual.injective
  exact (InnerProductSpace.toDual ℝ (HBall k)).symm.injective hv_eq

private lemma weak_continuous_on_balls
    {σ S d C_poly : ℝ} {z : ℝ → Space3 → Space3}
    (hd : 0 < d) (hd1 : d < 1) (hC : 0 ≤ C_poly)
    (hmem : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
      MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hdiv : ∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0)
    (hbound : ∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R →
      ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2)
    (hcont : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S))
    (k : ℕ) (ψ : HBall k) :
    ContinuousOn (fun s : ℝ =>
      if hs : s ∈ Set.Icc σ S then
        inner ℝ ((hmem s hs ((k : ℝ) + 1) (by positivity)).toLp (z s)) ψ
      else 0) (Set.Icc σ S) := by
  let zLp : ∀ (s : Set.Icc σ S) (m : ℕ), HBall m := fun s m =>
    (hmem s.1 s.2 ((m : ℝ) + 1) (by positivity)).toLp (z s.1)
  have hzLp_ae : ∀ (s : Set.Icc σ S) (m : ℕ),
      (zLp s m : Space3 → Space3) =ᵐ[muBall m] z s.1 := fun s m =>
    (hmem s.1 s.2 ((m : ℝ) + 1) (by positivity)).coeFn_toLp
  let Φ_raw : Set.Icc σ S → WeakBallProd := fun s m =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (HBall m) (zLp s m))
  have hΦ_mem : ∀ s : Set.Icc σ S, Φ_raw s ∈ XSet d C_poly := by
    intro s
    refine ⟨?_, ?_, ?_⟩
    · intro m
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm_eq : ‖WeakDual.toStrongDual (Φ_raw s m)‖ = ‖zLp s m‖ :=
        LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (HBall m)) (zLp s m)
      rw [hnorm_eq]
      have hsq_eq : ‖zLp s m‖ ^ 2 =
          ∫ y in Metric.ball (0 : Space3) ((m : ℝ) + 1), ‖z s.1 y‖ ^ 2 :=
        memLp2_toLp_norm_sq (hmem s.1 s.2 ((m : ℝ) + 1) (by positivity))
      have hsq : ‖zLp s m‖ ^ 2 ≤ (C_poly * (1 + ((m : ℝ) + 1) ^ d)) ^ 2 := by
        rw [hsq_eq]
        exact hbound s.1 s.2 ((m : ℝ) + 1) (by positivity)
      have hM_nonneg : 0 ≤ C_poly * (1 + ((m : ℝ) + 1) ^ d) := by positivity
      exact le_of_pow_le_pow_left₀ (by norm_num) hM_nonneg hsq
    · intro m φ_m
      change inner ℝ (zLp s (m + 1)) (extBall m φ_m) = inner ℝ (zLp s m) φ_m
      rw [inner_extBall, L2.inner_def]
      refine integral_congr_ae ?_
      have h1 : (zLp s (m + 1) : Space3 → Space3) =ᵐ[muBall m] z s.1 := by
        rw [← muBall_restrict (Nat.le_succ m)]
        exact ae_restrict_of_ae (hzLp_ae s (m + 1))
      filter_upwards [h1, hzLp_ae s m] with y hy1 hy2
      rw [hy1, hy2]
    · intro φ hφ m hm
      let g_m : HBall m :=
        (((continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport
          (hasCompactSupport_gradScalar hφ)).restrict (ballN m)).toLp (gradScalar φ)
      change inner ℝ (zLp s m) g_m = 0
      rw [L2.inner_def]
      have hcongr : (fun y : Space3 => inner ℝ ((zLp s m) y) (g_m y)) =ᵐ[muBall m]
          fun y : Space3 => inner ℝ (z s.1 y) (gradScalar φ y) := by
        filter_upwards [hzLp_ae s m,
          (((continuous_gradScalar_of_smooth hφ.1).memLp_of_hasCompactSupport
            (hasCompactSupport_gradScalar hφ)).restrict (ballN m)).coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2]
      rw [integral_congr_ae hcongr, ← integral_indicator (measurableSet_ballN m)]
      have hind : Set.indicator (ballN m) (fun y : Space3 => inner ℝ (z s.1 y) (gradScalar φ y)) =
          fun y : Space3 => inner ℝ (z s.1 y) (gradScalar φ y) := by
        ext y
        by_cases hy : y ∈ ballN m
        · simp [hy]
        · have hnot : y ∉ tsupport (gradScalar φ) := fun h => hy (hm h)
          simp [hy, image_eq_zero_of_notMem_tsupport hnot]
      rw [hind]
      exact hdiv s.1 s.2 φ hφ
  let Φ : Set.Icc σ S → XSet d C_poly := fun s => ⟨Φ_raw s, hΦ_mem s⟩
  have : CompactSpace (XSet d C_poly) := isCompact_iff_compactSpace.mp (isCompact_XSet d C_poly)
  have hEmb : Topology.IsEmbedding (evalSolTest (d := d) (C_poly := C_poly)) :=
    ((continuous_evalSolTest d C_poly).isClosedEmbedding
      (injective_evalSolTest hd hd1 hC)).isEmbedding
  have hcomp_cont : Continuous (evalSolTest (d := d) (C_poly := C_poly) ∘ Φ) := by
    refine continuous_pi fun p => ?_
    have heq_p : (fun s : Set.Icc σ S => evalSolTest (Φ s) p) =
        fun s : Set.Icc σ S => ∫ y : Space3, inner ℝ (z s.1 y) (p.1.1 y) := by
      ext s
      let η_m : HBall p.1.2 :=
        ((p.2.1.1.1.continuous.memLp_of_hasCompactSupport p.2.1.1.2).restrict
          (ballN p.1.2)).toLp p.1.1
      change inner ℝ (zLp s p.1.2) η_m = ∫ y : Space3, inner ℝ (z s.1 y) (p.1.1 y)
      rw [L2.inner_def]
      have hcongr : (fun y : Space3 => inner ℝ ((zLp s p.1.2) y) (η_m y)) =ᵐ[muBall p.1.2]
          fun y : Space3 => inner ℝ (z s.1 y) (p.1.1 y) := by
        filter_upwards [hzLp_ae s p.1.2,
          ((p.2.1.1.1.continuous.memLp_of_hasCompactSupport p.2.1.1.2).restrict
            (ballN p.1.2)).coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2]
      rw [integral_congr_ae hcongr, ← integral_indicator (measurableSet_ballN p.1.2)]
      congr 1
      ext y
      by_cases hy : y ∈ ballN p.1.2
      · simp [hy]
      · have hnot : y ∉ tsupport p.1.1 := fun h => hy (p.2.2 h)
        simp [hy, image_eq_zero_of_notMem_tsupport hnot]
    change Continuous fun s : Set.Icc σ S => evalSolTest (Φ s) p
    rw [heq_p]
    exact continuousOn_iff_continuous_domRestrict.mp (hcont p.1.1 p.2.1)
  have hΦ_cont : Continuous Φ := hEmb.continuous_iff.mpr hcomp_cont
  have heval_cont : Continuous (fun s : Set.Icc σ S => ((Φ s).1 k) ψ) :=
    (WeakDual.eval_continuous ψ).comp ((continuous_apply k).comp (continuous_subtype_val.comp hΦ_cont))
  rw [continuousOn_iff_continuous_domRestrict]
  refine heval_cont.congr fun s => ?_
  rw [Set.domRestrict_apply, dite_eq_left_of_eq_true (eq_true s.2)]
  rfl

private lemma countable_of_orthonormal {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {ι : Type*} {b : ι → E}
    (hb : Orthonormal ℝ b) : Countable ι := by
  let s : ι → Set E := fun i => Metric.ball (b i) (1 / 2 : ℝ)
  have ho : ∀ i : ι, IsOpen (s i) := fun _ => Metric.isOpen_ball
  have hne : ∀ i : ι, (s i).Nonempty := fun i => Metric.nonempty_ball.mpr (by norm_num)
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rw [Metric.mem_ball] at hxi hxj
    have htri : dist (b i) (b j) < (1 : ℝ) := by
      calc dist (b i) (b j)
          ≤ dist (b i) x + dist x (b j) := dist_triangle (b i) x (b j)
        _ = dist x (b i) + dist x (b j) := by rw [dist_comm (b i) x]
        _ < (1 / 2 : ℝ) + (1 / 2 : ℝ) := add_lt_add hxi hxj
        _ = 1 := by norm_num
    have hsq_lt : dist (b i) (b j) ^ 2 < 1 := by
      nlinarith [dist_nonneg (x := b i) (y := b j)]
    have hsq_eq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
        inner_sub_right, inner_sub_right, hb.2 hij, hb.2 hij.symm,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hb.1 i, hb.1 j]
      norm_num
    linarith
  exact Pairwise.countable_of_isOpen_disjoint hd ho hne

private lemma exists_monotone_finset_exhaustion {ι : Type*} [Countable ι] :
    ∃ F : ℕ → Finset ι, Monotone F ∧ Filter.Tendsto F Filter.atTop Filter.atTop := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hfin : ∀ n : ℕ, (e ⁻¹' (Finset.range n : Set ℕ)).Finite := fun n =>
    (Finset.finite_toSet (Finset.range n)).preimage he.injOn
  let F : ℕ → Finset ι := fun n => (hfin n).toFinset
  have hmem : ∀ (n : ℕ) (i : ι), i ∈ F n ↔ e i < n := by
    intro n i
    simp [F]
  refine ⟨F, ?_, ?_⟩
  · intro m n hmn i hi
    rw [hmem] at hi ⊢
    exact Nat.lt_of_lt_of_le hi hmn
  · rw [Filter.tendsto_atTop_atTop]
    intro A
    refine ⟨A.sup e + 1, fun n hn i hi => ?_⟩
    rw [hmem]
    have hle : e i ≤ A.sup e := Finset.le_sup hi
    omega

private lemma orthonormal_norm_sum_sq {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ι → E} (hb : Orthonormal ℝ b) (A : Finset ι) (a : ι → ℝ) :
    ‖∑ i ∈ A, a i • b i‖ ^ 2 = ∑ i ∈ A, (a i) ^ 2 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← real_inner_self_eq_norm_sq]
    have horth : inner ℝ (a j • b j) (∑ i ∈ s, a i • b i) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : j ≠ i := fun h => hj (h ▸ hi)
      rw [real_inner_smul_left, real_inner_smul_right, hb.2 hne, mul_zero, mul_zero]
    have horth2 : inner ℝ (∑ i ∈ s, a i • b i) (a j • b j) = 0 := by
      rw [real_inner_comm, horth]
    rw [inner_add_left, inner_add_right, inner_add_right, horth, horth2, add_zero, zero_add,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ih, norm_smul,
      hb.1 j, mul_one, Real.norm_eq_abs, sq_abs]

private lemma lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : Finset ι) (f : ι → Lp Space3 2 μ) :
    ((∑ i ∈ A, f i : Lp Space3 2 μ) : α → Space3) =ᵐ[μ]
      fun x => ∑ i ∈ A, (f i : α → Space3) x := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Lp.coeFn_zero Space3 2 μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma memLp_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : Finset ι) {f : ι → α → Space3} (hf : ∀ i ∈ A, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ A, f i x) 2 μ := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_mem : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have hs_mem : MemLp (fun x => ∑ i ∈ s, f i x) 2 μ :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact ha_mem.add hs_mem

private lemma measurable_of_continuousOn_Icc_zero {σ S : ℝ} {c : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc σ S))
    (hc_out : ∀ s : ℝ, s ∉ Set.Icc σ S → c s = 0) :
    Measurable c := by
  intro U hU
  have hcont_sub : Continuous ((Set.Icc σ S).domRestrict c) :=
    continuousOn_iff_continuous_domRestrict.mp hc_cont
  have hinter : MeasurableSet (c ⁻¹' U ∩ Set.Icc σ S) := by
    have himg : Subtype.val '' (((Set.Icc σ S).domRestrict c) ⁻¹' U) = c ⁻¹' U ∩ Set.Icc σ S := by
      ext s
      constructor
      · rintro ⟨⟨t, htI⟩, htU, rfl⟩
        exact ⟨htU, htI⟩
      · rintro ⟨hsU, hsI⟩
        exact ⟨⟨s, hsI⟩, hsU, rfl⟩
    rw [← himg]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image'
      (hcont_sub.measurable hU)
  have hdiff : MeasurableSet (c ⁻¹' U \ Set.Icc σ S) := by
    by_cases h0 : (0 : ℝ) ∈ U
    · have heq : c ⁻¹' U \ Set.Icc σ S = (Set.Icc σ S)ᶜ := by
        ext s
        simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_compl_iff]
        exact ⟨fun h => h.2, fun h => ⟨by rw [hc_out s h]; exact h0, h⟩⟩
      rw [heq]
      exact measurableSet_Icc.compl
    · have heq : c ⁻¹' U \ Set.Icc σ S = ∅ := by
        ext s
        simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
        intro hsU hsI
        rw [hc_out s hsI] at hsU
        exact False.elim (h0 hsU)
      rw [heq]
      exact MeasurableSet.empty
  have hunion : c ⁻¹' U = (c ⁻¹' U ∩ Set.Icc σ S) ∪ (c ⁻¹' U \ Set.Icc σ S) :=
    (Set.inter_union_sdiff (c ⁻¹' U) (Set.Icc σ S)).symm
  rw [hunion]
  exact hinter.union hdiff

private lemma joint_measurable_on_ball {σ S M : ℝ} (k : ℕ) (u : ℝ → HBall k)
    (hu_bound : ∀ s ∈ Set.Icc σ S, ‖u s‖ ≤ M)
    (hu_cont : ∀ ψ : HBall k, ContinuousOn (fun s : ℝ => inner ℝ (u s) ψ) (Set.Icc σ S)) :
    ∃ u_meas : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => u_meas tx.1 tx.2)
        ((volume.restrict (Set.Ioo σ S)).prod (muBall k)) ∧
      ∀ s ∈ Set.Icc σ S, u_meas s =ᵐ[muBall k] (u s : Space3 → Space3) := by
  classical
  let μ_t : Measure ℝ := volume.restrict (Set.Ioo σ S)
  let ν_k : Measure (ℝ × Space3) := μ_t.prod (muBall k)
  have hμt_fin : IsFiniteMeasure μ_t := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top⟩
  let M' : ℝ := max 0 M
  have hM'_nonneg : 0 ≤ M' := le_max_left 0 M
  have hu_bound' : ∀ s ∈ Set.Icc σ S, ‖u s‖ ≤ M' := fun s hs =>
    (hu_bound s hs).trans (le_max_right 0 M)
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ (HBall k)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : Countable w := countable_of_orthonormal b.orthonormal
  obtain ⟨F, hF_mono, hF_tendsto⟩ := exists_monotone_finset_exhaustion (ι := w)
  let c : w → ℝ → ℝ := fun i s => if s ∈ Set.Icc σ S then inner ℝ (b i) (u s) else 0
  have hc_pos : ∀ (i : w) {s : ℝ}, s ∈ Set.Icc σ S → c i s = inner ℝ (b i) (u s) :=
    fun _ _ hs => ite_eq_left_iff.mpr fun h => (h hs).elim
  have hc_neg : ∀ (i : w) {s : ℝ}, s ∉ Set.Icc σ S → c i s = 0 :=
    fun _ _ hs => ite_eq_right_iff.mpr fun h => (hs h).elim
  have hc_meas : ∀ i : w, Measurable (c i) := by
    intro i
    refine measurable_of_continuousOn_Icc_zero (σ := σ) (S := S) ?_ ?_
    · refine ((hu_cont (b i)).congr fun s hs => ?_)
      rw [hc_pos i hs, real_inner_comm]
    · intro s hs
      exact hc_neg i hs
  have hc_bound : ∀ (i : w) (s : ℝ), |c i s| ≤ M' := by
    intro i s
    by_cases hs : s ∈ Set.Icc σ S
    · rw [hc_pos i hs]
      calc |inner ℝ (b i) (u s)|
          ≤ ‖b i‖ * ‖u s‖ := abs_real_inner_le_norm (b i) (u s)
        _ = 1 * ‖u s‖ := by rw [b.orthonormal.1 i]
        _ ≤ M' := by rw [one_mul]; exact hu_bound' s hs
    · rw [hc_neg i hs, abs_zero]
      exact hM'_nonneg
  have hterm_lp : ∀ i : w,
      MemLp (fun tx : ℝ × Space3 => c i tx.1 • (b i : Space3 → Space3) tx.2) 2 ν_k := by
    intro i
    have hsm : StronglyMeasurable
        (fun tx : ℝ × Space3 => c i tx.1 • (b i : Space3 → Space3) tx.2) :=
      ((hc_meas i).comp measurable_fst).stronglyMeasurable.smul
        ((Lp.stronglyMeasurable (b i)).comp_measurable measurable_snd)
    rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
    have hc_sq_int : Integrable (fun s : ℝ => (c i s) ^ 2) μ_t := by
      refine Integrable.of_bound ((hc_meas i).pow_const 2).aestronglyMeasurable (M' ^ 2) ?_
      refine Eventually.of_forall fun s => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc_bound i s) 2
    have hb_sq_int : Integrable (fun x : Space3 => ‖(b i : Space3 → Space3) x‖ ^ 2) (muBall k) :=
      lp2_integrable_norm_sq (b i)
    have hprod_int : Integrable
        (fun tx : ℝ × Space3 => (c i tx.1) ^ 2 * ‖(b i : Space3 → Space3) tx.2‖ ^ 2) ν_k :=
      hc_sq_int.mul_prod hb_sq_int
    refine hprod_int.congr (Eventually.of_forall fun tx => ?_)
    dsimp only
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  let Psum : ℕ → ℝ × Space3 → Space3 := fun n tx =>
    ∑ i ∈ F n, c i tx.1 • (b i : Space3 → Space3) tx.2
  have hPsum_lp : ∀ n : ℕ, MemLp (Psum n) 2 ν_k := fun n =>
    memLp_finset_sum' (F n) fun i _ => hterm_lp i
  let Psum_lp : ℕ → Lp Space3 2 ν_k := fun n => (hPsum_lp n).toLp (Psum n)
  let g : ℕ → ℝ → ℝ := fun n s => ∑ i ∈ F n, (c i s) ^ 2
  have hg_bound : ∀ (n : ℕ) (s : ℝ), 0 ≤ g n s ∧ g n s ≤ M' ^ 2 := by
    intro n s
    refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _, ?_⟩
    by_cases hs : s ∈ Set.Icc σ S
    · have h1 : g n s = ∑ i ∈ F n, ‖inner ℝ (b i) (u s)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc_pos i hs, Real.norm_eq_abs, sq_abs]
      rw [h1]
      exact (b.orthonormal.sum_inner_products_le (u s)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hu_bound' s hs) 2)
    · have h0 : g n s = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hc_neg i hs]
        ring
      rw [h0]
      exact sq_nonneg M'
  have hg_int : ∀ n : ℕ, Integrable (g n) μ_t := by
    intro n
    have hg_meas : Measurable (g n) :=
      Finset.measurable_sum (F n) fun i _ => (hc_meas i).pow_const 2
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (M' ^ 2) ?_
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (hg_bound n s).1]
    exact (hg_bound n s).2
  let I : ℕ → ℝ := fun n => ∫ s, g n s ∂μ_t
  have hI_mono : Monotone I := by
    intro m n hmn
    refine integral_mono (hg_int m) (hg_int n) fun s => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (hF_mono hmn) fun i _ _ => sq_nonneg _
  have hI_bdd : BddAbove (Set.range I) := by
    refine ⟨∫ _s, M' ^ 2 ∂μ_t, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact integral_mono (hg_int n) (integrable_const (M' ^ 2)) fun s => (hg_bound n s).2
  have hI_cauchy : CauchySeq I := (tendsto_atTop_ciSup hI_mono hI_bdd).cauchySeq
  have hPsum_slice_ae : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc σ S →
      ((∑ i ∈ F n, inner ℝ (b i) (u s) • b i : HBall k) : Space3 → Space3) =ᵐ[muBall k]
        fun x : Space3 => Psum n (s, x) := by
    intro n s hs
    have hsum := lp_coeFn_finset_sum (F n) (fun i : w => inner ℝ (b i) (u s) • b i)
    have hsmul : ∀ᵐ x ∂(muBall k), ∀ i ∈ (F n : Set w),
        ((inner ℝ (b i) (u s) • b i : HBall k) : Space3 → Space3) x =
          c i s • (b i : Space3 → Space3) x := by
      rw [ae_ball_iff (Finset.countable_toSet (F n))]
      intro i _
      filter_upwards [Lp.coeFn_smul (inner ℝ (b i) (u s)) (b i)] with x hx
      rw [hx, Pi.smul_apply, hc_pos i hs]
    filter_upwards [hsum, hsmul] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun i hi => hx2 i hi
  have hPsum_diff_le : ∀ {m n : ℕ}, m ≤ n → ‖Psum_lp n - Psum_lp m‖ ^ 2 = I n - I m := by
    intro m n hmn
    have hsub_lp : Psum_lp n - Psum_lp m = ((hPsum_lp n).sub (hPsum_lp m)).toLp (Psum n - Psum m) :=
      (MemLp.toLp_sub (hPsum_lp n) (hPsum_lp m)).symm
    rw [hsub_lp, memLp2_toLp_norm_sq ((hPsum_lp n).sub (hPsum_lp m))]
    have hint_diff : Integrable (fun tx : ℝ × Space3 => ‖(Psum n - Psum m) tx‖ ^ 2) ν_k :=
      memLp2_integrable_norm_sq ((hPsum_lp n).sub (hPsum_lp m))
    rw [integral_prod _ hint_diff]
    have hslice_eq : ∀ᵐ s ∂μ_t,
        (∫ x, ‖(Psum n - Psum m) (s, x)‖ ^ 2 ∂(muBall k)) = g n s - g m s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs_ioo
      have hs : s ∈ Set.Icc σ S := Set.Ioo_subset_Icc_self hs_ioo
      let Pn : HBall k := ∑ i ∈ F n, inner ℝ (b i) (u s) • b i
      let Pm : HBall k := ∑ i ∈ F m, inner ℝ (b i) (u s) • b i
      have hcongr : (fun x : Space3 => ‖(Psum n - Psum m) (s, x)‖ ^ 2) =ᵐ[muBall k]
          fun x : Space3 => ‖((Pn - Pm : HBall k) : Space3 → Space3) x‖ ^ 2 := by
        filter_upwards [hPsum_slice_ae n s hs, hPsum_slice_ae m s hs, Lp.coeFn_sub Pn Pm] with
          x hxn hxm hxsub
        rw [hxsub, Pi.sub_apply, Pi.sub_apply, hxn, hxm]
      rw [integral_congr_ae hcongr, ← lp2_norm_sq_eq_integral (Pn - Pm)]
      have hsdiff : Pn - Pm = ∑ i ∈ F n \ F m, inner ℝ (b i) (u s) • b i := by
        dsimp only [Pn, Pm]
        rw [← Finset.sum_sdiff (hF_mono hmn), add_sub_cancel_right]
      rw [hsdiff, orthonormal_norm_sum_sq b.orthonormal (F n \ F m)]
      have hnum : (∑ i ∈ F n \ F m, (inner ℝ (b i) (u s)) ^ 2) + g m s = g n s := by
        have hgm : g m s = ∑ i ∈ F m, (inner ℝ (b i) (u s)) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hc_pos i hs]
        have hgn : g n s = ∑ i ∈ F n, (inner ℝ (b i) (u s)) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hc_pos i hs]
        rw [hgm, hgn]
        exact Finset.sum_sdiff (hF_mono hmn)
      linarith
    rw [integral_congr_ae hslice_eq, integral_sub (hg_int n) (hg_int m)]
  have hPsum_cauchy : CauchySeq Psum_lp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hI_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖Psum_lp m - Psum_lp n‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev, hPsum_diff_le hmn]
        have hd := hN n hn m hm
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hI_mono hmn))] at hd
        exact hd
      · rw [hPsum_diff_le hnm]
        have hd := hN m hm n hn
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hI_mono hnm))] at hd
        exact hd
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨U, hU_tendsto⟩ := cauchySeq_tendsto_of_complete hPsum_cauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hU_tendsto).exists_seq_tendsto_ae
  have hPsum_ns_ae : ∀ᵐ tx ∂ν_k,
      Filter.Tendsto (fun j : ℕ => Psum (ns j) tx) Filter.atTop (nhds (U tx)) := by
    have hall : ∀ᵐ tx ∂ν_k, ∀ j : ℕ, Psum_lp (ns j) tx = Psum (ns j) tx :=
      ae_all_iff.mpr fun j => (hPsum_lp (ns j)).coeFn_toLp
    filter_upwards [hns_ae, hall] with tx hlim heq
    exact hlim.congr heq
  let Good : Set ℝ :=
    { s : ℝ | s ∈ Set.Icc σ S ∧
      ∀ᵐ x ∂(muBall k),
        Filter.Tendsto (fun j : ℕ => Psum (ns j) (s, x)) Filter.atTop (nhds (U (s, x))) }
  have hGood_ae : ∀ᵐ s ∂μ_t, s ∈ Good := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ae_of_ae_prod hPsum_ns_ae] with
      s hs_ioo hs_lim
    exact ⟨Set.Ioo_subset_Icc_self hs_ioo, hs_lim⟩
  have hGood_slice : ∀ s ∈ Good, (fun x : Space3 => U (s, x)) =ᵐ[muBall k] (u s : Space3 → Space3) := by
    rintro s ⟨hs_icc, hs_lim⟩
    have hrepr : Filter.Tendsto
        (fun j : ℕ => (∑ i ∈ F (ns j), inner ℝ (b i) (u s) • b i : HBall k))
        Filter.atTop (nhds (u s)) := by
      have h1 : HasSum (fun i : w => inner ℝ (b i) (u s) • b i) (u s) := by
        simpa only [b.repr_apply_apply] using b.hasSum_repr (u s)
      have hhas : Filter.Tendsto
          (fun A : Finset w => (∑ i ∈ A, inner ℝ (b i) (u s) • b i : HBall k))
          Filter.atTop (nhds (u s)) := h1
      exact hhas.comp (hF_tendsto.comp hns_mono.tendsto_atTop)
    obtain ⟨ms, hms_mono, hms_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hrepr).exists_seq_tendsto_ae
    have hall_ms : ∀ᵐ x ∂(muBall k), ∀ l : ℕ,
        ((∑ i ∈ F (ns (ms l)), inner ℝ (b i) (u s) • b i : HBall k) : Space3 → Space3) x =
          Psum (ns (ms l)) (s, x) :=
      ae_all_iff.mpr fun l => hPsum_slice_ae (ns (ms l)) s hs_icc
    filter_upwards [hs_lim, hms_ae, hall_ms] with x hxU hxu hxeq
    have h1 : Filter.Tendsto (fun l : ℕ => Psum (ns (ms l)) (s, x)) Filter.atTop (nhds (U (s, x))) :=
      hxU.comp hms_mono.tendsto_atTop
    have h2 : Filter.Tendsto (fun l : ℕ => Psum (ns (ms l)) (s, x)) Filter.atTop (nhds ((u s) x)) :=
      hxu.congr hxeq
    exact tendsto_nhds_unique h1 h2
  let u_meas : ℝ → Space3 → Space3 := fun s x =>
    if s ∈ Good then U (s, x) else (u s : Space3 → Space3) x
  refine ⟨u_meas, ?_, ?_⟩
  · have hU_eq : (fun tx : ℝ × Space3 => u_meas tx.1 tx.2) =ᵐ[ν_k] (U : ℝ × Space3 → Space3) := by
      have hnull : μ_t Goodᶜ = 0 := ae_iff.mp hGood_ae
      let N : Set ℝ := toMeasurable μ_t Goodᶜ
      have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ_t Goodᶜ
      have hN_sub : Goodᶜ ⊆ N := subset_toMeasurable μ_t Goodᶜ
      have hN_zero : μ_t N = 0 := by rw [measure_toMeasurable, hnull]
      have hprod_zero : ν_k (N ×ˢ (Set.univ : Set Space3)) = 0 := by
        rw [Measure.prod_prod, hN_zero, zero_mul]
      have hae_notMem : ∀ᵐ tx ∂ν_k, tx ∉ N ×ˢ (Set.univ : Set Space3) :=
        compl_mem_ae_iff.mpr hprod_zero
      filter_upwards [hae_notMem] with tx htx
      have hs_good : tx.1 ∈ Good := by
        by_contra hnot
        exact htx ⟨hN_sub hnot, trivial⟩
      simp [u_meas, hs_good]
    exact (Lp.aestronglyMeasurable U).congr hU_eq.symm
  · intro s hs
    by_cases hsg : s ∈ Good
    · have heq : u_meas s = fun x : Space3 => U (s, x) := by
        ext x
        simp [u_meas, hsg]
      rw [heq]
      exact hGood_slice s hsg
    · have heq : u_meas s = (u s : Space3 → Space3) := by
        ext x
        simp [u_meas, hsg]
      rw [heq]

theorem weyl_liouville_joint_measurable_proved : ∀ (σ S d C_poly : ℝ) (z : ℝ → Space3 → Space3), 0 ≤ σ → σ < S → 0 < d → d < 1 → 0 ≤ C_poly →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → MemLp (z s) 2 (volume.restrict (Metric.ball (0 : Space3) R))) →
      (∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ y : Space3, inner ℝ (z s y) (gradScalar φ y) = 0) →
      (∀ s ∈ Set.Icc σ S, ∀ R : ℝ, 0 < R → ∫ y in Metric.ball (0 : Space3) R, ‖z s y‖ ^ 2 ≤ (C_poly * (1 + R ^ d)) ^ 2) →
      (∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (z s y) (η y)) (Set.Icc σ S)) →
      ∃ z_meas : ℝ → Space3 → Space3, AEStronglyMeasurable (fun tx : ℝ × Space3 => z_meas tx.1 tx.2)
          ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) ∧
        ∀ s ∈ Set.Icc σ S, z_meas s =ᵐ[volume] z s := by
  classical
  intro σ S d C_poly z _ _ hd hd1 hC hmem hdiv hbound hcont
  let uBall : ∀ (k : ℕ), ℝ → HBall k := fun k s =>
    if hs : s ∈ Set.Icc σ S then
      (hmem s hs ((k : ℝ) + 1) (by positivity)).toLp (z s)
    else 0
  have huBall_pos : ∀ (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc σ S),
      uBall k s = (hmem s hs ((k : ℝ) + 1) (by positivity)).toLp (z s) :=
    fun _ _ hs => dite_eq_left_of_eq_true (eq_true hs)
  have hu_ex : ∀ k : ℕ, ∃ u_meas : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => u_meas tx.1 tx.2)
        ((volume.restrict (Set.Ioo σ S)).prod (muBall k)) ∧
      ∀ s ∈ Set.Icc σ S, u_meas s =ᵐ[muBall k] (uBall k s : Space3 → Space3) := by
    intro k
    refine joint_measurable_on_ball (M := C_poly * (1 + ((k : ℝ) + 1) ^ d)) k (uBall k) ?_ ?_
    · intro s hs
      rw [huBall_pos k hs]
      have hsq : ‖(hmem s hs ((k : ℝ) + 1) (by positivity)).toLp (z s)‖ ^ 2 ≤
          (C_poly * (1 + ((k : ℝ) + 1) ^ d)) ^ 2 := by
        rw [memLp2_toLp_norm_sq]
        exact hbound s hs ((k : ℝ) + 1) (by positivity)
      have hM_nonneg : 0 ≤ C_poly * (1 + ((k : ℝ) + 1) ^ d) := by positivity
      exact le_of_pow_le_pow_left₀ (by norm_num) hM_nonneg hsq
    · intro ψ
      refine (weak_continuous_on_balls hd hd1 hC hmem hdiv hbound hcont k ψ).congr fun s hs => ?_
      dsimp only
      rw [huBall_pos k hs, dite_eq_left_of_eq_true (eq_true hs)]
      rfl
  choose u_meas hu_aesm hu_slice using hu_ex
  let z_meas : ℝ → Space3 → Space3 := fun s x => u_meas ⌊‖x‖⌋₊ s x
  refine ⟨z_meas, ?_, ?_⟩
  · let μ_t : Measure ℝ := volume.restrict (Set.Ioo σ S)
    let ν : Measure (ℝ × Space3) := μ_t.prod (volume : Measure Space3)
    let shell : ℕ → Set Space3 := fun k => { x : Space3 | ⌊‖x‖⌋₊ = k }
    have hshell_meas : ∀ k : ℕ, MeasurableSet (shell k) := fun k =>
      (Measurable.nat_floor measurable_norm) (measurableSet_singleton k)
    have hshell_sub : ∀ k : ℕ, shell k ⊆ ballN k := by
      intro k x hx
      change ⌊‖x‖⌋₊ = k at hx
      rw [← hx]
      exact mem_ballN_floor x
    have hpiece_aesm : ∀ k : ℕ,
        AEStronglyMeasurable
          (Set.indicator (Set.univ ×ˢ shell k) (fun tx : ℝ × Space3 => u_meas k tx.1 tx.2)) ν := by
      intro k
      rw [aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod (hshell_meas k))]
      have hres_ball : ν.restrict (Set.univ ×ˢ ballN k) = μ_t.prod (muBall k) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      have hon_ball : AEStronglyMeasurable (fun tx : ℝ × Space3 => u_meas k tx.1 tx.2)
          (ν.restrict (Set.univ ×ˢ ballN k)) := by
        rw [hres_ball]
        exact hu_aesm k
      have hsub_prod : (Set.univ : Set ℝ) ×ˢ shell k ⊆ (Set.univ : Set ℝ) ×ˢ ballN k :=
        Set.prod_mono_right (hshell_sub k)
      have hres_eq : ν.restrict (Set.univ ×ˢ shell k) =
          (ν.restrict (Set.univ ×ˢ ballN k)).restrict (Set.univ ×ˢ shell k) := by
        rw [Measure.restrict_restrict (MeasurableSet.univ.prod (hshell_meas k)),
          Set.inter_eq_left.mpr hsub_prod]
      rw [hres_eq]
      exact hon_ball.restrict
    let G : ℕ → ℝ × Space3 → Space3 := fun N tx =>
      ∑ k ∈ Finset.range N,
        Set.indicator (Set.univ ×ˢ shell k) (fun pq : ℝ × Space3 => u_meas k pq.1 pq.2) tx
    have hG_aesm : ∀ N : ℕ, AEStronglyMeasurable (G N) ν := by
      intro N
      induction N with
      | zero =>
        simpa [G] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ => (0 : Space3)) ν)
      | succ N ih =>
        have heq : G (N + 1) = fun tx => G N tx +
            Set.indicator (Set.univ ×ˢ shell N) (fun pq : ℝ × Space3 => u_meas N pq.1 pq.2) tx := by
          ext tx
          simp [G, Finset.sum_range_succ]
        rw [heq]
        exact ih.add (hpiece_aesm N)
    have hG_lim : ∀ᵐ tx ∂ν,
        Filter.Tendsto (fun N : ℕ => G N tx) Filter.atTop (nhds (z_meas tx.1 tx.2)) := by
      refine Eventually.of_forall fun tx => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := ⌊‖tx.2‖⌋₊ + 1) fun N hN => ?_
      dsimp only [G, z_meas]
      rw [Finset.sum_eq_single ⌊‖tx.2‖⌋₊]
      · have hmem : tx ∈ Set.univ ×ˢ shell ⌊‖tx.2‖⌋₊ := ⟨trivial, rfl⟩
        simp [hmem]
      · intro k _ hk_ne
        have hnot : tx ∉ Set.univ ×ˢ shell k := by
          intro h
          exact hk_ne h.2.symm
        simp [hnot]
      · intro hnot
        rw [Finset.mem_range] at hnot
        omega
    exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hG_aesm hG_lim
  · intro s hs
    have hall : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure Space3),
        x ∈ ballN k → u_meas k s x = z s x := by
      intro k
      rw [← ae_restrict_iff' (measurableSet_ballN k)]
      have h1 : u_meas k s =ᵐ[muBall k] (uBall k s : Space3 → Space3) := hu_slice k s hs
      rw [huBall_pos k hs] at h1
      exact h1.trans (hmem s hs ((k : ℝ) + 1) (by positivity)).coeFn_toLp
    rw [← ae_all_iff] at hall
    filter_upwards [hall] with x hx
    exact hx ⌊‖x‖⌋₊ (mem_ballN_floor x)

end NavierStokesPrevalence
