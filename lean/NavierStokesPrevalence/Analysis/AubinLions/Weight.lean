-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # A radial weight that makes local bounds global -/

/-- The step weight `a ⌊r⌋`. -/
noncomputable def wt (a : ℕ → ℝ) (r : ℝ) : ℝ := a ⌊r⌋₊

/-- A bound for the inverse weight below radius `R`. -/
noncomputable def bd (a : ℕ → ℝ) (R : ℝ) : ℝ := ∑ k ∈ Finset.range (⌊R⌋₊ + 1), (a k)⁻¹

theorem measurable_wt (a : ℕ → ℝ) : Measurable (wt a) := measurable_from_nat.comp Nat.measurable_floor

section Weight

variable {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
include ha

theorem wt_pos (r : ℝ) : 0 < wt a r := ha _

theorem bd_nonneg (R : ℝ) : 0 ≤ bd a R := Finset.sum_nonneg fun k _ => (inv_pos.2 (ha k)).le

theorem inv_wt_le {r R : ℝ} (h : r < R) : (wt a r)⁻¹ ≤ bd a R := by
  have hm : ⌊r⌋₊ ∈ Finset.range (⌊R⌋₊ + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono h.le))
  exact Finset.single_le_sum (f := fun k => (a k)⁻¹) (fun k _ => (inv_pos.2 (ha k)).le) hm

end Weight

/-- For every sequence of local bounds there is a weight that makes the sum small. -/
theorem exists_weight (M : ℕ → ℝ) : ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ n, a n ^ 2 * M n ≤ (1 / 2 : ℝ) ^ n := by
  refine ⟨fun n => (2 ^ n * (1 + |M n|))⁻¹, fun n => by positivity, fun n => ?_⟩
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hM := abs_nonneg (M n)
  have hP : 0 < 2 ^ n * (1 + |M n|) := by positivity
  have e : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [div_pow, one_pow]
  rw [e, inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : M n ≤ 1 + |M n| := by linarith [le_abs_self (M n)]
  have h4 : 1 * (1 + |M n|) ≤ (2 ^ n * (1 + |M n|)) * (1 + |M n|) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  calc M n * 2 ^ n ≤ (1 + |M n|) * 2 ^ n := by gcongr
    _ = 1 * (1 + |M n|) * 2 ^ n := by ring
    _ ≤ (2 ^ n * (1 + |M n|)) * (1 + |M n|) * 2 ^ n := by gcongr
    _ = 1 * (2 ^ n * (1 + |M n|)) ^ 2 := by ring

section General

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → ℝ}

theorem lintegral_wt_le {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hr : Measurable r) {f : X → Space3}
    (hf : AEStronglyMeasurable f μ) {M : ℕ → ℝ}
    (hM : ∀ n : ℕ, ∫⁻ x in {x | r x < n + 1}, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (M n))
    (haM : ∀ n, a n ^ 2 * M n ≤ (1 / 2 : ℝ) ^ n) :
    ∫⁻ x, ‖wt a (r x) • f x‖ₑ ^ 2 ∂μ ≤ 2 := by
  have hS : ∀ n : ℕ, MeasurableSet {x | r x < n + 1} := fun n => measurableSet_lt hr measurable_const
  set G : ℕ → X → ℝ≥0∞ := fun n => {x | r x < (n : ℝ) + 1}.indicator
    fun x => ENNReal.ofReal (a n ^ 2) * ‖f x‖ₑ ^ 2 with hG
  have hpt : ∀ x, ‖wt a (r x) • f x‖ₑ ^ 2 ≤ ∑' n, G n x := by
    intro x
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ⌊r x⌋₊)
    have hx : x ∈ {y | r y < ((⌊r x⌋₊ : ℕ) : ℝ) + 1} := Nat.lt_floor_add_one (r x)
    simp only [hG]
    rw [Set.indicator_of_mem hx, enorm_smul, mul_pow, wt, Real.enorm_eq_ofReal (ha _).le,
      ENNReal.ofReal_pow (ha _).le]
  have hme : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) μ := hf.enorm.pow_const 2
  calc ∫⁻ x, ‖wt a (r x) • f x‖ₑ ^ 2 ∂μ ≤ ∫⁻ x, ∑' n, G n x ∂μ := lintegral_mono hpt
    _ = ∑' n, ∫⁻ x, G n x ∂μ := lintegral_tsum fun n => (hme.const_mul _).indicator (hS n)
    _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        simp only [hG]
        rw [lintegral_indicator (hS n), lintegral_const_mul'' _ hme.restrict]
        calc _ ≤ ENNReal.ofReal (a n ^ 2) * ENNReal.ofReal (M n) := by gcongr; exact hM n
          _ = ENNReal.ofReal (a n ^ 2 * M n) := (ENNReal.ofReal_mul (sq_nonneg _)).symm
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal (haM n)
          _ = _ := by
            rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
            simp
    _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

theorem eLpNorm_two_le {f : X → Space3} (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ 2) :
    eLpNorm f 2 μ ≤ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  calc _ ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by gcongr
    _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := ENNReal.rpow_one 2

theorem memLp_of_lintegral {f : X → Space3} (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ 2) :
    MemLp f 2 μ :=
  (eLpNorm_two_le hf h).trans_lt (by simp)

theorem norm_toLp_le_two {f : X → Space3} (hf : MemLp f 2 μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ 2) :
    ‖hf.toLp f‖ ≤ 2 := by
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
    ((eLpNorm_two_le hf.aestronglyMeasurable h).trans (by simp))

theorem inner_toLp {f g : X → Space3} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (inner ℝ (hf.toLp f) (hg.toLp g) : ℝ) = ∫ x, (inner ℝ (f x) (g x) : ℝ) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem inner_toLp_right (v : Lp Space3 2 μ) {g : X → Space3} (hg : MemLp g 2 μ) :
    (inner ℝ v (hg.toLp g) : ℝ) = ∫ x, (inner ℝ (v x) (g x) : ℝ) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x h2
  rw [h2]

theorem norm_sq_Lp (v : Lp Space3 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem integrable_inner {f g : X → Space3} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => (inner ℝ (f x) (g x) : ℝ)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- Dividing by the weight keeps square integrability where the radius is bounded. -/
theorem memLp_inv_wt {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hr : Measurable r) {f : X → Space3} (hf : MemLp f 2 μ)
    {R : ℝ} (hR : ∀ᵐ x ∂μ, r x < R) : MemLp (fun x => (wt a (r x))⁻¹ • f x) 2 μ := by
  refine MemLp.of_le_mul (c := bd a R) hf
    ((((measurable_wt a).comp hr).inv.aestronglyMeasurable).smul hf.aestronglyMeasurable) ?_
  filter_upwards [hR] with x hx
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (wt_pos ha _)]
  exact mul_le_mul_of_nonneg_right (inv_wt_le ha hx) (norm_nonneg _)

theorem integral_inv_wt_le {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {f : X → Space3} (hf : MemLp f 2 μ)
    {R : ℝ} (hR : ∀ᵐ x ∂μ, r x < R) :
    ∫ x, ‖(wt a (r x))⁻¹ • f x‖ ^ 2 ∂μ ≤ bd a R ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (hf.norm.integrable_sq.const_mul _) ?_
  filter_upwards [hR] with x hx
  have h1 := inv_wt_le ha hx
  have h2 := (inv_pos.2 (wt_pos ha (r x))).le
  show ‖(wt a (r x))⁻¹ • f x‖ ^ 2 ≤ bd a R ^ 2 * ‖f x‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h2, mul_pow]
  gcongr

end General

/-! ## Weighted tests -/

section Tests

variable {a : ℕ → ℝ}

/-- The test divided by the weight. -/
noncomputable def tw (a : ℕ → ℝ) (η : Space3 → Space3) (x : Space3) : Space3 := (wt a ‖x‖)⁻¹ • η x

theorem inner_tw (v : Space3) (η : Space3 → Space3) (x : Space3) :
    (inner ℝ v (tw a η x) : ℝ) = inner ℝ ((wt a ‖x‖)⁻¹ • v) (η x) := by
  rw [tw, inner_smul_right, real_inner_smul_left]

theorem inner_wt_tw (ha : ∀ n, 0 < a n) (v : Space3) (η : Space3 → Space3) (x : Space3) :
    (inner ℝ (wt a ‖x‖ • v) (tw a η x) : ℝ) = inner ℝ v (η x) := by
  rw [inner_tw, smul_smul, inv_mul_cancel₀ (wt_pos ha _).ne', one_smul]

theorem isSmoothCompactVec_partialDerivVec {η : Space3 → Space3} (h : IsSmoothCompactVec η) (i : Fin 3) :
    IsSmoothCompactVec (partialDerivVec i η) :=
  ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.2.fderiv_apply ℝ (basis3 i)⟩

theorem memLp_tw (ha : ∀ n, 0 < a n) {η : Space3 → Space3} (h : IsSmoothCompactVec η) :
    MemLp (tw a η) 2 (volume : Measure Space3) := by
  have h1 : MemLp η 2 (volume : Measure Space3) := h.1.continuous.memLp_of_hasCompactSupport h.2
  obtain ⟨R, hR⟩ := h.2.isCompact.isBounded.subset_ball (0 : Space3)
  refine MemLp.of_le_mul (c := bd a R) h1
    ((((measurable_wt a).comp measurable_norm).inv.aestronglyMeasurable).smul h1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport η
  · have hx' : ‖x‖ < R := by simpa using hR hx
    rw [tw, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (wt_pos ha _)]
    exact mul_le_mul_of_nonneg_right (inv_wt_le ha hx') (norm_nonneg _)
  · simp [tw, image_eq_zero_of_notMem_tsupport hx]

/-- The weighted test as an element of `L²`. -/
noncomputable def twLp (ha : ∀ n, 0 < a n) {η : Space3 → Space3} (h : IsSmoothCompactVec η) : L2Field :=
  (memLp_tw ha h).toLp (tw a η)

theorem inner_twLp (ha : ∀ n, 0 < a n) {η : Space3 → Space3} (h : IsSmoothCompactVec η) (v : L2Field) :
    (inner ℝ v (twLp ha h) : ℝ) = ∫ x, (inner ℝ ((wt a ‖x‖)⁻¹ • v x) (η x) : ℝ) := by
  rw [twLp, inner_toLp_right]
  exact integral_congr_ae (Eventually.of_forall fun x => inner_tw _ _ _)

/-- The weighted tests form a total set. -/
theorem tw_total (ha : ∀ n, 0 < a n) (v : L2Field)
    (h : ∀ (η : Space3 → Space3) (hη : IsSmoothCompactVec η), (inner ℝ v (twLp ha hη) : ℝ) = 0) : v = 0 := by
  have hloc : ∀ k : Fin 3, LocallyIntegrable (fun x => ((wt a ‖x‖)⁻¹ • v x) k) (volume : Measure Space3) := by
    intro k
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Space3)
    have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have h1 : MemLp (fun x => (wt a ‖x‖)⁻¹ • v x) 2 (volume.restrict K) :=
      memLp_inv_wt ha measurable_norm ((Lp.memLp v).restrict K) (R := R)
        ((ae_restrict_mem hK.measurableSet).mono fun x hx => by simpa using hR hx)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (h1.integrable one_le_two))
  have hz : ∀ k : Fin 3, ∀ᵐ x : Space3, ((wt a ‖x‖)⁻¹ • v x) k = 0 := by
    intro k
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc k) fun g hg hgc => ?_
    have hη : IsSmoothCompactVec (fun x => g x • basis3 k) := ⟨hg.smul contDiff_const, hgc.smul_right⟩
    rw [← h _ hη, inner_twLp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [basis3, inner_smul_right, EuclideanSpace.inner_single_right, smul_eq_mul]
    simp
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_all_iff.2 hz] with x hx
  have : (wt a ‖x‖)⁻¹ • v x = 0 := by ext k; exact hx k
  exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero (wt_pos ha _).ne')

/-- Countably many tests decide a weak gradient relation. -/
theorem exists_countable_tests (ha : ∀ n, 0 < a n) :
    ∃ (D : ℕ → Space3 → Space3) (hD : ∀ n, IsSmoothCompactVec (D n)), ∀ (i : Fin 3) (v w : L2Field),
      (∀ n, (inner ℝ v (twLp ha (hD n)) : ℝ) =
        inner ℝ w (twLp ha (isSmoothCompactVec_partialDerivVec (hD n) i))) →
      ∀ (η : Space3 → Space3) (hη : IsSmoothCompactVec η), (inner ℝ v (twLp ha hη) : ℝ) =
        inner ℝ w (twLp ha (isSmoothCompactVec_partialDerivVec hη i)) := by
  let S := {η : Space3 → Space3 // IsSmoothCompactVec η}
  let Φ : S → L2Field × (Fin 3 → L2Field) := fun η =>
    (twLp ha η.2, fun i => twLp ha (isSmoothCompactVec_partialDerivVec η.2 i))
  have hne : Nonempty (Set.range Φ) :=
    ⟨⟨_, ⟨⟨0, contDiff_const, HasCompactSupport.zero⟩, rfl⟩⟩⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have h2 : SecondCountableTopology L2Field := inferInstance
  have h3 : SecondCountableTopology (L2Field × (Fin 3 → L2Field)) := inferInstance
  have h4 : SecondCountableTopology (Set.range Φ) := inferInstance
  have h5 : TopologicalSpace.SeparableSpace (Set.range Φ) := inferInstance
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Set.range Φ)
  choose D hD using fun n => (d n).2
  refine ⟨fun n => (D n).1, fun n => (D n).2, fun i v w h η hη => ?_⟩
  have key : ∀ p : Set.range Φ, (inner ℝ v p.1.1 : ℝ) = inner ℝ w (p.1.2 i) := by
    intro p
    refine hd.induction_on (p := fun p : Set.range Φ => (inner ℝ v p.1.1 : ℝ) = inner ℝ w (p.1.2 i)) p
      (isClosed_eq (by fun_prop) (by fun_prop)) fun n => ?_
    rw [← hD n]
    exact h n
  exact key ⟨Φ ⟨η, hη⟩, ⟨_, rfl⟩⟩

end Tests

end NavierStokesPrevalence.AubinLions
