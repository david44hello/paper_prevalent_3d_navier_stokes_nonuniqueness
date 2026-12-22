-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Weak limits on all strips `(δ, T) × ℝ³` at once -/

/-- Lebesgue measure on `(a, b) × ℝ³`. -/
noncomputable def strip (a b : ℝ) : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)

instance (a b : ℝ) : SigmaFinite (strip a b) := by unfold strip; infer_instance

lemma strip_eq (a b : ℝ) : strip a b = (volume : Measure (ℝ × Space3)).restrict (Set.Ioo a b ×ˢ Set.univ) := by
  rw [strip, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

lemma strip_mono {a b c d : ℝ} (h1 : c ≤ a) (h2 : b ≤ d) : strip a b ≤ strip c d := by
  rw [strip_eq, strip_eq]
  exact Measure.restrict_mono (Set.prod_mono (Set.Ioo_subset_Ioo h1 h2) subset_rfl) le_rfl

lemma measurableSet_strip (a b : ℝ) : MeasurableSet (Set.Ioo a b ×ˢ (Set.univ : Set Space3)) := measurableSet_Ioo.prod MeasurableSet.univ

/-- Bounded sequences in `L^q(ℝ × ℝ³)` have weakly convergent subsequences. -/
def WeaklyCompactBound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q r : ℝ≥0∞) : Prop :=
  ∀ (f : ℕ → ℝ × Space3 → E) (C : ℝ), (∀ n, MemLp (f n) q (volume : Measure (ℝ × Space3))) →
    (∀ n, eLpNorm (f n) q (volume : Measure (ℝ × Space3)) ≤ ENNReal.ofReal C) →
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ g : ℝ × Space3 → E, MemLp g q (volume : Measure (ℝ × Space3)) ∧
      ∀ φ : ℝ × Space3 → E, MemLp φ r (volume : Measure (ℝ × Space3)) →
        Tendsto (fun n => ∫ x, inner ℝ (f (sub n) x) (φ x)) atTop (𝓝 (∫ x, inner ℝ (g x) (φ x)))

/-- Weights that make a sequence of bounds summable. -/
lemma exists_weight {p : ℝ} (hp : 0 < p) (C : ℕ → ℝ≥0∞) (hC : ∀ m, C m ≠ ⊤) :
    ∃ c : ℕ → ℝ, ∀ m, 0 < c m ∧ ‖c m‖ₑ ^ p * C m ≤ 2⁻¹ ^ m := by
  have h : ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧ ‖c‖ₑ ^ p * C m ≤ 2⁻¹ ^ m := by
    intro m
    set D := (C m).toReal with hD
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    set e : ℝ := 2⁻¹ ^ m with he
    have he0 : 0 < e := by positivity
    have hy : 0 < e / (D + 1) := by positivity
    refine ⟨(e / (D + 1)) ^ (1 / p), Real.rpow_pos_of_pos hy _, ?_⟩
    have h1 : (2⁻¹ : ℝ≥0∞) ^ m = ENNReal.ofReal e := by
      rw [he, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [h1, Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul hy.le,
      one_div_mul_cancel hp.ne', Real.rpow_one, ← ENNReal.ofReal_toReal (hC m), ← ENNReal.ofReal_mul hy.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hD, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  choose c hc using h
  exact ⟨c, hc⟩

lemma measurable_weight {β : Type*} [MeasurableSpace β] (c : ℕ → β) : Measurable fun x : ℝ × Space3 => c ⌊x.1⌋₊ :=
  (measurable_from_top (f := c)).comp (Nat.measurable_floor.comp measurable_fst)

/-- Weak limits on all strips, for a sequence bounded in `L^q((δ, T) × ℝ³)` uniformly in `δ`. -/
theorem exists_strip_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ⊤)
    (hW : WeaklyCompactBound E q r) (f : ℕ → ℝ × Space3 → E)
    (hf : ∀ T : ℝ, 0 < T → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ < T → ∀ᶠ k in atTop,
      MemLp (f k) q (strip δ T) ∧ ∫⁻ x, ‖f k x‖ₑ ^ q.toReal ∂(strip δ T) ≤ C) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ g : ℝ × Space3 → E, (∀ T : ℝ, 0 < T → MemLp g q (strip 0 T)) ∧
      ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → E, MemLp φ r (strip δ T) →
        Tendsto (fun n => ∫ x, inner ℝ (f (sub n) x) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (g x) (φ x) ∂(strip δ T))) := by
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hf' : ∀ m : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ < (m : ℝ) + 1 → ∀ᶠ k in atTop,
      MemLp (f k) q (strip δ (m + 1)) ∧ ∫⁻ x, ‖f k x‖ₑ ^ q.toReal ∂(strip δ (m + 1)) ≤ C := fun m => hf (m + 1) (by positivity)
  choose C hC hCf using hf'
  have hlt : ∀ j m : ℕ, 1 / ((j : ℝ) + 2) < (m : ℝ) + 1 := by
    intro j m
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (0 : ℝ) ≤ j := by positivity
    have h2 : (0 : ℝ) ≤ m := by positivity
    nlinarith
  obtain ⟨κ, hκ, hP⟩ := extraction_forall_of_eventually (P := fun j k => ∀ m ∈ Finset.range (j + 1),
      MemLp (f k) q (strip (1 / ((j : ℝ) + 2)) (m + 1)) ∧ ∫⁻ x, ‖f k x‖ₑ ^ q.toReal ∂(strip (1 / ((j : ℝ) + 2)) (m + 1)) ≤ C m)
    fun j => (Finset.eventually_all (Finset.range (j + 1))).2 fun m _ => hCf m _ (by positivity) (hlt j m)
  obtain ⟨c, hc⟩ := exists_weight hp C hC
  let S : ℕ → Set (ℝ × Space3) := fun j => Set.Ioo (1 / ((j : ℝ) + 2)) ((j : ℝ) + 1) ×ˢ Set.univ
  have hS : ∀ j, MeasurableSet (S j) := fun j => measurableSet_strip _ _
  let H : ℕ → ℝ × Space3 → E := fun j => (S j).indicator fun x => c ⌊x.1⌋₊ • f (κ j) x
  have hHm : ∀ j, AEStronglyMeasurable (H j) volume := by
    intro j
    rw [aestronglyMeasurable_indicator_iff (hS j), ← strip_eq]
    exact (measurable_weight c).aestronglyMeasurable.smul (hP j j (by simp)).1.aestronglyMeasurable
  have hHb : ∀ j, ∫⁻ x, ‖H j x‖ₑ ^ q.toReal ≤ 2 := by
    intro j
    have e1 : ∀ x, ‖H j x‖ₑ ^ q.toReal = (S j).indicator (fun x => ‖c ⌊x.1⌋₊ • f (κ j) x‖ₑ ^ q.toReal) x := by
      intro x
      by_cases hx : x ∈ S j
      · simp only [H, Set.indicator_of_mem hx]
      · simp only [H, Set.indicator_of_notMem hx, enorm_zero, ENNReal.zero_rpow_of_pos hp]
    rw [lintegral_congr e1, lintegral_indicator (hS j)]
    let U : ℕ → Set (ℝ × Space3) := fun m => S j ∩ {x | ⌊x.1⌋₊ = m}
    have hU : ∀ m, MeasurableSet (U m) := fun m =>
      (hS j).inter ((Nat.measurable_floor.comp measurable_fst) (measurableSet_singleton m))
    have hcover : S j ⊆ ⋃ m, U m := fun x hx => Set.mem_iUnion.2 ⟨⌊x.1⌋₊, hx, rfl⟩
    calc ∫⁻ x in S j, ‖c ⌊x.1⌋₊ • f (κ j) x‖ₑ ^ q.toReal ≤ ∫⁻ x in ⋃ m, U m, ‖c ⌊x.1⌋₊ • f (κ j) x‖ₑ ^ q.toReal :=
          lintegral_mono_set hcover
      _ ≤ ∑' m, ∫⁻ x in U m, ‖c ⌊x.1⌋₊ • f (κ j) x‖ₑ ^ q.toReal := lintegral_iUnion_le _ _
      _ ≤ ∑' m : ℕ, 2⁻¹ ^ m := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          have e2 : ∫⁻ x in U m, ‖c ⌊x.1⌋₊ • f (κ j) x‖ₑ ^ q.toReal = ∫⁻ x in U m, ‖c m‖ₑ ^ q.toReal * ‖f (κ j) x‖ₑ ^ q.toReal := by
            refine setLIntegral_congr_fun (hU m) fun x hx => ?_
            have : ⌊x.1⌋₊ = m := hx.2
            simp only [this, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
          rw [e2, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le enorm_ne_top)]
          refine le_trans ?_ (hc m).2
          gcongr
          by_cases hm : m ∈ Finset.range (j + 1)
          · refine le_trans ?_ (hP j m hm).2
            rw [strip_eq]
            refine lintegral_mono_set fun x hx => ⟨⟨hx.1.1.1, ?_⟩, trivial⟩
            have h1 : ⌊x.1⌋₊ = m := hx.2
            rw [← h1]
            exact Nat.lt_floor_add_one _
          · have : U m = ∅ := by
              refine Set.eq_empty_of_forall_notMem fun x hx => hm ?_
              have h1 : ⌊x.1⌋₊ = m := hx.2
              rw [Finset.mem_range, ← h1]
              have h2 : (0 : ℝ) ≤ x.1 := le_trans (by positivity) hx.1.1.1.le
              rw [Nat.floor_lt h2]
              exact_mod_cast hx.1.1.2
            rw [this, setLIntegral_empty]
            exact bot_le
      _ ≤ 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hHe : ∀ j, eLpNorm (H j) q volume ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / q.toReal)) := by
    intro j
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq (hHm j), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity),
      ENNReal.ofReal_ofNat]
    exact ENNReal.rpow_le_rpow (hHb j) (by positivity)
  obtain ⟨sub, hsub, G, hG, hlim⟩ := hW H _ (fun j => (hHe j).trans_lt ENNReal.ofReal_lt_top) hHe
  have hbound : ∀ T : ℝ, ∃ K : ℝ, ∀ t : ℝ, 0 < t → t < T → ‖(c ⌊t⌋₊)⁻¹‖ ≤ K := by
    intro T
    refine ⟨∑ m ∈ Finset.range (⌊T⌋₊ + 1), ‖(c m)⁻¹‖, fun t _ ht => ?_⟩
    exact Finset.single_le_sum (f := fun m => ‖(c m)⁻¹‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ht.le)))
  have hwm : ∀ ν : Measure (ℝ × Space3), AEStronglyMeasurable (fun x : ℝ × Space3 => (c ⌊x.1⌋₊)⁻¹) ν := fun ν =>
    (measurable_weight fun m => (c m)⁻¹).aestronglyMeasurable
  refine ⟨κ ∘ sub, hκ.comp hsub, fun x => (c ⌊x.1⌋₊)⁻¹ • G x, fun T hT => ?_, fun δ T hδ hT φ hφ => ?_⟩
  · obtain ⟨K, hK⟩ := hbound T
    have hG' : MemLp G q (strip 0 T) := by rw [strip_eq]; exact hG.restrict _
    refine hG'.of_le_mul (c := K) ((hwm _).smul hG'.aestronglyMeasurable) ?_
    rw [strip_eq]
    refine ae_restrict_of_forall_mem (measurableSet_strip _ _) fun x hx => ?_
    rw [norm_smul]
    gcongr
    exact hK x.1 hx.1.1 hx.1.2
  · obtain ⟨K, hK⟩ := hbound T
    let ψ : ℝ × Space3 → E := (Set.Ioo δ T ×ˢ Set.univ).indicator fun x => (c ⌊x.1⌋₊)⁻¹ • φ x
    have hψ : MemLp ψ r volume := by
      rw [memLp_indicator_iff_restrict (measurableSet_strip _ _).nullMeasurableSet, ← strip_eq]
      refine hφ.of_le_mul (c := K) ((hwm _).smul hφ.aestronglyMeasurable) ?_
      rw [strip_eq]
      refine ae_restrict_of_forall_mem (measurableSet_strip _ _) fun x hx => ?_
      rw [norm_smul]
      gcongr
      exact hK x.1 (hδ.trans hx.1.1) hx.1.2
    have h := hlim ψ hψ
    have e1 : ∫ x, inner ℝ (G x) (ψ x) = ∫ x, inner ℝ ((c ⌊x.1⌋₊)⁻¹ • G x) (φ x) ∂(strip δ T) := by
      rw [strip_eq, ← integral_indicator (measurableSet_strip _ _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Ioo δ T ×ˢ (Set.univ : Set Space3)
      · simp only [ψ, Set.indicator_of_mem hx, inner_smul_left, inner_smul_right, conj_trivial]
      · simp only [ψ, Set.indicator_of_notMem hx, inner_zero_right]
    rw [e1] at h
    refine h.congr' ?_
    have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 2) ≤ δ := by
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simp only [one_div]
        exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop
      exact (this.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le
    have h2 : ∀ᶠ n : ℕ in atTop, T ≤ (n : ℝ) + 1 :=
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop T).mono fun n hn => by linarith
    filter_upwards [hsub.tendsto_atTop.eventually (h1.and h2)] with n hn
    rw [strip_eq, ← integral_indicator (measurableSet_strip _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioo δ T ×ˢ (Set.univ : Set Space3)
    · have hx' : x ∈ S (sub n) := ⟨⟨hn.1.trans_lt hx.1.1, hx.1.2.trans_le hn.2⟩, trivial⟩
      simp only [ψ, H, Set.indicator_of_mem hx, Set.indicator_of_mem hx', inner_smul_left, inner_smul_right, conj_trivial,
        Function.comp_apply]
      rw [← mul_assoc, inv_mul_cancel₀ (hc _).1.ne', one_mul]
    · simp only [ψ, Set.indicator_of_notMem hx, inner_zero_right]

end NavierStokesPrevalence.LerayHopf
