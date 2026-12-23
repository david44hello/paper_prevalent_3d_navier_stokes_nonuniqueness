-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Weak sequential compactness in `L²` and in `L^{5/3}` -/

instance fact_one_le_five_halves : Fact ((1 : ℝ≥0∞) ≤ 5 / 2) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

instance fact_one_le_five_thirds : Fact ((1 : ℝ≥0∞) ≤ 5 / 3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

instance holderConjugate_five_thirds : ENNReal.HolderConjugate ((5 : ℝ≥0∞) / 3) (5 / 2) :=
  ⟨by
    rw [ENNReal.inv_div (by simp) (by simp), ENNReal.inv_div (by simp) (by simp), ENNReal.div_add_div_same, inv_one]
    rw [show (3 : ℝ≥0∞) + 2 = 5 by norm_num]
    exact ENNReal.div_self (by simp) (by simp)⟩

lemma five_halves_ne_top : ((5 : ℝ≥0∞) / 2) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
lemma five_thirds_ne_top : ((5 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
lemma five_halves_ne_zero : ((5 : ℝ≥0∞) / 2) ≠ 0 := by simp
lemma five_thirds_ne_zero : ((5 : ℝ≥0∞) / 3) ≠ 0 := by simp
lemma toReal_five_halves : ((5 : ℝ≥0∞) / 2).toReal = 5 / 2 := by simp
lemma toReal_five_thirds : ((5 : ℝ≥0∞) / 3).toReal = 5 / 3 := by simp

section Pairing

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Hölder's inequality for pairings. -/
theorem enorm_integral_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q r : ℝ≥0∞} [ENNReal.HolderConjugate q r]
    {f φ : α → E} (hf : AEStronglyMeasurable f μ) (hφ : AEStronglyMeasurable φ μ) :
    ‖∫ x, inner ℝ (f x) (φ x) ∂μ‖ₑ ≤ eLpNorm f q μ * eLpNorm φ r μ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_enorm_le_eLpNorm_one.trans ?_)
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (p := q) (q := r) (r := 1) (μ := μ) (fun a b : E => inner ℝ a b) 1
    (fun h1 h2 => h1.inner h2) hf hφ (Eventually.of_forall fun x => by rw [one_mul]; exact enorm_inner_le_enorm _ _)
  simpa using h

/-- A bounded sequence in `L^q` has a subsequence whose pairings with every element of `L^r` converge to a bounded functional. -/
theorem exists_subseq_pairing [MeasurableSpace.CountablyGenerated α] [SigmaFinite μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderConjugate q r] (hr : r ≠ ⊤)
    (f : ℕ → α → E) (C : ℝ) (hf : ∀ n, MemLp (f n) q μ) (hC : ∀ n, eLpNorm (f n) q μ ≤ ENNReal.ofReal C) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ ℓ : StrongDual ℝ (Lp E r μ),
      ∀ φ : α → E, ∀ hφ : MemLp φ r μ,
        Tendsto (fun n => ∫ x, inner ℝ (f (sub n) x) (φ x) ∂μ) atTop (𝓝 (ℓ (hφ.toLp φ))) := by
  have : Fact (r ≠ ⊤) := ⟨hr⟩
  let L : Lp E q μ →L[ℝ] Lp E r μ →L[ℝ] ℝ := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing μ q r
  let x : ℕ → WeakDual ℝ (Lp E r μ) := fun n => StrongDual.toWeakDual (L ((hf n).toLp (f n)))
  have hLe : ∀ n, ∀ φ : Lp E r μ, L ((hf n).toLp (f n)) φ = ∫ x, inner ℝ (f n x) (φ x) ∂μ := by
    intro n φ
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hf n).coeFn_toLp] with y hy
    rw [hy]
    rfl
  have hx : ∀ n, x n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp E r μ)) (max C 0) := by
    intro n
    rw [Set.mem_preimage]
    refine (mem_closedBall_zero_iff (E := StrongDual ℝ (Lp E r μ))).2 ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun φ => ?_
    change ‖L ((hf n).toLp (f n)) φ‖ ≤ _
    rw [hLe n φ, ← toReal_enorm, Lp.norm_def, ← ENNReal.toReal_ofReal', ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top φ)) ?_
    refine (enorm_integral_inner_le (q := q) (r := r) (hf n).aestronglyMeasurable (Lp.aestronglyMeasurable φ)).trans ?_
    gcongr
    exact hC n
  obtain ⟨ℓ, -, sub, hsub, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp E r μ) 0 (max C 0) hx
  refine ⟨sub, hsub, WeakDual.toStrongDual ℓ, fun φ hφ => ?_⟩
  have h := ((WeakDual.eval_continuous (𝕜 := ℝ) (E := Lp E r μ) (hφ.toLp φ)).tendsto ℓ).comp hlim
  refine h.congr fun n => ?_
  change L ((hf (sub n)).toLp (f (sub n))) (hφ.toLp φ) = _
  rw [hLe]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with y hy'
  rw [hy']

/-- Weak sequential compactness of `L²`. -/
theorem exists_weak_subseq_two [MeasurableSpace.CountablyGenerated α] [SigmaFinite μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (f : ℕ → α → E) (C : ℝ) (hf : ∀ n, MemLp (f n) 2 μ) (hC : ∀ n, eLpNorm (f n) 2 μ ≤ ENNReal.ofReal C) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ g : α → E, MemLp g 2 μ ∧ ∀ φ : α → E, MemLp φ 2 μ →
      Tendsto (fun n => ∫ x, inner ℝ (f (sub n) x) (φ x) ∂μ) atTop (𝓝 (∫ x, inner ℝ (g x) (φ x) ∂μ)) := by
  obtain ⟨sub, hsub, ℓ, hℓ⟩ := exists_subseq_pairing (μ := μ) (E := E) (q := 2) (r := 2) (by simp) f C hf hC
  refine ⟨sub, hsub, (InnerProductSpace.toDual ℝ (Lp E 2 μ)).symm ℓ, Lp.memLp _, fun φ hφ => ?_⟩
  convert hℓ φ hφ using 2
  rw [← InnerProductSpace.toDual_symm_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with y hy
  rw [hy]

end Pairing

section Riesz

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A functional on `L^{5/2}`, viewed on functions. -/
noncomputable def onFun (ℓ : StrongDual ℝ (Lp ℝ ((5 : ℝ≥0∞) / 2) μ)) (φ : α → ℝ) : ℝ :=
  open Classical in if h : MemLp φ ((5 : ℝ≥0∞) / 2) μ then ℓ (h.toLp φ) else 0

variable (ℓ : StrongDual ℝ (Lp ℝ ((5 : ℝ≥0∞) / 2) μ))

lemma onFun_eq {φ : α → ℝ} (h : MemLp φ ((5 : ℝ≥0∞) / 2) μ) : onFun ℓ φ = ℓ (h.toLp φ) := by
  simp [onFun, h]

lemma onFun_add {φ ψ : α → ℝ} (hφ : MemLp φ ((5 : ℝ≥0∞) / 2) μ) (hψ : MemLp ψ ((5 : ℝ≥0∞) / 2) μ) :
    onFun ℓ (fun x => φ x + ψ x) = onFun ℓ φ + onFun ℓ ψ := by
  have h : MemLp (fun x => φ x + ψ x) ((5 : ℝ≥0∞) / 2) μ := hφ.add hψ
  rw [onFun_eq ℓ h, onFun_eq ℓ hφ, onFun_eq ℓ hψ, ← map_add]
  rfl

lemma onFun_sub {φ ψ : α → ℝ} (hφ : MemLp φ ((5 : ℝ≥0∞) / 2) μ) (hψ : MemLp ψ ((5 : ℝ≥0∞) / 2) μ) :
    onFun ℓ (fun x => φ x - ψ x) = onFun ℓ φ - onFun ℓ ψ := by
  have h : MemLp (fun x => φ x - ψ x) ((5 : ℝ≥0∞) / 2) μ := hφ.sub hψ
  rw [onFun_eq ℓ h, onFun_eq ℓ hφ, onFun_eq ℓ hψ, ← map_sub]
  rfl

lemma onFun_const_mul {φ : α → ℝ} (c : ℝ) (hφ : MemLp φ ((5 : ℝ≥0∞) / 2) μ) :
    onFun ℓ (fun x => c * φ x) = c * onFun ℓ φ := by
  have h : MemLp (fun x => c * φ x) ((5 : ℝ≥0∞) / 2) μ := hφ.const_mul c
  rw [onFun_eq ℓ h, onFun_eq ℓ hφ, ← smul_eq_mul, ← map_smul]
  rfl

lemma onFun_zero : onFun ℓ (fun _ => 0) = 0 := by
  have h := onFun_const_mul ℓ (φ := fun _ => 0) 0 (by simp)
  simpa using h

lemma onFun_sum {ι : Type*} (s : Finset ι) (φ : ι → α → ℝ) (hφ : ∀ i ∈ s, MemLp (φ i) ((5 : ℝ≥0∞) / 2) μ) :
    onFun ℓ (fun x => ∑ i ∈ s, φ i x) = ∑ i ∈ s, onFun ℓ (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [onFun_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [onFun_add ℓ (hφ a (by simp)) (memLp_finsetSum s fun i hi => hφ i (by simp [hi])), ih fun i hi => hφ i (by simp [hi])]

lemma norm_toLp_five_halves {φ : α → ℝ} (hφ : MemLp φ ((5 : ℝ≥0∞) / 2) μ) :
    ‖hφ.toLp φ‖ = (∫ x, |φ x| ^ ((5 : ℝ) / 2) ∂μ) ^ ((2 : ℝ) / 5) := by
  rw [Lp.norm_toLp, hφ.eLpNorm_eq_integral_rpow_norm five_halves_ne_zero five_halves_ne_top, ENNReal.toReal_ofReal (by positivity),
    toReal_five_halves]
  simp only [Real.norm_eq_abs]
  norm_num

lemma abs_onFun_le {φ : α → ℝ} (hφ : MemLp φ ((5 : ℝ≥0∞) / 2) μ) :
    |onFun ℓ φ| ≤ ‖ℓ‖ * (∫ x, |φ x| ^ ((5 : ℝ) / 2) ∂μ) ^ ((2 : ℝ) / 5) := by
  rw [onFun_eq ℓ hφ, ← norm_toLp_five_halves hφ]
  exact ℓ.le_opNorm _

/-- Convergence of the functional along sequences converging in `L^{5/2}`. -/
lemma tendsto_onFun {ι : Type*} {l : Filter ι} {φ : ι → α → ℝ} {φ₀ : α → ℝ} (hφ : ∀ i, MemLp (φ i) ((5 : ℝ≥0∞) / 2) μ)
    (hφ₀ : MemLp φ₀ ((5 : ℝ≥0∞) / 2) μ)
    (h : Tendsto (fun i => ∫ x, |φ i x - φ₀ x| ^ ((5 : ℝ) / 2) ∂μ) l (𝓝 0)) :
    Tendsto (fun i => onFun ℓ (φ i)) l (𝓝 (onFun ℓ φ₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun i => ‖ℓ‖ * (∫ x, |φ i x - φ₀ x| ^ ((5 : ℝ) / 2) ∂μ) ^ ((2 : ℝ) / 5)) l (𝓝 0) := by
    have := (h.rpow_const (p := (2 : ℝ) / 5) (Or.inr (by norm_num))).const_mul ‖ℓ‖
    rwa [Real.zero_rpow (by norm_num), mul_zero] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h1
  rw [← onFun_sub ℓ (hφ i) hφ₀, Real.norm_eq_abs]
  exact abs_onFun_le ℓ ((hφ i).sub hφ₀)

/-- A strictly positive measurable function in `L^{5/2}`. -/
lemma exists_pos_memLp (μ : Measure α) [SigmaFinite μ] :
    ∃ v : α → ℝ, (∀ x, 0 < v x) ∧ Measurable v ∧ MemLp v ((5 : ℝ≥0∞) / 2) μ := by
  obtain ⟨w, hpos, hmeas, hint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hv : Measurable fun x => ((w x : ℝ)) ^ ((2 : ℝ) / 5) := (measurable_coe_nnreal_real.comp hmeas).pow_const _
  refine ⟨fun x => (w x : ℝ) ^ ((2 : ℝ) / 5), fun x => Real.rpow_pos_of_pos (NNReal.coe_pos.2 (hpos x)) _, hv, ?_⟩
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal five_halves_ne_zero five_halves_ne_top hv.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  refine ((lintegral_congr fun x => ?_).trans_lt (hint.trans ENNReal.one_lt_top)).ne
  rw [toReal_five_halves, Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity)]
  norm_num

/-- The weighted signed measure `s ↦ ℓ(1_s v)`. -/
noncomputable def weightedFun (v : α → ℝ) (s : Set α) : ℝ :=
  open Classical in if MeasurableSet s then onFun ℓ (s.indicator v) else 0

lemma rpow_abs_five_halves_integrable {v : α → ℝ} (hv : MemLp v ((5 : ℝ≥0∞) / 2) μ) :
    Integrable (fun x => |v x| ^ ((5 : ℝ) / 2)) μ := by
  have h := hv.integrable_norm_rpow five_halves_ne_zero five_halves_ne_top
  simpa only [toReal_five_halves, Real.norm_eq_abs] using h

lemma weightedFun_hasSum {v : α → ℝ} (hv : MemLp v ((5 : ℝ≥0∞) / 2) μ) {f : ℕ → Set α} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i => weightedFun ℓ v (f i)) (weightedFun ℓ v (⋃ i, f i)) := by
  classical
  have hw := rpow_abs_five_halves_integrable hv
  have hsum := hasSum_integral_iUnion (μ := μ) (f := fun x => |v x| ^ ((5 : ℝ) / 2)) hf hd hw.integrableOn
  have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
  unfold HasSum at hsum ⊢
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun F : Finset ℕ => ‖ℓ‖ * ((∫ x in ⋃ i, f i, |v x| ^ ((5 : ℝ) / 2) ∂μ)
      - ∑ i ∈ F, ∫ x in f i, |v x| ^ ((5 : ℝ) / 2) ∂μ) ^ ((2 : ℝ) / 5)) (SummationFilter.unconditional ℕ).filter (𝓝 0) := by
    have := ((hsum.const_sub (∫ x in ⋃ i, f i, |v x| ^ ((5 : ℝ) / 2) ∂μ)).rpow_const (p := (2 : ℝ) / 5)
      (Or.inr (by norm_num))).const_mul ‖ℓ‖
    rwa [sub_self, Real.zero_rpow (by norm_num), mul_zero] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_) h0
  have hF : MeasurableSet (⋃ i ∈ F, f i) := F.measurableSet_biUnion fun i _ => hf i
  have hsub : (⋃ i ∈ F, f i) ⊆ ⋃ i, f i := Set.iUnion₂_subset fun i _ => Set.subset_iUnion f i
  have hD : MeasurableSet ((⋃ i, f i) \ ⋃ i ∈ F, f i) := hU.diff hF
  have e1 : ∑ i ∈ F, weightedFun ℓ v (f i) = onFun ℓ ((⋃ i ∈ F, f i).indicator v) := by
    rw [Finset.indicator_biUnion F f (fun i _ j _ hij => hd hij), onFun_sum ℓ F _ fun i _ => hv.indicator (hf i).nullMeasurableSet]
    exact Finset.sum_congr rfl fun i _ => by simp [weightedFun, hf i]
  have e2 : weightedFun ℓ v (⋃ i, f i) = onFun ℓ ((⋃ i, f i).indicator v) := by simp [weightedFun, hU]
  have e3 : ∫ x, |((⋃ i, f i) \ ⋃ i ∈ F, f i).indicator v x| ^ ((5 : ℝ) / 2) ∂μ
      = (∫ x in ⋃ i, f i, |v x| ^ ((5 : ℝ) / 2) ∂μ) - ∑ i ∈ F, ∫ x in f i, |v x| ^ ((5 : ℝ) / 2) ∂μ := by
    rw [← integral_biUnion_finset F (fun i _ => hf i) (fun i _ j _ hij => hd hij) (fun i _ => hw.integrableOn),
      ← setIntegral_sdiff hF hw.integrableOn hsub, ← integral_indicator hD]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ (⋃ i, f i) \ ⋃ i ∈ F, f i
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, abs_zero]
      exact Real.zero_rpow (by norm_num)
  rw [e1, e2, ← e3, norm_sub_rev, ← onFun_sub ℓ (hv.indicator hU.nullMeasurableSet) (hv.indicator hF.nullMeasurableSet), Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) (abs_onFun_le ℓ (hv.indicator hD.nullMeasurableSet))
  congr 2
  funext x
  by_cases h1 : x ∈ ⋃ i ∈ F, f i
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1), Set.indicator_of_notMem (fun h => h.2 h1), sub_self]
  · by_cases h2 : x ∈ ⋃ i, f i
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem (Set.mem_sdiff_of_mem h2 h1), sub_zero]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem (fun h => h2 h.1), sub_zero]

/-- The weighted signed measure. -/
noncomputable def weightedMeasure {v : α → ℝ} (hv : MemLp v ((5 : ℝ≥0∞) / 2) μ) : SignedMeasure α where
  measureOf' := weightedFun ℓ v
  empty' := by simp only [weightedFun, MeasurableSet.empty, ite_true, Set.indicator_empty]; exact onFun_zero ℓ
  not_measurable' := fun s hs => by simp [weightedFun, hs]
  m_iUnion' := fun f hf hd => weightedFun_hasSum ℓ hv hf hd

lemma exists_weighted_density [SigmaFinite μ] {v : α → ℝ} (hv : MemLp v ((5 : ℝ≥0∞) / 2) μ) :
    ∃ k : α → ℝ, Measurable k ∧ Integrable k μ ∧ ∀ s, MeasurableSet s → onFun ℓ (s.indicator v) = ∫ x in s, k x ∂μ := by
  have hac : weightedMeasure ℓ hv ≪ᵥ μ.toENNRealVectorMeasure := by
    refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hμ => ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hμ
    change weightedFun ℓ v s = 0
    rw [weightedFun, ite_eq_left hs, ← abs_eq_zero]
    refine le_antisymm ((abs_onFun_le ℓ (hv.indicator hs.nullMeasurableSet)).trans (le_of_eq ?_)) (abs_nonneg _)
    rw [integral_eq_zero_of_ae, Real.zero_rpow (by norm_num), mul_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx
    rw [Set.indicator_of_notMem hx, abs_zero, Real.zero_rpow (by norm_num)]
    rfl
  refine ⟨(weightedMeasure ℓ hv).rnDeriv μ, SignedMeasure.measurable_rnDeriv _ _, SignedMeasure.integrable_rnDeriv _ _, fun s hs => ?_⟩
  have h := congrArg (fun m : SignedMeasure α => m s) (SignedMeasure.withDensityᵥ_rnDeriv_eq (weightedMeasure ℓ hv) μ hac)
  simp only [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at h
  rw [h]
  change _ = weightedFun ℓ v s
  rw [weightedFun, ite_eq_left hs]

lemma onFun_simple {v k : α → ℝ} (hv : MemLp v ((5 : ℝ≥0∞) / 2) μ) (hk : Integrable k μ)
    (h : ∀ s, MeasurableSet s → onFun ℓ (s.indicator v) = ∫ x in s, k x ∂μ) (ψ : SimpleFunc α ℝ) :
    onFun ℓ (fun x => ψ x * v x) = ∫ x, ψ x * k x ∂μ := by
  have e : ∀ w : α → ℝ, (fun x => ψ x * w x) = fun x => ∑ c ∈ ψ.range, c * (ψ ⁻¹' {c}).indicator w x := by
    intro w
    funext x
    rw [Finset.sum_eq_single (ψ x)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro c _ hc
      rw [Set.indicator_of_notMem (by simpa using hc.symm), mul_zero]
    · intro hx
      exact absurd (SimpleFunc.mem_range_self ψ x) hx
  have hm : ∀ c : ℝ, MeasurableSet (ψ ⁻¹' {c}) := fun c => ψ.measurableSet_preimage {c}
  rw [e v, e k, onFun_sum ℓ _ _ fun c _ => (hv.indicator (hm c).nullMeasurableSet).const_mul c,
    integral_finsetSum _ fun c _ => (hk.indicator (hm c)).const_mul c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [onFun_const_mul ℓ c (hv.indicator (hm c).nullMeasurableSet), h _ (hm c), integral_const_mul, integral_indicator (hm c)]

lemma onFun_bounded {v k : α → ℝ} (hv : MemLp v ((5 : ℝ≥0∞) / 2) μ) (hk : Integrable k μ)
    (h : ∀ s, MeasurableSet s → onFun ℓ (s.indicator v) = ∫ x in s, k x ∂μ) {ψ : α → ℝ} (hψ : StronglyMeasurable ψ) {c : ℝ}
    (hc : ∀ x, |ψ x| ≤ c) (hc0 : 0 ≤ c) : onFun ℓ (fun x => ψ x * v x) = ∫ x, ψ x * k x ∂μ := by
  have hb : ∀ n x, |hψ.approxBounded c n x| ≤ c := fun n x => hψ.norm_approxBounded_le hc0 n x
  have ht : ∀ x, Tendsto (fun n => hψ.approxBounded c n x) atTop (𝓝 (ψ x)) := fun x =>
    hψ.tendsto_approxBounded_of_norm_le (hc x)
  have hm1 : ∀ n, MemLp (fun x => hψ.approxBounded c n x * v x) ((5 : ℝ≥0∞) / 2) μ := fun n =>
    hv.of_le_mul (c := c) ((hψ.approxBounded c n).stronglyMeasurable.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul]; gcongr; exact hb n x)
  have hm2 : MemLp (fun x => ψ x * v x) ((5 : ℝ≥0∞) / 2) μ :=
    hv.of_le_mul (c := c) (hψ.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul]; gcongr; exact hc x)
  have hw := rpow_abs_five_halves_integrable hv
  have l1 : Tendsto (fun n => onFun ℓ (fun x => hψ.approxBounded c n x * v x)) atTop (𝓝 (onFun ℓ (fun x => ψ x * v x))) := by
    refine tendsto_onFun ℓ hm1 hm2 ?_
    have hz : (0 : ℝ) = ∫ _x : α, (0 : ℝ) ∂μ := by simp
    rw [hz]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * c) ^ ((5 : ℝ) / 2) * |v x| ^ ((5 : ℝ) / 2)) (fun n => ?_)
      (hw.const_mul _) (fun n => ?_) ?_
    · exact (rpow_abs_five_halves_integrable ((hm1 n).sub hm2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow (by positivity) (abs_nonneg _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      rw [← sub_mul, abs_mul]
      gcongr
      calc |hψ.approxBounded c n x - ψ x| ≤ |hψ.approxBounded c n x| + |ψ x| := abs_sub _ _
        _ ≤ 2 * c := by linarith [hb n x, hc x]
    · refine Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun n => hψ.approxBounded c n x * v x - ψ x * v x) atTop (𝓝 0) := by
        have := ((ht x).mul_const (v x)).sub_const (ψ x * v x)
        rwa [sub_self] at this
      have := (h1.abs).rpow_const (p := (5 : ℝ) / 2) (Or.inr (by norm_num))
      rwa [abs_zero, Real.zero_rpow (by norm_num)] at this
  have l2 : Tendsto (fun n => ∫ x, hψ.approxBounded c n x * k x ∂μ) atTop (𝓝 (∫ x, ψ x * k x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => c * |k x|) (fun n => ?_) (hk.abs.const_mul c) (fun n => ?_) ?_
    · exact (hψ.approxBounded c n).stronglyMeasurable.aestronglyMeasurable.mul hk.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb n x) (abs_nonneg _)
    · exact Eventually.of_forall fun x => (ht x).mul_const _
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  exact (onFun_simple ℓ hv hk h (hψ.approxBounded c n)).symm

/-- The truncation sets used for testing. -/
def truncSet (v g : α → ℝ) (n : ℕ) : Set α := {x | |g x| ≤ n ∧ 1 / ((n : ℝ) + 1) ≤ v x}

lemma measurableSet_truncSet {v g : α → ℝ} (hv : Measurable v) (hg : Measurable g) (n : ℕ) : MeasurableSet (truncSet v g n) :=
  (measurableSet_le hg.abs measurable_const).inter (measurableSet_le measurable_const hv)

omit [MeasurableSpace α] in
lemma eventually_mem_truncSet {v g : α → ℝ} (hv : ∀ x, 0 < v x) (x : α) : ∀ᶠ n in atTop, x ∈ truncSet v g n := by
  have h1 : ∀ᶠ n : ℕ in atTop, |g x| ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ v x :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (hv x))).mono fun _ h => h.le
  exact h1.and h2

lemma aecover_truncSet {v g : α → ℝ} (hv : ∀ x, 0 < v x) (hvm : Measurable v) (hg : Measurable g) :
    AECover μ atTop (truncSet v g) where
  ae_eventually_mem := Eventually.of_forall fun x => eventually_mem_truncSet hv x
  measurableSet := measurableSet_truncSet hvm hg

/-- Testing with bounded functions supported in a truncation set. -/
lemma onFun_trunc {v k : α → ℝ} (hv0 : ∀ x, 0 < v x) (hvm : Measurable v) (hv : MemLp v ((5 : ℝ≥0∞) / 2) μ)
    (hk : Integrable k μ) (h : ∀ s, MeasurableSet s → onFun ℓ (s.indicator v) = ∫ x in s, k x ∂μ)
    {φ : α → ℝ} (hφ : Measurable φ) (n : ℕ) {c : ℝ} (hc : ∀ x, |φ x| ≤ c) (hc0 : 0 ≤ c)
    (hs : ∀ x, v x < 1 / ((n : ℝ) + 1) → φ x = 0) :
    MemLp φ ((5 : ℝ≥0∞) / 2) μ ∧ onFun ℓ φ = ∫ x, k x / v x * φ x ∂μ := by
  have hψ : StronglyMeasurable fun x => φ x / v x := (hφ.div hvm).stronglyMeasurable
  have hb : ∀ x, |φ x / v x| ≤ c * (n + 1) := by
    intro x
    by_cases hx : v x < 1 / ((n : ℝ) + 1)
    · rw [hs x hx, zero_div, abs_zero]; positivity
    · rw [not_lt] at hx
      rw [abs_div, abs_of_pos (hv0 x), div_le_iff₀ (hv0 x)]
      have hn : (0 : ℝ) < n + 1 := by positivity
      calc |φ x| ≤ c := hc x
        _ = c * (n + 1) * (1 / (n + 1)) := by field_simp
        _ ≤ c * (n + 1) * v x := by gcongr
  have e1 : (fun x => φ x / v x * v x) = φ := funext fun x => div_mul_cancel₀ _ (hv0 x).ne'
  have h1 := onFun_bounded ℓ hv hk h hψ hb (by positivity)
  rw [e1] at h1
  constructor
  · refine hv.of_le_mul (c := c * (n + 1)) hφ.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h2 : φ x = φ x / v x * v x := (div_mul_cancel₀ _ (hv0 x).ne').symm
    rw [h2, norm_mul]
    gcongr
    exact hb x
  · rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring

lemma rpow_testing (a : ℝ) : a * (a * |a| ^ (-(1 : ℝ) / 3)) = |a| ^ ((5 : ℝ) / 3) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [abs_zero, Real.zero_rpow (by norm_num)]; simp
  calc a * (a * |a| ^ (-(1 : ℝ) / 3)) = |a| ^ (2 : ℝ) * |a| ^ (-(1 : ℝ) / 3) := by
        rw [Real.rpow_two, sq_abs]; ring
    _ = |a| ^ ((5 : ℝ) / 3) := by rw [← Real.rpow_add (abs_pos.2 ha)]; norm_num

lemma abs_testing (a : ℝ) : |a * |a| ^ (-(1 : ℝ) / 3)| = |a| ^ ((2 : ℝ) / 3) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [abs_zero, Real.zero_rpow (by norm_num)]; simp
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |a| ^ (-(1 : ℝ) / 3))]
  calc |a| * |a| ^ (-(1 : ℝ) / 3) = |a| ^ (1 : ℝ) * |a| ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
    _ = |a| ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add (abs_pos.2 ha)]; norm_num

lemma le_of_le_mul_rpow {I C : ℝ} (hI : 0 ≤ I) (hC : 0 ≤ C) (h : I ≤ C * I ^ ((2 : ℝ) / 5)) : I ≤ C ^ ((5 : ℝ) / 3) := by
  rcases hI.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h1 : I ^ ((3 : ℝ) / 5) ≤ C := by
    have h2 : I = I ^ ((3 : ℝ) / 5) * I ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_add h0]; norm_num
    have h3 : 0 < I ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos h0 _
    refine le_of_mul_le_mul_right ?_ h3
    rw [← h2]; exact h
  calc I = (I ^ ((3 : ℝ) / 5)) ^ ((5 : ℝ) / 3) := by rw [← Real.rpow_mul hI]; norm_num
    _ ≤ C ^ ((5 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

/-- **Riesz representation** of the functionals on `L^{5/2}` by functions in `L^{5/3}`. -/
theorem exists_density_five_thirds [SigmaFinite μ] :
    ∃ g : α → ℝ, MemLp g ((5 : ℝ≥0∞) / 3) μ ∧
      ∀ φ : α → ℝ, ∀ hφ : MemLp φ ((5 : ℝ≥0∞) / 2) μ, ℓ (hφ.toLp φ) = ∫ x, g x * φ x ∂μ := by
  obtain ⟨v, hv0, hvm, hv⟩ := exists_pos_memLp μ
  obtain ⟨k, hkm, hk, h⟩ := exists_weighted_density ℓ hv
  have hgm : Measurable fun x => k x / v x := hkm.div hvm
  set g : α → ℝ := fun x => k x / v x with hg
  have hcov := aecover_truncSet (μ := μ) hv0 hvm hgm
  have key : ∀ n : ℕ, IntegrableOn (fun x => |g x| ^ ((5 : ℝ) / 3)) (truncSet v g n) μ ∧
      ∫ x in truncSet v g n, ‖|g x| ^ ((5 : ℝ) / 3)‖ ∂μ ≤ ‖ℓ‖ ^ ((5 : ℝ) / 3) := by
    intro n
    have hA := measurableSet_truncSet hvm hgm n
    let φ : α → ℝ := (truncSet v g n).indicator fun x => g x * |g x| ^ (-(1 : ℝ) / 3)
    have hφm : Measurable φ := by
      exact (hgm.mul (hgm.abs.pow_const _)).indicator hA
    have habs : ∀ x, |φ x| ^ ((5 : ℝ) / 2) = (truncSet v g n).indicator (fun x => |g x| ^ ((5 : ℝ) / 3)) x := by
      intro x
      by_cases hx : x ∈ truncSet v g n
      · simp only [φ, Set.indicator_of_mem hx]
        rw [abs_testing, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      · simp only [φ, Set.indicator_of_notMem hx, abs_zero]
        exact Real.zero_rpow (by norm_num)
    have hprod : ∀ x, g x * φ x = (truncSet v g n).indicator (fun x => |g x| ^ ((5 : ℝ) / 3)) x := by
      intro x
      by_cases hx : x ∈ truncSet v g n
      · simp only [φ, Set.indicator_of_mem hx]
        exact rpow_testing _
      · simp only [φ, Set.indicator_of_notMem hx, mul_zero]
    have hφb : ∀ x, |φ x| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      intro x
      by_cases hx : x ∈ truncSet v g n
      · simp only [φ, Set.indicator_of_mem hx]
        rw [abs_testing]
        exact Real.rpow_le_rpow (abs_nonneg _) hx.1 (by norm_num)
      · simp only [φ, Set.indicator_of_notMem hx, abs_zero]; positivity
    obtain ⟨hφL, hφe⟩ := onFun_trunc ℓ hv0 hvm hv hk h hφm n hφb (by positivity) fun x hx => by
      simp only [φ]
      exact Set.indicator_of_notMem (fun hx' => absurd hx'.2 (not_le.2 hx)) _
    have hint : IntegrableOn (fun x => |g x| ^ ((5 : ℝ) / 3)) (truncSet v g n) μ := by
      rw [← integrable_indicator_iff hA]
      exact (rpow_abs_five_halves_integrable hφL).congr (Eventually.of_forall habs)
    refine ⟨hint, ?_⟩
    have e1 : ∫ x in truncSet v g n, ‖|g x| ^ ((5 : ℝ) / 3)‖ ∂μ = ∫ x in truncSet v g n, |g x| ^ ((5 : ℝ) / 3) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (by positivity))
    have e2 : ∫ x in truncSet v g n, |g x| ^ ((5 : ℝ) / 3) ∂μ = onFun ℓ φ := by
      rw [hφe, ← integral_indicator hA]
      exact integral_congr_ae (Eventually.of_forall fun x => (hprod x).symm)
    have e3 : ∫ x, |φ x| ^ ((5 : ℝ) / 2) ∂μ = ∫ x in truncSet v g n, |g x| ^ ((5 : ℝ) / 3) ∂μ := by
      rw [← integral_indicator hA]
      exact integral_congr_ae (Eventually.of_forall habs)
    rw [e1]
    refine le_of_le_mul_rpow (integral_nonneg fun x => by positivity) (norm_nonneg ℓ) ?_
    calc ∫ x in truncSet v g n, |g x| ^ ((5 : ℝ) / 3) ∂μ = onFun ℓ φ := e2
      _ ≤ |onFun ℓ φ| := le_abs_self _
      _ ≤ ‖ℓ‖ * (∫ x, |φ x| ^ ((5 : ℝ) / 2) ∂μ) ^ ((2 : ℝ) / 5) := abs_onFun_le ℓ hφL
      _ = _ := by rw [e3]
  have hgint : Integrable (fun x => |g x| ^ ((5 : ℝ) / 3)) μ :=
    hcov.integrable_of_integral_norm_bounded (‖ℓ‖ ^ ((5 : ℝ) / 3)) (fun n => (key n).1) (Eventually.of_forall fun n => (key n).2)
  have hgL : MemLp g ((5 : ℝ≥0∞) / 3) μ := by
    rw [← integrable_norm_rpow_iff hgm.aestronglyMeasurable five_thirds_ne_zero five_thirds_ne_top, toReal_five_thirds]
    exact hgint
  refine ⟨g, hgL, fun φ₀ hφ₀ => ?_⟩
  -- replace `φ₀` by a measurable version
  obtain ⟨φ, hφm, hφe⟩ := hφ₀.aestronglyMeasurable
  have hφ : MemLp φ ((5 : ℝ≥0∞) / 2) μ := (memLp_congr_ae hφe).1 hφ₀
  have e0 : hφ₀.toLp φ₀ = hφ.toLp φ := (MemLp.toLp_eq_toLp_iff _ _).2 hφe
  rw [e0, integral_congr_ae (g := fun x => g x * φ x) (hφe.mono fun x hx => by simp only [hx]), ← onFun_eq ℓ hφ]
  have hgφ : Integrable (fun x => g x * φ x) μ := hgL.integrable_mul hφ
  have hcov2 := aecover_truncSet (μ := μ) hv0 hvm hφm.measurable
  have hB := measurableSet_truncSet hvm hφm.measurable
  let φn : ℕ → α → ℝ := fun n => (truncSet v φ n).indicator φ
  have ht : ∀ n, MemLp (φn n) ((5 : ℝ≥0∞) / 2) μ ∧ onFun ℓ (φn n) = ∫ x, k x / v x * φn n x ∂μ := by
    intro n
    refine onFun_trunc ℓ hv0 hvm hv hk h (hφm.measurable.indicator (hB n)) n (c := n) (fun x => ?_) (by positivity) fun x hx => ?_
    · by_cases hx : x ∈ truncSet v φ n
      · simp only [φn, Set.indicator_of_mem hx]; exact hx.1
      · simp only [φn, Set.indicator_of_notMem hx, abs_zero]; positivity
    · exact Set.indicator_of_notMem (fun hx' => absurd hx'.2 (not_le.2 hx)) _
  have l1 : Tendsto (fun n => onFun ℓ (φn n)) atTop (𝓝 (onFun ℓ φ)) := by
    refine tendsto_onFun ℓ (fun n => (ht n).1) hφ ?_
    have hz : (0 : ℝ) = ∫ _x : α, (0 : ℝ) ∂μ := by simp
    rw [hz]
    refine tendsto_integral_of_dominated_convergence (fun x => |φ x| ^ ((5 : ℝ) / 2)) (fun n => ?_)
      (rpow_abs_five_halves_integrable hφ) (fun n => ?_) ?_
    · exact (rpow_abs_five_halves_integrable ((ht n).1.sub hφ)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      by_cases hx : x ∈ truncSet v φ n
      · simp only [φn, Set.indicator_of_mem hx, sub_self, abs_zero]; positivity
      · simp only [φn, Set.indicator_of_notMem hx, zero_sub, abs_neg, le_refl]
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_truncSet (g := φ) hv0 x] with n hn
      simp only [φn, Set.indicator_of_mem hn, sub_self, abs_zero]
      exact (Real.zero_rpow (by norm_num)).symm
  have l2 : Tendsto (fun n => ∫ x, g x * φn n x ∂μ) atTop (𝓝 (∫ x, g x * φ x ∂μ)) := by
    refine (hcov2.integral_tendsto_of_countably_generated hgφ).congr fun n => ?_
    rw [← integral_indicator (hB n)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [φn, Set.indicator_mul_right]
  exact tendsto_nhds_unique l1 (l2.congr fun n => ((ht n).2).symm)

/-- Weak sequential compactness of `L^{5/3}`. -/
theorem exists_weak_subseq_five_thirds [MeasurableSpace.CountablyGenerated α] [SigmaFinite μ]
    (f : ℕ → α → ℝ) (C : ℝ) (hf : ∀ n, MemLp (f n) ((5 : ℝ≥0∞) / 3) μ)
    (hC : ∀ n, eLpNorm (f n) ((5 : ℝ≥0∞) / 3) μ ≤ ENNReal.ofReal C) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ g : α → ℝ, MemLp g ((5 : ℝ≥0∞) / 3) μ ∧ ∀ φ : α → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) μ →
      Tendsto (fun n => ∫ x, inner ℝ (f (sub n) x) (φ x) ∂μ) atTop (𝓝 (∫ x, inner ℝ (g x) (φ x) ∂μ)) := by
  obtain ⟨sub, hsub, ℓ, hℓ⟩ := exists_subseq_pairing (μ := μ) (E := ℝ) (q := (5 : ℝ≥0∞) / 3) (r := (5 : ℝ≥0∞) / 2)
    five_halves_ne_top f C hf hC
  obtain ⟨g, hg, hgℓ⟩ := exists_density_five_thirds ℓ
  refine ⟨sub, hsub, g, hg, fun φ hφ => ?_⟩
  have h := hℓ φ hφ
  rw [hgℓ φ hφ] at h
  refine h.congr' ?_ |>.trans ?_
  · exact Eventually.of_forall fun n => rfl
  · refine le_of_eq (congrArg 𝓝 (integral_congr_ae (Eventually.of_forall fun x => ?_)))
    simp only [RCLike.inner_apply, conj_trivial]
    ring

end Riesz

end NavierStokesPrevalence.LerayHopf
