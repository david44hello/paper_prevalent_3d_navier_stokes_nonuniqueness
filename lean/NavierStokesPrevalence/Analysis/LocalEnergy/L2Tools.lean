-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Convergence in `L²`: sums, bounded factors, inner products, translations -/

section General

variable {α ι κ E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι}

/-- `f i → f₀` in `L²(μ)` along `l`, where all functions are square integrable. -/
structure TendstoL2 (μ : Measure α) (l : Filter ι) (f : ι → α → E) (f₀ : α → E) : Prop where
  mem : ∀ i, MemLp (f i) 2 μ
  mem₀ : MemLp f₀ 2 μ
  lim : Tendsto (fun i => eLpNorm (fun x => f i x - f₀ x) 2 μ) l (𝓝 0)

theorem TendstoL2.const {f : α → E} (hf : MemLp f 2 μ) : TendstoL2 μ l (fun _ => f) f :=
  ⟨fun _ => hf, hf, by simpa using tendsto_const_nhds⟩

theorem TendstoL2.comp {f : ι → α → E} {f₀ : α → E} (h : TendstoL2 μ l f f₀) {l' : Filter κ} {m : κ → ι}
    (hm : Tendsto m l' l) : TendstoL2 μ l' (fun j => f (m j)) f₀ :=
  ⟨fun _ => h.mem _, h.mem₀, h.lim.comp hm⟩

theorem TendstoL2.add {f g : ι → α → E} {f₀ g₀ : α → E} (hf : TendstoL2 μ l f f₀) (hg : TendstoL2 μ l g g₀) :
    TendstoL2 μ l (fun i x => f i x + g i x) (fun x => f₀ x + g₀ x) := by
  refine ⟨fun i => (hf.mem i).add (hg.mem i), hf.mem₀.add hg.mem₀, ?_⟩
  have h := hf.lim.add hg.lim
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun i => ?_
  have e : (fun x => f i x + g i x - (f₀ x + g₀ x)) =
      (fun x => f i x - f₀ x) + (fun x => g i x - g₀ x) := by
    ext x; simp only [Pi.add_apply]; abel
  change eLpNorm (fun x => f i x + g i x - (f₀ x + g₀ x)) 2 μ ≤ _
  rw [e]
  exact eLpNorm_add_le (by norm_num)

theorem TendstoL2.congr {f f' : ι → α → E} {f₀ f₀' : α → E} (h : TendstoL2 μ l f f₀)
    (hf : ∀ i, f i =ᵐ[μ] f' i) (h₀ : f₀ =ᵐ[μ] f₀') : TendstoL2 μ l f' f₀' := by
  refine ⟨fun i => (memLp_congr_ae (hf i)).1 (h.mem i), (memLp_congr_ae h₀).1 h.mem₀, ?_⟩
  refine h.lim.congr fun i => eLpNorm_congr_ae ?_
  filter_upwards [hf i, h₀] with x h1 h2
  rw [h1, h2]

theorem eLpNorm_two_eq {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp

/-- Dominated convergence in `L²` for factors that tend to `0`. -/
theorem tendsto_eLpNorm_smul_zero [NormedSpace ℝ E] [l.IsCountablyGenerated] {c : ι → α → ℝ} {C : ℝ}
    {f : α → E} (hf : MemLp f 2 μ) (hc : ∀ i, AEStronglyMeasurable (c i) μ) (hb : ∀ i x, |c i x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, f x ≠ 0 → Tendsto (fun i => c i x) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => c i x • f x) 2 μ) l (𝓝 0) := by
  have hint : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have h : eLpNorm f 2 μ < ⊤ := hf
    rw [eLpNorm_two_eq hf.aestronglyMeasurable] at h
    intro htop
    rw [htop] at h
    simp at h
  have key : Tendsto (fun i => ∫⁻ x, ‖c i x • f x‖ₑ ^ 2 ∂μ) l (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_of_seq_tendsto fun m hm => ?_
    refine tendsto_lintegral_of_dominated_convergence'
      (fun x => ENNReal.ofReal C ^ 2 * ‖f x‖ₑ ^ 2) (fun i => ?_) (fun i => ?_) ?_ ?_
    · exact ((hc (m i)).smul hf.aestronglyMeasurable).enorm.pow_const 2
    · filter_upwards with x
      rw [enorm_smul, mul_pow]
      gcongr
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hb (m i) x)
    · rw [lintegral_const_mul'' _ (hf.aestronglyMeasurable.enorm.pow_const 2)]
      exact ENNReal.mul_ne_top (by simp) hint
    · filter_upwards [hlim] with x hx
      by_cases h0 : f x = 0
      · simp [h0]
      · have h1 : Tendsto (fun i => c (m i) x • f x) atTop (𝓝 0) := by
          simpa using ((hx h0).comp hm).smul_const (f x)
        have h2 := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h1.enorm
        simpa [Function.comp_def] using h2
  rw [lintegral_zero] at key
  have h3 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  exact (h3.comp key).congr fun i => (eLpNorm_two_eq ((hc i).smul hf.aestronglyMeasurable)).symm

theorem memLp_bdd_smul [NormedSpace ℝ E] {c : α → ℝ} {C : ℝ} {f : α → E} (hf : MemLp f 2 μ)
    (hc : AEStronglyMeasurable c μ) (hb : ∀ x, |c x| ≤ C) : MemLp (fun x => c x • f x) 2 μ := by
  refine hf.of_le_mul (c := C) (hc.smul hf.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- Bounded factors that converge almost everywhere may be multiplied into an `L²` limit. -/
theorem TendstoL2.bdd_smul [NormedSpace ℝ E] [l.IsCountablyGenerated] {f : ι → α → E} {f₀ : α → E}
    (hf : TendstoL2 μ l f f₀) {c : ι → α → ℝ} {c₀ : α → ℝ} {C : ℝ}
    (hc : ∀ i, AEStronglyMeasurable (c i) μ) (hc₀ : AEStronglyMeasurable c₀ μ)
    (hb : ∀ i x, |c i x| ≤ C) (hb₀ : ∀ x, |c₀ x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, f₀ x ≠ 0 → Tendsto (fun i => c i x) l (𝓝 (c₀ x))) :
    TendstoL2 μ l (fun i x => c i x • f i x) (fun x => c₀ x • f₀ x) := by
  refine ⟨fun i => memLp_bdd_smul (hf.mem i) (hc i) (hb i), memLp_bdd_smul hf.mem₀ hc₀ hb₀, ?_⟩
  have h2 : Tendsto (fun i => eLpNorm (fun x => (c i x - c₀ x) • f₀ x) 2 μ) l (𝓝 0) := by
    refine tendsto_eLpNorm_smul_zero (C := 2 * C) hf.mem₀ (fun i => (hc i).sub hc₀) (fun i x => ?_) ?_
    · have h3 := abs_sub (c i x) (c₀ x)
      linarith [hb i x, hb₀ x]
    · filter_upwards [hlim] with x hx h0
      simpa using (hx h0).sub_const (c₀ x)
  have h1 : Tendsto (fun i => ENNReal.ofReal C * eLpNorm (fun x => f i x - f₀ x) 2 μ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hf.lim (Or.inr ENNReal.ofReal_ne_top)
  have h := h1.add h2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun i => ?_
  have e : (fun x => c i x • f i x - c₀ x • f₀ x) =
      (fun x => c i x • (f i x - f₀ x)) + (fun x => (c i x - c₀ x) • f₀ x) := by
    ext x; simp only [Pi.add_apply, smul_sub, sub_smul]; abel
  change eLpNorm (fun x => c i x • f i x - c₀ x • f₀ x) 2 μ ≤ _
  rw [e]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  gcongr
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hc i).smul ((hf.mem i).sub hf.mem₀).aestronglyMeasurable) (Eventually.of_forall fun x => ?_) 2
  change ‖c i x • (f i x - f₀ x)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb i x) (norm_nonneg _)

/-- A fixed bounded factor. -/
theorem TendstoL2.const_bdd_smul [NormedSpace ℝ E] [l.IsCountablyGenerated] {f : ι → α → E} {f₀ : α → E}
    (hf : TendstoL2 μ l f f₀) {c : α → ℝ} {C : ℝ} (hc : AEStronglyMeasurable c μ) (hb : ∀ x, |c x| ≤ C) :
    TendstoL2 μ l (fun i x => c x • f i x) (fun x => c x • f₀ x) :=
  hf.bdd_smul (fun _ => hc) hc (fun _ => hb) hb (Eventually.of_forall fun _ _ => tendsto_const_nhds)

section Inner

variable [InnerProductSpace ℝ E]

theorem integral_inner_eq_toLp {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, inner ℝ (f x) (g x) ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem integrable_inner_L2 {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

omit [InnerProductSpace ℝ E] in
theorem TendstoL2.toLp {f : ι → α → E} {f₀ : α → E} (h : TendstoL2 μ l f f₀) :
    Tendsto (fun i => (h.mem i).toLp (f i)) l (𝓝 (h.mem₀.toLp f₀)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h.mem _ h.mem₀).2 h.lim

theorem TendstoL2.inner {f g : ι → α → E} {f₀ g₀ : α → E} (hf : TendstoL2 μ l f f₀) (hg : TendstoL2 μ l g g₀) :
    Tendsto (fun i => ∫ x, inner ℝ (f i x) (g i x) ∂μ) l (𝓝 (∫ x, inner ℝ (f₀ x) (g₀ x) ∂μ)) := by
  simp_rw [fun i => integral_inner_eq_toLp (hf.mem i) (hg.mem i)]
  rw [integral_inner_eq_toLp hf.mem₀ hg.mem₀]
  exact hf.toLp.inner hg.toLp

theorem norm_toLp_sq {f : α → E} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, ← integral_inner_eq_toLp hf hf]
  simp_rw [real_inner_self_eq_norm_sq]

theorem integral_norm_inner_le {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖(inner ℝ (f x) (g x) : ℝ)‖ ∂μ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have h1 : ∫ x, ‖(inner ℝ (f x) (g x) : ℝ)‖ ∂μ ≤ ∫ x, inner ℝ (‖f x‖) (‖g x‖) ∂μ := by
    refine integral_mono (integrable_inner_L2 hf hg).norm (integrable_inner_L2 hf.norm hg.norm) fun x => ?_
    have h := norm_inner_le_norm (𝕜 := ℝ) (f x) (g x)
    simpa [mul_comm] using h
  refine h1.trans ?_
  rw [integral_inner_eq_toLp hf.norm hg.norm]
  refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp]
  exact congrArg₂ (· * ·) (congrArg ENNReal.toReal (eLpNorm_norm _ hf.aestronglyMeasurable))
    (congrArg ENNReal.toReal (eLpNorm_norm _ hg.aestronglyMeasurable))

end Inner

end General

section Shift

variable {X ι E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X] [NormedAddCommGroup E]
  {μ : Measure X} [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] {l : Filter ι}

/-- Composition with measure preserving maps that tend to the identity. -/
theorem tendstoL2_comp_of_tendsto_id {F : X → E} (hF : MemLp F 2 μ) {m : ι → C(X, X)}
    (hm : Tendsto m l (𝓝 (ContinuousMap.id X))) (hmp : ∀ i, MeasurePreserving (m i) μ μ) :
    TendstoL2 μ l (fun i x => F (m i x)) F := by
  have hmem : ∀ i, MemLp (fun x => F (m i x)) 2 μ := fun i => hF.comp_measurePreserving (hmp i)
  refine ⟨hmem, hF, ?_⟩
  have h := Filter.Tendsto.compMeasurePreservingLp (p := 2) (f := fun _ => hF.toLp F) (l := l)
    tendsto_const_nhds hm hmp (MeasurePreserving.id μ) (by simp)
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun i x => F (m i x)) hmem F hF).1 ?_
  refine (h.congr fun i => ?_).trans_eq ?_
  · exact Lp.toLp_compMeasurePreserving hF (hmp i)
  · exact congrArg 𝓝 (Lp.toLp_compMeasurePreserving hF (MeasurePreserving.id μ))

end Shift

/-- The time translation `(t, x) ↦ (t + h, x)`. -/
def timeShift : C(ℝ, C(ℝ × Space3, ℝ × Space3)) :=
  ContinuousMap.curry ⟨fun q : ℝ × (ℝ × Space3) => (q.2.1 + q.1, q.2.2), by fun_prop⟩

theorem timeShift_apply (h : ℝ) (p : ℝ × Space3) : timeShift h p = (p.1 + h, p.2) := rfl

theorem measurePreserving_timeShift (h : ℝ) :
    MeasurePreserving (timeShift h) (volume : Measure (ℝ × Space3)) volume :=
  (measurePreserving_add_right (volume : Measure ℝ) h).prod (MeasurePreserving.id (volume : Measure Space3))

theorem tendstoL2_timeShift {E : Type*} [NormedAddCommGroup E] {F : ℝ × Space3 → E} (hF : MemLp F 2 volume) :
    TendstoL2 volume (𝓝 (0 : ℝ)) (fun h p => F (p.1 + h, p.2)) F := by
  have h0 : Tendsto (fun h : ℝ => timeShift h) (𝓝 0) (𝓝 (ContinuousMap.id (ℝ × Space3))) := by
    have h1 : timeShift 0 = ContinuousMap.id (ℝ × Space3) := by
      ext p <;> simp [timeShift_apply]
    rw [← h1]
    exact timeShift.continuous.tendsto 0
  exact tendstoL2_comp_of_tendsto_id hF h0 measurePreserving_timeShift

/-- The space translation `x ↦ x - z`. -/
def spaceShift : C(Space3, C(Space3, Space3)) :=
  ContinuousMap.curry ⟨fun q : Space3 × Space3 => q.2 - q.1, by fun_prop⟩

theorem spaceShift_apply (z x : Space3) : spaceShift z x = x - z := rfl

theorem tendstoL2_spaceShift {E : Type*} [NormedAddCommGroup E] {F : Space3 → E} (hF : MemLp F 2 volume) :
    TendstoL2 volume (𝓝 (0 : Space3)) (fun z x => F (x - z)) F := by
  have h0 : Tendsto (fun z : Space3 => spaceShift z) (𝓝 0) (𝓝 (ContinuousMap.id Space3)) := by
    have h1 : spaceShift 0 = ContinuousMap.id Space3 := by
      ext x; simp [spaceShift_apply]
    rw [← h1]
    exact spaceShift.continuous.tendsto 0
  exact tendstoL2_comp_of_tendsto_id hF h0 fun z => measurePreserving_sub_right volume z

end NavierStokesPrevalence.LocalEnergy
