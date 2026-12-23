-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Interpolation
public import NavierStokesPrevalence.Analysis.LerayHopf.Strip
public import NavierStokesPrevalence.Analysis.LerayHopf.Limits
public import NavierStokesPrevalence.Analysis.LerayHopf.Velocity
public import NavierStokesPrevalence.Analysis.LerayHopf.Slices
public import NavierStokesPrevalence.Analysis.LerayHopf.Strong
public import NavierStokesPrevalence.Analysis.LerayHopf.WeakGrad
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Convergence on a bounded cylinder -/

/-- Lebesgue measure on `(a, b) × B_R`. -/
noncomputable def cyl (a b R : ℝ) : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Metric.ball (0 : Space3) R))

instance (a b R : ℝ) : IsFiniteMeasure (cyl a b R) := by
  have h1 : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have h2 : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) R)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  unfold cyl
  infer_instance

lemma cyl_eq (a b R : ℝ) : cyl a b R = (strip a b).restrict (Set.univ ×ˢ Metric.ball (0 : Space3) R) := by
  rw [cyl, strip, ← Measure.prod_restrict, Measure.restrict_univ]

lemma cyl_le (a b R : ℝ) : cyl a b R ≤ strip a b := by rw [cyl_eq]; exact Measure.restrict_le_self

/-- Weak convergence passes from the strip to the cylinder. -/
lemma weak_cyl {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ≥0∞} {a b R : ℝ} {f : ℕ → ℝ × Space3 → E} {f₀ : ℝ × Space3 → E}
    (hw : ∀ φ : ℝ × Space3 → E, MemLp φ r (strip a b) →
      Tendsto (fun k => ∫ x, inner ℝ (f k x) (φ x) ∂(strip a b)) atTop (𝓝 (∫ x, inner ℝ (f₀ x) (φ x) ∂(strip a b))))
    (φ : ℝ × Space3 → E) (hφ : MemLp φ r (cyl a b R)) :
    Tendsto (fun k => ∫ x, inner ℝ (f k x) (φ x) ∂(cyl a b R)) atTop (𝓝 (∫ x, inner ℝ (f₀ x) (φ x) ∂(cyl a b R))) := by
  have hS : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R) := MeasurableSet.univ.prod measurableSet_ball
  have h1 : MemLp (((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R).indicator φ) r (strip a b) := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, ← cyl_eq]; exact hφ
  have e : ∀ F : ℝ × Space3 → E, ∫ x, inner ℝ (F x) (((Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R).indicator φ x) ∂(strip a b)
      = ∫ x, inner ℝ (F x) (φ x) ∂(cyl a b R) := by
    intro F
    rw [cyl_eq, ← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : Space3) R
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, inner_zero_right]
  have h2 := hw _ h1
  rw [e] at h2
  exact h2.congr fun k => e _

lemma integral_rpow_le_of_lintegral {α E : Type*} [MeasurableSpace α] {μ ν : Measure α} [NormedAddCommGroup E] {f : α → E} {r : ℝ} (hr : 0 ≤ r)
    (hf : AEStronglyMeasurable f μ) (hν : ν ≤ μ) {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : ∫⁻ x, ‖f x‖ₑ ^ r ∂μ ≤ C) :
    ∫ x, ‖f x‖ ^ r ∂ν ≤ C.toReal := by
  rw [integral_rpow_norm_eq (hf.mono_measure hν) hr]
  exact ENNReal.toReal_mono hC ((lintegral_mono' hν le_rfl).trans h)

/-- Everything that is needed on the cylinder. -/
structure CylinderData (u : ℕ → ℝ → EnergySpace) (g : ℕ → ℝ → Space3 → Fin 3 → Space3) (p : ℕ → ℝ → Space3 → ℝ) (u₀ : ℝ → EnergySpace)
    (G₀ : Fin 3 → ℝ × Space3 → Space3) (P₀ : ℝ × Space3 → ℝ) (a b R : ℝ) (V : ℕ → ℝ → Space3 → Space3) (V₀ : ℝ → Space3 → Space3)
    (K KP : ℝ) : Prop where
  strong : StrongData (cyl a b R) (fun k z => V k z.1 z.2) (fun z => V₀ z.1 z.2) K
  ver : ∀ᶠ k in atTop, ∀ t ∈ Set.Icc a b, V k t =ᵐ[volume] ((u k t).1 : Space3 → Space3)
  ver₀ : ∀ t ∈ Set.Icc a b, V₀ t =ᵐ[volume] ((u₀ t).1 : Space3 → Space3)
  pres : ∀ᶠ k in atTop, MemLp (fun z : ℝ × Space3 => p k z.1 z.2) ((5 : ℝ≥0∞) / 3) (cyl a b R) ∧
    ∫ z, |p k z.1 z.2| ^ ((5 : ℝ) / 3) ∂(cyl a b R) ≤ KP
  pres₀ : MemLp P₀ ((5 : ℝ≥0∞) / 3) (cyl a b R)
  presw : ∀ φ : ℝ × Space3 → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) (cyl a b R) →
    Tendsto (fun k => ∫ z, p k z.1 z.2 * φ z ∂(cyl a b R)) atTop (𝓝 (∫ z, P₀ z * φ z ∂(cyl a b R)))
  grad : ∀ᶠ k in atTop, ∀ i, MemLp (fun z : ℝ × Space3 => g k z.1 z.2 i) 2 (cyl a b R)
  grad₀ : ∀ i, MemLp (G₀ i) 2 (cyl a b R)
  gradw : ∀ i, ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (cyl a b R) →
    Tendsto (fun k => ∫ z, inner ℝ (g k z.1 z.2 i) (φ z) ∂(cyl a b R)) atTop (𝓝 (∫ z, inner ℝ (G₀ i z) (φ z) ∂(cyl a b R)))

variable {u : ℕ → ℝ → EnergySpace} {g : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ} {u₀ : ℝ → EnergySpace}

theorem exists_cylinderData (h : ApproxSeq u g p)
    (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    {G₀ : Fin 3 → ℝ × Space3 → Space3} (hG₀ : ∀ i, ∀ T : ℝ, 0 < T → MemLp (G₀ i) 2 (strip 0 T))
    (hw : ∀ i, ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → Space3, MemLp φ 2 (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (g k x.1 x.2 i) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (G₀ i x) (φ x) ∂(strip δ T))))
    {P₀ : ℝ × Space3 → ℝ} (hP₀ : ∀ T : ℝ, 0 < T → MemLp P₀ ((5 : ℝ≥0∞) / 3) (strip 0 T))
    (hPw : ∀ δ T : ℝ, 0 < δ → δ < T → ∀ φ : ℝ × Space3 → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) (strip δ T) →
      Tendsto (fun k => ∫ x, inner ℝ (p k x.1 x.2) (φ x) ∂(strip δ T)) atTop (𝓝 (∫ x, inner ℝ (P₀ x) (φ x) ∂(strip δ T))))
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hR : 0 < R) :
    ∃ V V₀ K KP, CylinderData u g p u₀ G₀ P₀ a b R V V₀ K KP := by
  have hb : 0 < b := ha.trans hab
  have hle := cyl_le a b R
  obtain ⟨M, hM⟩ := h.bdd b hb
  obtain ⟨M', -, hM'⟩ := velocity_bdd h hlim b hb
  choose C hC hCg using fun i => h.grad i b hb
  obtain ⟨CP, hCP, hCPp⟩ := h.pres b hb
  obtain ⟨CG, hCG, hI⟩ := exists_strip_ten_thirds
  have hG₀' : ∀ i, MemLp (G₀ i) 2 (strip a b) := fun i => (hG₀ i b hb).mono_measure (strip_mono ha.le le_rfl)
  have hC₀ : ∀ i, ∫⁻ x, ‖G₀ i x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip a b) ≠ ⊤ := fun i =>
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) (hG₀' i).eLpNorm_lt_top).ne
  -- versions
  have hver : ∀ k, ∃ V : ℝ → Space3 → Space3, (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u k t) φ) (Set.Icc a b)) →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (strip a b) ∧ ∀ t ∈ Set.Icc a b, V t =ᵐ[volume] ((u k t).1 : Space3 → Space3) := by
    intro k
    by_cases hk : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u k t) φ) (Set.Icc a b)
    · obtain ⟨V, hV⟩ := exists_joint_version a b (u k) hk
      exact ⟨V, fun _ => hV⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose V hV using hver
  obtain ⟨V₀, hV₀m, hV₀e⟩ := exists_joint_version a b u₀ fun φ => (velocity_cont h hlim φ).mono fun t ht => ha.trans_le ht.1
  -- bounds
  set B2 : ℝ≥0∞ := ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (b - a) with hB2
  set B3 : ℝ≥0∞ := ENNReal.ofReal (CG * (M ^ 2) ^ ((2 : ℝ) / 3)) * ∑ i, C i with hB3
  have hB2t : B2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hB3t : B3 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun i _ => hC i)
  have hbd : ∀ᶠ k in atTop, AEStronglyMeasurable (fun tx : ℝ × Space3 => V k tx.1 tx.2) (strip a b) ∧
      (∀ t ∈ Set.Icc a b, V k t =ᵐ[volume] ((u k t).1 : Space3 → Space3)) ∧
      ∫⁻ tx, ‖V k tx.1 tx.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip a b) ≤ B2 ∧
      ∫⁻ tx, ‖V k tx.1 tx.2‖ₑ ^ ((10 : ℝ≥0∞) / 3).toReal ∂(strip a b) ≤ B3 := by
    filter_upwards [h.cont a b ha hab, h.wgrad a b ha hab, hM a ha hab, eventually_all.2 fun i => hCg i a ha hab] with k h1 h2 h3 h4
    obtain ⟨m1, m2⟩ := hV k h1
    have h3' : ∀ t ∈ Set.Ioo a b, ‖u k t‖ ≤ M := fun t ht => h3 t (Set.Ioo_subset_Icc_self ht)
    exact ⟨m1, m2, lintegral_strip_sq m1 m2 h3', hI a b M (u k) (g k) (V k) C m1 m2 h3' h4 h2⟩
  have hM'' : ∀ t ∈ Set.Ioo a b, ‖u₀ t‖ ≤ M' := fun t ht => hM' t ⟨ha.trans ht.1, ht.2.le⟩
  have b2 := lintegral_strip_sq hV₀m hV₀e hM''
  have b3 := hI a b M' u₀ (fun t x i => G₀ i (t, x)) V₀ (fun i => ∫⁻ x, ‖G₀ i x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip a b)) hV₀m hV₀e hM''
    (fun i => ⟨hG₀' i, le_rfl⟩) (weak_grad_limit h hlim hG₀ hw ha hab)
  have m2₀ : MemLp (fun z : ℝ × Space3 => V₀ z.1 z.2) 2 (cyl a b R) := by
    refine (memLp_of_lintegral (by simp) (by simp) hV₀m (ne_top_of_le_ne_top ?_ b2)).mono_measure hle
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have m3₀ : MemLp (fun z : ℝ × Space3 => V₀ z.1 z.2) ((10 : ℝ≥0∞) / 3) (cyl a b R) := by
    refine (memLp_of_lintegral ten_thirds_ne_zero ten_thirds_ne_top hV₀m (ne_top_of_le_ne_top ?_ b3)).mono_measure hle
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun i _ => hC₀ i)
  have hmem : ∀ᶠ k in atTop, MemLp (fun z : ℝ × Space3 => V k z.1 z.2) 2 (cyl a b R) ∧
      MemLp (fun z : ℝ × Space3 => V k z.1 z.2) ((10 : ℝ≥0∞) / 3) (cyl a b R) := by
    filter_upwards [hbd] with k hk
    exact ⟨(memLp_of_lintegral (by simp) (by simp) hk.1 (ne_top_of_le_ne_top hB2t hk.2.2.1)).mono_measure hle,
      (memLp_of_lintegral ten_thirds_ne_zero ten_thirds_ne_top hk.1 (ne_top_of_le_ne_top hB3t hk.2.2.2)).mono_measure hle⟩
  refine ⟨V, V₀, max B2.toReal B3.toReal, CP.toReal, ⟨hmem, ?_, ⟨m2₀, m3₀⟩, ?_⟩, hbd.mono fun k hk => hk.2.1, hV₀e, ?_,
    (hP₀ b hb).mono_measure (hle.trans (strip_mono ha.le le_rfl)), ?_, ?_, fun i => (hG₀' i).mono_measure hle, fun i φ hφ => ?_⟩
  · filter_upwards [hbd] with k hk
    constructor
    · refine le_trans (le_of_eq ?_) ((integral_rpow_le_of_lintegral ENNReal.toReal_nonneg hk.1 hle hB2t hk.2.2.1).trans (le_max_left _ _))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    · refine le_trans (le_of_eq ?_) ((integral_rpow_le_of_lintegral ENNReal.toReal_nonneg hk.1 hle hB3t hk.2.2.2).trans (le_max_right _ _))
      simp only [toReal_ten_thirds]
  · refine (strong_limit h hlim ha hab hR).congr' ?_
    filter_upwards [hmem, hbd] with k hk hk'
    have hi : Integrable (fun z : ℝ × Space3 => ‖V k z.1 z.2 - V₀ z.1 z.2‖ ^ 2) (cyl a b R) := integrable_sq (hk.1.sub m2₀)
    unfold cyl at hi ⊢
    rw [integral_prod _ hi]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht' := Set.Ioo_subset_Icc_self ht
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hk'.2.1 t ht', hV₀e t ht'] with x h1 h2
    simp only [h1, h2]
  · filter_upwards [hCPp a ha hab] with k hk
    refine ⟨hk.1.mono_measure hle, ?_⟩
    refine le_trans (le_of_eq ?_) (integral_rpow_le_of_lintegral ENNReal.toReal_nonneg hk.1.aestronglyMeasurable hle hCP hk.2)
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, Real.norm_eq_abs]
  · intro φ hφ
    have h1 := weak_cyl (hPw a b ha hab) φ hφ
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm (φ _)] using h1
  · filter_upwards [eventually_all.2 fun i => hCg i a ha hab] with k hk i using (hk i).1.mono_measure hle
  · exact weak_cyl (hw i a b ha hab) φ hφ

/-! ## Reduction of iterated integrals to the cylinder -/

lemma integral_reduce {a b R : ℝ} (ha : 0 < a) {F : ℝ → Space3 → ℝ} (F' : ℝ × Space3 → ℝ)
    (h0 : ∀ t x, (t, x) ∉ Set.Ioo a b ×ˢ Metric.ball (0 : Space3) R → F t x = 0)
    (hF : ∀ t ∈ Set.Ioo a b, ∀ᵐ x : Space3, F t x = F' (t, x)) (hi : Integrable F' (cyl a b R)) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, F t x = ∫ z, F' z ∂(cyl a b R) := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, F t x = ∫ t in Set.Ioo a b, ∫ x : Space3, F t x := by
    have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun t ht => ha.trans ht.1
    have hz : ∀ t ∈ Set.Ioi (0 : ℝ) \ Set.Ioo a b, (fun t => ∫ x : Space3, F t x) t = 0 := by
      intro t ht
      have h2 : ∀ x, F t x = 0 := fun x => h0 t x fun h => ht.2 h.1
      simp only [h2, integral_zero]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) measurableSet_Ioi hsub hz
  unfold cyl at hi ⊢
  rw [h1, integral_prod _ hi]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h2 : ∫ x in Metric.ball (0 : Space3) R, F t x = ∫ x, F t x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 t x fun h => hx h.2
  rw [← h2]
  exact integral_congr_ae (ae_restrict_of_ae (hF t ht))

end NavierStokesPrevalence.LerayHopf
