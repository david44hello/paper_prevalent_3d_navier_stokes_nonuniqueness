-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions
public import NavierStokesPrevalence.Analysis.Interpolation
public import NavierStokesPrevalence.Analysis.LerayHopf.Strip
public import NavierStokesPrevalence.Analysis.LerayHopf.Velocity
public import NavierStokesPrevalence.Analysis.LerayHopf.Tests
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Strong local convergence of the velocities -/

lemma integral_rpow_norm_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 ≤ r) : ∫ x, ‖f x‖ ^ r ∂μ = (∫⁻ x, ‖f x‖ₑ ^ r ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr, ofReal_norm_eq_enorm]

lemma integral_sq_norm_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ).toReal := by
  rw [ENNReal.toReal_ofNat, ← integral_rpow_norm_eq hf (by norm_num)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_two]

lemma prod_restrict_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (s : Set β) : μ.prod (ν.restrict s) ≤ μ.prod ν := by
  have h := Measure.prod_restrict (μ := μ) (ν := ν) Set.univ s
  rw [Measure.restrict_univ] at h
  rw [h]
  exact Measure.restrict_le_self

/-- The affine change of time from `(0, 1)` to `(a, b)`. -/
noncomputable def timeMap (a b s : ℝ) : ℝ := (b - a) * s + a

lemma timeMap_mem {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc (0 : ℝ) 1) : timeMap a b s ∈ Set.Icc a b := by
  have h : 0 < b - a := by linarith
  unfold timeMap
  constructor <;> nlinarith [hs.1, hs.2]

lemma timeMap_preimage {a b : ℝ} (hab : a < b) : timeMap a b ⁻¹' Set.Ioo a b = Set.Ioo 0 1 := by
  have h : 0 < b - a := by linarith
  ext s
  simp only [Set.mem_preimage, Set.mem_Ioo, timeMap]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

lemma measurePreserving_timeMap {a b : ℝ} (hab : a < b) :
    MeasurePreserving (timeMap a b) (volume.restrict (Set.Ioo 0 1)) (ENNReal.ofReal |(b - a)⁻¹| • volume.restrict (Set.Ioo a b)) := by
  have h : b - a ≠ 0 := by linarith
  have h1 : MeasurePreserving (fun s : ℝ => (b - a) * s) volume (ENNReal.ofReal |(b - a)⁻¹| • volume) :=
    ⟨measurable_const_mul _, Real.map_volume_mul_left h⟩
  have h2 : MeasurePreserving (fun s : ℝ => s + a) (ENNReal.ofReal |(b - a)⁻¹| • volume) (ENNReal.ofReal |(b - a)⁻¹| • volume) :=
    (measurePreserving_add_right volume a).smul_measure _
  have h3 := (h2.comp h1).restrict_preimage (measurableSet_Ioo (a := a) (b := b))
  rw [Measure.restrict_smul] at h3
  have e : ((fun s : ℝ => s + a) ∘ fun s : ℝ => (b - a) * s) = timeMap a b := rfl
  rw [e, timeMap_preimage hab] at h3
  exact h3

lemma measurePreserving_spaceTimeMap {a b : ℝ} (hab : a < b) :
    MeasurePreserving (fun z : ℝ × Space3 => (timeMap a b z.1, z.2)) (strip 0 1) (ENNReal.ofReal |(b - a)⁻¹| • strip a b) := by
  have h := (measurePreserving_timeMap hab).prod (MeasurePreserving.id (volume : Measure Space3))
  rw [Measure.prod_smul_left] at h
  exact h

lemma measurableEmbedding_timeMap {a b : ℝ} (hab : a < b) : MeasurableEmbedding (timeMap a b) := by
  have h : b - a ≠ 0 := by linarith
  exact (measurableEmbedding_addRight a).comp (measurableEmbedding_mulLeft₀ h)

/-- Change of time in an integral, without any measurability assumption. -/
lemma integral_timeMap {a b : ℝ} (hab : a < b) (Φ : ℝ → ℝ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, Φ (timeMap a b s) = (b - a)⁻¹ * ∫ t in Set.Ioo a b, Φ t := by
  have h : 0 < b - a := by linarith
  rw [(measurePreserving_timeMap hab).integral_comp (measurableEmbedding_timeMap hab) Φ, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), smul_eq_mul]

section Strong

variable {u : ℕ → ℝ → EnergySpace} {g : ℕ → ℝ → Space3 → Fin 3 → Space3} {p : ℕ → ℝ → Space3 → ℝ} {u₀ : ℝ → EnergySpace}

lemma integral_sq_le_norm (v : EnergySpace) (S : Set Space3) : ∫ x in S, ‖v.1 x‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hi : Integrable (fun x => ‖v.1 x‖ ^ 2) (volume : Measure Space3) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v.1)).1 (Lp.memLp v.1)
  have e : ‖v‖ ^ 2 = ∫ x, ‖v.1 x‖ ^ 2 := by
    change ‖v.1‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [real_inner_self_eq_norm_sq]
  rw [e]
  exact setIntegral_le_integral hi (Eventually.of_forall fun x => by positivity)

/-- The Dirichlet bound on the unit time interval. -/
lemma dirichlet_unit {a b : ℝ} (hab : a < b) {G : ℝ → Space3 → Fin 3 → Space3} {C : Fin 3 → ℝ≥0∞} (hC : ∀ i, C i ≠ ⊤)
    (hG : ∀ i, MemLp (fun tx : ℝ × Space3 => G tx.1 tx.2 i) 2 (strip a b) ∧
      ∫⁻ tx, ‖G tx.1 tx.2 i‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip a b) ≤ C i) (R : ℝ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R, gradNormSq (fun s => G (timeMap a b s)) s y
      ≤ ∑ i, (b - a)⁻¹ * (C i).toReal := by
  have h0 : 0 < b - a := by linarith
  have hmp := measurePreserving_spaceTimeMap hab
  have hm : ∀ i, MemLp (fun tx : ℝ × Space3 => G (timeMap a b tx.1) tx.2 i) 2 (strip 0 1) := fun i =>
    ((hG i).1.smul_measure (c := ENNReal.ofReal |(b - a)⁻¹|) ENNReal.ofReal_ne_top).comp_measurePreserving hmp
  have hi : ∀ i, Integrable (fun tx : ℝ × Space3 => ‖G (timeMap a b tx.1) tx.2 i‖ ^ 2) (strip 0 1) := fun i =>
    (memLp_two_iff_integrable_sq_norm (hm i).aestronglyMeasurable).1 (hm i)
  have hs : Integrable (fun tx : ℝ × Space3 => ∑ i, ‖G (timeMap a b tx.1) tx.2 i‖ ^ 2) (strip 0 1) := integrable_finsetSum _ fun i _ => hi i
  have hle : (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R)) ≤ strip 0 1 := prod_restrict_le _ _ _
  have e1 : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R, gradNormSq (fun s => G (timeMap a b s)) s y
      = ∫ tx, ∑ i, ‖G (timeMap a b tx.1) tx.2 i‖ ^ 2
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R))) :=
    (integral_prod _ (hs.mono_measure hle)).symm
  rw [e1]
  refine (integral_mono_measure hle (Eventually.of_forall fun x => by positivity) hs).trans ?_
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_sq_norm_eq (hm i).aestronglyMeasurable]
  have e2 : ∫⁻ x, ‖G (timeMap a b x.1) x.2 i‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip 0 1)
      = ENNReal.ofReal |(b - a)⁻¹| * ∫⁻ tx, ‖G tx.1 tx.2 i‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip a b) := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    refine hmp.lintegral_comp_emb ?_ (fun tx : ℝ × Space3 => ‖G tx.1 tx.2 i‖ₑ ^ (2 : ℝ≥0∞).toReal)
    exact (measurableEmbedding_timeMap hab).prodMap MeasurableEmbedding.id
  rw [e2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
  gcongr
  · exact hC i
  · exact (hG i).2

theorem strong_limit (h : ApproxSeq u g p)
    (hlim : ∀ t : ℝ, 0 < t → ∀ φ : L2Field, Tendsto (fun k => inner ℝ (u k t).1 φ) atTop (𝓝 (inner ℝ (u₀ t).1 φ)))
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hR : 0 < R) :
    Tendsto (fun k => ∫ t in Set.Ioo a b, ∫ x in Metric.ball (0 : Space3) R, ‖(u k t).1 x - (u₀ t).1 x‖ ^ 2) atTop (𝓝 0) := by
  have h0 : 0 < b - a := by linarith
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨M, hM⟩ := h.bdd b (ha.trans hab)
  choose C hC hCg using fun i => h.grad i b (ha.trans hab)
  obtain ⟨K0, hK0⟩ := h.equi a b ha hab
  have hev : ∀ᶠ k in atTop, (∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u k t) φ) (Set.Icc a b)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (g k t x i) (η x) = -(∫ x : Space3, inner ℝ ((u k t).1 x) (partialDerivVec i η x))) ∧
      (∀ t ∈ Set.Icc a b, ‖u k t‖ ≤ M) ∧
      (∀ i, MemLp (fun tx : ℝ × Space3 => g k tx.1 tx.2 i) 2 (strip a b) ∧
        ∫⁻ tx, ‖g k tx.1 tx.2 i‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(strip a b) ≤ C i) ∧ K0 ≤ k := by
    filter_upwards [h.cont a b ha hab, h.wgrad a b ha hab, hM a ha hab, eventually_all.2 fun i => hCg i a ha hab, eventually_ge_atTop K0]
      with k h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hns.eventually hev)
  let m : ℕ → ℕ := fun j => ns (j + J)
  have hm := fun j => hJ (j + J) (Nat.le_add_left _ _)
  have hmt : Tendsto m atTop atTop := hns.comp (tendsto_add_atTop_nat J)
  choose V hVm hVe using fun j => exists_joint_version a b (u (m j)) (hm j).1
  let z : ℕ → ℝ → Space3 → Space3 := fun j s => V j (timeMap a b s)
  let G : ℕ → ℝ → Space3 → Fin 3 → Space3 := fun j s => g (m j) (timeMap a b s)
  have hmp := measurePreserving_spaceTimeMap hab
  have hle : ∀ R, (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Space3) R)) ≤ strip 0 1 := fun R =>
    prod_restrict_le _ _ _
  have hz : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) 1, z j s =ᵐ[volume] ((u (m j) (timeMap a b s)).1 : Space3 → Space3) := fun j s hs =>
    hVe j _ (timeMap_mem hab hs)
  have hzη : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ η : Space3 → Space3, ∫ y : Space3, inner ℝ (z j s y) (η y)
      = ∫ y : Space3, inner ℝ ((u (m j) (timeMap a b s)).1 y) (η y) := by
    intro j s hs η
    refine integral_congr_ae ?_
    filter_upwards [hz j s hs] with y hy
    rw [hy]
  have heq : ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |s - t| < ρ →
        |(∫ y : Space3, inner ℝ (z j s y) (η y)) - (∫ y : Space3, inner ℝ (z j t y) (η y))| < ε := by
    intro η hη ε hε
    obtain ⟨ρ, hρ, hρe⟩ := hK0 η hη ε hε
    refine ⟨ρ / (b - a), by positivity, fun j s hs t ht hst => ?_⟩
    rw [hzη j s hs, hzη j t ht]
    refine hρe (m j) (hm j).2.2.2.2 _ (timeMap_mem hab hs) _ (timeMap_mem hab ht) ?_
    have e : timeMap a b s - timeMap a b t = (b - a) * (s - t) := by unfold timeMap; ring
    rw [e, abs_mul, abs_of_pos h0]
    rw [lt_div_iff₀ h0] at hst
    linarith
  have hsq : ∀ j R, ∀ s ∈ Set.Icc (0 : ℝ) 1, MemLp (z j s) 2 (volume.restrict (Metric.ball (0 : Space3) R)) ∧
      ∫ y in Metric.ball (0 : Space3) R, ‖z j s y‖ ^ 2 ≤ max (M ^ 2) (∑ i, (b - a)⁻¹ * (C i).toReal) := by
    intro j R s hs
    refine ⟨((memLp_congr_ae (hz j s hs)).2 (Lp.memLp _)).restrict _, le_trans ?_ (le_max_left _ _)⟩
    have e1 : ∫ y in Metric.ball (0 : Space3) R, ‖z j s y‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, ‖(u (m j) (timeMap a b s)).1 y‖ ^ 2 := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hz j s hs] with y hy
      rw [hy]
    rw [e1]
    refine (integral_sq_le_norm _ _).trans ?_
    have := (hm j).2.2.1 _ (timeMap_mem hab hs)
    gcongr
  obtain ⟨sub, hsub, z₀, gradZ, c1, -, -, -, c5, c6, -⟩ := local_aubin_lions_compactness_proved (fun _ => 0) (fun _ => 1) 0 1 z G
    (fun _ => ⟨le_rfl, zero_le_one, le_rfl⟩) tendsto_const_nhds tendsto_const_nhds
    (fun j R _ => ⟨by
      have h1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => V j tx.1 tx.2) (ENNReal.ofReal |(b - a)⁻¹| • strip a b) :=
        (hVm j).smul_measure _
      exact (h1.comp_measurePreserving hmp).mono_measure (hle R), fun i =>
      (((hm j).2.2.2.1 i).1.smul_measure (c := ENNReal.ofReal |(b - a)⁻¹|) ENNReal.ofReal_ne_top |>.comp_measurePreserving hmp).mono_measure
        (hle R)⟩)
    (fun j => by
      have h1 : ∀ᵐ t ∂(ENNReal.ofReal |(b - a)⁻¹| • volume.restrict (Set.Ioo a b)), ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
          ∫ x : Space3, inner ℝ (g (m j) t x i) (η x) = -(∫ x : Space3, inner ℝ ((u (m j) t).1 x) (partialDerivVec i η x)) :=
        Measure.ae_smul_measure (hm j).2.1 _
      filter_upwards [(measurePreserving_timeMap hab).quasiMeasurePreserving.ae h1, ae_restrict_mem measurableSet_Ioo] with s hs hs' i η hη
      rw [hzη j s (Set.Ioo_subset_Icc_self hs')]
      exact hs i η hη)
    (fun R _ => ⟨max (M ^ 2) (∑ i, (b - a)⁻¹ * (C i).toReal), fun j => ⟨hsq j R, (dirichlet_unit hab hC (hm j).2.2.2.1 _).trans (le_max_right _ _)⟩⟩)
    (fun η hη => ⟨fun j => by
      refine Metric.continuousOn_iff.2 fun s hs ε hε => ?_
      obtain ⟨ρ, hρ, hρe⟩ := heq η hη ε hε
      exact ⟨ρ, hρ, fun t ht hst => hρe j t ht s hs hst⟩, heq η hη⟩)
  refine ⟨fun n => sub n + J, ?_⟩
  have hz₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, z₀ s =ᵐ[volume] ((u₀ (timeMap a b s)).1 : Space3 → Space3) := by
    intro s hs
    have hs0 : 0 < timeMap a b s := ha.trans_le (timeMap_mem hab hs).1
    refine ae_eq_of_tests (locallyIntegrable_of_balls (c1 s hs)) ((Lp.memLp _).locallyIntegrable one_le_two) fun η hη => ?_
    have l1 := (c5 η hη).2 (fun _ => s) s (fun _ => hs) tendsto_const_nhds
    have l2 := (tendsto_test hlim hs0 hη).comp (hmt.comp hsub.tendsto_atTop)
    exact tendsto_nhds_unique l1 (l2.congr fun n => (hzη (sub n) s hs η).symm)
  have l3 := (c6 R hR).const_mul (b - a)
  rw [mul_zero] at l3
  refine l3.congr fun n => ?_
  have e1 : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y in Metric.ball (0 : Space3) R,
      ‖(if s ∈ Set.Icc (0 : ℝ) 1 then z (sub n) s y else 0) - (if s ∈ Set.Icc (0 : ℝ) 1 then z₀ s y else 0)‖ ^ 2
      = ∫ s in Set.Ioo (0 : ℝ) 1, (fun t => ∫ x in Metric.ball (0 : Space3) R, ‖(u (ns (sub n + J)) t).1 x - (u₀ t).1 x‖ ^ 2) (timeMap a b s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs' := Set.Ioo_subset_Icc_self hs
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hz (sub n) s hs', hz₀ s hs'] with y h1 h2
    simp only [ite_eq_left hs']
    rw [h1, h2]
  have e2 := integral_timeMap hab fun t => ∫ x in Metric.ball (0 : Space3) R, ‖(u (ns (sub n + J)) t).1 x - (u₀ t).1 x‖ ^ 2
  simp only at e1 e2 ⊢
  rw [e1, e2, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]

end Strong

end NavierStokesPrevalence.LerayHopf
