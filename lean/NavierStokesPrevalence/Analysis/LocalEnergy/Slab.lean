-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.LocalEnergy.Approx
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Space-time slabs, tests from `H¹`, and averages of time shifts -/

/-- Lebesgue measure on `(a, b) × ℝ³`. -/
noncomputable abbrev slab (a b : ℝ) : Measure (ℝ × Space3) :=
  (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)

theorem slab_eq_restrict (a b : ℝ) : slab a b = volume.restrict (Set.Ioo a b ×ˢ (Set.univ : Set Space3)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem measurableSet_slab (a b : ℝ) : MeasurableSet (Set.Ioo a b ×ˢ (Set.univ : Set Space3)) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem slab_mono {a b a' b' : ℝ} (h1 : a ≤ a') (h2 : b' ≤ b) : slab a' b' ≤ slab a b := by
  rw [slab_eq_restrict, slab_eq_restrict]
  exact Measure.restrict_mono (Set.prod_mono (Set.Ioo_subset_Ioo h1 h2) le_rfl) le_rfl

section Snd

variable {E ι : Type*} [NormedAddCommGroup E] {l : Filter ι}

theorem eLpNorm_comp_snd {ν : Measure ℝ} [SFinite ν] {f : Space3 → E} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun p : ℝ × Space3 => f p.2) 2 (ν.prod volume) = (ν Set.univ) ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  have h : ∫⁻ p : ℝ × Space3, ‖f p.2‖ₑ ^ 2 ∂(ν.prod volume) = ν Set.univ * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [lintegral_prod _ (hf.comp_snd.enorm.pow_const 2)]
    change ∫⁻ _ : ℝ, (∫⁻ y, ‖f y‖ₑ ^ 2) ∂ν = _
    rw [lintegral_const, mul_comm]
  rw [eLpNorm_two_eq hf, eLpNorm_two_eq hf.comp_snd, h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

theorem memLp_comp_snd {ν : Measure ℝ} [IsFiniteMeasure ν] {f : Space3 → E} (hf : MemLp f 2 volume) :
    MemLp (fun p : ℝ × Space3 => f p.2) 2 (ν.prod volume) := by
  rw [memLp_iff, eLpNorm_comp_snd hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)) hf

theorem TendstoL2.comp_snd {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ι → Space3 → E} {f₀ : Space3 → E}
    (h : TendstoL2 volume l f f₀) :
    TendstoL2 (ν.prod volume) l (fun i (p : ℝ × Space3) => f i p.2) (fun p => f₀ p.2) := by
  refine ⟨fun i => memLp_comp_snd (h.mem i), memLp_comp_snd h.mem₀, ?_⟩
  have h1 : ∀ i, eLpNorm (fun p : ℝ × Space3 => f i p.2 - f₀ p.2) 2 (ν.prod volume) =
      (ν Set.univ) ^ (1 / 2 : ℝ) * eLpNorm (fun x => f i x - f₀ x) 2 volume := fun i =>
    eLpNorm_comp_snd (f := fun x => f i x - f₀ x) ((h.mem i).sub h.mem₀).aestronglyMeasurable
  simp_rw [h1]
  have h2 := ENNReal.Tendsto.const_mul (a := (ν Set.univ) ^ (1 / 2 : ℝ)) h.lim
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
  simpa using h2

end Snd

/-- Pairing of a space-time field with a field that does not depend on time. -/
theorem slab_pair {s1 s2 : ℝ} {N : ℝ × Space3 → Space3} (hN : MemLp N 2 (slab s1 s2)) {z : Space3 → Space3}
    (hz : MemLp z 2 volume) : ∫ q in Set.Ioo s1 s2, ∫ x, inner ℝ (N (q, x)) (z x) =
      ∫ p, inner ℝ (N p) (z p.2) ∂(slab s1 s2) :=
  (integral_prod _ (integrable_inner_L2 hN (memLp_comp_snd hz))).symm

theorem slab_pair_integrable {s1 s2 : ℝ} {N : ℝ × Space3 → Space3} (hN : MemLp N 2 (slab s1 s2))
    {z : Space3 → Space3} (hz : MemLp z 2 volume) :
    IntegrableOn (fun q => ∫ x, inner ℝ (N (q, x)) (z x)) (Set.Ioo s1 s2) volume :=
  (integrable_inner_L2 hN (memLp_comp_snd hz)).integral_prod_left

/-- An identity known for smooth compactly supported tests holds for `ψ w`, where `ψ` is a test and `w` has a weak
gradient in `L²`. -/
theorem extend_test {s1 s2 : ℝ} {N : Fin 3 → ℝ × Space3 → Space3} (hN : ∀ k, MemLp (N k) 2 (slab s1 s2))
    {d : Space3 → Space3} (hd : MemLp d 2 volume)
    (hid : ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x, inner ℝ (d x) (η x) =
      -∑ k, ∫ q in Set.Ioo s1 s2, ∫ x, inner ℝ (N k (q, x)) (partialDerivVec k η x))
    {w : Space3 → Space3} {g : Space3 → Fin 3 → Space3} (hw : MemLp w 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hwg : WeakGrad w g) {ψ : Space3 → ℝ}
    (hψ : IsSmoothCompactScalar ψ) : ∫ x, inner ℝ (d x) (ψ x • w x) =
      -∑ k, ∫ q in Set.Ioo s1 s2, ∫ x, inner ℝ (N k (q, x)) (partialDerivScalar k ψ x • w x + ψ x • g x k) := by
  obtain ⟨W, hW, hWw, hWg⟩ := exists_smooth_approx hw hg hwg
  have bd : ∀ {φ : Space3 → ℝ}, IsSmoothCompactScalar φ → ∃ C, ∀ x, |φ x| ≤ C := fun {φ} hφ => by
    simpa using hφ.2.exists_bound_of_continuous hφ.1.continuous
  have T1 : TendstoL2 volume atTop (fun n x => ψ x • W n x) (fun x => ψ x • w x) := by
    obtain ⟨C, hC⟩ := bd hψ
    exact hWw.const_bdd_smul hψ.1.continuous.aestronglyMeasurable hC
  have T2 : ∀ k, TendstoL2 volume atTop
      (fun n x => partialDerivScalar k ψ x • W n x + ψ x • partialDerivVec k (W n) x)
      (fun x => partialDerivScalar k ψ x • w x + ψ x • g x k) := by
    intro k
    have h1 := isSmoothCompactScalar_partialDerivScalar hψ k
    obtain ⟨C, hC⟩ := bd hψ
    obtain ⟨C', hC'⟩ := bd h1
    exact (hWw.const_bdd_smul h1.1.continuous.aestronglyMeasurable hC').add
      ((hWg k).const_bdd_smul hψ.1.continuous.aestronglyMeasurable hC)
  have L1 := (TendstoL2.const (l := atTop (α := ℕ)) hd).inner T1
  have L2 : ∀ k, _ := fun k => (TendstoL2.const (l := atTop (α := ℕ)) (hN k)).inner (T2 k).comp_snd
  have L3 := (tendsto_finsetSum Finset.univ fun k _ => L2 k).neg
  have e : ∀ k, ∫ q in Set.Ioo s1 s2, ∫ x, inner ℝ (N k (q, x)) (partialDerivScalar k ψ x • w x + ψ x • g x k) =
      ∫ p, inner ℝ (N k p) (partialDerivScalar k ψ p.2 • w p.2 + ψ p.2 • g p.2 k) ∂(slab s1 s2) := fun k =>
    slab_pair (hN k) (T2 k).mem₀
  simp_rw [e]
  refine tendsto_nhds_unique (L1.congr fun n => ?_) L3
  have hη : IsSmoothCompactVec (fun x => ψ x • W n x) := ⟨hψ.1.smul (hW n), hψ.2.smul_right⟩
  rw [hid _ hη]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hder : ∀ x, partialDerivVec k (fun x => ψ x • W n x) x =
      partialDerivScalar k ψ x • W n x + ψ x • partialDerivVec k (W n) x := by
    intro x
    have h1 := (hψ.1.differentiable (by simp) x).hasFDerivAt.smul ((hW n).differentiable (by simp) x).hasFDerivAt
    have h2 : fderiv ℝ (fun x => ψ x • W n x) x = _ := h1.fderiv
    rw [partialDerivVec, h2]
    simp [partialDerivScalar, partialDerivVec, add_comm]
  simp_rw [hder]
  exact slab_pair (hN k) ((T2 k).mem n)

/-! ## Averages of time shifts -/

theorem quasiMeasurePreserving_shift (ν : Measure ℝ) [SFinite ν] :
    QuasiMeasurePreserving (fun q : ℝ × (ℝ × Space3) => (q.2.1 + q.1, q.2.2)) (ν.prod volume) volume := by
  have hm : Measurable (fun q : ℝ × (ℝ × Space3) => (q.2.1 + q.1, q.2.2)) := by fun_prop
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply hm hS, Measure.prod_apply (hS.preimage hm)]
  have h1 : ∀ σ : ℝ, volume (Prod.mk σ ⁻¹' ((fun q : ℝ × (ℝ × Space3) => (q.2.1 + q.1, q.2.2)) ⁻¹' S)) = 0 := by
    intro σ
    have h2 := (measurePreserving_timeShift σ).measure_preimage hS.nullMeasurableSet
    rw [h0] at h2
    exact h2
  simp [h1]

theorem memLp_timeShift {F : ℝ × Space3 → Space3} (hF : MemLp F 2 volume) (σ : ℝ) :
    MemLp (fun p : ℝ × Space3 => F (p.1 + σ, p.2)) 2 volume :=
  hF.comp_measurePreserving (measurePreserving_timeShift σ)

theorem shift_pair_integrable {F Y : ℝ × Space3 → Space3} (hF : MemLp F 2 volume) (hY : MemLp Y 2 volume)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable (fun q : ℝ × (ℝ × Space3) =>
      (inner ℝ (F (q.2.1 + q.1, q.2.2)) (Y q.2) : ℝ)) (ν.prod volume) := by
  have hm : AEStronglyMeasurable (fun q : ℝ × (ℝ × Space3) =>
      (inner ℝ (F (q.2.1 + q.1, q.2.2)) (Y q.2) : ℝ)) (ν.prod volume) :=
    (hF.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_shift ν)).inner
      hY.aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun σ => integrable_inner_L2 (memLp_timeShift hF σ) hY, ?_⟩
  refine (integrable_const (‖hF.toLp F‖ * ‖hY.toLp Y‖)).mono' hm.norm.integral_prod_right'
    (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_norm_inner_le (memLp_timeShift hF σ) hY).trans (le_of_eq ?_)
  congr 1
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (measurePreserving_timeShift σ))

/-- `h⁻¹ ∫₀ʰ ⟨F(· + σ), Y_h⟩ dσ → ⟨F, Y₀⟩`. -/
theorem average_shift_tendsto {F Y₀ : ℝ × Space3 → Space3} {Y : ℝ → ℝ × Space3 → Space3} (hF : MemLp F 2 volume)
    (hY : TendstoL2 volume (𝓝[>] (0 : ℝ)) Y Y₀) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ σ in Set.Ioo 0 h, ∫ p : ℝ × Space3, inner ℝ (F (p.1 + σ, p.2)) (Y h p))
      (𝓝[>] 0) (𝓝 (∫ p, inner ℝ (F p) (Y₀ p))) := by
  set L : ℝ := ∫ p, inner ℝ (F p) (Y₀ p) with hL
  have hJ : Tendsto (fun q : ℝ × ℝ => ∫ p : ℝ × Space3, (inner ℝ (F (p.1 + q.1, p.2)) (Y q.2 p) : ℝ))
      (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 L) :=
    ((tendstoL2_timeShift hF).comp tendsto_fst).inner (hY.comp tendsto_snd)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 hJ) (ε / 2) (half_pos hε)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpa
  filter_upwards [hpb, Ioo_mem_nhdsGT hδ] with h hh hhδ
  have hh0 : 0 < h := hhδ.1
  have hint : IntegrableOn (fun σ => ∫ p : ℝ × Space3, (inner ℝ (F (p.1 + σ, p.2)) (Y h p) : ℝ)) (Set.Ioo 0 h) :=
    (shift_pair_integrable hF (hY.mem h) (volume.restrict (Set.Ioo 0 h))).integral_prod_left
  have hvol : volume.real (Set.Ioo 0 h) = h := by simp [Measure.real, hh0.le]
  have e1 : h⁻¹ * (∫ σ in Set.Ioo 0 h, ∫ p : ℝ × Space3, (inner ℝ (F (p.1 + σ, p.2)) (Y h p) : ℝ)) - L =
      h⁻¹ * ∫ σ in Set.Ioo 0 h, ((∫ p : ℝ × Space3, (inner ℝ (F (p.1 + σ, p.2)) (Y h p) : ℝ)) - L) := by
    rw [integral_sub hint (integrableOn_const (by simp)), setIntegral_const, hvol, smul_eq_mul]
    field_simp
  have e2 : ‖∫ σ in Set.Ioo 0 h, ((∫ p : ℝ × Space3, (inner ℝ (F (p.1 + σ, p.2)) (Y h p) : ℝ)) - L)‖ ≤
      ε / 2 * volume.real (Set.Ioo 0 h) := by
    refine norm_setIntegral_le_of_norm_le_const (by simp) fun σ hσ => ?_
    have h2 := hab (hball (y := σ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hσ.1]; exact hσ.2.trans hhδ.2)) hh
    rw [Real.dist_eq] at h2
    exact h2.le
  rw [Real.dist_eq, e1, abs_mul, abs_of_pos (inv_pos.2 hh0)]
  rw [hvol, Real.norm_eq_abs] at e2
  calc h⁻¹ * |∫ σ in Set.Ioo 0 h, ((∫ p : ℝ × Space3, (inner ℝ (F (p.1 + σ, p.2)) (Y h p) : ℝ)) - L)|
      ≤ h⁻¹ * (ε / 2 * h) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- The averaged increment of a continuous function tends to the total increment. -/
theorem average_increment_tendsto {Φ : ℝ → ℝ} {a s : ℝ} (has : a < s) (hΦ : ContinuousOn Φ (Set.Icc a s)) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t in Set.Ioo a (s - h), (Φ (t + h) - Φ t)) (𝓝[>] 0) (𝓝 (Φ s - Φ a)) := by
  let Ψ : ℝ → ℝ := Set.IccExtend has.le ((Set.Icc a s).domRestrict Φ)
  have hΨc : Continuous Ψ := (continuousOn_iff_continuous_domRestrict.1 hΦ).Icc_extend'
  have hΨ : ∀ t ∈ Set.Icc a s, Ψ t = Φ t := fun t ht =>
    (Set.IccExtend_of_mem has.le ((Set.Icc a s).domRestrict Φ) ht).trans rfl
  let P : ℝ → ℝ := fun x => ∫ t in a..x, Ψ t
  have hP : ∀ x, HasDerivAt P (Ψ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hΨc.intervalIntegrable _ _)
      (hΨc.stronglyMeasurableAtFilter _ _) hΨc.continuousAt
  have hPa : P a = 0 := intervalIntegral.integral_same
  have d1 := (hP a).tendsto_slope_zero_right
  have d2 : Tendsto (fun h : ℝ => h⁻¹ • (P s - P (s - h))) (𝓝[>] 0) (𝓝 (Ψ s)) := by
    have h1 : HasDerivAt (fun h => P (s - h)) (-Ψ s) 0 := by
      have h2 : HasDerivAt (fun h : ℝ => s - h) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub s
      have h3 : HasDerivAt P (Ψ s) (s - 0) := by simpa using hP s
      have h4 := h3.comp (0 : ℝ) h2
      rw [mul_neg_one] at h4
      exact h4
    have h2 := h1.tendsto_slope_zero_right.neg
    refine (h2.congr fun h => ?_).trans_eq (by simp)
    simp only [zero_add, sub_zero, smul_eq_mul]
    ring
  rw [← hΨ s ⟨has.le, le_rfl⟩, ← hΨ a ⟨le_rfl, has.le⟩]
  refine (d2.sub d1).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 has)] with h hh
  have hh1 : a ≤ s - h := by linarith [hh.2]
  have e0 : ∫ t in Set.Ioo a (s - h), (Φ (t + h) - Φ t) = ∫ t in a..(s - h), (Ψ (t + h) - Ψ t) := by
    rw [intervalIntegral.integral_of_le hh1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [hΨ t ⟨ht.1.le, by linarith [ht.2, hh.1]⟩, hΨ (t + h) ⟨by linarith [ht.1, hh.1], by linarith [ht.2]⟩]
  have i1 : IntervalIntegrable (fun t => Ψ (t + h)) volume a (s - h) :=
    (hΨc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [e0, intervalIntegral.integral_sub i1 (hΨc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (fun t => Ψ t) h, sub_add_cancel]
  have e1 : ∫ t in (a + h)..s, Ψ t = P s - P (a + h) :=
    (intervalIntegral.integral_interval_sub_left (hΨc.intervalIntegrable _ _) (hΨc.intervalIntegrable _ _)).symm
  rw [e1, hPa, smul_eq_mul, smul_eq_mul]
  change _ = h⁻¹ * (P s - P (a + h) - P (s - h))
  ring

end NavierStokesPrevalence.LocalEnergy
