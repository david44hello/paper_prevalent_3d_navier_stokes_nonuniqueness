-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.LocalEnergy.Doubling
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Letting the time step tend to zero -/

/-- Extension by zero outside the slab `(a, s) × ℝ³`. -/
noncomputable def ext0 (a s : ℝ) (F : ℝ × Space3 → Space3) : ℝ × Space3 → Space3 :=
  (Set.Ioo a s ×ˢ (Set.univ : Set Space3)).indicator F

theorem ext0_of_mem {a s : ℝ} {F : ℝ × Space3 → Space3} {p : ℝ × Space3} (hp : p.1 ∈ Set.Ioo a s) :
    ext0 a s F p = F p := Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ _)) F

theorem ext0_of_notMem {a s : ℝ} {F : ℝ × Space3 → Space3} {p : ℝ × Space3} (hp : p.1 ∉ Set.Ioo a s) :
    ext0 a s F p = 0 := Set.indicator_of_notMem (fun h => hp h.1) F

theorem memLp_ext0 {a s : ℝ} {F : ℝ × Space3 → Space3} (hF : MemLp F 2 (slab a s)) :
    MemLp (ext0 a s F) 2 volume := by
  rw [ext0, memLp_indicator_iff_restrict (measurableSet_slab a s).nullMeasurableSet, ← slab_eq_restrict]
  exact hF

/-- The indicator of `(a, s - h)` as a real function. -/
noncomputable def chi (a s h t : ℝ) : ℝ := (Set.Ioo a (s - h)).indicator (fun _ => 1) t

theorem chi_of_mem {a s h t : ℝ} (ht : t ∈ Set.Ioo a (s - h)) : chi a s h t = 1 := Set.indicator_of_mem ht _

theorem chi_of_notMem {a s h t : ℝ} (ht : t ∉ Set.Ioo a (s - h)) : chi a s h t = 0 := Set.indicator_of_notMem ht _

theorem abs_chi_le (a s h t : ℝ) : |chi a s h t| ≤ 1 := by
  by_cases ht : t ∈ Set.Ioo a (s - h)
  · simp [chi_of_mem ht]
  · simp [chi_of_notMem ht]

theorem measurable_chi (a s h : ℝ) : Measurable (chi a s h) := measurable_const.indicator measurableSet_Ioo

theorem chi_tendsto {a s t : ℝ} (ht : t ∈ Set.Ioo a s) : ∀ᶠ h in 𝓝[>] (0 : ℝ), chi a s h t = 1 := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 ht.2)] with h hh
  exact chi_of_mem ⟨ht.1, by linarith [hh.2]⟩

theorem ae_memLp_slice {a s : ℝ} {F : ℝ × Space3 → Space3} (hF : MemLp F 2 (slab a s)) :
    ∀ᵐ r ∂(volume.restrict (Set.Ioo a s)), MemLp (fun x => F (r, x)) 2 volume := by
  have h1 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  filter_upwards [h1.prod_right_ae, hF.aestronglyMeasurable.prodMk_left] with r h2 h3
  exact (memLp_two_iff_integrable_sq_norm h3).2 h2

theorem setIntegral_shift (f : ℝ → ℝ) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ q in Set.Ioo t (t + h), f q = ∫ σ in Set.Ioo 0 h, f (t + σ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_add_left (fun q => f q) t, add_zero]

section Increment

variable {φ : ℝ × Space3 → ℝ}

/-- The test field at step `h`. -/
noncomputable def stepField (φ : ℝ × Space3 → ℝ) (a s : ℝ) (R G : ℝ × Space3 → Space3) (k : Fin 3) (h : ℝ)
    (p : ℝ × Space3) : Space3 :=
  chi a s h p.1 • (dx k φ p • (ext0 a s R p + ext0 a s R (p.1 + h, p.2)) +
    φ p • (ext0 a s G p + ext0 a s G (p.1 + h, p.2)))

theorem tendsto_stepField (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {a s : ℝ} {R G : ℝ × Space3 → Space3}
    (hR : MemLp R 2 (slab a s)) (hG : MemLp G 2 (slab a s)) (k : Fin 3) :
    TendstoL2 volume (𝓝[>] (0 : ℝ)) (stepField φ a s R G k) (fun p => (1 : ℝ) •
      (dx k φ p • (ext0 a s R p + ext0 a s R p) + φ p • (ext0 a s G p + ext0 a s G p))) := by
  obtain ⟨hc, C, hC⟩ := dx_props hφ hφc k
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hle : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t1 := (TendstoL2.const (memLp_ext0 hR)).add ((tendstoL2_timeShift (memLp_ext0 hR)).comp hle)
  have t2 := (TendstoL2.const (memLp_ext0 hG)).add ((tendstoL2_timeShift (memLp_ext0 hG)).comp hle)
  have t3 := (t1.const_bdd_smul hc.aestronglyMeasurable hC).add
    (t2.const_bdd_smul hφ.continuous.aestronglyMeasurable hM)
  refine t3.bdd_smul (c := fun h p => chi a s h p.1) (C := 1)
    (fun h => ((measurable_chi a s h).comp measurable_fst).aestronglyMeasurable) aestronglyMeasurable_const
    (fun h p => abs_chi_le a s h p.1) (fun _ => by simp) (Eventually.of_forall fun p hp => ?_)
  have hmem : p.1 ∈ Set.Ioo a s := by
    by_contra hn
    exact hp (by simp [ext0_of_notMem hn])
  exact tendsto_const_nhds.congr' ((chi_tendsto hmem).mono fun h hh => hh.symm)

/-- The difference quotient of the test at step `h`. -/
noncomputable def stepQuot (φ : ℝ × Space3 → ℝ) (a s h : ℝ) (p : ℝ × Space3) : ℝ :=
  chi a s h p.1 * (h⁻¹ * (φ (p.1 + h, p.2) - φ p))

theorem tendsto_stepQuot (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {a s : ℝ} {R : ℝ × Space3 → Space3}
    (hR : MemLp R 2 (slab a s)) : TendstoL2 volume (𝓝[>] (0 : ℝ))
      (fun h p => stepQuot φ a s h p • ext0 a s R (p.1 + h, p.2)) (fun p => dt φ p • ext0 a s R p) := by
  obtain ⟨C, hC0, hC, hC'⟩ := exists_bound_time_quotient hφ hφc
  have hle : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ((tendstoL2_timeShift (memLp_ext0 hR)).comp hle).bdd_smul (C := C) (fun h => ?_)
    (dt_props hφ hφc).1.aestronglyMeasurable (fun h p => ?_) hC' (Eventually.of_forall fun p hp => ?_)
  · refine AEStronglyMeasurable.mul ((measurable_chi a s h).comp measurable_fst).aestronglyMeasurable ?_
    have h1 : Continuous fun p : ℝ × Space3 => h⁻¹ * (φ (p.1 + h, p.2) - φ p) :=
      continuous_const.mul ((hφ.continuous.comp (by fun_prop)).sub hφ.continuous)
    exact h1.aestronglyMeasurable
  · change |chi a s h p.1 * (h⁻¹ * (φ (p.1 + h, p.2) - φ p))| ≤ C
    rw [abs_mul]
    calc |chi a s h p.1| * |h⁻¹ * (φ (p.1 + h, p.2) - φ p)| ≤ 1 * C :=
          mul_le_mul (abs_chi_le _ _ _ _) (hC h p) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  · have hmem : p.1 ∈ Set.Ioo a s := by
      by_contra hn
      exact hp (ext0_of_notMem hn)
    have h1 := (hasDerivAt_time hφ p).tendsto_slope_zero_right
    rw [← dt_eq hφ p] at h1
    refine h1.congr' ((chi_tendsto hmem).mono fun h hh => ?_)
    change _ = chi a s h p.1 * (h⁻¹ * (φ (p.1 + h, p.2) - φ p))
    rw [hh, one_mul]
    rfl

variable {a s : ℝ} {u : ℝ → L2Field} {R : ℝ × Space3 → Space3} {N G : Fin 3 → ℝ × Space3 → Space3}

/-- The equation tested with the solution at a fixed time `r`. -/
def TestedAt (φ : ℝ × Space3 → ℝ) (a s : ℝ) (u : ℝ → L2Field) (N G : Fin 3 → ℝ × Space3 → Space3) (r : ℝ) : Prop :=
  ∀ t, ∀ s1 ∈ Set.Icc a s, ∀ s2 ∈ Set.Icc a s, s1 ≤ s2 →
    ∫ x, inner ℝ (u s2 x - u s1 x) (φ (t, x) • u r x) =
      -∑ k, ∫ q in Set.Ioo s1 s2, ∫ x, inner ℝ (N k (q, x)) (dx k φ (t, x) • u r x + φ (t, x) • G k (r, x))

theorem increment_slice (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hRu : ∀ t ∈ Set.Ioo a s, (fun x => R (t, x)) =ᵐ[volume] u t) (hN : ∀ k, MemLp (N k) 2 (slab a s))
    {h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Ioo a (s - h)) (h1 : TestedAt φ a s u N G t) (h2 : TestedAt φ a s u N G (t + h))
    (g1 : ∀ k, MemLp (fun x => G k (t, x)) 2 volume) (g2 : ∀ k, MemLp (fun x => G k (t + h, x)) 2 volume) :
    (∫ x, φ (t + h, x) * ‖u (t + h) x‖ ^ 2) - ∫ x, φ (t, x) * ‖u t x‖ ^ 2 =
      h * (∫ x, inner ℝ (stepQuot φ a s h (t, x) • ext0 a s R (t + h, x)) (ext0 a s R (t + h, x))) -
        ∑ k, ∫ σ in Set.Ioo 0 h, ∫ x, inner ℝ (ext0 a s (N k) (t + σ, x)) (stepField φ a s R (G k) k h (t, x)) := by
  have ht1 : t ∈ Set.Ioo a s := ⟨ht.1, by linarith [ht.2]⟩
  have ht2 : t + h ∈ Set.Ioo a s := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hN' : ∀ k, MemLp (N k) 2 (slab t (t + h)) := fun k =>
    (hN k).mono_measure (slab_mono ht1.1.le ht2.2.le)
  have I1 := Set.Ioo_subset_Icc_self ht1
  have I2 := Set.Ioo_subset_Icc_self ht2
  have hstep := energy_step hφ hφc hN' (Lp.memLp (u t)) (Lp.memLp (u (t + h))) g1 g2
    (h1 t t I1 (t + h) I2 (by linarith)) (h2 t t I1 (t + h) I2 (by linarith))
  rw [hstep, ← integral_const_mul]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hRu _ ht2] with x hx
    rw [ext0_of_mem (p := (t + h, x)) ht2, hx, stepQuot, chi_of_mem ht, real_inner_smul_left, real_inner_smul_left]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_shift _ t hh.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
    have ht3 : t + σ ∈ Set.Ioo a s := ⟨by linarith [ht.1, hσ.1], by linarith [ht.2, hσ.2]⟩
    refine integral_congr_ae ?_
    filter_upwards [hRu _ ht1, hRu _ ht2] with x hx1 hx2
    rw [ext0_of_mem (p := (t + σ, x)) ht3, stepField, chi_of_mem ht, one_smul, ext0_of_mem (p := (t, x)) ht1,
      ext0_of_mem (p := (t + h, x)) ht2, ext0_of_mem (p := (t, x)) ht1, ext0_of_mem (p := (t + h, x)) ht2, hx1, hx2]

theorem increment_eq (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hR : MemLp R 2 (slab a s))
    (hRu : ∀ t ∈ Set.Ioo a s, (fun x => R (t, x)) =ᵐ[volume] u t) (hN : ∀ k, MemLp (N k) 2 (slab a s))
    (hG : ∀ k, MemLp (G k) 2 (slab a s)) (hid : ∀ᵐ r ∂(volume.restrict (Set.Ioo a s)), TestedAt φ a s u N G r)
    {h : ℝ} (hh : 0 < h) :
    ∫ t in Set.Ioo a (s - h), ((∫ x, φ (t + h, x) * ‖u (t + h) x‖ ^ 2) - ∫ x, φ (t, x) * ‖u t x‖ ^ 2) =
      h * (∫ p : ℝ × Space3, inner ℝ (stepQuot φ a s h p • ext0 a s R (p.1 + h, p.2)) (ext0 a s R (p.1 + h, p.2))) -
        ∑ k, ∫ σ in Set.Ioo 0 h, ∫ p : ℝ × Space3,
          inner ℝ (ext0 a s (N k) (p.1 + σ, p.2)) (stepField φ a s R (G k) k h p) := by
  have hY : ∀ k, MemLp (stepField φ a s R (G k) k h) 2 volume := fun k => (tendsto_stepField hφ hφc hR (hG k) k).mem h
  have hA : Integrable (fun p : ℝ × Space3 =>
      (inner ℝ (stepQuot φ a s h p • ext0 a s R (p.1 + h, p.2)) (ext0 a s R (p.1 + h, p.2)) : ℝ)) volume :=
    integrable_inner_L2 ((tendsto_stepQuot hφ hφc hR).mem h) (memLp_timeShift (memLp_ext0 hR) h)
  have hB : ∀ k, Integrable (fun q : ℝ × ℝ => ∫ x, (inner ℝ (ext0 a s (N k) (q.2 + q.1, x))
      (stepField φ a s R (G k) k h (q.2, x)) : ℝ)) ((volume.restrict (Set.Ioo 0 h)).prod volume) := by
    intro k
    have h1 := shift_pair_integrable (memLp_ext0 (hN k)) (hY k) (volume.restrict (Set.Ioo 0 h))
    have h2 := ((measurePreserving_prodAssoc (volume.restrict (Set.Ioo 0 h)) (volume : Measure ℝ)
      (volume : Measure Space3)).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 h1
    exact h2.integral_prod_left
  have eA : ∫ p : ℝ × Space3, (inner ℝ (stepQuot φ a s h p • ext0 a s R (p.1 + h, p.2)) (ext0 a s R (p.1 + h, p.2)) : ℝ) =
      ∫ t, ∫ x, inner ℝ (stepQuot φ a s h (t, x) • ext0 a s R (t + h, x)) (ext0 a s R (t + h, x)) :=
    integral_prod _ hA
  have eB : ∀ k, ∫ σ in Set.Ioo 0 h, ∫ p : ℝ × Space3,
        (inner ℝ (ext0 a s (N k) (p.1 + σ, p.2)) (stepField φ a s R (G k) k h p) : ℝ) =
      ∫ t, ∫ σ in Set.Ioo 0 h, ∫ x, inner ℝ (ext0 a s (N k) (t + σ, x)) (stepField φ a s R (G k) k h (t, x)) := by
    intro k
    refine Eq.trans ?_ (integral_integral_swap (f := fun σ t => ∫ x, (inner ℝ (ext0 a s (N k) (t + σ, x))
      (stepField φ a s R (G k) k h (t, x)) : ℝ)) (hB k))
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    exact integral_prod _ (integrable_inner_L2 (memLp_timeShift (memLp_ext0 (hN k)) σ) (hY k))
  have iA : Integrable (fun t => h * ∫ x, (inner ℝ (stepQuot φ a s h (t, x) • ext0 a s R (t + h, x))
      (ext0 a s R (t + h, x)) : ℝ)) volume := hA.integral_prod_left.const_mul h
  have iB : ∀ k, Integrable (fun t => ∫ σ in Set.Ioo 0 h, ∫ x, (inner ℝ (ext0 a s (N k) (t + σ, x))
      (stepField φ a s R (G k) k h (t, x)) : ℝ)) volume := fun k => (hB k).integral_prod_right
  rw [eA]
  simp_rw [eB]
  rw [← integral_const_mul, ← integral_finsetSum _ fun k _ => iB k,
    ← integral_sub iA (integrable_finsetSum _ fun k _ => iB k), ← integral_indicator measurableSet_Ioo]
  have hgood : ∀ᵐ r, r ∈ Set.Ioo a s → TestedAt φ a s u N G r ∧ ∀ k, MemLp (fun x => G k (r, x)) 2 volume := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hid, ae_all_iff.2 fun k => ae_memLp_slice (hG k)] with r h1 h2 using ⟨h1, h2⟩
  have hgood' := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae hgood
  refine integral_congr_ae ?_
  filter_upwards [hgood, hgood'] with t h1 h2
  by_cases ht : t ∈ Set.Ioo a (s - h)
  · rw [Set.indicator_of_mem ht]
    have h3 := h1 ⟨ht.1, by linarith [ht.2]⟩
    have h4 := h2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact increment_slice hφ hφc hRu hN hh ht h3.1 h4.1 h3.2 h4.2
  · rw [Set.indicator_of_notMem ht]
    simp [stepQuot, stepField, chi_of_notMem ht]

/-- **Energy increment.** If `∂_t u = ∑ ∂_k N_k` may be tested with `φ u` itself, then
`[∫ φ|u|²]` increases by `∫∫ ∂_tφ |u|² - 2 ∑ ∫∫ ⟨N_k, ∂_kφ u + φ G_k⟩`. -/
theorem energy_increment (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (has : a < s)
    (hu : ContinuousOn u (Set.Icc a s)) (hR : MemLp R 2 (slab a s))
    (hRu : ∀ t ∈ Set.Ioo a s, (fun x => R (t, x)) =ᵐ[volume] u t) (hN : ∀ k, MemLp (N k) 2 (slab a s))
    (hG : ∀ k, MemLp (G k) 2 (slab a s)) (hid : ∀ᵐ r ∂(volume.restrict (Set.Ioo a s)), TestedAt φ a s u N G r) :
    (∫ x, φ (s, x) * ‖u s x‖ ^ 2) - ∫ x, φ (a, x) * ‖u a x‖ ^ 2 =
      (∫ p, dt φ p * ‖R p‖ ^ 2 ∂(slab a s)) -
        2 * ∑ k, ∫ p, inner ℝ (N k p) (dx k φ p • R p + φ p • G k p) ∂(slab a s) := by
  have hle : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have L0 := average_increment_tendsto has (continuousOn_energy hφ hφc hu)
  have L1 := (tendsto_stepQuot hφ hφc hR).inner ((tendstoL2_timeShift (memLp_ext0 hR)).comp hle)
  have L2 := tendsto_finsetSum Finset.univ fun k _ =>
    average_shift_tendsto (memLp_ext0 (hN k)) (tendsto_stepField hφ hφc hR (hG k) k)
  have L3 := tendsto_nhds_unique (L0.congr' ?_) (L1.sub L2)
  · rw [L3]
    congr 1
    · rw [slab_eq_restrict, ← integral_indicator (measurableSet_slab a s)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      by_cases hp : p.1 ∈ Set.Ioo a s
      · simp only [ext0_of_mem hp, Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ p.2)), real_inner_smul_left,
          real_inner_self_eq_norm_sq]
      · have hp' : p ∉ Set.Ioo a s ×ˢ (Set.univ : Set Space3) := fun h => hp h.1
        simp [ext0_of_notMem hp, Set.indicator_of_notMem hp']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [slab_eq_restrict, ← integral_indicator (measurableSet_slab a s), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      by_cases hp : p.1 ∈ Set.Ioo a s
      · simp only [ext0_of_mem hp, Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ p.2)), one_smul,
          inner_add_right, real_inner_smul_right]
        ring
      · have hp' : p ∉ Set.Ioo a s ×ˢ (Set.univ : Set Space3) := fun h => hp h.1
        simp [ext0_of_notMem hp, Set.indicator_of_notMem hp']
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0 : ℝ) < h := hh
    rw [increment_eq hφ hφc hR hRu hN hG hid hh0, mul_sub, ← mul_assoc, inv_mul_cancel₀ hh0.ne', one_mul, Finset.mul_sum]

end Increment

end NavierStokesPrevalence.LocalEnergy
