-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.ForcedHeat

open scoped Topology ENNReal
open MeasureTheory Filter Set

/-! # Square-integrable functions on a product and square-integrable curves in `L²` -/

section Curry
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν] [NormedAddCommGroup E]

omit [SFinite μ] in
/-- Tonelli for the square of the norm of a product function whose slices are given by a curve in `L²`. -/
theorem lintegral_sq_prod_eq {F : X × Y → E} (hF : AEStronglyMeasurable F (μ.prod ν)) {f : X → Lp E 2 ν}
    (hfF : ∀ᵐ t ∂μ, (fun y => F (t, y)) =ᵐ[ν] f t) :
    ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) = ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [lintegral_prod _ (hF.enorm.pow_const _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hfF] with t ht
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable _), ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one]
  refine lintegral_congr_ae ?_
  filter_upwards [ht] with y hy
  rw [hy]

omit [SFinite μ] in
/-- A product function with slices given by a curve in `L²` is square-integrable exactly if the curve is. -/
theorem memLp_prod_iff_of_slices {F : X × Y → E} (hF : AEStronglyMeasurable F (μ.prod ν)) {f : X → Lp E 2 ν}
    (hf : AEStronglyMeasurable f μ) (hfF : ∀ᵐ t ∂μ, (fun y => F (t, y)) =ᵐ[ν] f t) :
    MemLp F 2 (μ.prod ν) ↔ MemLp f 2 μ := by
  have h := lintegral_sq_prod_eq hF hfF
  rw [memLp_iff, memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hF,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, h]

omit [SFinite μ] in
/-- A square-integrable function on a product is a square-integrable curve in `L²`. -/
theorem exists_curry [SecondCountableTopology ↥(Lp E 2 ν)] {F : X × Y → E}
    (hF : MemLp F 2 (μ.prod ν)) :
    ∃ f : X → Lp E 2 ν, StronglyMeasurable f ∧ MemLp f 2 μ ∧ ∀ᵐ t ∂μ, (fun y => F (t, y)) =ᵐ[ν] f t := by
  classical
  borelize E
  let _ : MeasurableSpace ↥(Lp E 2 ν) := borel _
  have _ : BorelSpace ↥(Lp E 2 ν) := ⟨rfl⟩
  obtain ⟨F', hF', hFF'⟩ := hF.aestronglyMeasurable
  have hsm : ∀ t, StronglyMeasurable (fun y => F' (t, y)) := fun t =>
    hF'.comp_measurable measurable_prodMk_left
  have hnorm : ∀ h : Lp E 2 ν, Measurable (fun t => eLpNorm (fun y => F' (t, y) - h y) 2 ν) := by
    intro h
    have h1 : StronglyMeasurable (fun z : X × Y => F' z - h z.2) :=
      hF'.sub ((Lp.stronglyMeasurable h).comp_measurable measurable_snd)
    have h2 : ∀ t, eLpNorm (fun y => F' (t, y) - h y) 2 ν
        = (∫⁻ y, ‖F' (t, y) - h y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
      intro t
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (show AEStronglyMeasurable (fun y => F' (t, y) - h y) ν from
          ((hsm t).sub (Lp.stronglyMeasurable h)).aestronglyMeasurable)]
      simp
    simp_rw [h2]
    exact ((h1.enorm.pow_const (2 : ℝ)).lintegral_prod_right').pow_const _
  have hmeas0 : MeasurableSet {t | MemLp (fun y => F' (t, y)) 2 ν} := by
    have h0 := hnorm 0
    have : {t | MemLp (fun y => F' (t, y)) 2 ν} = {t | eLpNorm (fun y => F' (t, y) - (0 : Lp E 2 ν) y) 2 ν < ∞} := by
      ext t
      have : eLpNorm (fun y => F' (t, y) - (0 : Lp E 2 ν) y) 2 ν = eLpNorm (fun y => F' (t, y)) 2 ν := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_zero E 2 ν] with y hy
        rw [hy, Pi.zero_apply, sub_zero]
      simp only [mem_ofPred_eq, this]
      exact Iff.rfl
    rw [this]
    exact measurableSet_lt h0 measurable_const
  let f : X → Lp E 2 ν := fun t => if h : MemLp (fun y => F' (t, y)) 2 ν then h.toLp _ else 0
  have hfm : Measurable f := by
    refine measurable_of_isOpen fun U hU => ?_
    obtain ⟨S, hS, hSU⟩ := TopologicalSpace.exists_countable_dense (Lp E 2 ν)
    have hball : ∀ (h : Lp E 2 ν) (r : ℝ), MeasurableSet (f ⁻¹' Metric.ball h r) := by
      intro h r
      have : f ⁻¹' Metric.ball h r = ({t | MemLp (fun y => F' (t, y)) 2 ν} ∩
          {t | eLpNorm (fun y => F' (t, y) - h y) 2 ν < ENNReal.ofReal r}) ∪
          ({t | MemLp (fun y => F' (t, y)) 2 ν}ᶜ ∩ {_t | (0 : Lp E 2 ν) ∈ Metric.ball h r}) := by
        ext t
        by_cases ht : MemLp (fun y => F' (t, y)) 2 ν
        · have hft : f t = ht.toLp _ := dite_eq_left ht
          have hed : edist (f t) h = eLpNorm (fun y => F' (t, y) - h y) 2 ν := by
            rw [hft, Lp.edist_def]
            refine eLpNorm_congr_ae ?_
            filter_upwards [ht.coeFn_toLp] with y hy
            simp [hy]
          simp only [mem_preimage, Metric.mem_ball, mem_union, mem_inter_iff, mem_ofPred_eq, ht, true_and,
            mem_compl_iff, not_true, false_and, or_false, ← hed, edist_lt_ofReal]
        · have hft : f t = 0 := dite_eq_right ht
          simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, ht, false_and, false_or,
            mem_compl_iff, not_false_iff, true_and, hft]
      rw [this]
      exact (hmeas0.inter (measurableSet_lt (hnorm h) measurable_const)).union
        (hmeas0.compl.inter (MeasurableSet.const _))
    obtain ⟨I, hI, hIU⟩ := (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (s := {B : Set (Lp E 2 ν) | ∃ h r, B = Metric.ball h r}) (by rintro _ ⟨h, r, rfl⟩; exact Metric.isOpen_ball)
      (fun x V hx hV => by
        obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
        exact ⟨_, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hrV⟩)).open_eq_sUnion hU
    obtain ⟨T, hT, hTI, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable I (by
      intro B hB
      obtain ⟨h, r, rfl⟩ := hI hB
      exact Metric.isOpen_ball)
    rw [hIU, ← hTU, preimage_sUnion]
    refine MeasurableSet.biUnion hT fun B hB => ?_
    obtain ⟨h, r, rfl⟩ := hI (hTI hB)
    exact hball h r
  have hF'2 : MemLp F' 2 (μ.prod ν) := hF.ae_eq hFF'
  have hslice : ∀ᵐ t ∂μ, MemLp (fun y => F' (t, y)) 2 ν := by
    have h1 : ∫⁻ z, ‖F' z‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) < ∞ := by
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hF'2
      simpa using this
    have hm : Measurable (fun z => ‖F' z‖ₑ ^ (2 : ℝ)) := hF'.enorm.pow_const _
    rw [lintegral_prod _ hm.aemeasurable] at h1
    filter_upwards [ae_lt_top hm.lintegral_prod_right' h1.ne] with t ht
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (hsm t).aestronglyMeasurable]
    simpa using ht
  have hfF : ∀ᵐ t ∂μ, (fun y => F (t, y)) =ᵐ[ν] f t := by
    filter_upwards [hslice, Measure.ae_ae_of_ae_prod hFF'] with t ht ht'
    have hft : f t = ht.toLp _ := dite_eq_left ht
    filter_upwards [ht.coeFn_toLp, ht'] with y hy hy'
    rw [hft, hy, hy']
  exact ⟨f, hfm.stronglyMeasurable, (memLp_prod_iff_of_slices hF.aestronglyMeasurable hfm.aestronglyMeasurable hfF).1 hF, hfF⟩

variable [CompleteSpace E] [SecondCountableTopology E]

omit [SFinite ν] in
/-- A measurable curve in `L²` has a jointly measurable version. -/
theorem exists_uncurry [SecondCountableTopology ↥(Lp E 2 ν)] {f : X → Lp E 2 ν}
    (hf : StronglyMeasurable f) :
    ∃ F : X × Y → E, StronglyMeasurable F ∧ ∀ t, (fun y => F (t, y)) =ᵐ[ν] f t := by
  classical
  borelize E
  let _ : MeasurableSpace ↥(Lp E 2 ν) := borel _
  have _ : BorelSpace ↥(Lp E 2 ν) := ⟨rfl⟩
  let u : ℕ → Lp E 2 ν := TopologicalSpace.denseSeq (Lp E 2 ν)
  have hex : ∀ (n : ℕ) (t : X), ∃ k, dist (f t) (u k) < (1 / 2 : ℝ) ^ n := fun n t => by
    exact (TopologicalSpace.denseRange_denseSeq (Lp E 2 ν)).exists_dist_lt (f t)
      (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  let N : ℕ → X → ℕ := fun n t => Nat.find (hex n t)
  have hN : ∀ n t, dist (f t) (u (N n t)) < (1 / 2 : ℝ) ^ n := fun n t => Nat.find_spec (hex n t)
  have hNm : ∀ n, Measurable (N n) := fun n => measurable_find (hex n) fun k =>
    measurableSet_lt (hf.measurable.dist measurable_const) measurable_const
  let Fn : ℕ → X × Y → E := fun n z => u (N n z.1) z.2
  have hFn : ∀ n, StronglyMeasurable (Fn n) := fun n => by
    have h1 : Measurable (fun p : ℕ × Y => u p.1 p.2) :=
      measurable_from_prod_countable_right fun k => (Lp.stronglyMeasurable (u k)).measurable
    exact (h1.comp (((hNm n).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨fun z => limUnder atTop (fun n => Fn n z), StronglyMeasurable.limUnder hFn, fun t => ?_⟩
  have hlim : Tendsto (fun n => u (N n t)) atTop (𝓝 (f t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [dist_comm]
    exact (hN n t).le
  have hcau : ∀ᵐ y ∂ν, ∃ l : E, Tendsto (fun n => u (N n t) y) atTop (𝓝 l) := by
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (p := 2) (B := fun n => ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n))
      (fun n => Lp.aestronglyMeasurable _) (by norm_num) ?_ ?_
    · have hs : Summable (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    · intro M n m hn hm
      rw [← Lp.edist_def, edist_lt_ofReal]
      have h1 := hN n t
      have h2 := hN m t
      have h3 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have h4 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      have h5 := dist_triangle_left (u (N n t)) (u (N m t)) (f t)
      linarith
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hcau, hae] with y ⟨l, hl⟩ hy
  have h1 : limUnder atTop (fun n => Fn n (t, y)) = l := hl.limUnder_eq
  have h2 := tendsto_nhds_unique (hl.comp hns.tendsto_atTop) hy
  simp only [h1, h2]

omit [SFinite μ] in
/-- A square-integrable curve in `L²` has a square-integrable version on the product. -/
theorem exists_uncurry_memLp [SecondCountableTopology ↥(Lp E 2 ν)] {f : X → Lp E 2 ν}
    (hf : StronglyMeasurable f) (hf2 : MemLp f 2 μ) :
    ∃ F : X × Y → E, MemLp F 2 (μ.prod ν) ∧ ∀ t, (fun y => F (t, y)) =ᵐ[ν] f t := by
  obtain ⟨F, hF, hfF⟩ := exists_uncurry hf
  exact ⟨F, (memLp_prod_iff_of_slices hF.aestronglyMeasurable hf2.aestronglyMeasurable (ae_of_all _ hfF)).2 hf2, hfF⟩

end Curry

end NavierStokesPrevalence.ForcedHeat
