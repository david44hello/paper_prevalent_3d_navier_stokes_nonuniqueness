-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Interpolation
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Joint space-time representative and `L^{10/3}` / `L^3` / pressure-velocity integrability -/

/-- The squared `H`-norm equals the spatial integral of the squared pointwise norm. -/
lemma norm_sq_energySpace (w : EnergySpace) :
    ‖w‖ ^ 2 = ∫ x : Space3, ‖(w.1 : Space3 → Space3) x‖ ^ 2 := by
  calc ‖w‖ ^ 2 = inner ℝ w w := (real_inner_self_eq_norm_sq w).symm
    _ = inner ℝ w.1 w.1 := rfl
    _ = ∫ x : Space3, inner ℝ ((w.1 : Space3 → Space3) x) ((w.1 : Space3 → Space3) x) :=
        L2.inner_def w.1 w.1
    _ = ∫ x : Space3, ‖(w.1 : Space3 → Space3) x‖ ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact real_inner_self_eq_norm_sq _

/-- Slicewise a.e. strong measurability from joint a.e. strong measurability on a product measure. -/
lemma ae_slice_aestronglyMeasurable_prod {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → β → E} (hf : AEStronglyMeasurable (fun tx : α × β => f tx.1 tx.2) (μ.prod ν)) :
    ∀ᵐ s ∂μ, AEStronglyMeasurable (f s) ν := by
  have h1 := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  filter_upwards [h1] with s hs
  exact (hf.stronglyMeasurable_mk.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
    (hs.mono fun _ h => h.symm)

/-- Extending a weakly continuous curve on `(0, ∞)` with strong right-hand trace at `0`
yields a jointly measurable representative on `(0, T) × ℝ³` agreeing a.e. at every `t ∈ (0, T)`. -/
lemma exists_joint_rep_Ioo {T : ℝ} (_hT : 0 < T) (u : ℝ → EnergySpace) (u_in : EnergySpace)
    (hw : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0))
    (htr : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in)) :
    ∃ r : ℝ → Space3 → Space3,
      AEStronglyMeasurable (fun tx : ℝ × Space3 => r tx.1 tx.2) (SpaceTimeMeasure T) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) T, r t =ᵐ[volume] ((u t).1 : Space3 → Space3) := by
  let v : ℝ → EnergySpace := fun t => if 0 < t then u t else u_in
  have hv_cont : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (v t) φ) (Set.Icc 0 T) := by
    intro φ t ht
    rcases lt_or_eq_of_le ht.1 with ht_pos | rfl
    · have hca : ContinuousAt (fun s : ℝ => inner ℝ (u s) φ) t :=
        (hw φ t ht_pos).continuousAt (Ioi_mem_nhds ht_pos)
      have hev : (fun s : ℝ => inner ℝ (v s) φ) =ᶠ[𝓝 t] (fun s : ℝ => inner ℝ (u s) φ) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        rw [Set.mem_Ioi] at hs
        simp [v, hs]
      exact (hca.congr hev.symm).continuousWithinAt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hlim : Filter.Tendsto (fun s : ℝ => inner ℝ (u s) φ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ u_in φ)) :=
        ((continuous_id.inner continuous_const).tendsto u_in).comp htr
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim
      rcases hlim ε hε with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
      rcases lt_or_eq_of_le hs.1 with hs_pos | rfl
      · have hv0 : v 0 = u_in := by simp [v]
        have hvs : v s = u s := by simp [v, hs_pos]
        rw [hvs, hv0]
        exact hδ hs_pos hdist
      · simp [hε]
  rcases exists_joint_version 0 T v hv_cont with ⟨r, hr_meas, hr_ae⟩
  refine ⟨r, hr_meas, fun t ht => ?_⟩
  have hvt : v t = u t := by simp [v, ht.1]
  simpa [hvt] using hr_ae t ⟨ht.1.le, ht.2.le⟩

/-- Elementary interpolation bound `y^s ≤ y^2 + y^{10/3}` for `y ≥ 0` and `2 ≤ s ≤ 10/3`. -/
lemma rpow_le_sq_add_ten_thirds {y s : ℝ} (hy : 0 ≤ y) (hs1 : 2 ≤ s) (hs2 : s ≤ 10 / 3) :
    y ^ s ≤ y ^ (2 : ℝ) + y ^ ((10 : ℝ) / 3) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hs_pos : (0 : ℝ) < s := by linarith
    rw [Real.zero_rpow hs_pos.ne', Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    norm_num
  · rcases le_or_gt y 1 with hy1 | hy1
    · have h1 : y ^ s ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 hs1
      have h2 : 0 ≤ y ^ ((10 : ℝ) / 3) := Real.rpow_nonneg hy _
      linarith
    · have h1 : y ^ s ≤ y ^ ((10 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hy1.le hs2
      have h2 : 0 ≤ y ^ (2 : ℝ) := Real.rpow_nonneg hy _
      linarith

/-- Young inequality with conjugate exponents `5/3` and `5/2`:
`|a| * b ≤ (3/5) |a|^{5/3} + (2/5) b^{5/2}` for `b ≥ 0`. -/
lemma abs_mul_le_five_thirds_five_halves (a b : ℝ) (hb : 0 ≤ b) :
    |a| * b ≤ (3 / 5 : ℝ) * |a| ^ ((5 : ℝ) / 3) + (2 / 5 : ℝ) * b ^ ((5 : ℝ) / 2) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (3 / 5 : ℝ)) (w₂ := (2 / 5 : ℝ))
    (p₁ := |a| ^ ((5 : ℝ) / 3)) (p₂ := b ^ ((5 : ℝ) / 2))
    (by norm_num) (by norm_num)
    (Real.rpow_nonneg (abs_nonneg a) _) (Real.rpow_nonneg hb _)
    (by norm_num)
  have ha1 : (|a| ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) = |a| := by
    rw [← Real.rpow_mul (abs_nonneg a)]
    norm_num
  have hb1 : (b ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) = b := by
    rw [← Real.rpow_mul hb]
    norm_num
  rwa [ha1, hb1] at hgm

/-- Space-time integrability package on every finite horizon `(0, T) × ℝ³`. -/
def EnergyClass (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
    (p : ℝ → Space3 → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ r : ℝ → Space3 → Space3,
    (∀ t ∈ Set.Ioo (0 : ℝ) T, r t =ᵐ[volume] ((u t).1 : Space3 → Space3)) ∧
    AEStronglyMeasurable (fun tx : ℝ × Space3 => r tx.1 tx.2) (SpaceTimeMeasure T) ∧
    Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 2) (SpaceTimeMeasure T) ∧
    Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 3) (SpaceTimeMeasure T) ∧
    Integrable (fun tx : ℝ × Space3 => |p tx.1 tx.2| * ‖r tx.1 tx.2‖) (SpaceTimeMeasure T) ∧
    Integrable (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2) (SpaceTimeMeasure T)

/-- Under the hypotheses of `energy_extension_to_zero`, `EnergyClass u gradU p` holds. -/
lemma energy_class_of_hypotheses
    (u : ℝ → EnergySpace) (gradU : ℝ → Space3 → Fin 3 → Space3)
    (p : ℝ → Space3 → ℝ) (u_in : EnergySpace)
    (hw : ∀ φ : EnergySpace, ContinuousOn (fun t : ℝ => inner ℝ (u t) φ) (Set.Ioi 0))
    (htr : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in))
    (hb : ∀ T : ℝ, 0 < T → ∃ M_T : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M_T)
    (hgrad : ∀ T : ℝ, 0 < T → ∀ i : Fin 3,
      MemLp (fun tx : ℝ × Space3 => gradU tx.1 tx.2 i) 2 (SpaceTimeMeasure T))
    (hwg : IsWeakSpatialGrad u gradU)
    (hp : ∀ T : ℝ, 0 < T →
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) ((5 : ℝ≥0∞) / 3) (SpaceTimeMeasure T)) :
    EnergyClass u gradU p := by
  intro T hT
  rcases exists_joint_rep_Ioo hT u u_in hw htr with ⟨r, hr_meas, hr_ae⟩
  rcases hb T hT with ⟨M0, hM0⟩
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right M0 0
  have hM : ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖u t‖ ≤ M := fun t ht => (hM0 t ht).trans (le_max_left M0 0)
  -- Slicewise `MemLp 2` and `L²` norm identity for `r t` at every `t ∈ (0, T)`.
  have hr_slice_mem2 : ∀ t ∈ Set.Ioo (0 : ℝ) T, MemLp (r t) 2 (volume : Measure Space3) :=
    fun t ht => (Lp.memLp (u t).1).ae_eq (hr_ae t ht).symm
  have hr_slice_int2 : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Integrable (fun x : Space3 => ‖r t x‖ ^ 2) (volume : Measure Space3) :=
    fun t ht => (hr_slice_mem2 t ht).norm.integrable_sq
  have hr_slice_sq_eq : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (∫ x : Space3, ‖r t x‖ ^ 2) = ‖u t‖ ^ 2 := by
    intro t ht
    rw [norm_sq_energySpace (u t)]
    refine integral_congr_ae ?_
    filter_upwards [hr_ae t ht] with x hx
    rw [hx]
  -- 1. `‖r‖²` is integrable on `(0, T) × ℝ³`.
  have hf2_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 2)
      (SpaceTimeMeasure T) := hr_meas.norm.pow 2
  have hr_int2 : Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 2) (SpaceTimeMeasure T) := by
    rw [SpaceTimeMeasure, integrable_prod_iff hf2_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hr_slice_int2 t ht
    · have hconst : Integrable (fun _ : ℝ => M ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine hconst.mono' hf2_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnn : 0 ≤ ∫ x : Space3, ‖‖r t x‖ ^ 2‖ :=
        integral_nonneg fun x => norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have heq : (∫ x : Space3, ‖‖r t x‖ ^ 2‖) = ∫ x : Space3, ‖r t x‖ ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (sq_nonneg _))
      rw [heq, hr_slice_sq_eq t ht]
      exact pow_le_pow_left₀ (norm_nonneg (u t)) (hM t ht) 2
  -- 2. `gradNormSq gradU` is integrable on `(0, T) × ℝ³`.
  have hgrad_int_i : ∀ i : Fin 3,
      Integrable (fun tx : ℝ × Space3 => ‖gradU tx.1 tx.2 i‖ ^ 2) (SpaceTimeMeasure T) :=
    fun i => (hgrad T hT i).norm.integrable_sq
  have hgrad_int : Integrable (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2)
      (SpaceTimeMeasure T) :=
    integrable_finsetSum Finset.univ fun i _ => hgrad_int_i i
  -- 3. `‖r‖^{10/3}` is integrable on `(0, T) × ℝ³` via `exists_interpolation_slice`.
  rcases exists_interpolation_slice with ⟨C_GN, hC_pos, h_interp⟩
  have hgrad_slice_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      ∀ i : Fin 3, MemLp (fun x : Space3 => gradU t x i) 2 (volume : Measure Space3) := by
    rw [eventually_all]
    intro i
    have hm := ae_slice_aestronglyMeasurable_prod
      (μ := volume.restrict (Set.Ioo (0 : ℝ) T)) (ν := (volume : Measure Space3))
      (f := fun t x => gradU t x i) (hgrad T hT i).aestronglyMeasurable
    have hi := (hgrad_int_i i).prod_right_ae
    filter_upwards [hm, hi] with t htm hti
    exact (memLp_two_iff_integrable_sq_norm htm).mpr hti
  have hwg_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      IsWeakGradAt (u t).1 (gradU t) :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioi_self hwg
  have hf10_meas : AEStronglyMeasurable
      (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ ((10 : ℝ) / 3)) (SpaceTimeMeasure T) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp_aestronglyMeasurable
      hr_meas.norm
  have hr_int103 : Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ ((10 : ℝ) / 3))
      (SpaceTimeMeasure T) := by
    rw [SpaceTimeMeasure, integrable_prod_iff hf10_meas]
    have hslice_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
        Integrable (fun x : Space3 => ‖r t x‖ ^ ((10 : ℝ) / 3)) (volume : Measure Space3) ∧
        (∫ x : Space3, ‖r t x‖ ^ ((10 : ℝ) / 3)) ≤
          C_GN * (M ^ 2) ^ ((2 : ℝ) / 3) * ∫ x : Space3, gradNormSq gradU t x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hgrad_slice_ae, hwg_Ioo] with
        t ht hgt hwgt
      have hwgr : IsWeakGradAt (r t) (gradU t) := by
        intro i η hη
        rw [hwgt i η hη, neg_inj]
        refine integral_congr_ae ?_
        filter_upwards [hr_ae t ht] with x hx
        rw [hx]
      rcases h_interp (r t) (gradU t) (hr_slice_mem2 t ht) hgt hwgr with ⟨hmem103, hbd103⟩
      have hint103 : Integrable (fun x : Space3 => ‖r t x‖ ^ ((10 : ℝ) / 3))
          (volume : Measure Space3) := by
        have h := hmem103.integrable_norm_rpow (by norm_num)
          (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num))
        have hexp : ((10 : ℝ≥0∞) / 3).toReal = (10 : ℝ) / 3 := by norm_num
        rwa [hexp] at h
      have hsq_le : (∫ x : Space3, ‖r t x‖ ^ 2) ^ ((2 : ℝ) / 3) ≤
          (M ^ 2) ^ ((2 : ℝ) / 3) := by
        rw [hr_slice_sq_eq t ht]
        exact Real.rpow_le_rpow (sq_nonneg _)
          (pow_le_pow_left₀ (norm_nonneg (u t)) (hM t ht) 2) (by norm_num)
      have hgrad_nn : 0 ≤ ∫ x : Space3, ∑ i : Fin 3, ‖gradU t x i‖ ^ 2 :=
        integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
      have hbd' : (∫ x : Space3, ‖r t x‖ ^ ((10 : ℝ) / 3)) ≤
          C_GN * (M ^ 2) ^ ((2 : ℝ) / 3) * ∫ x : Space3, gradNormSq gradU t x := by
        refine hbd103.trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_le hC_pos.le) hgrad_nn
      exact ⟨hint103, hbd'⟩
    refine ⟨hslice_all.mono fun _ h => h.1, ?_⟩
    have hmaj : Integrable
        (fun t : ℝ => (C_GN * (M ^ 2) ^ ((2 : ℝ) / 3)) * ∫ x : Space3, ‖gradNormSq gradU t x‖)
        (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
      hgrad_int.integral_norm_prod_left.const_mul _
    refine hmaj.mono' hf10_meas.norm.integral_prod_right' ?_
    filter_upwards [hslice_all] with t ht
    have hnn10 : 0 ≤ ∫ x : Space3, ‖‖r t x‖ ^ ((10 : ℝ) / 3)‖ :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn10]
    have heq1 : (∫ x : Space3, ‖‖r t x‖ ^ ((10 : ℝ) / 3)‖) =
        ∫ x : Space3, ‖r t x‖ ^ ((10 : ℝ) / 3) :=
      integral_congr_ae (Eventually.of_forall fun x =>
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
    have heq2 : (∫ x : Space3, ‖gradNormSq gradU t x‖) =
        ∫ x : Space3, gradNormSq gradU t x :=
      integral_congr_ae (Eventually.of_forall fun x =>
        Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _))
    rw [heq1, heq2]
    exact ht.2
  -- 4. `‖r‖³` and `‖r‖^{5/2}` are integrable on `(0, T) × ℝ³`.
  have hmaj210 : Integrable
      (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 2 + ‖r tx.1 tx.2‖ ^ ((10 : ℝ) / 3))
      (SpaceTimeMeasure T) := hr_int2.add hr_int103
  have hr_int3 : Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 3) (SpaceTimeMeasure T) := by
    refine hmaj210.mono' (hr_meas.norm.pow 3) (Eventually.of_forall fun tx => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), ← Real.rpow_natCast _ 3,
      ← Real.rpow_natCast _ 2]
    push_cast
    exact rpow_le_sq_add_ten_thirds (norm_nonneg _) (by norm_num) (by norm_num)
  have hr_int52 : Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ ((5 : ℝ) / 2))
      (SpaceTimeMeasure T) := by
    have hm52 : AEStronglyMeasurable
        (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ ((5 : ℝ) / 2)) (SpaceTimeMeasure T) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 2)).comp_aestronglyMeasurable
        hr_meas.norm
    refine hmaj210.mono' hm52 (Eventually.of_forall fun tx => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_natCast _ 2]
    push_cast
    exact rpow_le_sq_add_ten_thirds (norm_nonneg _) (by norm_num) (by norm_num)
  -- 5. `|p| * ‖r‖` is integrable on `(0, T) × ℝ³`.
  have hp_int53 : Integrable (fun tx : ℝ × Space3 => |p tx.1 tx.2| ^ ((5 : ℝ) / 3))
      (SpaceTimeMeasure T) := by
    have h := (hp T hT).integrable_norm_rpow (by norm_num)
      (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num))
    have hexp : ((5 : ℝ≥0∞) / 3).toReal = (5 : ℝ) / 3 := by norm_num
    rw [hexp] at h
    simpa only [Real.norm_eq_abs] using h
  have hpr_int : Integrable (fun tx : ℝ × Space3 => |p tx.1 tx.2| * ‖r tx.1 tx.2‖)
      (SpaceTimeMeasure T) := by
    have hmpr : AEStronglyMeasurable (fun tx : ℝ × Space3 => |p tx.1 tx.2| * ‖r tx.1 tx.2‖)
        (SpaceTimeMeasure T) := by
      have hpm : AEStronglyMeasurable (fun tx : ℝ × Space3 => |p tx.1 tx.2|) (SpaceTimeMeasure T) := by
        simpa only [Real.norm_eq_abs] using (hp T hT).aestronglyMeasurable.norm
      exact hpm.mul hr_meas.norm
    have hmaj_pr : Integrable
        (fun tx : ℝ × Space3 =>
          (3 / 5 : ℝ) * |p tx.1 tx.2| ^ ((5 : ℝ) / 3) +
          (2 / 5 : ℝ) * ‖r tx.1 tx.2‖ ^ ((5 : ℝ) / 2))
        (SpaceTimeMeasure T) :=
      (hp_int53.const_mul (3 / 5 : ℝ)).add (hr_int52.const_mul (2 / 5 : ℝ))
    refine hmaj_pr.mono' hmpr (Eventually.of_forall fun tx => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact abs_mul_le_five_thirds_five_halves (p tx.1 tx.2) ‖r tx.1 tx.2‖ (norm_nonneg _)
  exact ⟨r, hr_ae, hr_meas, hr_int2, hr_int3, hpr_int, hgrad_int⟩

/-- `t ↦ ‖u t‖²` is a.e. strongly measurable on `(0, ∞)` whenever `EnergyClass u gradU p` holds. -/
lemma aestronglyMeasurable_norm_sq_Ioi
    {u : ℝ → EnergySpace} {gradU : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hE : EnergyClass u gradU p) :
    AEStronglyMeasurable (fun t : ℝ => ‖u t‖ ^ 2) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hiunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun ht => ?_, fun ⟨n, ht, _⟩ => ht⟩
    rcases exists_nat_gt t with ⟨n, hn⟩
    exact ⟨n, ht, by linarith⟩
  rw [hiunion, aestronglyMeasurable_iUnion_iff]
  intro n
  have hTn : 0 < (n : ℝ) + 1 := by positivity
  rcases hE ((n : ℝ) + 1) hTn with ⟨r, hr_ae, _, hr_int2, _, _, _⟩
  have hslice_meas : AEStronglyMeasurable (fun t : ℝ => ∫ x : Space3, ‖r t x‖ ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) ((n : ℝ) + 1))) :=
    hr_int2.aestronglyMeasurable.integral_prod_right'
  refine hslice_meas.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_sq_energySpace (u t)]
  refine integral_congr_ae ?_
  filter_upwards [hr_ae t ht] with x hx
  rw [hx]

/-- Slicewise gradient dissipation `t ↦ ∫ x, gradNormSq gradU t x` is integrable on `(0, T)`. -/
lemma integrableOn_gradNormSq_Ioo
    {u : ℝ → EnergySpace} {gradU : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hE : EnergyClass u gradU p) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => ∫ x : Space3, gradNormSq gradU t x) (Set.Ioo (0 : ℝ) T) volume := by
  rcases hE T hT with ⟨_, _, _, _, _, _, hgrad_int⟩
  have h1 := hgrad_int.integral_norm_prod_left
  refine h1.congr ?_
  filter_upwards with t
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)

end NavierStokesPrevalence
