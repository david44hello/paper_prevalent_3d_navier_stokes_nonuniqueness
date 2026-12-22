-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The equation tested with a fixed field, between two times -/

lemma l2_norm_sq_eq (w : L2Field) : ∫ x : Space3, ‖w x‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (real_inner_self_eq_norm_sq (w x)).symm

/-- If `u : ℝ → Lp E 2 volume` is continuous on `[a, b]` (`a < b`), there exists a jointly
measurable space-time representative `u_rep : ℝ → Space3 → E` in `L²((a, b) × ℝ³)` that agrees
a.e. in `Space3` with `u s` for EVERY `s ∈ [a, b]`. -/
theorem exists_joint_measurable_rep_of_continuousOn
    {a b : ℝ} (hab : a < b) {u : ℝ → L2Field}
    (hu : ContinuousOn u (Set.Icc a b)) :
    ∃ u_rep : ℝ → Space3 → Space3,
      MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
      ∀ s ∈ Set.Icc a b, u_rep s =ᵐ[volume] (u s : Space3 → Space3) := by
  let μT : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  have huc : UniformContinuousOn u (Set.Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hu
  -- For each `k : ℕ`, choose `N k ≥ 1` so grid mesh `(b - a) / N k` keeps `‖u s - u t‖ < 2⁻ᵏ`.
  have hgrid : ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |s - t| ≤ (b - a) / (N : ℝ) →
        ‖u s - u t‖ ≤ ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rcases Metric.uniformContinuousOn_iff.mp huc ((1 / 2 : ℝ) ^ k) hpos with ⟨δ, hδ, hδ_bd⟩
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨max N0 1, le_max_right _ _, fun s hs t ht hst => ?_⟩
    have hN_pos : (0 : ℝ) < (max N0 1 : ℕ) := by positivity
    have hmesh : (b - a) / (max N0 1 : ℕ) < δ := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : (b - a) / δ < (max N0 1 : ℕ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left _ _))
      rwa [div_lt_iff₀ hδ, mul_comm] at h1
    have hlt := hδ_bd s hs t ht (by rw [Real.dist_eq]; exact lt_of_le_of_lt hst hmesh)
    rw [dist_eq_norm] at hlt
    exact hlt.le
  choose N hN_pos hN_bd using hgrid
  let cell : (k : ℕ) → Fin (N k) → Set ℝ := fun k j =>
    Set.Ico (a + (j : ℝ) * (b - a) / (N k : ℝ)) (a + ((j : ℝ) + 1) * (b - a) / (N k : ℝ))
  let pt : (k : ℕ) → Fin (N k) → ℝ := fun k j => a + (j : ℝ) * (b - a) / (N k : ℝ)
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hpt_mem : ∀ k (j : Fin (N k)), pt k j ∈ Set.Icc a b := fun k j => by
    have hNk : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hN_pos k))
    have hj1 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hj2 : (j : ℝ) ≤ (N k : ℝ) := Nat.cast_le.mpr j.isLt.le
    constructor
    · dsimp [pt]
      have hterm_nn : 0 ≤ (j : ℝ) * (b - a) / (N k : ℝ) := by positivity
      linarith
    · dsimp [pt]
      have : (j : ℝ) * (b - a) / (N k : ℝ) ≤ b - a := by rw [div_le_iff₀ hNk]; nlinarith
      linarith
  let F : ℕ → ℝ × Space3 → Space3 := fun k tx =>
    ∑ j : Fin (N k), Set.indicator (cell k j) (fun _ => (u (pt k j) : Space3 → Space3) tx.2) tx.1
  have hcell_uniq : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Ioo a b →
      ∃ j : Fin (N k), s ∈ cell k j ∧ ∀ j' : Fin (N k), s ∈ cell k j' → j' = j := by
    intro k s hs
    have hNk : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hN_pos k))
    let q : ℝ := (s - a) * (N k : ℝ) / (b - a)
    have hsa_nn : 0 ≤ s - a := sub_nonneg.mpr hs.1.le
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < (N k : ℝ) := by
      dsimp [q]; rw [div_lt_iff₀ hba_pos]
      have hs_lt : s - a < b - a := by linarith [hs.2]
      have h1 : (s - a) * (N k : ℝ) < (b - a) * (N k : ℝ) := mul_lt_mul_of_pos_right hs_lt hNk
      rwa [mul_comm (b - a) (N k : ℝ)] at h1
    have hfl_lt : Nat.floor q < N k := (Nat.floor_lt hq_nn).mpr hq_lt
    let j0 : Fin (N k) := ⟨Nat.floor q, hfl_lt⟩
    have hj0_mem : s ∈ cell k j0 := by
      have h1 : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_nn
      have h2 : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
      dsimp [cell, j0, q] at h1 h2 ⊢
      constructor
      · rw [le_div_iff₀ hba_pos] at h1
        have : (Nat.floor q : ℝ) * (b - a) / (N k : ℝ) ≤ s - a := by rw [div_le_iff₀ hNk]; linarith
        linarith
      · rw [div_lt_iff₀ hba_pos] at h2
        have : s - a < ((Nat.floor q : ℝ) + 1) * (b - a) / (N k : ℝ) := by rw [lt_div_iff₀ hNk]; linarith
        linarith
    refine ⟨j0, hj0_mem, fun j' hj' => ?_⟩
    by_contra hne
    have hord : (j' : ℕ) < (j0 : ℕ) ∨ (j0 : ℕ) < (j' : ℕ) := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hord with hlt | hgt
    · have hle : (j' : ℝ) + 1 ≤ (j0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : a + ((j' : ℝ) + 1) * (b - a) / (N k : ℝ) ≤ a + (j0 : ℝ) * (b - a) / (N k : ℝ) := by gcongr
      linarith [hj'.2, hj0_mem.1]
    · have hle : (j0 : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : a + ((j0 : ℝ) + 1) * (b - a) / (N k : ℝ) ≤ a + (j' : ℝ) * (b - a) / (N k : ℝ) := by gcongr
      linarith [hj0_mem.2, hj'.1]
  have hF_mem : ∀ k : ℕ, MemLp (F k) 2 μT := by
    intro k
    refine memLp_finsetSum Finset.univ fun j _ => ?_
    have hmeas : AEStronglyMeasurable (fun tx : ℝ × Space3 =>
        Set.indicator (cell k j) (fun _ => (u (pt k j) : Space3 → Space3) tx.2) tx.1) μT := by
      have heq : (fun tx : ℝ × Space3 => Set.indicator (cell k j) (fun _ => (u (pt k j) : Space3 → Space3) tx.2) tx.1) =
          Set.indicator ((cell k j) ×ˢ (Set.univ : Set Space3)) (fun tx => (u (pt k j) : Space3 → Space3) tx.2) := by
        ext ⟨s, x⟩; by_cases hs : s ∈ cell k j <;> simp [Set.indicator, hs]
      rw [heq]
      exact (Lp.memLp (u (pt k j))).aestronglyMeasurable.comp_snd.indicator (measurableSet_Ico.prod MeasurableSet.univ)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hdom : Integrable (fun tx : ℝ × Space3 => ‖(u (pt k j) : Space3 → Space3) tx.2‖ ^ 2) μT := by
      have hu2 : Integrable (fun x : Space3 => ‖(u (pt k j) : Space3 → Space3) x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp (u (pt k j))).aestronglyMeasurable).mp (Lp.memLp (u (pt k j)))
      exact (integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioo a b))).mul_prod hu2 |>.congr
        (Filter.Eventually.of_forall fun tx => by simp)
    refine hdom.mono' (hmeas.norm.pow 2) ?_
    filter_upwards with tx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hs : tx.1 ∈ cell k j
    · simp [Set.indicator, hs]
    · simp [Set.indicator, hs]
  let FLp : ℕ → MeasureTheory.Lp Space3 2 μT := fun k => (hF_mem k).toLp (F k)
  have hF_slice : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Ioo a b →
      ∃ j : Fin (N k), (∀ x : Space3, F k (s, x) = (u (pt k j) : Space3 → Space3) x) ∧
        ‖u (pt k j) - u s‖ ≤ ((1 / 2 : ℝ) ^ k) := by
    intro k s hs
    rcases hcell_uniq k hs with ⟨j, hj, huniq⟩
    refine ⟨j, fun x => ?_, ?_⟩
    · dsimp [F]
      rw [Finset.sum_eq_single j]
      · simp [Set.indicator, hj]
      · intro j' _ hne
        have hnot : s ∉ cell k j' := fun h => hne (huniq j' h)
        simp [Set.indicator, hnot]
      · intro h; exact absurd (Finset.mem_univ j) h
    · refine hN_bd k (pt k j) (hpt_mem k j) s (Set.Ioo_subset_Icc_self hs) ?_
      have hdiff : (a + ((j : ℝ) + 1) * (b - a) / (N k : ℝ)) - (a + (j : ℝ) * (b - a) / (N k : ℝ)) =
          (b - a) / (N k : ℝ) := by ring
      dsimp [cell, pt] at hj ⊢
      rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
  have hdiff_sq : ∀ k l : ℕ, ‖FLp k - FLp l‖ ^ 2 ≤ (b - a) * (((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2) := by
    intro k l
    have hsub_mem : MemLp (fun tx => F k tx - F l tx) 2 μT := (hF_mem k).sub (hF_mem l)
    have hsub_int : Integrable (fun tx => ‖F k tx - F l tx‖ ^ 2) μT :=
      (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
    have hnorm_eq : ‖FLp k - FLp l‖ ^ 2 = ∫ tx : ℝ × Space3, ‖F k tx - F l tx‖ ^ 2 ∂μT := by
      have h1 : ‖FLp k - FLp l‖ ^ 2 = ∫ tx : ℝ × Space3, ‖(FLp k - FLp l) tx‖ ^ 2 ∂μT := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (FLp k) (FLp l), (hF_mem k).coeFn_toLp, (hF_mem l).coeFn_toLp] with tx h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [hnorm_eq, integral_prod _ hsub_int]
    have hsec : ∀ s ∈ Set.Ioo a b, ∫ x : Space3, ‖F k (s, x) - F l (s, x)‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2 := by
      intro s hs
      rcases hF_slice k hs with ⟨jk, hFk, hdk⟩
      rcases hF_slice l hs with ⟨jl, hFl, hdl⟩
      have heq_x : (fun x : Space3 => ‖F k (s, x) - F l (s, x)‖ ^ 2) =ᵐ[volume]
          fun x => ‖((u (pt k jk) - u (pt l jl) : L2Field) : Space3 → Space3) x‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (u (pt k jk)) (u (pt l jl))] with x hx
        rw [hFk x, hFl x, hx, Pi.sub_apply]
      rw [integral_congr_ae heq_x]
      have hnsq : ∫ x : Space3, ‖((u (pt k jk) - u (pt l jl) : L2Field) : Space3 → Space3) x‖ ^ 2 =
          ‖u (pt k jk) - u (pt l jl)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
      rw [hnsq]
      have htri : ‖u (pt k jk) - u (pt l jl)‖ ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l := by
        calc ‖u (pt k jk) - u (pt l jl)‖ = ‖(u (pt k jk) - u s) - (u (pt l jl) - u s)‖ := by abel_nf
          _ ≤ ‖u (pt k jk) - u s‖ + ‖u (pt l jl) - u s‖ := norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l := add_le_add hdk hdl
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc ∫ s in Set.Ioo a b, ∫ x : Space3, ‖F k (s, x) - F l (s, x)‖ ^ 2
        ≤ ∫ _ in Set.Ioo a b, ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2 :=
          setIntegral_mono_on hsub_int.integral_prod_left (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo hsec
      _ = (b - a) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_nn, smul_eq_mul]
  have hcauchy : CauchySeq FLp := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlim : Filter.Tendsto (fun k : ℕ => Real.sqrt (b - a) * (2 * (1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa using (h0.const_mul 2).const_mul (Real.sqrt (b - a))
    rcases (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop with ⟨K, hK⟩
    refine ⟨K, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    have h1 := Real.sqrt_le_sqrt (hdiff_sq k l)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hba_nn, Real.sqrt_sq (by positivity)] at h1
    have hle_k : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_of_le_one (by positivity) (by norm_num) hk
    have hle_l : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_of_le_one (by positivity) (by norm_num) hl
    have h2 : Real.sqrt (b - a) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ≤ Real.sqrt (b - a) * (2 * (1 / 2 : ℝ) ^ K) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    exact lt_of_le_of_lt (le_trans h1 h2) (hK K le_rfl)
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨F_lim, hF_lim⟩
  have hsec_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      (fun x : Space3 => (F_lim : ℝ × Space3 → Space3) (s, x)) =ᵐ[volume] (u s : Space3 → Space3) := by
    have hsum_int : ∀ k : ℕ, ‖FLp k - F_lim‖ ^ 2 ≤ (b - a) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      intro k
      have hlim_l : Filter.Tendsto (fun l : ℕ => ‖FLp k - FLp l‖ ^ 2) Filter.atTop (nhds (‖FLp k - F_lim‖ ^ 2)) :=
        ((tendsto_const_nhds.sub hF_lim).norm).pow 2
      have hrhs_l : Filter.Tendsto (fun l : ℕ => (b - a) * (((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) ^ 2))
          Filter.atTop (nhds ((b - a) * ((1 / 2 : ℝ) ^ k) ^ 2)) := by
        have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have h1 : Filter.Tendsto (fun l : ℕ => (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ l) Filter.atTop (nhds ((1 / 2 : ℝ) ^ k)) := by
          simpa using tendsto_const_nhds.add h0
        exact (h1.pow 2).const_mul (b - a)
      exact le_of_tendsto_of_tendsto hlim_l hrhs_l (Filter.Eventually.of_forall fun l => hdiff_sq k l)
    have htsum_fin : ∫⁻ s in Set.Ioo a b, ∑' k : ℕ,
        ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) ≠ ⊤ := by
      have htsum_eq : (∫⁻ s in Set.Ioo a b, ∑' k : ℕ,
          ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)) =
          ∑' k : ℕ, ∫⁻ s in Set.Ioo a b,
            ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) :=
        lintegral_tsum fun k =>
          ((((hF_mem k).sub (Lp.memLp F_lim)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal).lintegral_prod_right'
      rw [htsum_eq]
      have hterm : ∀ k : ℕ, ∫⁻ s in Set.Ioo a b, ∫⁻ x : Space3,
          ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) ≤
          ENNReal.ofReal ((b - a) * ((1 / 4 : ℝ) ^ k)) := by
        intro k
        have hm := (hF_mem k).sub (Lp.memLp F_lim)
        have hint : Integrable (fun tx => ‖F k tx - (F_lim : ℝ × Space3 → Space3) tx‖ ^ 2) μT :=
          (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
        have hlp_eq : ∫⁻ tx, ENNReal.ofReal (‖F k tx - (F_lim : ℝ × Space3 → Space3) tx‖ ^ 2) ∂μT =
            ∫⁻ s in Set.Ioo a b, ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) :=
          lintegral_prod _ (hm.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
        rw [← hlp_eq, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        have heq : ∫ tx, ‖F k tx - (F_lim : ℝ × Space3 → Space3) tx‖ ^ 2 ∂μT = ‖FLp k - F_lim‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (FLp k) F_lim, (hF_mem k).coeFn_toLp] with tx h1 h2
          rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq]
        rw [heq]
        have h4 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [← h4]
        exact ENNReal.ofReal_le_ofReal (hsum_int k)
      have hsumm : Summable (fun k : ℕ => (b - a) * ((1 / 4 : ℝ) ^ k)) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (b - a)
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
        (∑' k : ℕ, ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum fun k =>
        ((((hF_mem k).sub (Lp.memLp F_lim)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal).lintegral_prod_right')
        htsum_fin
    have hF_lim_sec_meas : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
        AEStronglyMeasurable (fun x : Space3 => (F_lim : ℝ × Space3 → Space3) (s, x)) volume := by
      let g_sm := (Lp.memLp F_lim).aestronglyMeasurable.mk (F_lim : ℝ × Space3 → Space3)
      have hsm : StronglyMeasurable g_sm := (Lp.memLp F_lim).aestronglyMeasurable.stronglyMeasurable_mk
      have hae_prod : ∀ᵐ tx ∂μT, (F_lim : ℝ × Space3 → Space3) tx = g_sm tx :=
        (Lp.memLp F_lim).aestronglyMeasurable.ae_eq_mk
      filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with s hs_eq
      exact (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (Filter.EventuallyEq.symm hs_eq)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_fin, hF_lim_sec_meas] with s hs hs_fin hs_meas
    let ak : ℕ → ℝ≥0∞ := fun k => ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)
    have hak_lt : ∀ k : ℕ, ak k ≠ ⊤ := fun k => ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum k) hs_fin)
    have hsumm_r : Summable (fun k : ℕ => (ak k).toReal) :=
      ENNReal.summable_toReal hs_fin.ne
    have hak_tend : Filter.Tendsto (fun k : ℕ => (ak k).toReal) Filter.atTop (nhds 0) :=
      hsumm_r.tendsto_atTop_zero
    have hlim_zero : ∫⁻ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) = 0 := by
      have hle_k : ∀ k : ℕ,
          ∫⁻ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) ≤
            ENNReal.ofReal (2 * (ak k).toReal + 2 * ((1 / 4 : ℝ) ^ k)) := by
        intro k
        rcases hF_slice k hs with ⟨jk, hFk, hdk⟩
        have htri : ∀ x : Space3,
            ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) ≤
              2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) +
              2 * ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) := by
          intro x
          have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          calc ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2)
              ≤ ENNReal.ofReal (2 * ‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2 +
                  2 * ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) := ENNReal.ofReal_le_ofReal (by
                have h1 : ‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ≤
                    ‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ + ‖F k (s, x) - (u s : Space3 → Space3) x‖ := by
                  calc ‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖
                      = ‖(F k (s, x) - (u s : Space3 → Space3) x) - (F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x))‖ := by abel_nf
                    _ ≤ ‖F k (s, x) - (u s : Space3 → Space3) x‖ + ‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ := norm_sub_le _ _
                    _ = _ := add_comm _ _
                nlinarith [sq_nonneg (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ - ‖F k (s, x) - (u s : Space3 → Space3) x‖),
                  norm_nonneg (F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)), norm_nonneg (F k (s, x) - (u s : Space3 → Space3) x),
                  norm_nonneg ((F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x)])
            _ = ENNReal.ofReal (2 * ‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) +
                ENNReal.ofReal (2 * ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) :=
                ENNReal.ofReal_add (by positivity) (by positivity)
            _ = 2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) +
                2 * ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) := by
                rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ← h2eq]
        have hbk : ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) ≤
            ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
          have hsub_int : Integrable (fun x : Space3 => ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) volume := by
            have heq : (fun x : Space3 => ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) =ᵐ[volume]
                fun x => ‖((u (pt k jk) - u s : L2Field) : Space3 → Space3) x‖ ^ 2 := by
              filter_upwards [Lp.coeFn_sub (u (pt k jk)) (u s)] with x hx
              rw [hFk x, hx, Pi.sub_apply]
            exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u (pt k jk) - u s)).aestronglyMeasurable).mp
              (Lp.memLp (u (pt k jk) - u s))).congr heq.symm
          rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
          have heq_int : ∫ x : Space3, ‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2 = ‖u (pt k jk) - u s‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (u (pt k jk)) (u s)] with x hx
            rw [hFk x, hx, Pi.sub_apply, real_inner_self_eq_norm_sq]
          rw [heq_int]
          have h4 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [← h4]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hdk 2)
        have hFk_meas : AEStronglyMeasurable (fun x : Space3 => F k (s, x)) volume := by
          have heq : (fun x : Space3 => F k (s, x)) = (u (pt k jk) : Space3 → Space3) := funext hFk
          rw [heq]; exact (Lp.memLp (u (pt k jk))).aestronglyMeasurable
        have hm1 : AEMeasurable (fun x : Space3 => 2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)) volume :=
          (((hFk_meas.sub hs_meas).norm.pow 2).aemeasurable.ennreal_ofReal).const_mul 2
        calc ∫⁻ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2)
            ≤ ∫⁻ x : Space3, (2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2) +
                2 * ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2)) := lintegral_mono htri
          _ = (∫⁻ x : Space3, 2 * ENNReal.ofReal (‖F k (s, x) - (F_lim : ℝ × Space3 → Space3) (s, x)‖ ^ 2)) +
              (∫⁻ x : Space3, 2 * ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2)) :=
              lintegral_add_left' hm1 _
          _ = 2 * ak k + 2 * ∫⁻ x : Space3, ENNReal.ofReal (‖F k (s, x) - (u s : Space3 → Space3) x‖ ^ 2) := by
              rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
          _ ≤ 2 * ENNReal.ofReal (ak k).toReal + 2 * ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
              rw [ENNReal.ofReal_toReal (hak_lt k)]; gcongr
          _ = ENNReal.ofReal (2 * (ak k).toReal + 2 * ((1 / 4 : ℝ) ^ k)) := by
              have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
              rw [h2eq, ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have htend0 : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (ak k).toReal + 2 * ((1 / 4 : ℝ) ^ k)))
          Filter.atTop (nhds 0) := by
        have hr0 : Filter.Tendsto (fun k : ℕ => 2 * (ak k).toReal + 2 * ((1 / 4 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
          have h1 := hak_tend.const_mul 2
          have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul 2
          simpa using h1.add h2
        have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hr0
        rwa [ENNReal.ofReal_zero] at hcomp
      have hle0 : ∫⁻ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) ≤ 0 :=
        ge_of_tendsto htend0 (Filter.Eventually.of_forall hle_k)
      exact le_antisymm hle0 bot_le
    have hae_zero : ∀ᵐ x : Space3, ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2) = 0 := by
      have hmeas_sec : AEMeasurable (fun x : Space3 => ENNReal.ofReal (‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2)) volume :=
        ((hs_meas.sub (Lp.memLp (u s)).aestronglyMeasurable).norm.pow 2).aemeasurable.ennreal_ofReal
      exact (lintegral_eq_zero_iff' hmeas_sec).mp hlim_zero
    filter_upwards [hae_zero] with x hx
    have hsq0 : ‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ ^ 2 ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hx
    have hnorm0 : ‖(F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x‖ = 0 := by
      nlinarith [norm_nonneg ((F_lim : ℝ × Space3 → Space3) (s, x) - (u s : Space3 → Space3) x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  classical
  let S_good : Set ℝ := { s : ℝ | s ∈ Set.Ioo a b ∧
    (fun x : Space3 => (F_lim : ℝ × Space3 → Space3) (s, x)) =ᵐ[volume] (u s : Space3 → Space3) }
  let u_rep : ℝ → Space3 → Space3 := fun s x =>
    if s ∈ S_good then (F_lim : ℝ × Space3 → Space3) (s, x) else (u s : Space3 → Space3) x
  have hrep_ae : (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) =ᵐ[μT] (F_lim : ℝ × Space3 → Space3) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : { tx : ℝ × Space3 | ¬ u_rep tx.1 tx.2 = (F_lim : ℝ × Space3 → Space3) tx } ⊆
        S_goodᶜ ×ˢ (Set.univ : Set Space3) := by
      intro tx htx
      refine ⟨?_, Set.mem_univ _⟩
      intro hmem; exact htx (by simp [u_rep, hmem])
    have hnull_s : volume.restrict (Set.Ioo a b) S_goodᶜ = 0 := by
      have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), s ∈ S_good := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hsec_ae] with s hs1 hs2
        exact ⟨hs1, hs2⟩
      exact ae_iff.mp hae
    have hnull : (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3) (S_goodᶜ ×ˢ (Set.univ : Set Space3)) = 0 := by
      rw [Measure.prod_prod, hnull_s, zero_mul]
    exact measure_mono_null hsub hnull
  refine ⟨u_rep, (Lp.memLp F_lim).ae_eq hrep_ae.symm, fun s _ => ?_⟩
  by_cases hs : s ∈ S_good
  · simp only [u_rep, hs, ↓reduceIte]; exact hs.2
  · simp only [u_rep, hs, ↓reduceIte]; rfl

set_option maxHeartbeats 600000 in
/-- Explicit 1D smooth nonnegative bump supported in `[1/4, 3/4]` with unit integral. -/
noncomputable def smoothBump1D : ℝ → ℝ :=
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  fun s => (∫ x : ℝ, b x)⁻¹ * b (s - 1 / 2)

lemma smoothBump1D_props :
    ContDiff ℝ ∞ smoothBump1D ∧
    (∀ s : ℝ, 0 ≤ smoothBump1D s) ∧
    (∀ s : ℝ, s ≤ (1 / 4 : ℝ) → smoothBump1D s = 0) ∧
    (∀ s : ℝ, (3 / 4 : ℝ) ≤ s → smoothBump1D s = 0) ∧
    (∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s = 1) ∧
    (∫ s : ℝ, smoothBump1D s = 1) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hb_int : Integrable (b : ℝ → ℝ) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hb_pos : 0 < ∫ x : ℝ, b x := by
    have hball_pos : 0 < (volume (Metric.ball (0 : ℝ) (1 / 8))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
    have hle : ∫ x in Metric.ball (0 : ℝ) (1 / 8), (1 : ℝ) ≤ ∫ x : ℝ, b x := by
      have h1 : ∫ x in Metric.ball (0 : ℝ) (1 / 8), (1 : ℝ) =
          ∫ x in Metric.ball (0 : ℝ) (1 / 8), b x := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        exact (b.one_of_mem_closedBall (Metric.ball_subset_closedBall (by simpa [b] using hx))).symm
      rw [h1]
      exact setIntegral_le_integral hb_int (Filter.Eventually.of_forall b.nonneg')
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hle
    linarith
  have hdef : smoothBump1D = fun s => (∫ x : ℝ, b x)⁻¹ * b (s - 1 / 2) := rfl
  have hsm : ContDiff ℝ ∞ smoothBump1D := by
    rw [hdef]; exact contDiff_const.mul (b.contDiff.comp (contDiff_id.sub contDiff_const))
  have hnn : ∀ s : ℝ, 0 ≤ smoothBump1D s := fun s => by
    rw [hdef]; exact mul_nonneg (inv_nonneg.mpr hb_pos.le) (b.nonneg' _)
  have hzero_le : ∀ s : ℝ, s ≤ (1 / 4 : ℝ) → smoothBump1D s = 0 := fun s hs => by
    rw [hdef]; dsimp only
    have hdist : b.rOut ≤ dist (s - 1 / 2) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos (by linarith)]; dsimp [b]; linarith
    rw [b.zero_of_le_dist hdist, mul_zero]
  have hzero_ge : ∀ s : ℝ, (3 / 4 : ℝ) ≤ s → smoothBump1D s = 0 := fun s hs => by
    rw [hdef]; dsimp only
    have hdist : b.rOut ≤ dist (s - 1 / 2) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; dsimp [b]; linarith
    rw [b.zero_of_le_dist hdist, mul_zero]
  have hint_full : ∫ s : ℝ, smoothBump1D s = 1 := by
    rw [hdef, integral_const_mul, integral_sub_right_eq_self]
    exact inv_mul_cancel₀ hb_pos.ne'
  have hint_Ioo : ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s = 1 := by
    rw [← hint_full]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs
      rcases hs with h1 | h2
      · exact hzero_le s (by linarith)
      · exact hzero_ge s (by linarith)
  exact ⟨hsm, hnn, hzero_le, hzero_ge, hint_Ioo, hint_full⟩

/-- Smooth 1D step function: `0` on `(-∞, 1/4]`, `1` on `[3/4, ∞)`, values in `[0, 1]`,
with derivative `smoothBump1D`. -/
noncomputable def smoothStep (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, smoothBump1D s

lemma smoothStep_props :
    ContDiff ℝ ∞ smoothStep ∧
    (∀ t : ℝ, HasDerivAt smoothStep (smoothBump1D t) t) ∧
    (∀ t : ℝ, t ≤ (1 / 4 : ℝ) → smoothStep t = 0) ∧
    (∀ t : ℝ, (3 / 4 : ℝ) ≤ t → smoothStep t = 1) ∧
    (∀ t : ℝ, 0 ≤ smoothStep t ∧ smoothStep t ≤ 1) := by
  rcases smoothBump1D_props with ⟨hsm, hnn, hzl, hzg, hIoo, _⟩
  have hderiv : ∀ t : ℝ, HasDerivAt smoothStep (smoothBump1D t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hsm.continuous.intervalIntegrable 0 t)
      (hsm.continuous.stronglyMeasurableAtFilter _ _) hsm.continuous.continuousAt
  have hcontDiff : ContDiff ℝ ∞ smoothStep := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    have heq : deriv smoothStep = smoothBump1D := funext fun t => (hderiv t).deriv
    rwa [heq]
  have hzero : ∀ t : ℝ, t ≤ (1 / 4 : ℝ) → smoothStep t = 0 := fun t ht => by
    unfold smoothStep
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      have hs_le : s ≤ 1 / 4 := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hs; linarith [hs.2]
        · rw [Set.uIcc_of_ge ht0] at hs; linarith [hs.2]
      exact hzl s hs_le]
    exact intervalIntegral.integral_zero
  have hone : ∀ t : ℝ, (3 / 4 : ℝ) ≤ t → smoothStep t = 1 := fun t ht => by
    unfold smoothStep
    have hsplit : ∫ s in (0 : ℝ)..t, smoothBump1D s =
        (∫ s in (0 : ℝ)..1, smoothBump1D s) + (∫ s in (1 : ℝ)..t, smoothBump1D s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hsm.continuous.intervalIntegrable 0 1) (hsm.continuous.intervalIntegrable 1 t)).symm
    rw [hsplit, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hIoo]
    have hrem : ∫ s in (1 : ℝ)..t, smoothBump1D s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
        have hs_ge : 3 / 4 ≤ s := by
          rcases le_total 1 t with h1t | ht1
          · rw [Set.uIcc_of_le h1t] at hs; linarith [hs.1]
          · rw [Set.uIcc_of_ge ht1] at hs; linarith [hs.1]
        exact hzg s hs_ge]
      exact intervalIntegral.integral_zero
    rw [hrem, add_zero]
  have hbd : ∀ t : ℝ, 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := fun t => by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hzero t (by linarith)]; norm_num
    · have h1 : 0 ≤ smoothStep t := by
        unfold smoothStep
        rw [intervalIntegral.integral_of_le ht0.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s _ => hnn s
      have h2 : smoothStep t ≤ 1 := by
        rcases le_or_gt t 1 with ht1 | ht1
        · unfold smoothStep
          rw [intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo, ← hIoo]
          exact setIntegral_mono_set (hsm.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
            (Filter.Eventually.of_forall hnn)
            (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_right ht1))
        · rw [hone t (by linarith)]
      exact ⟨h1, h2⟩
  exact ⟨hcontDiff, hderiv, hzero, hone, hbd⟩

/-- Right-sided 1D bump approximation of evaluation at `t0`:
`∫_{t0}^{t0 + δ} δ⁻¹ smoothBump1D ((t - t0) / δ) * f t → f t0` as `δ ↓ 0`. -/
lemma bump1D_eval_right_tendsto {f : ℝ → ℝ} {t0 r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Set.Icc t0 (t0 + r))) :
    Filter.Tendsto (fun δ : ℝ =>
      ∫ t in Set.Ioo t0 (t0 + δ), δ⁻¹ * smoothBump1D ((t - t0) / δ) * f t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f t0)) := by
  rcases smoothBump1D_props with ⟨hsm, hnn, _, _, hIoo, _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_at : ContinuousWithinAt f (Set.Ici t0) t0 :=
    (hf t0 ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith : t0 < t0 + r))
  rw [Metric.continuousWithinAt_iff] at hcont_at
  rcases hcont_at (ε / 2) (half_pos hε) with ⟨η, hη, hη_bd⟩
  have hmin_pos : 0 < min r η := lt_min hr hη
  filter_upwards [Ioo_mem_nhdsGT hmin_pos] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_r : δ < r := lt_of_lt_of_le hδ.2 (min_le_left r η)
  have hδ_η : δ < η := lt_of_lt_of_le hδ.2 (min_le_right r η)
  have hcov : ∫ t in Set.Ioo t0 (t0 + δ), δ⁻¹ * smoothBump1D ((t - t0) / δ) * f t =
      ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * f (t0 + δ * s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : t0 ≤ t0 + δ),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have htr := intervalIntegral.integral_comp_add_left (fun t : ℝ => δ⁻¹ * smoothBump1D ((t - t0) / δ) * f t) t0 (a := 0) (b := δ)
    simp only [add_zero, add_sub_cancel_left] at htr
    rw [← htr]
    have hassoc : ∫ x in (0 : ℝ)..δ, δ⁻¹ * smoothBump1D (x / δ) * f (t0 + x) =
        δ⁻¹ * ∫ x in (0 : ℝ)..δ, smoothBump1D (x / δ) * f (t0 + x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => mul_assoc _ _ _
    rw [hassoc]
    have hsc := intervalIntegral.integral_comp_mul_left (fun u : ℝ => smoothBump1D (u / δ) * f (t0 + u)) hδ_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsc
    rw [← hsc]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [mul_div_cancel_left₀ s hδ_pos.ne']
  rw [hcov, Real.dist_eq]
  have hf0_eq : f t0 = ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * f t0 := by
    rw [integral_mul_const, hIoo, one_mul]
  have hint1 : IntegrableOn (fun s : ℝ => smoothBump1D s * f (t0 + δ * s)) (Set.Ioo 0 1) := by
    have hc : ContinuousOn (fun s : ℝ => smoothBump1D s * f (t0 + δ * s)) (Set.Icc 0 1) :=
      hsm.continuous.continuousOn.mul (hf.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hbump_Ioo : IntegrableOn smoothBump1D (Set.Ioo 0 1) :=
    hsm.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun s : ℝ => smoothBump1D s * f t0) (Set.Ioo 0 1) :=
    hbump_Ioo.mul_const (f t0)
  rw [hf0_eq, ← integral_sub hint1 hint2]
  have hle : |∫ s in Set.Ioo (0 : ℝ) 1, (smoothBump1D s * f (t0 + δ * s) - smoothBump1D s * f t0)| ≤
      ε / 2 := by
    calc |∫ s in Set.Ioo (0 : ℝ) 1, (smoothBump1D s * f (t0 + δ * s) - smoothBump1D s * f t0)|
        ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |smoothBump1D s * f (t0 + δ * s) - smoothBump1D s * f t0| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * (ε / 2) := by
          refine setIntegral_mono_on (hint1.sub hint2).abs (hbump_Ioo.mul_const _)
            measurableSet_Ioo fun s hs => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hnn s)]
          refine mul_le_mul_of_nonneg_left ?_ (hnn s)
          have hmem : t0 + δ * s ∈ Set.Ici t0 := Set.mem_Ici.mpr (by nlinarith [hs.1, hδ_pos])
          have hdist : dist (t0 + δ * s) t0 < η := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos hδ_pos hs.1)]
            nlinarith [hs.2]
          have := hη_bd hmem hdist
          rw [Real.dist_eq] at this; exact this.le
      _ = ε / 2 := by rw [integral_mul_const, hIoo, one_mul]
  linarith

/-- Left-sided 1D bump approximation of evaluation at `t0`:
`∫_{t0 - δ}^{t0} δ⁻¹ smoothBump1D ((t - (t0 - δ)) / δ) * f t → f t0` as `δ ↓ 0`. -/
lemma bump1D_eval_left_tendsto {f : ℝ → ℝ} {t0 r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Set.Icc (t0 - r) t0)) :
    Filter.Tendsto (fun δ : ℝ =>
      ∫ t in Set.Ioo (t0 - δ) t0, δ⁻¹ * smoothBump1D ((t - (t0 - δ)) / δ) * f t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f t0)) := by
  rcases smoothBump1D_props with ⟨hsm, hnn, _, _, hIoo, _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_at : ContinuousWithinAt f (Set.Iic t0) t0 :=
    (hf t0 ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith : t0 - r < t0))
  rw [Metric.continuousWithinAt_iff] at hcont_at
  rcases hcont_at (ε / 2) (half_pos hε) with ⟨η, hη, hη_bd⟩
  have hmin_pos : 0 < min r η := lt_min hr hη
  filter_upwards [Ioo_mem_nhdsGT hmin_pos] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_r : δ < r := lt_of_lt_of_le hδ.2 (min_le_left r η)
  have hδ_η : δ < η := lt_of_lt_of_le hδ.2 (min_le_right r η)
  have hcov : ∫ t in Set.Ioo (t0 - δ) t0, δ⁻¹ * smoothBump1D ((t - (t0 - δ)) / δ) * f t =
      ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * f (t0 - δ + δ * s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : t0 - δ ≤ t0),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have htr := intervalIntegral.integral_comp_add_left
      (fun t : ℝ => δ⁻¹ * smoothBump1D ((t - (t0 - δ)) / δ) * f t) (t0 - δ) (a := 0) (b := δ)
    simp only [add_zero, sub_add_cancel, add_sub_cancel_left] at htr
    rw [← htr]
    have hassoc : ∫ x in (0 : ℝ)..δ, δ⁻¹ * smoothBump1D (x / δ) * f (t0 - δ + x) =
        δ⁻¹ * ∫ x in (0 : ℝ)..δ, smoothBump1D (x / δ) * f (t0 - δ + x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => mul_assoc _ _ _
    rw [hassoc]
    have hsc := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => smoothBump1D (u / δ) * f (t0 - δ + u)) hδ_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsc
    rw [← hsc]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [mul_div_cancel_left₀ s hδ_pos.ne']
  rw [hcov, Real.dist_eq]
  have hf0_eq : f t0 = ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * f t0 := by
    rw [integral_mul_const, hIoo, one_mul]
  have hint1 : IntegrableOn (fun s : ℝ => smoothBump1D s * f (t0 - δ + δ * s)) (Set.Ioo 0 1) := by
    have hc : ContinuousOn (fun s : ℝ => smoothBump1D s * f (t0 - δ + δ * s)) (Set.Icc 0 1) :=
      hsm.continuous.continuousOn.mul (hf.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hbump_Ioo : IntegrableOn smoothBump1D (Set.Ioo 0 1) :=
    hsm.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun s : ℝ => smoothBump1D s * f t0) (Set.Ioo 0 1) :=
    hbump_Ioo.mul_const (f t0)
  rw [hf0_eq, ← integral_sub hint1 hint2]
  have hle : |∫ s in Set.Ioo (0 : ℝ) 1, (smoothBump1D s * f (t0 - δ + δ * s) - smoothBump1D s * f t0)| ≤
      ε / 2 := by
    calc |∫ s in Set.Ioo (0 : ℝ) 1, (smoothBump1D s * f (t0 - δ + δ * s) - smoothBump1D s * f t0)|
        ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |smoothBump1D s * f (t0 - δ + δ * s) - smoothBump1D s * f t0| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s * (ε / 2) := by
          refine setIntegral_mono_on (hint1.sub hint2).abs (hbump_Ioo.mul_const _)
            measurableSet_Ioo fun s hs => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hnn s)]
          refine mul_le_mul_of_nonneg_left ?_ (hnn s)
          have hmem : t0 - δ + δ * s ∈ Set.Iic t0 := Set.mem_Iic.mpr (by nlinarith [hs.2, hδ_pos])
          have hdist : dist (t0 - δ + δ * s) t0 < η := by
            rw [Real.dist_eq]
            have hneg : t0 - δ + δ * s - t0 < 0 := by nlinarith [hs.2, hδ_pos]
            rw [abs_of_neg hneg]; nlinarith [hs.1]
          have := hη_bd hmem hdist
          rw [Real.dist_eq] at this; exact this.le
      _ = ε / 2 := by rw [integral_mul_const, hIoo, one_mul]
  linarith

/-- Scaling a space-time vector test `η` by a smooth function of time `χ : ℝ → ℝ`:
exact formulas for `timeDerivVec`, `laplacianVec`, `partialDerivScalar`, `divVec`. -/
lemma test_smul_time_derivs {χ : ℝ → ℝ} {η : ℝ × Space3 → Space3}
    (hχ : ContDiff ℝ ∞ χ) (hη : ContDiff ℝ ∞ η) (q : ℝ) (x : Space3) :
    timeDerivVec (fun tx : ℝ × Space3 => χ tx.1 • η tx) q x =
      deriv χ q • η (q, x) + χ q • timeDerivVec η q x ∧
    laplacianVec (fun y => χ q • η (q, y)) x = χ q • laplacianVec (fun y => η (q, y)) x ∧
    (∀ i k : Fin 3, partialDerivScalar k (fun y => (χ q • η (q, y)) i) x =
      χ q * partialDerivScalar k (fun y => η (q, y) i) x) ∧
    divVec (fun y => χ q • η (q, y)) x = χ q * divVec (fun y => η (q, y)) x := by
  have h1 : timeDerivVec (fun tx : ℝ × Space3 => χ tx.1 • η tx) q x =
      deriv χ q • η (q, x) + χ q • timeDerivVec η q x := by
    unfold timeDerivVec
    have hd1 : HasDerivAt χ (deriv χ q) q := (hχ.differentiable (by simp) q).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => η (s, x)) (deriv (fun s : ℝ => η (s, x)) q) q :=
      ((hη.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q).hasDerivAt
    rw [add_comm]
    exact (hd1.smul hd2).deriv
  have hpd_const : ∀ (f : Space3 → ℝ) (k : Fin 3) (y : Space3), ContDiff ℝ ∞ f →
      partialDerivScalar k (fun z => χ q * f z) y = χ q * partialDerivScalar k f y := by
    intro f k y hf
    unfold partialDerivScalar
    have hfd := ((hf.differentiable (by simp) y).hasFDerivAt.const_mul (χ q)).fderiv
    rw [hfd]; rfl
  have h3 : ∀ i k : Fin 3, partialDerivScalar k (fun y => (χ q • η (q, y)) i) x =
      χ q * partialDerivScalar k (fun y => η (q, y) i) x := fun i k => by
    have hηi : ContDiff ℝ ∞ (fun y : Space3 => η (q, y) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη.comp (contDiff_const.prodMk contDiff_id))
    simpa [PiLp.smul_apply, smul_eq_mul] using hpd_const (fun y => η (q, y) i) k x hηi
  have h2 : laplacianVec (fun y => χ q • η (q, y)) x = χ q • laplacianVec (fun y => η (q, y)) x := by
    ext i
    change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => (χ q • η (q, y)) i) z) x =
      χ q * ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η (q, y) i) z) x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hηi : ContDiff ℝ ∞ (fun y : Space3 => η (q, y) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη.comp (contDiff_const.prodMk contDiff_id))
    have hinner : (fun z : Space3 => partialDerivScalar k (fun y => (χ q • η (q, y)) i) z) =
        fun z => χ q * partialDerivScalar k (fun y => η (q, y) i) z := funext fun z => by
      simpa [PiLp.smul_apply, smul_eq_mul] using hpd_const (fun y => η (q, y) i) k z hηi
    rw [hinner]
    have hdk : ContDiff ℝ ∞ (fun z : Space3 => partialDerivScalar k (fun y => η (q, y) i) z) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hηi.fderiv_right (by simp))
    exact hpd_const _ k x hdk
  have h4 : divVec (fun y => χ q • η (q, y)) x = χ q * divVec (fun y => η (q, y)) x := by
    unfold divVec; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h3 i i
  exact ⟨h1, h2, h3, h4⟩

/-- Time-window distributional pairing identity: on `[a, b]`, for any `C([a, b]; H)` weak
solution `(u, F, p)` of `∂_t u - Δu + div F + ∇p = 0` (`F, p ∈ L²((a, b) × ℝ³)`) and any
smooth compact spatial test `η`, for all `s ≤ t` in `[a, b]`:
`⟨u(t), η⟩ - ⟨u(s), η⟩ = ∫_s^t ∫ (⟨u, Δ η⟩ + ∑ F_{ik} ∂_k η_i + p div η)`. -/
lemma time_window_pairing_identity {a b : ℝ} (hab : a < b)
    (u : ℝ → EnergySpace) (hu_cont : ContinuousOn u (Set.Icc a b))
    (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (hF_mem : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (p : ℝ → Space3 → ℝ)
    (hp_mem : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)))
    (hdist : ∀ Ψ : ℝ × Space3 → Space3,
      ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      tsupport Ψ ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3) →
      ∫ q in Set.Ioo a b, ∫ x : Space3,
        (-inner ℝ ((u q).1 x) (timeDerivVec Ψ q x + laplacianVec (fun y => Ψ (q, y)) x)
          - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => Ψ (q, y) i) x
          - p q x * divVec (fun y => Ψ (q, y)) x) = 0)
    (η : Space3 → Space3) (hη : IsSmoothCompactVec η)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    (∫ x : Space3, inner ℝ ((u t).1 x) (η x)) - (∫ x : Space3, inner ℝ ((u s).1 x) (η x)) =
      ∫ q in Set.Ioo s t, ∫ x : Space3,
        (inner ℝ ((u q).1 x) (laplacianVec η x)
          + ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x
          + p q x * divVec η x) := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let μ_st : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  rcases exists_joint_measurable_rep_of_continuousOn hab (continuous_subtype_val.comp_continuousOn hu_cont) with
    ⟨u_rep, hu_rep_mem, hu_rep_ae'⟩
  have hu_rep_ae : ∀ s ∈ Set.Icc a b, u_rep s =ᵐ[volume] ((u s).1 : Space3 → Space3) := hu_rep_ae'
  have hu_rep_meas := hu_rep_mem.aestronglyMeasurable
  rcases isCompact_Icc.exists_bound_of_continuousOn hu_cont with ⟨Mu0, hMu0⟩
  have hu_memLp : MemLp (fun tx : ℝ × Space3 => u_rep tx.1 tx.2) 2 μ_st := by
    refine (memLp_two_iff_integrable_sq_norm hu_rep_meas).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖u_rep tx.1 tx.2‖ ^ 2) μ_st :=
      hu_rep_meas.norm.pow 2
    rw [integrable_prod_iff hms]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
               exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u q).1).aestronglyMeasurable).mp
                 (Lp.memLp (u q).1)).congr (by filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx]), ?_⟩
    refine (integrableOn_const (C := (max Mu0 0) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hms.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnn : (fun x : Space3 => ‖‖u_rep q x‖ ^ 2‖) = fun x => ‖u_rep q x‖ ^ 2 := by
      ext x; exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn]
    have heq : ∫ x : Space3, ‖u_rep q x‖ ^ 2 = ‖(u q).1‖ ^ 2 := by
      rw [← l2_norm_sq_eq (u q).1]
      exact integral_congr_ae (by filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx])
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hMu0 q (Set.Ioo_subset_Icc_self hq)) (le_max_left _ _)) 2
  have hη_L2 : MemLp η 2 volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
  have hpd_sm : ∀ (f : Space3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun y => partialDerivScalar k f y) := fun f k hf_s =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf_s.fderiv_right (by simp))
  have hpd_supp : ∀ (f : Space3 → ℝ) (k : Fin 3), HasCompactSupport f →
      HasCompactSupport (fun y => partialDerivScalar k f y) := fun f k hf_s => by
    refine HasCompactSupport.of_support_subset_isCompact hf_s.isCompact fun x hx => ?_
    by_contra hnot
    have h0 : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (by simp [partialDerivScalar, h0.fderiv_eq])
  have hη_pd_mem : ∀ i k : Fin 3, MemLp (fun x : Space3 => partialDerivScalar k (fun y => η y i) x) 2 volume := by
    intro i k
    have hi_sm : ContDiff ℝ ∞ (fun y : Space3 => η y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1
    have hi_supp : HasCompactSupport (fun y : Space3 => η y i) := hη.2.comp_left (g := fun v : Space3 => v i) (by simp)
    exact (hpd_sm _ k hi_sm).continuous.memLp_of_hasCompactSupport (hpd_supp _ k hi_supp)
  have hη_div_mem : MemLp (divVec η) 2 volume := memLp_finsetSum Finset.univ fun i _ => hη_pd_mem i i
  have hη_lap_mem : MemLp (laplacianVec η) 2 volume := by
    have hsm_lap : ContDiff ℝ ∞ (laplacianVec η) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      have hi_sm : ContDiff ℝ ∞ (fun y : Space3 => η y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη.1
      change ContDiff ℝ ∞ (fun x => ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η y i) z) x)
      exact ContDiff.sum fun k _ => hpd_sm _ k (hpd_sm _ k hi_sm)
    have hsupp : HasCompactSupport (laplacianVec η) := by
      refine HasCompactSupport.of_support_subset_isCompact hη.2.isCompact fun x hx => ?_
      by_contra hnot
      have h0 : η =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply hx; ext i
      change ∑ k : Fin 3, partialDerivScalar k (fun z => partialDerivScalar k (fun y => η y i) z) x = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz1 : (fun z : Space3 => partialDerivScalar k (fun y => η y i) z) =ᶠ[𝓝 x] 0 := by
        filter_upwards [h0.eventually_nhds] with z hz
        have hc : (fun y : Space3 => η y i) =ᶠ[𝓝 z] 0 := hz.mono fun y hy => by
          simpa using congrArg (fun v : Space3 => v i) hy
        simp [partialDerivScalar, hc.fderiv_eq]
      rw [partialDerivScalar, hz1.fderiv_eq]; simp
    exact hsm_lap.continuous.memLp_of_hasCompactSupport hsupp
  have hlift_vec : ∀ (v : Space3 → Space3), MemLp v 2 volume → MemLp (fun tx : ℝ × Space3 => v tx.2) 2 μ_st := by
    intro v hv
    refine (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable.comp_snd).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖v tx.2‖ ^ 2) μ_st :=
      (hv.aestronglyMeasurable.comp_snd).norm.pow 2
    rw [integrable_prod_iff hms]
    have hv_sq : Integrable (fun x : Space3 => ‖v x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    exact ⟨Filter.Eventually.of_forall fun _ => hv_sq,
      integrableOn_const (C := ∫ x : Space3, ‖‖v x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
  have hlift_real : ∀ (v : Space3 → ℝ), MemLp v 2 volume → MemLp (fun tx : ℝ × Space3 => v tx.2) 2 μ_st := by
    intro v hv
    refine (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable.comp_snd).mpr ?_
    have hms : AEStronglyMeasurable (fun tx : ℝ × Space3 => ‖v tx.2‖ ^ 2) μ_st :=
      (hv.aestronglyMeasurable.comp_snd).norm.pow 2
    rw [integrable_prod_iff hms]
    have hv_sq : Integrable (fun x : Space3 => ‖v x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    exact ⟨Filter.Eventually.of_forall fun _ => hv_sq,
      integrableOn_const (C := ∫ x : Space3, ‖‖v x‖ ^ 2‖) (hs := measure_Ioo_lt_top.ne)⟩
  let f : ℝ → ℝ := fun q => ∫ x : Space3, inner ℝ ((u q).1 x) (η x)
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    have heq : f = fun q => inner ℝ (u q).1 (hη_L2.toLp η) := funext fun q => by
      dsimp [f]; rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hη_L2.coeFn_toLp] with x hx; rw [hx, real_inner_comm]
    rw [heq]
    exact (continuous_subtype_val.comp_continuousOn hu_cont).inner continuousOn_const
  let g : ℝ → ℝ := fun q => ∫ x : Space3,
    (inner ℝ ((u q).1 x) (laplacianVec η x)
      + ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x
      + p q x * divVec η x)
  have hg_prod_int : Integrable (fun tx : ℝ × Space3 =>
      inner ℝ (u_rep tx.1 tx.2) (laplacianVec η tx.2)
        + ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2
        + p tx.1 tx.2 * divVec η tx.2) μ_st := by
    have h1 : Integrable (fun tx : ℝ × Space3 => inner ℝ (u_rep tx.1 tx.2) (laplacianVec η tx.2)) μ_st :=
      (L2.integrable_inner (hu_memLp.toLp _) ((hlift_vec _ hη_lap_mem).toLp _)).congr (by
        filter_upwards [hu_memLp.coeFn_toLp, (hlift_vec _ hη_lap_mem).coeFn_toLp] with tx h1 h2
        rw [h1, h2, real_inner_comm])
    have h2 : Integrable (fun tx : ℝ × Space3 =>
        ∑ i : Fin 3, ∑ k : Fin 3, F tx.1 tx.2 i k * partialDerivScalar k (fun y => η y i) tx.2) μ_st :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (hF_mem i k).integrable_mul (hlift_real _ (hη_pd_mem i k))
    have h3 : Integrable (fun tx : ℝ × Space3 => p tx.1 tx.2 * divVec η tx.2) μ_st :=
      hp_mem.integrable_mul (hlift_real _ hη_div_mem)
    exact (h1.add h2).add h3
  have hg_slice_int : ∀ᵐ q ∂(volume.restrict (Set.Ioo a b)),
      Integrable (fun x : Space3 =>
        inner ℝ ((u q).1 x) (laplacianVec η x)
          + ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x
          + p q x * divVec η x) volume := by
    filter_upwards [hg_prod_int.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with q hqi hq
    exact hqi.congr (by filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx])
  have hg_int : IntegrableOn g (Set.Ioo a b) := by
    refine hg_prod_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    refine integral_congr_ae ?_
    filter_upwards [hu_rep_ae q (Set.Ioo_subset_Icc_self hq)] with x hx; rw [hx]
  have hg_int_st : IntegrableOn g (Set.Ioo s t) :=
    hg_int.mono_set (Set.Ioo_subset_Ioo hs.1 ht.2)
  rcases smoothStep_props with ⟨hstep_sm, hstep_d, hstep_0, hstep_1, hstep_bd⟩
  rcases smoothBump1D_props with ⟨hbump_sm, hbump_nn, hbump_zl, hbump_zg, _, _⟩
  let δ : ℕ → ℝ := fun n => (t - s) / (2 * ((n : ℝ) + 2))
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ_lt : ∀ n : ℕ, 2 * δ n < t - s := fun n => by
    dsimp [δ]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 2 * ((t - s) / (2 * ((n : ℝ) + 2))) = (t - s) / ((n : ℝ) + 2) := by field_simp [hpos.ne']
    rw [h1, div_lt_iff₀ hpos]; nlinarith
  let χ : ℕ → ℝ → ℝ := fun n q =>
    smoothStep ((q - s) / δ n) * (1 - smoothStep ((q - (t - δ n)) / δ n))
  have hχ_eq : ∀ n : ℕ,
      (∫ q in Set.Ioo s (s + δ n), (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q) -
      (∫ q in Set.Ioo (t - δ n) t, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) +
      (∫ q in Set.Ioo s t, χ n q * g q) = 0 := by
    intro n
    have hχ_sm : ContDiff ℝ ∞ (χ n) :=
      (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
        (contDiff_const.sub (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
    have hχ_deriv : ∀ q : ℝ, deriv (χ n) q =
        (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) - (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) := by
      intro q
      have hd1 : HasDerivAt (fun r : ℝ => smoothStep ((r - s) / δ n))
          (smoothBump1D ((q - s) / δ n) * (1 / δ n)) q := by
        have hlin : HasDerivAt (fun r : ℝ => (r - s) / δ n) (1 / δ n) q :=
          ((hasDerivAt_id q).sub_const s).div_const (δ n)
        exact (hstep_d ((q - s) / δ n)).comp q hlin
      have hd2 : HasDerivAt (fun r : ℝ => 1 - smoothStep ((r - (t - δ n)) / δ n))
          (-(smoothBump1D ((q - (t - δ n)) / δ n) * (δ n)⁻¹)) q := by
        have hlin : HasDerivAt (fun r : ℝ => (r - (t - δ n)) / δ n) (1 / δ n) q :=
          ((hasDerivAt_id q).sub_const (t - δ n)).div_const (δ n)
        have hsub := (hasDerivAt_const q (1 : ℝ)).sub ((hstep_d ((q - (t - δ n)) / δ n)).comp q hlin)
        have hfun : ((fun _ : ℝ => (1 : ℝ)) - smoothStep ∘ fun r : ℝ => (r - (t - δ n)) / δ n) =
            fun r : ℝ => 1 - smoothStep ((r - (t - δ n)) / δ n) := rfl
        rw [hfun] at hsub
        exact hsub.congr_deriv (by ring)
      have hprod := (hd1.mul hd2).deriv
      change deriv (χ n) q = _
      have hprod' : deriv (χ n) q =
          smoothBump1D ((q - s) / δ n) * (1 / δ n) * (1 - smoothStep ((q - (t - δ n)) / δ n)) +
          smoothStep ((q - s) / δ n) * -(smoothBump1D ((q - (t - δ n)) / δ n) * (δ n)⁻¹) := hprod
      rw [hprod']
      have hterm1 : smoothBump1D ((q - s) / δ n) * (1 / δ n) * (1 - smoothStep ((q - (t - δ n)) / δ n)) =
          (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) := by
        by_cases hge : (3 / 4 : ℝ) ≤ (q - s) / δ n
        · rw [hbump_zg _ hge]; ring
        · push Not at hge
          have hq_lt : q < s + (3 / 4 : ℝ) * δ n := by
            have := (div_lt_iff₀ (hδ_pos n)).mp hge; linarith
          have hle2 : (q - (t - δ n)) / δ n ≤ 1 / 4 := by
            rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_lt n, hδ_pos n]
          rw [hstep_0 _ hle2]; ring
      have hterm2 : smoothStep ((q - s) / δ n) * -(smoothBump1D ((q - (t - δ n)) / δ n) * (δ n)⁻¹) =
          -((δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n)) := by
        by_cases hle : (q - (t - δ n)) / δ n ≤ (1 / 4 : ℝ)
        · rw [hbump_zl _ hle]; ring
        · push Not at hle
          have hq_gt : t - (3 / 4 : ℝ) * δ n < q := by
            have := (lt_div_iff₀ (hδ_pos n)).mp hle; linarith
          have hge1 : (3 / 4 : ℝ) ≤ (q - s) / δ n := by
            rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_lt n, hδ_pos n]
          rw [hstep_1 _ hge1]; ring
      rw [hterm1, hterm2]; ring
    have hχ_zero_out : ∀ q : ℝ, q ∉ Set.Icc (s + δ n / 4) (t - δ n / 4) → χ n q = 0 := by
      intro q hq
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq
      dsimp [χ]
      rcases hq with h1 | h2
      · have : (q - s) / δ n ≤ 1 / 4 := by rw [div_le_iff₀ (hδ_pos n)]; linarith
        rw [hstep_0 _ this, zero_mul]
      · have : 3 / 4 ≤ (q - (t - δ n)) / δ n := by rw [le_div_iff₀ (hδ_pos n)]; linarith
        rw [hstep_1 _ this, sub_self, mul_zero]
    let Ψ : ℝ × Space3 → Space3 := fun tx => χ n tx.1 • η tx.2
    have hΨ_sm : ContDiff ℝ ∞ Ψ := (hχ_sm.comp contDiff_fst).smul (hη.1.comp contDiff_snd)
    have hΨ_tsupp : tsupport Ψ ⊆ Set.Icc (s + δ n / 4) (t - δ n / 4) ×ˢ tsupport η := by
      refine closure_minimal ?_ (isClosed_Icc.prod (isClosed_tsupport η))
      rintro ⟨q, x⟩ hqx
      refine ⟨?_, subset_tsupport η ?_⟩
      · by_contra hnot; exact hqx (by simp [Ψ, hχ_zero_out q hnot])
      · intro hx0; exact hqx (by simp [Ψ, hx0])
    have hΨ_supp : HasCompactSupport Ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hη.2.isCompact)
        (Set.Subset.trans (subset_tsupport Ψ) hΨ_tsupp)
    have hΨ_in_ab : tsupport Ψ ⊆ Set.Ioo a b ×ˢ Set.univ := fun tx htx => by
      have hm := (hΨ_tsupp htx).1
      exact ⟨⟨by linarith [hs.1, hδ_pos n, hm.1], by linarith [ht.2, hδ_pos n, hm.2]⟩, Set.mem_univ _⟩
    have h0 := hdist Ψ hΨ_sm hΨ_supp hΨ_in_ab
    have hrew_ae : ∀ᵐ q ∂(volume.restrict (Set.Ioo a b)),
        (∫ x : Space3,
          (-inner ℝ ((u q).1 x) (timeDerivVec Ψ q x + laplacianVec (fun y => Ψ (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => Ψ (q, y) i) x
            - p q x * divVec (fun y => Ψ (q, y)) x)) =
        -(deriv (χ n) q * f q + χ n q * g q) := by
      filter_upwards [hg_slice_int] with q hgq
      have hf_int_q : Integrable (fun x : Space3 => inner ℝ ((u q).1 x) (η x)) volume :=
        (L2.integrable_inner (u q).1 (hη_L2.toLp η)).congr (by
          filter_upwards [hη_L2.coeFn_toLp] with x hx; rw [hx, real_inner_comm])
      have hpt : ∀ x : Space3,
          -inner ℝ ((u q).1 x) (timeDerivVec Ψ q x + laplacianVec (fun y => Ψ (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => Ψ (q, y) i) x
            - p q x * divVec (fun y => Ψ (q, y)) x =
          -(deriv (χ n) q * inner ℝ ((u q).1 x) (η x) +
            χ n q * (inner ℝ ((u q).1 x) (laplacianVec η x)
              + ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x
              + p q x * divVec η x)) := fun x => by
        have hη_st : ContDiff ℝ ∞ (fun tx : ℝ × Space3 => η tx.2) := hη.1.comp contDiff_snd
        have h := test_smul_time_derivs hχ_sm hη_st q x
        have htd0 : timeDerivVec (fun tx : ℝ × Space3 => η tx.2) q x = 0 := by
          unfold timeDerivVec; exact deriv_const q (η x)
        rcases h with ⟨h1, h2, h3, h4⟩
        rw [htd0, smul_zero, add_zero] at h1
        change -inner ℝ ((u q).1 x) (timeDerivVec (fun tx : ℝ × Space3 => χ n tx.1 • η tx.2) q x +
            laplacianVec (fun y => χ n q • η y) x) - _ - _ = _
        rw [h1, h2, inner_add_right, real_inner_smul_right, real_inner_smul_right, h4]
        have hsum : ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => (χ n q • η y) i) x =
            χ n q * ∑ i : Fin 3, ∑ k : Fin 3, F q x i k * partialDerivScalar k (fun y => η y i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [h3 i k]; ring
        rw [hsum]; ring
      simp_rw [hpt, integral_neg]
      rw [integral_add (hf_int_q.const_mul _) (hgq.const_mul _), integral_const_mul, integral_const_mul]
    rw [integral_congr_ae hrew_ae, integral_neg, neg_eq_zero] at h0
    have hfa : IntegrableOn (fun q : ℝ => (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q) (Set.Ioo a b) := by
      have hc : ContinuousOn (fun q : ℝ => (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q) (Set.Icc a b) :=
        (continuousOn_const.mul (hbump_sm.continuous.continuousOn.comp
          ((continuousOn_id.sub continuousOn_const).div_const _) fun _ _ => Set.mem_univ _)).mul hf_cont
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hfb : IntegrableOn (fun q : ℝ => (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) (Set.Ioo a b) := by
      have hc : ContinuousOn (fun q : ℝ => (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) (Set.Icc a b) :=
        (continuousOn_const.mul (hbump_sm.continuous.continuousOn.comp
          ((continuousOn_id.sub continuousOn_const).div_const _) fun _ _ => Set.mem_univ _)).mul hf_cont
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hcg : IntegrableOn (fun q : ℝ => χ n q * g q) (Set.Ioo a b) := by
      refine hg_int.norm.mono' ((hχ_sm.continuous.aestronglyMeasurable.restrict).mul hg_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      have hb1 := hstep_bd ((q - s) / δ n)
      have hb2 := hstep_bd ((q - (t - δ n)) / δ n)
      have hχ_bd : 0 ≤ χ n q ∧ χ n q ≤ 1 := ⟨mul_nonneg hb1.1 (by linarith), by nlinarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ_bd.1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hχ_bd.2
    have hfab : IntegrableOn (fun q : ℝ =>
        (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q -
        (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) (Set.Ioo a b) := hfa.sub hfb
    have hsplit : ∀ q : ℝ, deriv (χ n) q * f q + χ n q * g q =
        ((δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q -
          (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) + χ n q * g q := fun q => by
      rw [hχ_deriv q]; ring
    simp_rw [hsplit] at h0
    rw [integral_add hfab hcg, integral_sub hfa hfb] at h0
    -- Restrict each of the 3 integrals from `Ioo a b` to its support subinterval!
    have hr1 : ∫ q in Set.Ioo a b, (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q =
        ∫ q in Set.Ioo s (s + δ n), (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo hs.1 (by linarith [ht.2, hδ_lt n, hδ_pos n]))
        (Filter.Eventually.of_forall fun q hq => ?_)
      simp only [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt] at hq
      rcases hq.2 with h1 | h2
      · rw [hbump_zl _ (by rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_pos n])]; ring
      · rw [hbump_zg _ (by rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_pos n])]; ring
    have hr2 : ∫ q in Set.Ioo a b, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q =
        ∫ q in Set.Ioo (t - δ n) t, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo (by linarith [hs.1, hδ_lt n, hδ_pos n]) ht.2)
        (Filter.Eventually.of_forall fun q hq => ?_)
      simp only [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt] at hq
      rcases hq.2 with h1 | h2
      · rw [hbump_zl _ (by rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_pos n])]; ring
      · rw [hbump_zg _ (by rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_pos n])]; ring
    have hr3 : ∫ q in Set.Ioo a b, χ n q * g q = ∫ q in Set.Ioo s t, χ n q * g q := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
        (Set.Ioo_subset_Ioo hs.1 ht.2)
        (Filter.Eventually.of_forall fun q hq => ?_)
      have hnot : q ∉ Set.Icc (s + δ n / 4) (t - δ n / 4) := fun hm =>
        hq.2 ⟨by linarith [hm.1, hδ_pos n], by linarith [hm.2, hδ_pos n]⟩
      rw [hχ_zero_out q hnot, zero_mul]
    rw [hr1, hr2, hr3] at h0
    exact h0
  -- Pass `n → ∞`!
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hδ_pos⟩
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, one_div, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using this
    have heq : δ = fun (n : ℕ) => ((t - s) / 2) * ((n : ℝ) + 2)⁻¹ := funext fun n => by
      dsimp [δ]; field_simp
    rw [heq]; simpa using h1.const_mul ((t - s) / 2)
  have hlim1 : Filter.Tendsto (fun n : ℕ =>
      ∫ q in Set.Ioo s (s + δ n), (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q)
      Filter.atTop (nhds (f s)) := by
    have hr : 0 < t - s := sub_pos.mpr hst_lt
    have hf_r : ContinuousOn f (Set.Icc s (s + (t - s))) := by
      rw [add_sub_cancel]; exact hf_cont.mono (Set.Icc_subset_Icc hs.1 ht.2)
    exact (bump1D_eval_right_tendsto hr hf_r).comp hδ_tendsto
  have hlim2 : Filter.Tendsto (fun n : ℕ =>
      ∫ q in Set.Ioo (t - δ n) t, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q)
      Filter.atTop (nhds (f t)) := by
    have hr : 0 < t - s := sub_pos.mpr hst_lt
    have hf_l : ContinuousOn f (Set.Icc (t - (t - s)) t) := by
      rw [sub_sub_cancel]; exact hf_cont.mono (Set.Icc_subset_Icc hs.1 ht.2)
    exact (bump1D_eval_left_tendsto hr hf_l).comp hδ_tendsto
  have hlim3 : Filter.Tendsto (fun n : ℕ => ∫ q in Set.Ioo s t, χ n q * g q)
      Filter.atTop (nhds (∫ q in Set.Ioo s t, g q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ‖g q‖) ?_ hg_int_st.norm ?_ ?_
    · intro n
      have hχ_sm : ContDiff ℝ ∞ (χ n) :=
        (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
          (contDiff_const.sub (hstep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
      exact (hχ_sm.continuous.aestronglyMeasurable.restrict).mul hg_int_st.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q _
      have hb1 := hstep_bd ((q - s) / δ n)
      have hb2 := hstep_bd ((q - (t - δ n)) / δ n)
      have hχ_bd : 0 ≤ χ n q ∧ χ n q ≤ 1 := ⟨mul_nonneg hb1.1 (by linarith), by nlinarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ_bd.1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hχ_bd.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have hmin : 0 < min (q - s) (t - q) := lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2)
      have hev := (tendsto_nhdsWithin_iff.mp hδ_tendsto).1.eventually (Iio_mem_nhds hmin)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have h1 : δ n < q - s := lt_of_lt_of_le hn (min_le_left _ _)
      have h2 : δ n < t - q := lt_of_lt_of_le hn (min_le_right _ _)
      have ha1 : (3 / 4 : ℝ) ≤ (q - s) / δ n := by rw [le_div_iff₀ (hδ_pos n)]; linarith [hδ_pos n]
      have ha2 : (q - (t - δ n)) / δ n ≤ 1 / 4 := by rw [div_le_iff₀ (hδ_pos n)]; linarith [hδ_pos n]
      dsimp [χ]; rw [hstep_1 _ ha1, hstep_0 _ ha2]; ring
  have hlim_all := (hlim1.sub hlim2).add hlim3
  have hzero_lim : Filter.Tendsto (fun n : ℕ =>
      (∫ q in Set.Ioo s (s + δ n), (δ n)⁻¹ * smoothBump1D ((q - s) / δ n) * f q) -
      (∫ q in Set.Ioo (t - δ n) t, (δ n)⁻¹ * smoothBump1D ((q - (t - δ n)) / δ n) * f q) +
      (∫ q in Set.Ioo s t, χ n q * g q)) Filter.atTop (nhds 0) := by
    simp_rw [hχ_eq]; exact tendsto_const_nhds
  have heq0 : f s - f t + ∫ q in Set.Ioo s t, g q = 0 := tendsto_nhds_unique hlim_all hzero_lim
  change f t - f s = ∫ q in Set.Ioo s t, g q
  linarith

end NavierStokesPrevalence.LocalEnergy
