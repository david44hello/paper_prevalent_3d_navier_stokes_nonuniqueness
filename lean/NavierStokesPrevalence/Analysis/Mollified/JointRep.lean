-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Space-time slices of square-integrable functions -/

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

end NavierStokesPrevalence.Mollified
