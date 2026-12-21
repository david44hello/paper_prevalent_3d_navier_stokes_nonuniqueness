-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.TextbookInputs
public import NavierStokesPrevalence.Proofs.Section2Cutoff
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31Full
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalBound
public import NavierStokesPrevalence.Proofs.Section4Rescaling
public import NavierStokesPrevalence.Proofs.Section4RescalingB
public import NavierStokesPrevalence.Proofs.Section4Case3Bounds
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Case 3 Rescaled PDE, Joint Riesz Pressure, and Single-Step Bounds -/

/-- Linearity of `ns.rieszPressure` for subtraction on `L²(ℝ³)`. -/
lemma rieszPressure_sub_ae (ns : GeneralMollifiedNSInputs)
    (F₁ F₂ : Space3 → Fin 3 → Fin 3 → ℝ)
    (h1 : ∀ i k : Fin 3, MemLp (fun x : Space3 => F₁ x i k) 2 volume)
    (h2 : ∀ i k : Fin 3, MemLp (fun x : Space3 => F₂ x i k) 2 volume) :
    ns.rieszPressure (fun x i k => F₁ x i k - F₂ x i k) =ᵐ[volume]
      fun x => ns.rieszPressure F₁ x - ns.rieszPressure F₂ x := by
  have hneg : ns.rieszPressure (fun x i k => (-1 : ℝ) * F₂ x i k) =ᵐ[volume]
      fun x => (-1 : ℝ) * ns.rieszPressure F₂ x :=
    ns.rieszPressure_smul (-1) F₂ (fun i k => Or.inl (h2 i k))
  have hadd := ns.rieszPressure_add F₁ (fun x i k => (-1 : ℝ) * F₂ x i k)
    (fun i k => Or.inl (h1 i k)) (fun i k => Or.inl ((h2 i k).const_mul (-1)))
  have heq : (fun x i k => F₁ x i k - F₂ x i k) = (fun x i k => F₁ x i k + (-1 : ℝ) * F₂ x i k) := by
    ext x i k; ring
  rw [heq]
  filter_upwards [hadd, hneg] with x hx1 hx2
  rw [hx1, hx2]; ring

/-- `ns.rieszPressure 0 = 0` a.e. -/
lemma rieszPressure_zero_ae (ns : GeneralMollifiedNSInputs) :
    ns.rieszPressure (fun _ _ _ => (0 : ℝ)) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
  have h0 : ∀ i k : Fin 3, MemLp (fun _ : Space3 => (0 : ℝ)) 2 volume := fun _ _ => MemLp.zero
  have hsm := ns.rieszPressure_smul 0 (fun _ _ _ => (0 : ℝ)) (fun i k => Or.inl (h0 i k))
  have heq : (fun (_ : Space3) (_ _ : Fin 3) => (0 : ℝ) * (0 : ℝ)) = (fun _ _ _ => (0 : ℝ)) := by
    ext; simp
  rw [heq] at hsm
  filter_upwards [hsm] with x hx; simpa using hx

/-- Slicewise a.e. strong measurability from joint a.e. strong measurability on a product measure. -/
lemma ae_slice_aestronglyMeasurable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → β → E} (hf : AEStronglyMeasurable (fun tx : α × β => f tx.1 tx.2) (μ.prod ν)) :
    ∀ᵐ s ∂μ, AEStronglyMeasurable (f s) ν := by
  have h1 := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  filter_upwards [h1] with s hs
  exact (hf.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
    (hs.mono fun _ h => h.symm)

/-- Joint a.e. equality on a product measure from iterated a.e. equality for a.e. strongly measurable functions. -/
lemma ae_eq_prod_of_ae_ae {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f g : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ s ∂μ, ∀ᵐ y ∂ν, f (s, y) = g (s, y)) :
    f =ᵐ[μ.prod ν] g := by
  have hm : AEMeasurable (fun tx : α × β => ‖f tx - g tx‖ₑ) (μ.prod ν) := (hf.sub hg).enorm
  have h0 : ∫⁻ tx : α × β, ‖f tx - g tx‖ₑ ∂(μ.prod ν) = 0 := by
    rw [lintegral_prod _ hm]
    have hslice : (fun s : α => ∫⁻ y : β, ‖f (s, y) - g (s, y)‖ₑ ∂ν) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [h] with s hs
      have h0y : (fun y : β => ‖f (s, y) - g (s, y)‖ₑ) =ᵐ[ν] fun _ => 0 :=
        hs.mono fun y hy => by simp [hy]
      rw [lintegral_congr_ae h0y, lintegral_zero]
    rw [lintegral_congr_ae hslice, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff' hm).mp h0] with tx htx
  exact sub_eq_zero.mp (enorm_eq_zero.mp htx)

set_option maxHeartbeats 600000 in
/-- Given any space-time tensor `F ∈ L²((a, b) × ℝ³)`, constructs a jointly `MemLp 2`
representative `p : ℝ → Space3 → ℝ` of `ns.rieszPressure (F s)` agreeing a.e. in `x`
for a.e. `s ∈ (a, b)` and obeying the space-time Calderón--Zygmund `L²` bound. -/
lemma exists_joint_rieszPressure_L2
    (ns : GeneralMollifiedNSInputs) {a b : ℝ} (hab : a < b)
    (F : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (hF : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k) 2
      ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3))) :
    ∃ p : ℝ → Space3 → ℝ,
      MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2
        ((volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), p s =ᵐ[volume] ns.rieszPressure (F s)) ∧
      ∫ s in Set.Ioo a b, ∫ x : Space3, (p s x) ^ 2 ≤
        ns.C_CZ2 * ∫ s in Set.Ioo a b, ∫ x : Space3, tensorNormSq (F s x) := by
  let μab : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo a b)).prod (volume : Measure Space3)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  -- Step 1: Approximate each `F_{i,k}` in `L²(μab)` by a continuous compactly supported `φ` at scale `2^{-(n+3)}`.
  have happrox_cc : ∀ (n : ℕ) (i k : Fin 3),
      ∃ φ : ℝ × Space3 → ℝ, Continuous φ ∧ HasCompactSupport φ ∧
        eLpNorm (fun tx : ℝ × Space3 => F tx.1 tx.2 i k - φ tx) 2 μab ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 3)) := by
    intro n i k
    let f_ext : ℝ × Space3 → ℝ :=
      Set.indicator (Set.Ioo a b ×ˢ (Set.univ : Set Space3)) (fun tx => F tx.1 tx.2 i k)
    have hprod_eq : μab = (volume : Measure (ℝ × Space3)).restrict (Set.Ioo a b ×ˢ (Set.univ : Set Space3)) := by
      dsimp [μab]
      rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    have hf_ext : MemLp f_ext 2 (volume : Measure (ℝ × Space3)) := by
      rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
      rw [← hprod_eq]; exact hF i k
    have hε_ne : ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 3)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rcases hf_ext.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε_ne with ⟨φ, hφ_supp, hφ_err, hφ_cont, _⟩
    refine ⟨φ, hφ_cont, hφ_supp, ?_⟩
    have hle1 : eLpNorm (fun tx : ℝ × Space3 => f_ext tx - φ tx) 2 μab ≤
        eLpNorm (f_ext - φ) 2 (volume : Measure (ℝ × Space3)) := by
      rw [hprod_eq]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have heq_ae : (fun tx : ℝ × Space3 => F tx.1 tx.2 i k - φ tx) =ᵐ[μab]
        fun tx => f_ext tx - φ tx := by
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with tx htx
      simp [f_ext, htx]
    rw [eLpNorm_congr_ae heq_ae]
    exact le_trans hle1 hφ_err
  choose φ hφ_cont hφ_supp hφ_err using happrox_cc
  -- Step 2: Approximate `φ n i k` by a time-step function `stepF n` on `N n` equal subintervals of `(a, b)`.
  have hstep_exists : ∀ n : ℕ, ∃ N : ℕ, 1 ≤ N ∧
      let cell : Fin N → Set ℝ := fun j =>
        Set.Ico (a + (j : ℝ) * (b - a) / (N : ℝ)) (a + ((j : ℝ) + 1) * (b - a) / (N : ℝ))
      let pt : Fin N → ℝ := fun j => a + (j : ℝ) * (b - a) / (N : ℝ)
      let stepF : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s x i k =>
        ∑ j : Fin N, Set.indicator (cell j) (fun _ => φ n i k (pt j, x)) s
      ∀ i k : Fin 3,
        eLpNorm (fun tx : ℝ × Space3 => φ n i k tx - stepF tx.1 tx.2 i k) 2 μab ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 3)) := by
    intro n
    -- Find a single closed ball `K` containing the compact supports of all 9 functions `φ n i k` and `[a, b]`.
    have hsupp_R : ∀ i k : Fin 3, ∃ R : ℝ, 0 < R ∧ tsupport (φ n i k) ⊆ Metric.closedBall (0 : ℝ × Space3) R := by
      intro i k
      rcases (hφ_supp n i k).isCompact.isBounded.subset_closedBall (0 : ℝ × Space3) with ⟨R, hR⟩
      exact ⟨max R 1, by positivity, Set.Subset.trans hR (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
    choose Rik hRik_pos hRik using hsupp_R
    let R0 : ℝ := (∑ i : Fin 3, ∑ k : Fin 3, Rik i k) + |a| + |b| + 2
    have hR0_pos : 0 < R0 := by
      have : 0 ≤ ∑ i : Fin 3, ∑ k : Fin 3, Rik i k := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hRik_pos _ _).le
      dsimp [R0]; positivity
    have hK_supp : ∀ i k : Fin 3, tsupport (φ n i k) ⊆ Metric.closedBall (0 : ℝ × Space3) R0 := fun i k => by
      refine Set.Subset.trans (hRik i k) (Metric.closedBall_subset_closedBall ?_)
      have h1 : Rik i k ≤ ∑ p : Fin 3, ∑ q : Fin 3, Rik p q :=
        le_trans (Finset.single_le_sum (f := fun q : Fin 3 => Rik i q) (fun _ _ => (hRik_pos i _).le) (Finset.mem_univ k))
          (Finset.single_le_sum (f := fun p : Fin 3 => ∑ q : Fin 3, Rik p q) (fun p _ => Finset.sum_nonneg fun q _ => (hRik_pos p q).le) (Finset.mem_univ i))
      dsimp [R0]; linarith [abs_nonneg a, abs_nonneg b]
    let volB : ℝ := (volume (Metric.ball (0 : Space3) (R0 + 1))).toReal
    have hvolB_nn : 0 ≤ volB := ENNReal.toReal_nonneg
    let η0 : ℝ := ((1 / 2 : ℝ) ^ (n + 3)) / Real.sqrt ((b - a) * (volB + 1))
    have hη0_pos : 0 < η0 := by positivity
    have hunif : ∀ i k : Fin 3, ∃ δ : ℝ, 0 < δ ∧
        ∀ p q : ℝ × Space3, p ∈ Metric.closedBall (0 : ℝ × Space3) (R0 + 2) →
          q ∈ Metric.closedBall (0 : ℝ × Space3) (R0 + 2) → dist p q < δ →
            |φ n i k p - φ n i k q| < η0 := by
      intro i k
      have huc := (isCompact_closedBall (0 : ℝ × Space3) (R0 + 2)).uniformContinuousOn_of_continuous (hφ_cont n i k).continuousOn
      rcases Metric.uniformContinuousOn_iff.mp huc η0 hη0_pos with ⟨δ, hδ, hδ_bd⟩
      exact ⟨δ, hδ, fun p q hp hq hd => by simpa [Real.dist_eq] using hδ_bd p hp q hq hd⟩
    choose δik hδik_pos hδik using hunif
    let δ0 : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 3 × Fin 3 => δik p.1 p.2)
    have hδ0_pos : 0 < δ0 := (Finset.lt_inf'_iff _).mpr fun p _ => hδik_pos p.1 p.2
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((b - a) / δ0)
    let N : ℕ := max N0 1
    have hN_ge1 : 1 ≤ N := le_max_right _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN_ge1)
    have hstep_lt : (b - a) / (N : ℝ) < δ0 := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : (b - a) / δ0 < (N : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left _ _))
      rwa [div_lt_iff₀ hδ0_pos, mul_comm] at h1
    refine ⟨N, hN_ge1, ?_⟩
    dsimp only
    let cell : Fin N → Set ℝ := fun j =>
      Set.Ico (a + (j : ℝ) * (b - a) / (N : ℝ)) (a + ((j : ℝ) + 1) * (b - a) / (N : ℝ))
    let pt : Fin N → ℝ := fun j => a + (j : ℝ) * (b - a) / (N : ℝ)
    let stepF : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s x i k =>
      ∑ j : Fin N, Set.indicator (cell j) (fun _ => φ n i k (pt j, x)) s
    intro i k
    have hcell_uniq : ∀ s ∈ Set.Ioo a b, ∃ j : Fin N, s ∈ cell j ∧ ∀ j' : Fin N, s ∈ cell j' → j' = j := by
      intro s hs
      let q : ℝ := (s - a) * (N : ℝ) / (b - a)
      have hq_nn : 0 ≤ q := by positivity [sub_nonneg.mpr hs.1.le]
      have hq_lt : q < (N : ℝ) := by
        dsimp [q]; rw [div_lt_iff₀ hba_pos]
        have : s - a < b - a := by linarith [hs.2]
        nlinarith
      let j_nat : ℕ := Nat.floor q
      have hj_lt : j_nat < N := by
        rw [← Nat.cast_lt (α := ℝ)]
        exact lt_of_le_of_lt (Nat.floor_le hq_nn) hq_lt
      let j : Fin N := ⟨j_nat, hj_lt⟩
      refine ⟨j, ?_, fun j' hj' => ?_⟩
      · constructor
        · have hfl : (j_nat : ℝ) ≤ q := Nat.floor_le hq_nn
          dsimp [j, q] at hfl ⊢
          rw [le_div_iff₀ hba_pos] at hfl
          have : (j_nat : ℝ) * (b - a) / (N : ℝ) ≤ s - a := by rw [div_le_iff₀ hN_pos]; linarith
          linarith
        · have hfl : q < (j_nat : ℝ) + 1 := Nat.lt_floor_add_one q
          dsimp [j, q] at hfl ⊢
          rw [div_lt_iff₀ hba_pos] at hfl
          have : s - a < ((j_nat : ℝ) + 1) * (b - a) / (N : ℝ) := by rw [lt_div_iff₀ hN_pos]; linarith
          linarith
      · apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (j'.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have h1 : a + ((j'.1 : ℝ) + 1) * (b - a) / (N : ℝ) ≤ a + (j.1 : ℝ) * (b - a) / (N : ℝ) := by
            have := mul_le_mul_of_nonneg_right hle (div_nonneg hba_pos.le hN_pos.le)
            linarith [mul_div_assoc ((j'.1 : ℝ) + 1) (b - a) (N : ℝ), mul_div_assoc (j.1 : ℝ) (b - a) (N : ℝ)]
          have hfl : (j.1 : ℝ) ≤ q := Nat.floor_le hq_nn
          have hs_ge : a + (j.1 : ℝ) * (b - a) / (N : ℝ) ≤ s := by
            dsimp [q] at hfl; rw [le_div_iff₀ hba_pos] at hfl
            have : (j.1 : ℝ) * (b - a) / (N : ℝ) ≤ s - a := by rw [div_le_iff₀ hN_pos]; linarith
            linarith
          linarith [hj'.2]
        · have hle : (j.1 : ℝ) + 1 ≤ (j'.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have h1 : a + ((j.1 : ℝ) + 1) * (b - a) / (N : ℝ) ≤ a + (j'.1 : ℝ) * (b - a) / (N : ℝ) := by
            have := mul_le_mul_of_nonneg_right hle (div_nonneg hba_pos.le hN_pos.le)
            linarith [mul_div_assoc ((j.1 : ℝ) + 1) (b - a) (N : ℝ), mul_div_assoc (j'.1 : ℝ) (b - a) (N : ℝ)]
          have hfl : q < (j.1 : ℝ) + 1 := Nat.lt_floor_add_one q
          have hs_lt : s < a + ((j.1 : ℝ) + 1) * (b - a) / (N : ℝ) := by
            dsimp [q] at hfl; rw [div_lt_iff₀ hba_pos] at hfl
            have : s - a < ((j.1 : ℝ) + 1) * (b - a) / (N : ℝ) := by rw [lt_div_iff₀ hN_pos]; linarith
            linarith
          linarith [hj'.1]
    have hpt_bd : ∀ tx : ℝ × Space3, tx.1 ∈ Set.Ioo a b →
        |φ n i k tx - stepF tx.1 tx.2 i k| ≤
          Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0) tx.2 := by
      intro tx htx
      rcases hcell_uniq tx.1 htx with ⟨j, hj, hj_u⟩
      have hstep_eq : stepF tx.1 tx.2 i k = φ n i k (pt j, tx.2) := by
        dsimp [stepF]
        rw [Finset.sum_eq_single j]
        · simp [Set.indicator, hj]
        · intro j' _ hne
          have hnot : tx.1 ∉ cell j' := fun h => hne (hj_u j' h)
          simp [Set.indicator, hnot]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hstep_eq]
      by_cases hx : tx.2 ∈ Metric.ball (0 : Space3) (R0 + 1)
      · simp only [Set.indicator, hx, ↓reduceIte]
        have hx_le : ‖tx.2‖ ≤ R0 + 1 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
        have htx1_le : |tx.1| ≤ |a| + |b| := by
          rcases le_total 0 tx.1 with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [htx.2, le_abs_self b, abs_nonneg a]
          · rw [abs_of_nonpos h0]; linarith [htx.1, neg_le_abs a, abs_nonneg b]
        have hptj_mem : pt j ∈ Set.Icc a b := by
          have h1 : 0 ≤ (j : ℝ) * (b - a) / (N : ℝ) := by positivity
          have h2 : (j : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
            rw [div_le_iff₀ hN_pos]
            have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr j.isLt.le
            nlinarith
          exact ⟨by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
        have hpt1_le : |pt j| ≤ |a| + |b| := by
          rcases le_total 0 (pt j) with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [hptj_mem.2, le_abs_self b, abs_nonneg a]
          · rw [abs_of_nonpos h0]; linarith [hptj_mem.1, neg_le_abs a, abs_nonneg b]
        have hp1 : tx ∈ Metric.closedBall (0 : ℝ × Space3) (R0 + 2) := by
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
          have hR_ge : |a| + |b| ≤ R0 := by
            have : 0 ≤ ∑ p : Fin 3, ∑ q : Fin 3, Rik p q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hRik_pos _ _).le
            dsimp [R0]; linarith
          exact max_le (by linarith) (by linarith)
        have hp2 : (pt j, tx.2) ∈ Metric.closedBall (0 : ℝ × Space3) (R0 + 2) := by
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
          have hR_ge : |a| + |b| ≤ R0 := by
            have : 0 ≤ ∑ p : Fin 3, ∑ q : Fin 3, Rik p q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hRik_pos _ _).le
            dsimp [R0]; linarith
          exact max_le (by linarith) (by linarith)
        have hdist : dist tx (pt j, tx.2) < δik i k := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          have hsub_nn : 0 ≤ tx.1 - pt j := by dsimp [pt]; linarith [hj.1]
          have hsub_lt : tx.1 - pt j < (b - a) / (N : ℝ) := by
            have h2 := hj.2
            have hring : a + ((j : ℝ) + 1) * (b - a) / (N : ℝ) = pt j + (b - a) / (N : ℝ) := by dsimp [pt]; ring
            linarith
          rw [abs_of_nonneg hsub_nn]
          exact lt_of_lt_of_le (lt_trans hsub_lt hstep_lt) (Finset.inf'_le _ (Finset.mem_univ (i, k)))
        exact (hδik i k tx (pt j, tx.2) hp1 hp2 hdist).le
      · simp only [Set.indicator, hx, ↓reduceIte]
        have hx_ge : R0 + 1 ≤ ‖tx.2‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
        have hnot1 : tx ∉ tsupport (φ n i k) := fun h => by
          have hm := hK_supp i k h
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hm
          linarith [le_max_right ‖tx.1‖ ‖tx.2‖]
        have hnot2 : (pt j, tx.2) ∉ tsupport (φ n i k) := fun h => by
          have hm := hK_supp i k h
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hm
          linarith [le_max_right ‖pt j‖ ‖tx.2‖]
        rw [image_eq_zero_of_notMem_tsupport hnot1, image_eq_zero_of_notMem_tsupport hnot2, sub_self, abs_zero]
    have hdiff_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => φ n i k tx - stepF tx.1 tx.2 i k) μab := by
      refine (hφ_cont n i k).aestronglyMeasurable.sub (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_)
      have h1 : Continuous (fun tx : ℝ × Space3 => φ n i k (pt j, tx.2)) :=
        (hφ_cont n i k).comp (continuous_const.prodMk continuous_snd)
      have hind : (fun tx : ℝ × Space3 => Set.indicator (cell j) (fun _ => φ n i k (pt j, tx.2)) tx.1) =
          Set.indicator (cell j ×ˢ (Set.univ : Set Space3)) (fun tx : ℝ × Space3 => φ n i k (pt j, tx.2)) := by
        ext ⟨s, x⟩; by_cases hs : s ∈ cell j <;> simp [Set.indicator, hs]
      rw [hind]; exact h1.aestronglyMeasurable.indicator (measurableSet_Ico.prod MeasurableSet.univ)
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hdiff_meas, eLpNorm'_eq_lintegral_enorm]
    simp only [ENNReal.toReal_ofNat]
    have hlin_le : ∫⁻ tx : ℝ × Space3, ‖φ n i k tx - stepF tx.1 tx.2 i k‖ₑ ^ (2 : ℝ) ∂μab ≤
        ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 3)) ^ 2) := by
      have hae_le : ∀ᵐ tx ∂μab, ‖φ n i k tx - stepF tx.1 tx.2 i k‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0 ^ 2) tx.2) := by
        have hae_t : ∀ᵐ tx ∂μab, tx.1 ∈ Set.Ioo a b :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hae_t] with tx htx
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt_bd tx htx) 2
        by_cases hx : tx.2 ∈ Metric.ball (0 : Space3) (R0 + 1) <;> simpa [Set.indicator, hx] using h1
      have hprod_eval : ∫⁻ tx : ℝ × Space3,
          ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0 ^ 2) tx.2) ∂μab =
          ENNReal.ofReal ((b - a) * (volB * η0 ^ 2)) := by
        dsimp [μab]
        rw [lintegral_prod_symm (fun tx : ℝ × Space3 => ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0 ^ 2) tx.2))
          (Measurable.ennreal_ofReal (measurable_const.indicator measurableSet_ball |>.comp measurable_snd)).aemeasurable]
        have hinner : ∀ x : Space3,
            ∫⁻ _ : ℝ in Set.Ioo a b, ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0 ^ 2) x) =
            ENNReal.ofReal (b - a) * ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0 ^ 2) x) := fun x => by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        simp_rw [hinner, lintegral_const_mul _ (Measurable.ennreal_ofReal (measurable_const.indicator measurableSet_ball))]
        have hball_eval : ∫⁻ x : Space3, ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0 ^ 2) x) =
            ENNReal.ofReal (volB * η0 ^ 2) := by
          have heq : (fun x : Space3 => ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0 ^ 2) x)) =
              Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => ENNReal.ofReal (η0 ^ 2)) := by
            ext x; by_cases hx : x ∈ Metric.ball (0 : Space3) (R0 + 1) <;> simp [Set.indicator, hx]
          rw [heq, lintegral_indicator measurableSet_ball, setLIntegral_const]
          have hfin : volume (Metric.ball (0 : Space3) (R0 + 1)) ≠ ⊤ := measure_ball_lt_top.ne
          rw [ENNReal.ofReal_mul hvolB_nn, mul_comm, ENNReal.ofReal_toReal hfin]
        rw [hball_eval, ← ENNReal.ofReal_mul hba_pos.le]
      calc _ ≤ ∫⁻ tx : ℝ × Space3, ENNReal.ofReal (Set.indicator (Metric.ball (0 : Space3) (R0 + 1)) (fun _ => η0 ^ 2) tx.2) ∂μab :=
            lintegral_mono_ae hae_le
        _ = ENNReal.ofReal ((b - a) * (volB * η0 ^ 2)) := hprod_eval
        _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 3)) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [η0]
            rw [div_pow, Real.sq_sqrt (by positivity)]
            have hle : (b - a) * volB ≤ (b - a) * (volB + 1) := by nlinarith
            have hpos_den : 0 < (b - a) * (volB + 1) := by positivity
            calc (b - a) * (volB * (((1 / 2 : ℝ) ^ (n + 3)) ^ 2 / ((b - a) * (volB + 1))))
                = ((b - a) * volB / ((b - a) * (volB + 1))) * ((1 / 2 : ℝ) ^ (n + 3)) ^ 2 := by ring
              _ ≤ 1 * ((1 / 2 : ℝ) ^ (n + 3)) ^ 2 :=
                  mul_le_mul_of_nonneg_right ((div_le_one hpos_den).mpr hle) (sq_nonneg _)
              _ = ((1 / 2 : ℝ) ^ (n + 3)) ^ 2 := one_mul _
    calc (∫⁻ tx : ℝ × Space3, ‖φ n i k tx - stepF tx.1 tx.2 i k‖ₑ ^ (2 : ℝ) ∂μab) ^ ((1 : ℝ) / 2)
        ≤ (ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 3)) ^ 2)) ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow hlin_le (by norm_num)
      _ = ENNReal.ofReal ((((1 / 2 : ℝ) ^ (n + 3)) ^ 2) ^ ((1 : ℝ) / 2)) :=
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 3)) := by
          congr 1; rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (n + 3)) 2, ← Real.rpow_mul (by positivity)]
          norm_num
  choose N hN_ge1 hstep_err using hstep_exists
  -- Define `stepF n` and its exact Riesz pressure `stepP n`.
  let cell : (n : ℕ) → Fin (N n) → Set ℝ := fun n j =>
    Set.Ico (a + (j : ℝ) * (b - a) / (N n : ℝ)) (a + ((j : ℝ) + 1) * (b - a) / (N n : ℝ))
  let pt : (n : ℕ) → Fin (N n) → ℝ := fun n j => a + (j : ℝ) * (b - a) / (N n : ℝ)
  let stepF : ℕ → ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun n s x i k =>
    ∑ j : Fin (N n), Set.indicator (cell n j) (fun _ => φ n i k (pt n j, x)) s
  let stepP : ℕ → ℝ → Space3 → ℝ := fun n s x =>
    ∑ j : Fin (N n), Set.indicator (cell n j) (fun _ => ns.rieszPressure (fun y i k => φ n i k (pt n j, y)) x) s
  have hφ_slice_mem : ∀ (n : ℕ) (j : Fin (N n)) (i k : Fin 3),
      MemLp (fun x : Space3 => φ n i k (pt n j, x)) 2 volume := by
    intro n j i k
    have hc : Continuous (fun x : Space3 => φ n i k (pt n j, x)) := (hφ_cont n i k).comp (continuous_const.prodMk continuous_id)
    have hs : HasCompactSupport (fun x : Space3 => φ n i k (pt n j, x)) := by
      rcases (hφ_supp n i k).isCompact.isBounded.subset_closedBall (0 : ℝ × Space3) with ⟨R, hR⟩
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) (max R 0)) ?_
      intro x hx
      have hmem : (pt n j, x) ∈ tsupport (φ n i k) := subset_tsupport _ hx
      have hbd := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hbd
      exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_trans (le_trans (le_max_right _ _) hbd) (le_max_left _ _))
    exact hc.memLp_of_hasCompactSupport hs
  have hcell_memLp : ∀ (n : ℕ) (j : Fin (N n)) (g : Space3 → ℝ), MemLp g 2 volume →
      MemLp (fun tx : ℝ × Space3 => Set.indicator (cell n j) (fun _ => g tx.2) tx.1) 2 μab := by
    intro n j g hg
    have hind : (fun tx : ℝ × Space3 => Set.indicator (cell n j) (fun _ => g tx.2) tx.1) =
        Set.indicator (cell n j ×ˢ (Set.univ : Set Space3)) (fun tx : ℝ × Space3 => g tx.2) := by
      ext ⟨s, x⟩; by_cases hs : s ∈ cell n j <;> simp [Set.indicator, hs]
    have hgm : AEStronglyMeasurable (fun tx : ℝ × Space3 => g tx.2) μab := hg.aestronglyMeasurable.comp_snd
    have hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => Set.indicator (cell n j) (fun _ => g tx.2) tx.1) μab := by
      rw [hind]; exact hgm.indicator (measurableSet_Ico.prod MeasurableSet.univ)
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    have hsq_g : Integrable (fun x : Space3 => (g x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
    have hsq_t : Integrable (fun s : ℝ => Set.indicator (cell n j) (fun _ => (1 : ℝ)) s) (volume.restrict (Set.Ioo a b)) :=
      (integrableOn_const_lt_top (1 : ℝ) measure_Ioo_lt_top).indicator measurableSet_Ico
    have hprod := hsq_t.mul_prod hsq_g
    refine hprod.congr (Filter.Eventually.of_forall fun tx => ?_)
    dsimp only; by_cases hs : tx.1 ∈ cell n j <;> simp [Set.indicator, hs]
  have hstepP_mem : ∀ n : ℕ, MemLp (fun tx : ℝ × Space3 => stepP n tx.1 tx.2) 2 μab := fun n =>
    memLp_finsetSum Finset.univ fun j _ => hcell_memLp n j _ (ns.rieszPressure_L2 _ (hφ_slice_mem n j)).1
  have hstepF_mem : ∀ (n : ℕ) (i k : Fin 3), MemLp (fun tx : ℝ × Space3 => stepF n tx.1 tx.2 i k) 2 μab := fun n i k =>
    memLp_finsetSum Finset.univ fun j _ => hcell_memLp n j _ (hφ_slice_mem n j i k)
  -- At every `s ∈ (a, b)`, `stepF n s` equals one slice `φ n (pt n j)`, so `stepP n s = ns.rieszPressure (stepF n s)`.
  have hstepP_eq_riesz : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo a b →
      (∀ i k : Fin 3, MemLp (fun x : Space3 => stepF n s x i k) 2 volume) ∧
      stepP n s = ns.rieszPressure (stepF n s) := by
    intro n s hs
    have hN_pos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hN_ge1 n))
    let q : ℝ := (s - a) * (N n : ℝ) / (b - a)
    have hq_nn : 0 ≤ q := by positivity [sub_nonneg.mpr hs.1.le]
    have hq_lt : q < (N n : ℝ) := by
      dsimp [q]; rw [div_lt_iff₀ hba_pos]
      have h1 : (s - a) * (N n : ℝ) < (b - a) * (N n : ℝ) := mul_lt_mul_of_pos_right (by linarith [hs.2]) hN_pos
      linarith
    let j : Fin (N n) := ⟨Nat.floor q, by rw [← Nat.cast_lt (α := ℝ)]; exact lt_of_le_of_lt (Nat.floor_le hq_nn) hq_lt⟩
    have hj_mem : s ∈ cell n j := by
      constructor
      · have hfl : (j.1 : ℝ) ≤ q := Nat.floor_le hq_nn
        dsimp [q] at hfl; rw [le_div_iff₀ hba_pos] at hfl
        have : (j.1 : ℝ) * (b - a) / (N n : ℝ) ≤ s - a := by rw [div_le_iff₀ hN_pos]; linarith
        linarith
      · have hfl : q < (j.1 : ℝ) + 1 := Nat.lt_floor_add_one q
        dsimp [q] at hfl; rw [div_lt_iff₀ hba_pos] at hfl
        have : s - a < ((j.1 : ℝ) + 1) * (b - a) / (N n : ℝ) := by rw [lt_div_iff₀ hN_pos]; linarith
        linarith
    have hj_uniq : ∀ j' : Fin (N n), s ∈ cell n j' → j' = j := by
      intro j' hj'; apply Fin.ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j'.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have h1 : a + ((j'.1 : ℝ) + 1) * (b - a) / (N n : ℝ) ≤ a + (j.1 : ℝ) * (b - a) / (N n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hle (div_nonneg hba_pos.le hN_pos.le)
          linarith [mul_div_assoc ((j'.1 : ℝ) + 1) (b - a) (N n : ℝ), mul_div_assoc (j.1 : ℝ) (b - a) (N n : ℝ)]
        linarith [hj_mem.1, hj'.2]
      · have hle : (j.1 : ℝ) + 1 ≤ (j'.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have h1 : a + ((j.1 : ℝ) + 1) * (b - a) / (N n : ℝ) ≤ a + (j'.1 : ℝ) * (b - a) / (N n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hle (div_nonneg hba_pos.le hN_pos.le)
          linarith [mul_div_assoc ((j.1 : ℝ) + 1) (b - a) (N n : ℝ), mul_div_assoc (j'.1 : ℝ) (b - a) (N n : ℝ)]
        linarith [hj_mem.2, hj'.1]
    have hF_eq : stepF n s = fun y i k => φ n i k (pt n j, y) := by
      ext y i k; dsimp [stepF]
      rw [Finset.sum_eq_single j]
      · simp [Set.indicator, hj_mem]
      · intro j' _ hne; simp [Set.indicator, show s ∉ cell n j' from fun h => hne (hj_uniq j' h)]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hP_eq : stepP n s = ns.rieszPressure (fun y i k => φ n i k (pt n j, y)) := by
      ext x; dsimp [stepP]
      rw [Finset.sum_eq_single j]
      · simp [Set.indicator, hj_mem]
      · intro j' _ hne; simp [Set.indicator, show s ∉ cell n j' from fun h => hne (hj_uniq j' h)]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hF_eq, hP_eq]
    exact ⟨hφ_slice_mem n j, rfl⟩
  -- Step 3: `eLpNorm (F - stepF n) 2 μab ≤ 2^{-(n+2)}`, so `P_seq n := (hstepP_mem n).toLp _` is Cauchy in `Lp ℝ 2 μab`.
  have hF_step_err : ∀ (n : ℕ) (i k : Fin 3),
      eLpNorm (fun tx : ℝ × Space3 => F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) 2 μab ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) := by
    intro n i k
    have hsplit : (fun tx : ℝ × Space3 => F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) =
        (fun tx => F tx.1 tx.2 i k - φ n i k tx) + (fun tx => φ n i k tx - stepF n tx.1 tx.2 i k) := by
      ext tx; simp
    have hm1 : AEStronglyMeasurable (fun tx : ℝ × Space3 => F tx.1 tx.2 i k - φ n i k tx) μab :=
      (hF i k).aestronglyMeasurable.sub (hφ_cont n i k).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun tx : ℝ × Space3 => φ n i k tx - stepF n tx.1 tx.2 i k) μab :=
      (hφ_cont n i k).aestronglyMeasurable.sub (hstepF_mem n i k).aestronglyMeasurable
    rw [hsplit]
    calc _ ≤ eLpNorm (fun tx : ℝ × Space3 => F tx.1 tx.2 i k - φ n i k tx) 2 μab +
            eLpNorm (fun tx : ℝ × Space3 => φ n i k tx - stepF n tx.1 tx.2 i k) 2 μab :=
          eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 3)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 3)) :=
          add_le_add (hφ_err n i k) (hstep_err n i k)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; rw [pow_succ]; ring
  let P_seq : ℕ → MeasureTheory.Lp ℝ 2 μab := fun n => (hstepP_mem n).toLp _
  have hP_diff_le : ∀ m n : ℕ,
      ‖P_seq m - P_seq n‖ ^ 2 ≤
        ns.C_CZ2 * ∑ i : Fin 3, ∑ k : Fin 3,
          ∫ tx : ℝ × Space3, (stepF m tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2 ∂μab := by
    intro m n
    have hnorm_eq : ‖P_seq m - P_seq n‖ ^ 2 = ∫ s in Set.Ioo a b, ∫ x : Space3, (stepP m s x - stepP n s x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hsub_ae : ((P_seq m - P_seq n : MeasureTheory.Lp ℝ 2 μab) : ℝ × Space3 → ℝ) =ᵐ[μab]
          fun tx => stepP m tx.1 tx.2 - stepP n tx.1 tx.2 := by
        filter_upwards [Lp.coeFn_sub (P_seq m) (P_seq n), (hstepP_mem m).coeFn_toLp, (hstepP_mem n).coeFn_toLp] with tx h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hsq_int : Integrable (fun tx : ℝ × Space3 => (stepP m tx.1 tx.2 - stepP n tx.1 tx.2) ^ 2) μab :=
        (memLp_two_iff_integrable_sq ((hstepP_mem m).sub (hstepP_mem n)).aestronglyMeasurable).mp ((hstepP_mem m).sub (hstepP_mem n))
      calc ∫ tx : ℝ × Space3, inner ℝ ((P_seq m - P_seq n) tx) ((P_seq m - P_seq n) tx) ∂μab
          = ∫ tx : ℝ × Space3, (stepP m tx.1 tx.2 - stepP n tx.1 tx.2) ^ 2 ∂μab :=
            integral_congr_ae (hsub_ae.mono fun tx htx => by dsimp only at htx ⊢; rw [htx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
        _ = ∫ s in Set.Ioo a b, ∫ x : Space3, (stepP m s x - stepP n s x) ^ 2 := integral_prod _ hsq_int
    have hrhs_eq : ∑ i : Fin 3, ∑ k : Fin 3,
          ∫ tx : ℝ × Space3, (stepF m tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2 ∂μab =
        ∫ s in Set.Ioo a b, ∫ x : Space3, tensorNormSq (fun i k => stepF m s x i k - stepF n s x i k) := by
      have hcomp_int : ∀ i k : Fin 3, Integrable (fun tx : ℝ × Space3 => (stepF m tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2) μab := fun i k =>
        (memLp_two_iff_integrable_sq ((hstepF_mem m i k).sub (hstepF_mem n i k)).aestronglyMeasurable).mp
          ((hstepF_mem m i k).sub (hstepF_mem n i k))
      have hts_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (fun i k => stepF m tx.1 tx.2 i k - stepF n tx.1 tx.2 i k)) μab :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hcomp_int i k
      rw [← integral_prod _ hts_int]
      unfold tensorNormSq
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hcomp_int i k]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (integral_finsetSum _ fun k _ => hcomp_int i k).symm
    rw [hnorm_eq, hrhs_eq, ← integral_const_mul]
    have hleft_int : IntegrableOn (fun s => ∫ x : Space3, (stepP m s x - stepP n s x) ^ 2) (Set.Ioo a b) :=
      ((memLp_two_iff_integrable_sq ((hstepP_mem m).sub (hstepP_mem n)).aestronglyMeasurable).mp
        ((hstepP_mem m).sub (hstepP_mem n))).integral_prod_left
    have hright_int : IntegrableOn (fun s => ns.C_CZ2 * ∫ x : Space3, tensorNormSq (fun i k => stepF m s x i k - stepF n s x i k)) (Set.Ioo a b) :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq ((hstepF_mem m i k).sub (hstepF_mem n i k)).aestronglyMeasurable).mp
          ((hstepF_mem m i k).sub (hstepF_mem n i k))).integral_prod_left.const_mul _
    refine setIntegral_mono_on hleft_int hright_int measurableSet_Ioo fun s hs => ?_
    have hm_s := hstepP_eq_riesz m s hs
    have hn_s := hstepP_eq_riesz n s hs
    have hsub_s := rieszPressure_sub_ae ns (stepF m s) (stepF n s) hm_s.1 hn_s.1
    have hcz_s := (ns.rieszPressure_L2 (fun x i k => stepF m s x i k - stepF n s x i k)
      (fun i k => (hm_s.1 i k).sub (hn_s.1 i k))).2
    rw [hm_s.2, hn_s.2]
    have heq_s : ∫ x : Space3, (ns.rieszPressure (stepF m s) x - ns.rieszPressure (stepF n s) x) ^ 2 =
        ∫ x : Space3, (ns.rieszPressure (fun x i k => stepF m s x i k - stepF n s x i k) x) ^ 2 :=
      integral_congr_ae (hsub_s.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
    rw [heq_s]; exact hcz_s
  have hF_step_sq : ∀ (n : ℕ) (i k : Fin 3),
      ∫ tx : ℝ × Space3, (F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2 ∂μab ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 := by
    intro n i k
    have hmem_d : MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) 2 μab :=
      (hF i k).sub (hstepF_mem n i k)
    have h1 := hF_step_err n i k
    have hsq : ∫⁻ tx : ℝ × Space3, ‖F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k‖ₑ ^ (2 : ℝ) ∂μab ≤
        ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 2)) ^ 2) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmem_d.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm] at h1
      simp only [ENNReal.toReal_ofNat] at h1
      have hp2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp2
      simpa using hp2
    have hint_d : Integrable (fun tx : ℝ × Space3 => (F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2) μab :=
      (memLp_two_iff_integrable_sq hmem_d.aestronglyMeasurable).mp hmem_d
    have hlhs : ENNReal.ofReal (∫ tx : ℝ × Space3, (F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2 ∂μab) =
        ∫⁻ tx : ℝ × Space3, ‖F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k‖ₑ ^ (2 : ℝ) ∂μab := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_d (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun tx => ?_
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [← hlhs] at hsq
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsq
  have hP_step_norm : ∀ m n : ℕ, m ≤ n →
      ‖P_seq m - P_seq n‖ ≤ Real.sqrt (36 * ns.C_CZ2) * (1 / 2 : ℝ) ^ (m + 2) := by
    intro m n hmn
    have hsq_le : ‖P_seq m - P_seq n‖ ^ 2 ≤ (Real.sqrt (36 * ns.C_CZ2) * (1 / 2 : ℝ) ^ (m + 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity [ns.C_CZ2_pos])]
      have hterm : ∀ i k : Fin 3,
          ∫ tx : ℝ × Space3, (stepF m tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2 ∂μab ≤
            4 * ((1 / 2 : ℝ) ^ (m + 2)) ^ 2 := by
        intro i k
        have hm1 : Integrable (fun tx : ℝ × Space3 => (F tx.1 tx.2 i k - stepF m tx.1 tx.2 i k) ^ 2) μab :=
          (memLp_two_iff_integrable_sq ((hF i k).sub (hstepF_mem m i k)).aestronglyMeasurable).mp
            ((hF i k).sub (hstepF_mem m i k))
        have hm2 : Integrable (fun tx : ℝ × Space3 => (F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2) μab :=
          (memLp_two_iff_integrable_sq ((hF i k).sub (hstepF_mem n i k)).aestronglyMeasurable).mp
            ((hF i k).sub (hstepF_mem n i k))
        have hm3 : Integrable (fun tx : ℝ × Space3 => (stepF m tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2) μab :=
          (memLp_two_iff_integrable_sq ((hstepF_mem m i k).sub (hstepF_mem n i k)).aestronglyMeasurable).mp
            ((hstepF_mem m i k).sub (hstepF_mem n i k))
        have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hmn 2)
        calc ∫ tx : ℝ × Space3, (stepF m tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2 ∂μab
            ≤ ∫ tx : ℝ × Space3, (2 * (F tx.1 tx.2 i k - stepF m tx.1 tx.2 i k) ^ 2 +
                2 * (F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2) ∂μab :=
              integral_mono hm3 ((hm1.const_mul 2).add (hm2.const_mul 2)) fun tx => by
                nlinarith [sq_nonneg ((F tx.1 tx.2 i k - stepF m tx.1 tx.2 i k) + (F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k))]
          _ = 2 * (∫ tx : ℝ × Space3, (F tx.1 tx.2 i k - stepF m tx.1 tx.2 i k) ^ 2 ∂μab) +
              2 * (∫ tx : ℝ × Space3, (F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2 ∂μab) := by
              rw [integral_add (hm1.const_mul 2) (hm2.const_mul 2), integral_const_mul, integral_const_mul]
          _ ≤ 2 * ((1 / 2 : ℝ) ^ (m + 2)) ^ 2 + 2 * ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 := by
              gcongr; exact hF_step_sq m i k; exact hF_step_sq n i k
          _ ≤ 2 * ((1 / 2 : ℝ) ^ (m + 2)) ^ 2 + 2 * ((1 / 2 : ℝ) ^ (m + 2)) ^ 2 := by
              gcongr
          _ = 4 * ((1 / 2 : ℝ) ^ (m + 2)) ^ 2 := by ring
      calc ‖P_seq m - P_seq n‖ ^ 2
          ≤ ns.C_CZ2 * ∑ i : Fin 3, ∑ k : Fin 3,
              ∫ tx : ℝ × Space3, (stepF m tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2 ∂μab := hP_diff_le m n
        _ ≤ ns.C_CZ2 * ∑ _i : Fin 3, ∑ _k : Fin 3, (4 * ((1 / 2 : ℝ) ^ (m + 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm i k) ns.C_CZ2_pos.le
        _ = 36 * ns.C_CZ2 * ((1 / 2 : ℝ) ^ (m + 2)) ^ 2 := by simp; ring
    have hnn : 0 ≤ Real.sqrt (36 * ns.C_CZ2) * (1 / 2 : ℝ) ^ (m + 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 2))
    nlinarith [norm_nonneg (P_seq m - P_seq n)]
  have hCauchy : CauchySeq P_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε0 hε0
    have htend0 : Filter.Tendsto (fun m : ℕ => Real.sqrt (36 * ns.C_CZ2) * (1 / 2 : ℝ) ^ (m + 2)) Filter.atTop (nhds 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 2)
      simpa using h1.const_mul (Real.sqrt (36 * ns.C_CZ2))
    rcases (Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds hε0))) with ⟨N0, hN0⟩
    refine ⟨N0, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · exact lt_of_le_of_lt (hP_step_norm m n hmn) (hN0 m hm)
    · rw [norm_sub_rev]; exact lt_of_le_of_lt (hP_step_norm n m hnm) (hN0 n hn)
  rcases cauchySeq_tendsto_of_complete hCauchy with ⟨P_lim, hP_tend⟩
  let p : ℝ → Space3 → ℝ := fun s x => (P_lim : ℝ × Space3 → ℝ) (s, x)
  have hp_mem : MemLp (fun tx : ℝ × Space3 => p tx.1 tx.2) 2 μab := Lp.memLp P_lim
  -- Quantitative convergence `‖P_seq n - P_lim‖ ≤ C * 2^{-(n+2)}`, so `∑_n ∫_s ∫_x |stepP n - p|² < ∞`!
  have hP_lim_bd : ∀ n : ℕ, ‖P_seq n - P_lim‖ ≤ Real.sqrt (36 * ns.C_CZ2) * (1 / 2 : ℝ) ^ (n + 2) := by
    intro n
    have ht : Filter.Tendsto (fun k => ‖P_seq n - P_seq k‖) Filter.atTop (nhds ‖P_seq n - P_lim‖) :=
      (tendsto_const_nhds.sub hP_tend).norm
    exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨n, fun k hk => hP_step_norm n k hk⟩)
  -- Step 4: Summable `L²` errors give a.e. `s ∈ (a, b)` where BOTH `stepP n s → p s` and `stepF n s → F s` in `L²(ℝ³)`.
  have hae_slice_m : ∀ (f : ℝ → Space3 → ℝ), AEStronglyMeasurable (fun tx : ℝ × Space3 => f tx.1 tx.2) μab →
      ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), AEStronglyMeasurable (f s) volume := fun _ hf =>
    ae_slice_aestronglyMeasurable hf
  have hae_F_slice : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), ∀ i k : Fin 3, MemLp (fun x : Space3 => F s x i k) 2 volume := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
    have hsq := (memLp_two_iff_integrable_sq (hF i k).aestronglyMeasurable).mp (hF i k)
    filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
      hae_slice_m (fun s x => F s x i k) (hF i k).aestronglyMeasurable] with s hs_int hs_m
    exact (memLp_two_iff_integrable_sq hs_m).mpr hs_int
  have hae_p_slice : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), MemLp (p s) 2 volume := by
    have hsq := (memLp_two_iff_integrable_sq hp_mem.aestronglyMeasurable).mp hp_mem
    filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
      hae_slice_m p hp_mem.aestronglyMeasurable] with s hs_int hs_m
    exact (memLp_two_iff_integrable_sq hs_m).mpr hs_int
  have hae_sum_P : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      (∑' n : ℕ, ∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2)) < ⊤ := by
    have hfin : ∫⁻ s in Set.Ioo a b, ∑' n : ℕ, ∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2) < ⊤ := by
      have hm_n : ∀ n : ℕ, AEMeasurable (fun s : ℝ => ∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2))
          (volume.restrict (Set.Ioo a b)) := fun n =>
        (((hstepP_mem n).sub hp_mem).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal.lintegral_prod_right'
      rw [lintegral_tsum hm_n]
      have hterm : ∀ n : ℕ,
          ∫⁻ s in Set.Ioo a b, ∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2) ≤
            ENNReal.ofReal (36 * ns.C_CZ2 * ((1 / 4 : ℝ) ^ (n + 2))) := by
        intro n
        have hm : MemLp (fun tx : ℝ × Space3 => stepP n tx.1 tx.2 - p tx.1 tx.2) 2 μab := (hstepP_mem n).sub hp_mem
        have hint : Integrable (fun tx : ℝ × Space3 => (stepP n tx.1 tx.2 - p tx.1 tx.2) ^ 2) μab :=
          (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
        rw [← lintegral_prod (fun tx : ℝ × Space3 => ENNReal.ofReal ((stepP n tx.1 tx.2 - p tx.1 tx.2) ^ 2))
            (hm.aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm_eq : ∫ tx : ℝ × Space3, (stepP n tx.1 tx.2 - p tx.1 tx.2) ^ 2 ∂μab = ‖P_seq n - P_lim‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (P_seq n) P_lim, (hstepP_mem n).coeFn_toLp] with tx h1 h2
          rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [hnorm_eq]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hP_lim_bd n) 2
        rw [mul_pow, Real.sq_sqrt (by positivity [ns.C_CZ2_pos]), ← pow_mul, mul_comm (n + 2) 2, pow_mul,
          show ((1 / 2 : ℝ) ^ 2) = (1 / 4 : ℝ) by norm_num] at h1
        exact h1
      calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (36 * ns.C_CZ2 * ((1 / 4 : ℝ) ^ (n + 2))) := ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' n : ℕ, 36 * ns.C_CZ2 * ((1 / 4 : ℝ) ^ (n + 2))) := by
            have hs : Summable (fun n : ℕ => 36 * ns.C_CZ2 * ((1 / 4 : ℝ) ^ (n + 2))) :=
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 2)).mul_left _
            exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity [ns.C_CZ2_pos]) hs).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ae_lt_top' (AEMeasurable.tsum fun n =>
      (((hstepP_mem n).sub hp_mem).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal.lintegral_prod_right') hfin.ne
  have hae_sum_F : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), ∀ i k : Fin 3,
      (∑' n : ℕ, ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2)) < ⊤ := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
    have hfin : ∫⁻ s in Set.Ioo a b, ∑' n : ℕ, ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2) < ⊤ := by
      have hm_n : ∀ n : ℕ, AEMeasurable (fun s : ℝ => ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2))
          (volume.restrict (Set.Ioo a b)) := fun n =>
        (((hF i k).sub (hstepF_mem n i k)).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal.lintegral_prod_right'
      rw [lintegral_tsum hm_n]
      have hterm : ∀ n : ℕ,
          ∫⁻ s in Set.Ioo a b, ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2) ≤
            ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 2)) := by
        intro n
        have hm : MemLp (fun tx : ℝ × Space3 => F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) 2 μab :=
          (hF i k).sub (hstepF_mem n i k)
        have hint : Integrable (fun tx : ℝ × Space3 => (F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2) μab :=
          (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
        rw [← lintegral_prod (fun tx : ℝ × Space3 => ENNReal.ofReal ((F tx.1 tx.2 i k - stepF n tx.1 tx.2 i k) ^ 2))
            (hm.aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hF_step_sq n i k
        rw [← pow_mul, mul_comm (n + 2) 2, pow_mul,
          show ((1 / 2 : ℝ) ^ 2) = (1 / 4 : ℝ) by norm_num] at h1
        exact h1
      calc _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 2)) := ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 2)) := by
            have hs : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 2)) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 2)
            exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ae_lt_top' (AEMeasurable.tsum fun n =>
      (((hF i k).sub (hstepF_mem n i k)).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal.lintegral_prod_right') hfin.ne
  have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), p s =ᵐ[volume] ns.rieszPressure (F s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_F_slice, hae_p_slice, hae_sum_P, hae_sum_F]
      with s hs hFs hps hsumP hsumF
    have hP0 : Filter.Tendsto (fun n => ∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2))
        Filter.atTop (nhds 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsumP.ne
    have hF0 : ∀ i k : Fin 3, Filter.Tendsto (fun n => ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2))
        Filter.atTop (nhds 0) := fun i k => ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hsumF i k).ne
    have hdiff_le : ∀ n : ℕ,
        ∫⁻ x : Space3, ENNReal.ofReal ((p s x - ns.rieszPressure (F s) x) ^ 2) ≤
          2 * (∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2)) +
          2 * ENNReal.ofReal ns.C_CZ2 * ∑ i : Fin 3, ∑ k : Fin 3,
            ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2) := by
      intro n
      have hsn := hstepP_eq_riesz n s hs
      have hsub := rieszPressure_sub_ae ns (F s) (stepF n s) hFs hsn.1
      have hcz := (ns.rieszPressure_L2 (fun x i k => F s x i k - stepF n s x i k)
        (fun i k => (hFs i k).sub (hsn.1 i k))).2
      have h2_int : Integrable (fun x : Space3 => (ns.rieszPressure (F s) x - stepP n s x) ^ 2) volume :=
        (memLp_two_iff_integrable_sq ((ns.rieszPressure_L2 (F s) hFs).1.sub (by rw [hsn.2]; exact (ns.rieszPressure_L2 _ hsn.1).1)).aestronglyMeasurable).mp
          ((ns.rieszPressure_L2 (F s) hFs).1.sub (by rw [hsn.2]; exact (ns.rieszPressure_L2 _ hsn.1).1))
      have hts_int : Integrable (fun x : Space3 => tensorNormSq (fun i k => F s x i k - stepF n s x i k)) volume :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
          (memLp_two_iff_integrable_sq ((hFs i k).sub (hsn.1 i k)).aestronglyMeasurable).mp ((hFs i k).sub (hsn.1 i k))
      have hterm2 : ∫⁻ x : Space3, ENNReal.ofReal ((ns.rieszPressure (F s) x - stepP n s x) ^ 2) ≤
          ENNReal.ofReal ns.C_CZ2 * ∑ i : Fin 3, ∑ k : Fin 3,
            ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal h2_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        have heq1 : ∫ x : Space3, (ns.rieszPressure (F s) x - stepP n s x) ^ 2 =
            ∫ x : Space3, (ns.rieszPressure (fun x i k => F s x i k - stepF n s x i k) x) ^ 2 := by
          rw [hsn.2]; exact integral_congr_ae (hsub.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
        rw [heq1]
        calc _ ≤ ENNReal.ofReal (ns.C_CZ2 * ∫ x : Space3, tensorNormSq (fun i k => F s x i k - stepF n s x i k)) :=
              ENNReal.ofReal_le_ofReal hcz
          _ = ENNReal.ofReal ns.C_CZ2 * ENNReal.ofReal (∫ x : Space3, tensorNormSq (fun i k => F s x i k - stepF n s x i k)) :=
              ENNReal.ofReal_mul ns.C_CZ2_pos.le
          _ = ENNReal.ofReal ns.C_CZ2 * ∫⁻ x : Space3, ENNReal.ofReal (tensorNormSq (fun i k => F s x i k - stepF n s x i k)) := by
              rw [ofReal_integral_eq_lintegral_ofReal hts_int (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          _ = ENNReal.ofReal ns.C_CZ2 * ∑ i : Fin 3, ∑ k : Fin 3,
                ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2) := by
              congr 1; unfold tensorNormSq
              have hpt_sum : ∀ x : Space3,
                  ENNReal.ofReal (∑ i : Fin 3, ∑ k : Fin 3, (F s x i k - stepF n s x i k) ^ 2) =
                  ∑ i : Fin 3, ∑ k : Fin 3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2) := fun x => by
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
                exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
              simp_rw [hpt_sum]
              have hm_ik : ∀ i k : Fin 3, AEMeasurable (fun x : Space3 => ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2)) volume :=
                fun i k => (((hFs i k).sub (hsn.1 i k)).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
              rw [lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun k _ => hm_ik i k]
              refine Finset.sum_congr rfl fun i _ => lintegral_finsetSum' _ fun k _ => hm_ik i k
      have htri : ∀ x : Space3, ENNReal.ofReal ((p s x - ns.rieszPressure (F s) x) ^ 2) ≤
          2 * ENNReal.ofReal ((stepP n s x - p s x) ^ 2) + 2 * ENNReal.ofReal ((ns.rieszPressure (F s) x - stepP n s x) ^ 2) := fun x => by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((stepP n s x - p s x) - (ns.rieszPressure (F s) x - stepP n s x))])
      calc ∫⁻ x : Space3, ENNReal.ofReal ((p s x - ns.rieszPressure (F s) x) ^ 2)
          ≤ ∫⁻ x : Space3, (2 * ENNReal.ofReal ((stepP n s x - p s x) ^ 2) +
              2 * ENNReal.ofReal ((ns.rieszPressure (F s) x - stepP n s x) ^ 2)) := lintegral_mono htri
        _ = 2 * (∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2)) +
            2 * (∫⁻ x : Space3, ENNReal.ofReal ((ns.rieszPressure (F s) x - stepP n s x) ^ 2)) := by
            have hstep_m : MemLp (stepP n s) 2 volume := by
              rw [hsn.2]; exact (ns.rieszPressure_L2 (stepF n s) hsn.1).1
            have hm_sp : AEMeasurable (fun x : Space3 => 2 * ENNReal.ofReal ((stepP n s x - p s x) ^ 2)) volume :=
              ((hstep_m.sub hps).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal.const_mul 2
            rw [lintegral_add_left' hm_sp,
              lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
        _ ≤ _ := by
            have h2 : 2 * ∫⁻ x : Space3, ENNReal.ofReal ((ns.rieszPressure (F s) x - stepP n s x) ^ 2) ≤
                2 * (ENNReal.ofReal ns.C_CZ2 * ∑ i : Fin 3, ∑ k : Fin 3,
                  ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2)) := by gcongr
            rw [← mul_assoc] at h2
            gcongr
    have htend_rhs : Filter.Tendsto (fun n =>
        2 * (∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2)) +
        2 * ENNReal.ofReal ns.C_CZ2 * ∑ i : Fin 3, ∑ k : Fin 3,
          ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n => 2 * ∫⁻ x : Space3, ENNReal.ofReal ((stepP n s x - p s x) ^ 2)) Filter.atTop (nhds 0) := by
        simpa using ENNReal.Tendsto.const_mul hP0 (Or.inr (by norm_num))
      have h2 : Filter.Tendsto (fun n => ∑ i : Fin 3, ∑ k : Fin 3, ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
          tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => hF0 i k
      have h3 : Filter.Tendsto (fun n => 2 * ENNReal.ofReal ns.C_CZ2 *
          ∑ i : Fin 3, ∑ k : Fin 3, ∫⁻ x : Space3, ENNReal.ofReal ((F s x i k - stepF n s x i k) ^ 2)) Filter.atTop (nhds 0) := by
        simpa using ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
      simpa using h1.add h3
    have h0 : ∫⁻ x : Space3, ENNReal.ofReal ((p s x - ns.rieszPressure (F s) x) ^ 2) = 0 :=
      le_antisymm (ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hdiff_le)) bot_le
    have hmeas_d : AEMeasurable (fun x : Space3 => ENNReal.ofReal ((p s x - ns.rieszPressure (F s) x) ^ 2)) volume :=
      ((hps.sub (ns.rieszPressure_L2 (F s) hFs).1).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
    filter_upwards [(lintegral_eq_zero_iff' hmeas_d).mp h0] with x hx
    have hsq0 : (p s x - ns.rieszPressure (F s) x) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    nlinarith [sq_nonneg (p s x - ns.rieszPressure (F s) x)]
  refine ⟨p, hp_mem, hae_eq, ?_⟩
  have hp_sq_int : Integrable (fun tx : ℝ × Space3 => (p tx.1 tx.2) ^ 2) μab :=
    (memLp_two_iff_integrable_sq hp_mem.aestronglyMeasurable).mp hp_mem
  have hF_sq_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (F tx.1 tx.2)) μab :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq (hF i k).aestronglyMeasurable).mp (hF i k)
  rw [← integral_const_mul]
  refine integral_mono_ae hp_sq_int.integral_prod_left (hF_sq_int.integral_prod_left.const_mul _) ?_
  filter_upwards [hae_F_slice, hae_eq] with s hFs heqs
  have heq_int : ∫ x : Space3, (p s x) ^ 2 = ∫ x : Space3, (ns.rieszPressure (F s) x) ^ 2 :=
    integral_congr_ae (heqs.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
  rw [heq_int]
  exact (ns.rieszPressure_L2 (F s) hFs).2

end NavierStokesPrevalence
