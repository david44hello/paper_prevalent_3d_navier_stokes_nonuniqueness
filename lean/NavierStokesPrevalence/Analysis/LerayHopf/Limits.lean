-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Limits of the quadratic, cubic and pressure terms on a finite measure space -/

/-! ## Pointwise inequalities -/

lemma mul_le_eps_add_sq {ε : ℝ} (hε : 0 < ε) (M d : ℝ) : M * d ≤ ε + M ^ 2 / (4 * ε) * d ^ 2 := by
  have h : ε + M ^ 2 / (4 * ε) * d ^ 2 - M * d = (2 * ε - M * d) ^ 2 / (4 * ε) := by field_simp; ring
  have h2 : 0 ≤ (2 * ε - M * d) ^ 2 / (4 * ε) := by positivity
  linarith

/-- Interpolation of `d s²` between `d²` and `s^{10/3}`. -/
lemma exists_cubic_split {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d s : ℝ, 0 ≤ d → d ≤ s → d * s ^ 2 ≤ ε * (s ^ ((10 : ℝ) / 3) + 1) + C * d ^ 2 := by
  set Λ : ℝ := (1 / ε) ^ (3 : ℝ) with hΛ
  have hΛ0 : 0 < Λ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨(Λ ^ 2) ^ 2 / (4 * ε), by positivity, fun d s hd hds => ?_⟩
  have hs : 0 ≤ s := hd.trans hds
  have hp : 0 ≤ s ^ ((10 : ℝ) / 3) := by positivity
  rcases le_total s Λ with h | h
  · calc d * s ^ 2 ≤ d * Λ ^ 2 := by gcongr
      _ = Λ ^ 2 * d := by ring
      _ ≤ ε + (Λ ^ 2) ^ 2 / (4 * ε) * d ^ 2 := mul_le_eps_add_sq hε _ _
      _ ≤ _ := by nlinarith
  · have hs0 : 0 < s := hΛ0.trans_le h
    have h1 : 1 / ε ≤ s ^ ((1 : ℝ) / 3) := by
      calc 1 / ε = Λ ^ ((1 : ℝ) / 3) := by
            rw [hΛ, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ s ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hΛ0.le h (by norm_num)
    have h2 : s ^ ((10 : ℝ) / 3) = s ^ 3 * s ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs0]; norm_num
    have h3 : 1 ≤ ε * s ^ ((1 : ℝ) / 3) := by
      rw [div_le_iff₀ hε] at h1; linarith
    calc d * s ^ 2 ≤ s * s ^ 2 := by gcongr
      _ = s ^ 3 * 1 := by ring
      _ ≤ s ^ 3 * (ε * s ^ ((1 : ℝ) / 3)) := by gcongr
      _ = ε * s ^ ((10 : ℝ) / 3) := by rw [h2]; ring
      _ ≤ _ := by
        have : 0 ≤ (Λ ^ 2) ^ 2 / (4 * ε) * d ^ 2 := by positivity
        linarith

/-- Interpolation of `p d` between `d²`, `d^{10/3}` and `p^{5/3}`. -/
lemma exists_pressure_split {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p d : ℝ, 0 ≤ p → 0 ≤ d → p * d ≤ ε * (p ^ ((5 : ℝ) / 3) + d ^ ((10 : ℝ) / 3)) + C * d ^ 2 := by
  set M : ℝ := (1 / ε) ^ ((3 : ℝ) / 2) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  set Λ : ℝ := (M / ε) ^ ((6 : ℝ) / 5) with hΛ
  have hΛ0 : 0 < Λ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨M * Λ ^ ((1 : ℝ) / 2), by positivity, fun p d hp hd => ?_⟩
  have hC : 0 ≤ M * Λ ^ ((1 : ℝ) / 2) * d ^ 2 := by positivity
  have hd' : 0 ≤ ε * d ^ ((10 : ℝ) / 3) := by positivity
  have hp' : 0 ≤ ε * p ^ ((5 : ℝ) / 3) := by positivity
  rcases le_or_gt d (ε * p ^ ((2 : ℝ) / 3)) with h | h
  · have h1 : p * p ^ ((2 : ℝ) / 3) = p ^ ((5 : ℝ) / 3) := by
      rcases hp.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num : (5 : ℝ) / 3 ≠ 0)]; simp
      · calc p * p ^ ((2 : ℝ) / 3) = p ^ (1 : ℝ) * p ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add h0]; norm_num
    calc p * d ≤ p * (ε * p ^ ((2 : ℝ) / 3)) := by gcongr
      _ = ε * p ^ ((5 : ℝ) / 3) := by rw [← h1]; ring
      _ ≤ _ := by linarith
  · have hd0 : 0 < d := lt_of_le_of_lt (by positivity) h
    have h1 : p ≤ M * d ^ ((3 : ℝ) / 2) := by
      have h2 : p ^ ((2 : ℝ) / 3) ≤ 1 / ε * d := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]; linarith
      calc p = (p ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_mul hp]; norm_num
        _ ≤ (1 / ε * d) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = _ := by rw [Real.mul_rpow (by positivity) hd]
    have h52 : d ^ ((3 : ℝ) / 2) * d = d ^ ((5 : ℝ) / 2) := by
      calc d ^ ((3 : ℝ) / 2) * d = d ^ ((3 : ℝ) / 2) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hd0]; norm_num
    have h3 : p * d ≤ M * d ^ ((5 : ℝ) / 2) := by
      calc p * d ≤ M * d ^ ((3 : ℝ) / 2) * d := by gcongr
        _ = _ := by rw [mul_assoc, h52]
    rcases le_total d Λ with h4 | h4
    · have h5 : d ^ ((5 : ℝ) / 2) = d ^ ((1 : ℝ) / 2) * d ^ 2 := by
        rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd0]; norm_num
      calc p * d ≤ M * (d ^ ((1 : ℝ) / 2) * d ^ 2) := by rw [← h5]; exact h3
        _ ≤ M * (Λ ^ ((1 : ℝ) / 2) * d ^ 2) := by
          have := Real.rpow_le_rpow hd h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          gcongr
        _ ≤ _ := by linarith
    · have h5 : d ^ ((10 : ℝ) / 3) = d ^ ((5 : ℝ) / 2) * d ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hd0]; norm_num
      have h6 : M ≤ ε * d ^ ((5 : ℝ) / 6) := by
        have : M / ε ≤ d ^ ((5 : ℝ) / 6) := by
          calc M / ε = Λ ^ ((5 : ℝ) / 6) := by rw [hΛ, ← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ _ := Real.rpow_le_rpow hΛ0.le h4 (by norm_num)
        rw [div_le_iff₀ hε] at this; linarith
      calc p * d ≤ M * d ^ ((5 : ℝ) / 2) := h3
        _ ≤ ε * d ^ ((5 : ℝ) / 6) * d ^ ((5 : ℝ) / 2) := by gcongr
        _ = ε * d ^ ((10 : ℝ) / 3) := by rw [h5]; ring
        _ ≤ _ := by linarith

/-! ## The limit lemma -/

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- If `|X_n| ≤ ε Y_n + C(ε) Z_n` for all `ε`, `∫ Y_n` is bounded and `∫ Z_n → 0`, then `∫ X_n → 0`. -/
theorem tendsto_integral_zero_of_split {X Y Z : ℕ → Ω → ℝ} {K : ℝ} (hY : ∀ᶠ n in atTop, Integrable (Y n) ν ∧ ∫ x, Y n x ∂ν ≤ K)
    (hZ : ∀ᶠ n in atTop, Integrable (Z n) ν) (hZ0 : Tendsto (fun n => ∫ x, Z n x ∂ν) atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, |X n x| ≤ ε * Y n x + C * Z n x) :
    Tendsto (fun n => ∫ x, X n x ∂ν) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨C, hC, hX⟩ := h (e / (2 * (|K| + 1))) (by positivity)
  have h1 : ∀ᶠ n in atTop, C * ∫ x, Z n x ∂ν < e / 2 := by
    have := hZ0.const_mul C
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hY, hZ, h1] with n hYn hZn hn
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  have h2 : ‖∫ x, X n x ∂ν‖ ≤ ∫ x, (e / (2 * (|K| + 1)) * Y n x + C * Z n x) ∂ν :=
    norm_integral_le_of_norm_le ((hYn.1.const_mul _).add (hZn.const_mul C)) (Eventually.of_forall fun x => hX n x)
  rw [integral_add (hYn.1.const_mul _) (hZn.const_mul C), integral_const_mul, integral_const_mul] at h2
  have h3 : e / (2 * (|K| + 1)) * ∫ x, Y n x ∂ν ≤ e / 2 := by
    calc e / (2 * (|K| + 1)) * ∫ x, Y n x ∂ν ≤ e / (2 * (|K| + 1)) * (|K| + 1) := by
          gcongr
          exact hYn.2.trans ((le_abs_self K).trans (by linarith))
      _ = e / 2 := by field_simp
  linarith

lemma tendsto_integral_of_sub {F : ℕ → Ω → ℝ} {F₀ : Ω → ℝ} (hF : ∀ᶠ n in atTop, Integrable (F n) ν) (hF₀ : Integrable F₀ ν)
    (h : Tendsto (fun n => ∫ x, (F n x - F₀ x) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, F₀ x ∂ν)) := by
  have h1 : Tendsto (fun n => ∫ x, (F n x - F₀ x) ∂ν + ∫ x, F₀ x ∂ν) atTop (𝓝 (0 + ∫ x, F₀ x ∂ν)) := h.add_const _
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hF] with n hn
  rw [integral_sub hn hF₀, sub_add_cancel]

/-! ## The fields -/

lemma ten_thirds_ne_top : ((10 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
lemma ten_thirds_ne_zero : ((10 : ℝ≥0∞) / 3) ≠ 0 := by simp
lemma toReal_ten_thirds : ((10 : ℝ≥0∞) / 3).toReal = 10 / 3 := by simp

lemma integrable_sq {V : Ω → Space3} (h : MemLp V 2 ν) : Integrable (fun x => ‖V x‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

lemma integrable_ten_thirds {V : Ω → Space3} (h : MemLp V ((10 : ℝ≥0∞) / 3) ν) :
    Integrable (fun x => ‖V x‖ ^ ((10 : ℝ) / 3)) ν := by
  have := h.integrable_norm_rpow ten_thirds_ne_zero ten_thirds_ne_top
  simpa only [toReal_ten_thirds] using this

lemma integrable_five_thirds {P : Ω → ℝ} (h : MemLp P ((5 : ℝ≥0∞) / 3) ν) : Integrable (fun x => |P x| ^ ((5 : ℝ) / 3)) ν := by
  have := h.integrable_norm_rpow (by simp) (ENNReal.div_ne_top (by simp) (by simp))
  simpa using this

/-- Fields that converge strongly in `L²` and are bounded in `L^{10/3}`. -/
structure StrongData (ν : Measure Ω) (U : ℕ → Ω → Space3) (U₀ : Ω → Space3) (K : ℝ) : Prop where
  mem : ∀ᶠ n in atTop, MemLp (U n) 2 ν ∧ MemLp (U n) ((10 : ℝ≥0∞) / 3) ν
  bd : ∀ᶠ n in atTop, ∫ x, ‖U n x‖ ^ 2 ∂ν ≤ K ∧ ∫ x, ‖U n x‖ ^ ((10 : ℝ) / 3) ∂ν ≤ K
  mem₀ : MemLp U₀ 2 ν ∧ MemLp U₀ ((10 : ℝ≥0∞) / 3) ν
  lim : Tendsto (fun n => ∫ x, ‖U n x - U₀ x‖ ^ 2 ∂ν) atTop (𝓝 0)

lemma rpow_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ ((10 : ℝ) / 3) ≤ 16 * (a ^ ((10 : ℝ) / 3) + b ^ ((10 : ℝ) / 3)) := by
  have hm : 0 ≤ max a b := le_max_of_le_left ha
  have h1 : (a + b) ^ ((10 : ℝ) / 3) ≤ (2 * max a b) ^ ((10 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by linarith [le_max_left a b, le_max_right a b]) (by norm_num)
  have h2 : (2 : ℝ) ^ ((10 : ℝ) / 3) ≤ 16 := by
    calc (2 : ℝ) ^ ((10 : ℝ) / 3) ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h3 : (max a b) ^ ((10 : ℝ) / 3) ≤ a ^ ((10 : ℝ) / 3) + b ^ ((10 : ℝ) / 3) := by
    have ha' : 0 ≤ a ^ ((10 : ℝ) / 3) := by positivity
    have hb' : 0 ≤ b ^ ((10 : ℝ) / 3) := by positivity
    rcases max_choice a b with h | h <;> rw [h] <;> linarith
  calc (a + b) ^ ((10 : ℝ) / 3) ≤ (2 * max a b) ^ ((10 : ℝ) / 3) := h1
    _ = 2 ^ ((10 : ℝ) / 3) * (max a b) ^ ((10 : ℝ) / 3) := Real.mul_rpow (by norm_num) hm
    _ ≤ 16 * (a ^ ((10 : ℝ) / 3) + b ^ ((10 : ℝ) / 3)) := by gcongr

namespace StrongData

variable {U : ℕ → Ω → Space3} {U₀ : Ω → Space3} {K : ℝ}

lemma sub_sq (hU : StrongData ν U U₀ K) : ∀ᶠ n in atTop, Integrable (fun x => ‖U n x - U₀ x‖ ^ 2) ν :=
  hU.mem.mono fun _ h => integrable_sq (h.1.sub hU.mem₀.1)

/-- The dominating functions. -/
lemma dom [IsFiniteMeasure ν] (hU : StrongData ν U U₀ K) : ∃ K' : ℝ, ∀ᶠ n in atTop,
    Integrable (fun x => (‖U n x‖ + ‖U₀ x‖) ^ 2 + (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) + 1) ν ∧
      ∫ x, ((‖U n x‖ + ‖U₀ x‖) ^ 2 + (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) + 1) ∂ν ≤ K' := by
  refine ⟨2 * K + 2 * ∫ x, ‖U₀ x‖ ^ 2 ∂ν + (16 * K + 16 * ∫ x, ‖U₀ x‖ ^ ((10 : ℝ) / 3) ∂ν) + ν.real Set.univ, ?_⟩
  filter_upwards [hU.mem, hU.bd] with n hn hb
  have i1 := integrable_sq hn.1
  have i2 := integrable_ten_thirds hn.2
  have i3 := integrable_sq hU.mem₀.1
  have i4 := integrable_ten_thirds hU.mem₀.2
  have hD : Integrable (fun x => 2 * ‖U n x‖ ^ 2 + 2 * ‖U₀ x‖ ^ 2 + (16 * ‖U n x‖ ^ ((10 : ℝ) / 3) + 16 * ‖U₀ x‖ ^ ((10 : ℝ) / 3)) + 1) ν :=
    (((i1.const_mul 2).add (i3.const_mul 2)).add ((i2.const_mul 16).add (i4.const_mul 16))).add (integrable_const 1)
  have hle : ∀ x, (‖U n x‖ + ‖U₀ x‖) ^ 2 + (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) + 1
      ≤ 2 * ‖U n x‖ ^ 2 + 2 * ‖U₀ x‖ ^ 2 + (16 * ‖U n x‖ ^ ((10 : ℝ) / 3) + 16 * ‖U₀ x‖ ^ ((10 : ℝ) / 3)) + 1 := by
    intro x
    have h1 := rpow_add_le (norm_nonneg (U n x)) (norm_nonneg (U₀ x))
    nlinarith [sq_nonneg (‖U n x‖ - ‖U₀ x‖)]
  have hm : AEStronglyMeasurable (fun x => (‖U n x‖ + ‖U₀ x‖) ^ 2 + (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) + 1) ν := by
    have h1 : AEMeasurable (fun x => ‖U n x‖ + ‖U₀ x‖) ν :=
      hn.1.aestronglyMeasurable.norm.aemeasurable.add hU.mem₀.1.aestronglyMeasurable.norm.aemeasurable
    exact (((h1.pow_const 2).add (h1.pow_const _)).add_const 1).aestronglyMeasurable
  have hI : Integrable (fun x => (‖U n x‖ + ‖U₀ x‖) ^ 2 + (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) + 1) ν :=
    hD.mono' hm (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hle x)
  refine ⟨hI, (integral_mono hI hD hle).trans (le_of_eq_of_le (b := 2 * (∫ x, ‖U n x‖ ^ 2 ∂ν) + 2 * ∫ x, ‖U₀ x‖ ^ 2 ∂ν + (16 * (∫ x, ‖U n x‖ ^ ((10 : ℝ) / 3) ∂ν) + 16 * ∫ x, ‖U₀ x‖ ^ ((10 : ℝ) / 3) ∂ν)
      + ν.real Set.univ) ?_ ?_)⟩
  · have j1 : Integrable (fun x => 2 * ‖U n x‖ ^ 2) ν := i1.const_mul 2
    have j2 : Integrable (fun x => 16 * ‖U n x‖ ^ ((10 : ℝ) / 3)) ν := i2.const_mul 16
    have j3 : Integrable (fun x => 2 * ‖U₀ x‖ ^ 2) ν := i3.const_mul 2
    have j4 : Integrable (fun x => 16 * ‖U₀ x‖ ^ ((10 : ℝ) / 3)) ν := i4.const_mul 16
    have j5 : Integrable (fun x => 2 * ‖U n x‖ ^ 2 + 2 * ‖U₀ x‖ ^ 2) ν := j1.add j3
    have j6 : Integrable (fun x => 16 * ‖U n x‖ ^ ((10 : ℝ) / 3) + 16 * ‖U₀ x‖ ^ ((10 : ℝ) / 3)) ν := j2.add j4
    have j7 : Integrable (fun x => 2 * ‖U n x‖ ^ 2 + 2 * ‖U₀ x‖ ^ 2 + (16 * ‖U n x‖ ^ ((10 : ℝ) / 3) + 16 * ‖U₀ x‖ ^ ((10 : ℝ) / 3))) ν :=
      j5.add j6
    rw [integral_add j7 (integrable_const 1), integral_add j5 j6, integral_add j1 j3, integral_add j2 j4]
    simp only [integral_const_mul, integral_const, smul_eq_mul, mul_one]
  · linarith [hb.1, hb.2]

lemma linear_split {ε : ℝ} (hε : 0 < ε) (M : ℝ) (hM : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d s : ℝ, 0 ≤ d → 0 ≤ s →
    M * d ≤ ε * (s ^ 2 + s ^ ((10 : ℝ) / 3) + 1) + C * d ^ 2 := by
  refine ⟨M ^ 2 / (4 * ε), by positivity, fun d s hd hs => ?_⟩
  have h1 : 0 ≤ ε * s ^ 2 := by positivity
  have h2 : 0 ≤ ε * s ^ ((10 : ℝ) / 3) := by positivity
  linarith [mul_le_eps_add_sq hε M d]

lemma quadratic_split {ε : ℝ} (hε : 0 < ε) (M : ℝ) (hM : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d s : ℝ, 0 ≤ d → 0 ≤ s →
    M * (d * s) ≤ ε * (s ^ 2 + s ^ ((10 : ℝ) / 3) + 1) + C * d ^ 2 := by
  refine ⟨M ^ 2 / (4 * ε), by positivity, fun d s hd hs => ?_⟩
  have h2 : 0 ≤ ε * s ^ ((10 : ℝ) / 3) := by positivity
  have h : ε * s ^ 2 + M ^ 2 / (4 * ε) * d ^ 2 - M * (d * s) = (2 * ε * s - M * d) ^ 2 / (4 * ε) := by field_simp; ring
  have h3 : 0 ≤ (2 * ε * s - M * d) ^ 2 / (4 * ε) := by positivity
  linarith

lemma cubic_split {ε : ℝ} (hε : 0 < ε) (M : ℝ) (hM : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d s : ℝ, 0 ≤ d → d ≤ s →
    M * (d * s ^ 2) ≤ ε * (s ^ 2 + s ^ ((10 : ℝ) / 3) + 1) + C * d ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_cubic_split (ε := ε / (M + 1)) (by positivity)
  refine ⟨M * C, by positivity, fun d s hd hds => ?_⟩
  have hs := hd.trans hds
  have h1 : 0 ≤ ε * s ^ 2 := by positivity
  have h2 : 0 ≤ s ^ ((10 : ℝ) / 3) := by positivity
  have h3 : M * (ε / (M + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc M * (d * s ^ 2) ≤ M * (ε / (M + 1) * (s ^ ((10 : ℝ) / 3) + 1) + C * d ^ 2) := by gcongr; exact h d s hd hds
    _ = M * (ε / (M + 1)) * (s ^ ((10 : ℝ) / 3) + 1) + M * C * d ^ 2 := by ring
    _ ≤ ε * (s ^ ((10 : ℝ) / 3) + 1) + M * C * d ^ 2 := by gcongr
    _ ≤ _ := by linarith

/-- The common form of the three limits. -/
lemma tendsto_of_bound [IsFiniteMeasure ν] (hU : StrongData ν U U₀ K) {F : ℕ → Ω → ℝ} {F₀ : Ω → ℝ}
    (hF : ∀ᶠ n in atTop, Integrable (F n) ν) (hF₀ : Integrable F₀ ν)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, |F n x - F₀ x| ≤
      ε * ((‖U n x‖ + ‖U₀ x‖) ^ 2 + (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) + 1) + C * ‖U n x - U₀ x‖ ^ 2) :
    Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, F₀ x ∂ν)) := by
  obtain ⟨K', hK'⟩ := hU.dom
  exact tendsto_integral_of_sub hF hF₀ (tendsto_integral_zero_of_split hK' hU.sub_sq hU.lim h)

end StrongData

/-! ## Integrability and limits of the terms -/

lemma aesm_comp {V : Ω → Space3} (h : AEStronglyMeasurable V ν) (i : Fin 3) : AEStronglyMeasurable (fun x => V x i) ν :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable h

lemma abs_comp_le (a : Space3) (i : Fin 3) : |a i| ≤ ‖a‖ := PiLp.norm_apply_le a i

lemma integrable_linear [IsFiniteMeasure ν] {V ζ : Ω → Space3} {M : ℝ} (hV : MemLp V 2 ν) (hζ : AEStronglyMeasurable ζ ν) (hM : ∀ x, ‖ζ x‖ ≤ M) :
    Integrable (fun x => inner ℝ (V x) (ζ x)) ν := by
  have h1 : Integrable V ν := hV.integrable one_le_two
  refine (h1.norm.mul_const M).mono' (hV.aestronglyMeasurable.inner hζ) (Eventually.of_forall fun x => ?_)
  exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM x)

lemma integrable_quadratic {V : Ω → Space3} {ψ : Ω → ℝ} {M : ℝ} (hV : MemLp V 2 ν) (hψ : AEStronglyMeasurable ψ ν) (hM : ∀ x, |ψ x| ≤ M)
    (i m : Fin 3) : Integrable (fun x => V x i * V x m * ψ x) ν := by
  refine ((integrable_sq hV).mul_const M).mono' (((aesm_comp hV.aestronglyMeasurable i).mul (aesm_comp hV.aestronglyMeasurable m)).mul hψ)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
  gcongr
  · exact abs_comp_le _ _
  · exact abs_comp_le _ _
  · exact hM x

lemma integrable_square {V : Ω → Space3} {ψ : Ω → ℝ} {M : ℝ} (hV : MemLp V 2 ν) (hψ : AEStronglyMeasurable ψ ν) (hM : ∀ x, |ψ x| ≤ M) :
    Integrable (fun x => ‖V x‖ ^ 2 * ψ x) ν :=
  (integrable_sq hV).mul_bdd (c := M) hψ (Eventually.of_forall hM)

lemma cube_le {s : ℝ} (hs : 0 ≤ s) : s ^ 3 ≤ 1 + s ^ ((10 : ℝ) / 3) := by
  have h0 : 0 ≤ s ^ ((10 : ℝ) / 3) := by positivity
  rcases le_total s 1 with h | h
  · have : s ^ 3 ≤ 1 := pow_le_one₀ hs h
    linarith
  · have : s ^ (3 : ℝ) ≤ s ^ ((10 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    push_cast at this
    linarith

lemma integrable_cubic [IsFiniteMeasure ν] {V ζ : Ω → Space3} {M : ℝ} (hV : MemLp V ((10 : ℝ≥0∞) / 3) ν) (hζ : AEStronglyMeasurable ζ ν)
    (hM : ∀ x, ‖ζ x‖ ≤ M) : Integrable (fun x => ‖V x‖ ^ 2 * inner ℝ (V x) (ζ x)) ν := by
  refine (((integrable_const (1 : ℝ)).add (integrable_ten_thirds hV)).mul_const M).mono'
    ((hV.aestronglyMeasurable.norm.pow 2).mul (hV.aestronglyMeasurable.inner hζ)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  calc ‖V x‖ ^ 2 * ‖inner ℝ (V x) (ζ x)‖ ≤ ‖V x‖ ^ 2 * (‖V x‖ * M) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM x)
    _ = ‖V x‖ ^ 3 * M := by ring
    _ ≤ (1 + ‖V x‖ ^ ((10 : ℝ) / 3)) * M := by
        have : 0 ≤ M := (norm_nonneg _).trans (hM x)
        gcongr
        exact cube_le (norm_nonneg _)

lemma five_halves_le_ten_thirds : ((5 : ℝ≥0∞) / 2) ≤ 10 / 3 := by
  rw [ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  norm_num

lemma memLp_inner_five_halves [IsFiniteMeasure ν] {V ζ : Ω → Space3} {M : ℝ} (hV : MemLp V ((10 : ℝ≥0∞) / 3) ν)
    (hζ : AEStronglyMeasurable ζ ν) (hM : ∀ x, ‖ζ x‖ ≤ M) : MemLp (fun x => inner ℝ (V x) (ζ x)) ((5 : ℝ≥0∞) / 2) ν := by
  refine (hV.mono_exponent five_halves_le_ten_thirds).of_le_mul (c := M) (hV.aestronglyMeasurable.inner hζ) (Eventually.of_forall fun x => ?_)
  calc ‖inner ℝ (V x) (ζ x)‖ ≤ ‖V x‖ * ‖ζ x‖ := norm_inner_le_norm _ _
    _ ≤ ‖V x‖ * M := by gcongr; exact hM x
    _ = M * ‖V x‖ := mul_comm _ _

lemma integrable_pressure [IsFiniteMeasure ν] {V ζ : Ω → Space3} {P : Ω → ℝ} {M : ℝ} (hP : MemLp P ((5 : ℝ≥0∞) / 3) ν)
    (hV2 : MemLp V 2 ν) (hV : MemLp V ((10 : ℝ≥0∞) / 3) ν) (hζ : AEStronglyMeasurable ζ ν) (hM : ∀ x, ‖ζ x‖ ≤ M) :
    Integrable (fun x => P x * inner ℝ (V x) (ζ x)) ν := by
  obtain ⟨C, hC, h⟩ := exists_pressure_split one_pos
  refine ((((integrable_five_thirds hP).add (integrable_ten_thirds hV)).const_mul 1).add ((integrable_sq hV2).const_mul C)).mul_const M |>.mono'
    (hP.aestronglyMeasurable.mul (hV.aestronglyMeasurable.inner hζ)) (Eventually.of_forall fun x => ?_)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  calc ‖P x * inner ℝ (V x) (ζ x)‖ ≤ |P x| * (‖V x‖ * M) := by
        rw [norm_mul, Real.norm_eq_abs]
        gcongr
        exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM x)
    _ = |P x| * ‖V x‖ * M := by ring
    _ ≤ _ := by
        gcongr
        exact h _ _ (abs_nonneg _) (norm_nonneg _)

namespace StrongData

variable {U : ℕ → Ω → Space3} {U₀ : Ω → Space3} {K : ℝ}

theorem tendsto_linear [IsFiniteMeasure ν] (hU : StrongData ν U U₀ K) {ζ : Ω → Space3} {M : ℝ} (hζ : AEStronglyMeasurable ζ ν)
    (hM : ∀ x, ‖ζ x‖ ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun n => ∫ x, inner ℝ (U n x) (ζ x) ∂ν) atTop (𝓝 (∫ x, inner ℝ (U₀ x) (ζ x) ∂ν)) := by
  refine hU.tendsto_of_bound (hU.mem.mono fun n hn => integrable_linear hn.1 hζ hM) (integrable_linear hU.mem₀.1 hζ hM) fun ε hε => ?_
  obtain ⟨C, hC, h⟩ := linear_split hε M hM0
  refine ⟨C, hC, fun n x => le_trans ?_ (h ‖U n x - U₀ x‖ (‖U n x‖ + ‖U₀ x‖) (norm_nonneg _) (by positivity))⟩
  rw [← inner_sub_left]
  calc |inner ℝ (U n x - U₀ x) (ζ x)| ≤ ‖U n x - U₀ x‖ * ‖ζ x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖U n x - U₀ x‖ * M := by gcongr; exact hM x
    _ = _ := mul_comm _ _

lemma abs_quadratic_sub (a b : Space3) (i m : Fin 3) : |a i * a m - b i * b m| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have e : a i * a m - b i * b m = (a - b) i * a m + b i * (a - b) m := by
    simp only [PiLp.sub_apply]; ring
  rw [e]
  calc |(a - b) i * a m + b i * (a - b) m| ≤ |(a - b) i| * |a m| + |b i| * |(a - b) m| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖a - b‖ * ‖a‖ + ‖b‖ * ‖a - b‖ := by gcongr <;> exact abs_comp_le _ _
    _ = _ := by ring

theorem tendsto_quadratic [IsFiniteMeasure ν] (hU : StrongData ν U U₀ K) {ψ : Ω → ℝ} {M : ℝ} (hψ : AEStronglyMeasurable ψ ν)
    (hM : ∀ x, |ψ x| ≤ M) (hM0 : 0 ≤ M) (i m : Fin 3) :
    Tendsto (fun n => ∫ x, U n x i * U n x m * ψ x ∂ν) atTop (𝓝 (∫ x, U₀ x i * U₀ x m * ψ x ∂ν)) := by
  refine hU.tendsto_of_bound (hU.mem.mono fun n hn => integrable_quadratic hn.1 hψ hM i m) (integrable_quadratic hU.mem₀.1 hψ hM i m)
    fun ε hε => ?_
  obtain ⟨C, hC, h⟩ := quadratic_split hε M hM0
  refine ⟨C, hC, fun n x => le_trans ?_ (h ‖U n x - U₀ x‖ (‖U n x‖ + ‖U₀ x‖) (norm_nonneg _) (by positivity))⟩
  rw [← sub_mul, abs_mul]
  calc |U n x i * U n x m - U₀ x i * U₀ x m| * |ψ x| ≤ (‖U n x - U₀ x‖ * (‖U n x‖ + ‖U₀ x‖)) * M := by
        gcongr
        · exact abs_quadratic_sub _ _ _ _
        · exact hM x
    _ = _ := mul_comm _ _

lemma abs_square_sub (a b : Space3) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have e : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  gcongr
  exact abs_norm_sub_norm_le _ _

theorem tendsto_square [IsFiniteMeasure ν] (hU : StrongData ν U U₀ K) {ψ : Ω → ℝ} {M : ℝ} (hψ : AEStronglyMeasurable ψ ν)
    (hM : ∀ x, |ψ x| ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun n => ∫ x, ‖U n x‖ ^ 2 * ψ x ∂ν) atTop (𝓝 (∫ x, ‖U₀ x‖ ^ 2 * ψ x ∂ν)) := by
  refine hU.tendsto_of_bound (hU.mem.mono fun n hn => integrable_square hn.1 hψ hM) (integrable_square hU.mem₀.1 hψ hM) fun ε hε => ?_
  obtain ⟨C, hC, h⟩ := quadratic_split hε M hM0
  refine ⟨C, hC, fun n x => le_trans ?_ (h ‖U n x - U₀ x‖ (‖U n x‖ + ‖U₀ x‖) (norm_nonneg _) (by positivity))⟩
  rw [← sub_mul, abs_mul]
  calc |‖U n x‖ ^ 2 - ‖U₀ x‖ ^ 2| * |ψ x| ≤ (‖U n x - U₀ x‖ * (‖U n x‖ + ‖U₀ x‖)) * M := by
        gcongr
        · exact abs_square_sub _ _
        · exact hM x
    _ = _ := mul_comm _ _

lemma abs_cubic_sub (a b z : Space3) {M : ℝ} (hz : ‖z‖ ≤ M) :
    |‖a‖ ^ 2 * inner ℝ a z - ‖b‖ ^ 2 * inner ℝ b z| ≤ 2 * M * (‖a - b‖ * (‖a‖ + ‖b‖) ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hz
  have e : ‖a‖ ^ 2 * inner ℝ a z - ‖b‖ ^ 2 * inner ℝ b z = ‖a‖ ^ 2 * inner ℝ (a - b) z + (‖a‖ ^ 2 - ‖b‖ ^ 2) * inner ℝ b z := by
    rw [inner_sub_left]; ring
  have h1 : |inner ℝ (a - b) z| ≤ ‖a - b‖ * M := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have h2 : |inner ℝ b z| ≤ ‖b‖ * M := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  rw [e]
  calc |‖a‖ ^ 2 * inner ℝ (a - b) z + (‖a‖ ^ 2 - ‖b‖ ^ 2) * inner ℝ b z|
      ≤ ‖a‖ ^ 2 * |inner ℝ (a - b) z| + |‖a‖ ^ 2 - ‖b‖ ^ 2| * |inner ℝ b z| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖a‖)]
    _ ≤ ‖a‖ ^ 2 * (‖a - b‖ * M) + (‖a - b‖ * (‖a‖ + ‖b‖)) * (‖b‖ * M) := by
        gcongr
        exact abs_square_sub _ _
    _ = M * ‖a - b‖ * (‖a‖ ^ 2 + (‖a‖ + ‖b‖) * ‖b‖) := by ring
    _ ≤ M * ‖a - b‖ * (2 * (‖a‖ + ‖b‖) ^ 2) := by
        gcongr
        nlinarith [mul_nonneg ha hb]
    _ = _ := by ring

theorem tendsto_cubic [IsFiniteMeasure ν] (hU : StrongData ν U U₀ K) {ζ : Ω → Space3} {M : ℝ} (hζ : AEStronglyMeasurable ζ ν)
    (hM : ∀ x, ‖ζ x‖ ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun n => ∫ x, ‖U n x‖ ^ 2 * inner ℝ (U n x) (ζ x) ∂ν) atTop (𝓝 (∫ x, ‖U₀ x‖ ^ 2 * inner ℝ (U₀ x) (ζ x) ∂ν)) := by
  refine hU.tendsto_of_bound (hU.mem.mono fun n hn => integrable_cubic hn.2 hζ hM) (integrable_cubic hU.mem₀.2 hζ hM) fun ε hε => ?_
  obtain ⟨C, hC, h⟩ := cubic_split hε (2 * M) (by positivity)
  exact ⟨C, hC, fun n x => (abs_cubic_sub _ _ _ (hM x)).trans
    (h ‖U n x - U₀ x‖ (‖U n x‖ + ‖U₀ x‖) (norm_nonneg _) (norm_sub_le _ _))⟩

theorem tendsto_pressure [IsFiniteMeasure ν] (hU : StrongData ν U U₀ K) {P : ℕ → Ω → ℝ} {P₀ : Ω → ℝ} {KP : ℝ}
    (hP : ∀ᶠ n in atTop, MemLp (P n) ((5 : ℝ≥0∞) / 3) ν ∧ ∫ x, |P n x| ^ ((5 : ℝ) / 3) ∂ν ≤ KP)
    (hPw : ∀ φ : Ω → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) ν → Tendsto (fun n => ∫ x, P n x * φ x ∂ν) atTop (𝓝 (∫ x, P₀ x * φ x ∂ν)))
    {ζ : Ω → Space3} {M : ℝ} (hζ : AEStronglyMeasurable ζ ν) (hM : ∀ x, ‖ζ x‖ ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun n => ∫ x, P n x * inner ℝ (U n x) (ζ x) ∂ν) atTop (𝓝 (∫ x, P₀ x * inner ℝ (U₀ x) (ζ x) ∂ν)) := by
  have h1 := hPw _ (memLp_inner_five_halves hU.mem₀.2 hζ hM)
  have h2 : Tendsto (fun n => ∫ x, P n x * inner ℝ (U n x - U₀ x) (ζ x) ∂ν) atTop (𝓝 0) := by
    obtain ⟨K', hK'⟩ := hU.dom
    refine tendsto_integral_zero_of_split (K := KP + K') (Y := fun n x => |P n x| ^ ((5 : ℝ) / 3) +
      ((‖U n x‖ + ‖U₀ x‖) ^ 2 + (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) + 1)) ?_ hU.sub_sq hU.lim fun ε hε => ?_
    · filter_upwards [hP, hK'] with n hn hn'
      refine ⟨(integrable_five_thirds hn.1).add hn'.1, ?_⟩
      rw [integral_add (integrable_five_thirds hn.1) hn'.1]
      exact add_le_add hn.2 hn'.2
    · obtain ⟨C, hC, h⟩ := exists_pressure_split (ε := ε / (M + 1)) (by positivity)
      refine ⟨M * C, by positivity, fun n x => ?_⟩
      have h3 : M * (ε / (M + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      have h4 : ‖U n x - U₀ x‖ ^ ((10 : ℝ) / 3) ≤ (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) (by norm_num)
      have h5 : 0 ≤ (‖U n x‖ + ‖U₀ x‖) ^ 2 := by positivity
      calc |P n x * inner ℝ (U n x - U₀ x) (ζ x)| ≤ |P n x| * (‖U n x - U₀ x‖ * M) := by
            rw [abs_mul]
            gcongr
            exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hM x)
        _ = M * (|P n x| * ‖U n x - U₀ x‖) := by ring
        _ ≤ M * (ε / (M + 1) * (|P n x| ^ ((5 : ℝ) / 3) + ‖U n x - U₀ x‖ ^ ((10 : ℝ) / 3)) + C * ‖U n x - U₀ x‖ ^ 2) := by
            gcongr
            exact h _ _ (abs_nonneg _) (norm_nonneg _)
        _ = M * (ε / (M + 1)) * (|P n x| ^ ((5 : ℝ) / 3) + ‖U n x - U₀ x‖ ^ ((10 : ℝ) / 3)) + M * C * ‖U n x - U₀ x‖ ^ 2 := by ring
        _ ≤ ε * (|P n x| ^ ((5 : ℝ) / 3) + ((‖U n x‖ + ‖U₀ x‖) ^ 2 + (‖U n x‖ + ‖U₀ x‖) ^ ((10 : ℝ) / 3) + 1))
              + M * C * ‖U n x - U₀ x‖ ^ 2 := by
            gcongr
            linarith
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [hP, hU.mem] with n hn hn'
  rw [← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_sub_left]
    ring
  · exact integrable_pressure hn.1 (hn'.1.sub hU.mem₀.1) (hn'.2.sub hU.mem₀.2) hζ hM
  · exact integrable_pressure hn.1 hU.mem₀.1 hU.mem₀.2 hζ hM

end StrongData

lemma integrable_inner_sq {V W : Ω → Space3} (hV : MemLp V 2 ν) (hW : MemLp W 2 ν) : Integrable (fun x => inner ℝ (V x) (W x)) ν := by
  refine ((integrable_sq hV).add (integrable_sq hW)).mono' (hV.aestronglyMeasurable.inner hW.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖V x‖ - ‖W x‖), sq_nonneg ‖V x‖, sq_nonneg ‖W x‖]

/-- Weighted lower semicontinuity of the Dirichlet term. -/
theorem eventually_dirichlet_le {G : ℕ → Ω → Space3} {G₀ : Ω → Space3} (hG : ∀ᶠ n in atTop, MemLp (G n) 2 ν) (hG₀ : MemLp G₀ 2 ν)
    (hw : ∀ φ : Ω → Space3, MemLp φ 2 ν → Tendsto (fun n => ∫ x, inner ℝ (G n x) (φ x) ∂ν) atTop (𝓝 (∫ x, inner ℝ (G₀ x) (φ x) ∂ν)))
    {ψ : Ω → ℝ} {M : ℝ} (hψ : AEStronglyMeasurable ψ ν) (hM : ∀ x, |ψ x| ≤ M) (hpos : ∀ᵐ x ∂ν, 0 ≤ ψ x) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∫ x, ‖G₀ x‖ ^ 2 * ψ x ∂ν - e ≤ ∫ x, ‖G n x‖ ^ 2 * ψ x ∂ν := by
  have hφ : MemLp (fun x => ψ x • G₀ x) 2 ν :=
    hG₀.of_le_mul (c := M) (hψ.smul hG₀.aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [norm_smul]; gcongr; exact hM x)
  have e0 : ∫ x, inner ℝ (G₀ x) (ψ x • G₀ x) ∂ν = ∫ x, ‖G₀ x‖ ^ 2 * ψ x ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have h1 := hw _ hφ
  rw [e0] at h1
  have h2 := h1.eventually (lt_mem_nhds (show ∫ x, ‖G₀ x‖ ^ 2 * ψ x ∂ν - e / 2 < _ by linarith))
  filter_upwards [hG, h2] with n hn hn'
  have i1 := integrable_square hn hψ hM
  have i0 := integrable_square hG₀ hψ hM
  have i2 : Integrable (fun x => inner ℝ (G n x) (ψ x • G₀ x)) ν := integrable_inner_sq hn hφ
  have h3 : ∫ x, (2 * inner ℝ (G n x) (ψ x • G₀ x) - ‖G₀ x‖ ^ 2 * ψ x) ∂ν ≤ ∫ x, ‖G n x‖ ^ 2 * ψ x ∂ν := by
    refine integral_mono_ae ((i2.const_mul 2).sub i0) i1 ?_
    filter_upwards [hpos] with x hx
    have h4 := mul_nonneg (sq_nonneg ‖G n x - G₀ x‖) hx
    rw [norm_sub_sq_real] at h4
    simp only [inner_smul_right]
    nlinarith
  rw [integral_sub (i2.const_mul 2) i0, integral_const_mul] at h3
  linarith

/-! ## The equation and the local energy inequality -/

/-- The integrand of the equation. -/
noncomputable def nsTerm (V ζ : Ω → Space3) (ψ : Fin 3 → Fin 3 → Ω → ℝ) (P χ : Ω → ℝ) (x : Ω) : ℝ :=
  -inner ℝ (V x) (ζ x) - ∑ i : Fin 3, ∑ m : Fin 3, V x i * V x m * ψ i m x - P x * χ x

/-- The integrand of the local energy inequality. -/
noncomputable def leiTerm (V ζ : Ω → Space3) (G : Fin 3 → Ω → Space3) (P ψ φ : Ω → ℝ) (x : Ω) : ℝ :=
  -(1 / 2 : ℝ) * ‖V x‖ ^ 2 * ψ x + (∑ i : Fin 3, ‖G i x‖ ^ 2) * φ x - ((1 / 2 : ℝ) * ‖V x‖ ^ 2 + P x) * inner ℝ (V x) (ζ x)

lemma integrable_mul_bounded [IsFiniteMeasure ν] {P χ : Ω → ℝ} {M : ℝ} (hP : MemLp P ((5 : ℝ≥0∞) / 3) ν) (hχ : AEStronglyMeasurable χ ν)
    (hM : ∀ x, |χ x| ≤ M) : Integrable (fun x => P x * χ x) ν := by
  have h1 : Integrable P ν := hP.integrable (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num)
  exact h1.mul_bdd (c := M) hχ (Eventually.of_forall hM)

lemma integral_nsTerm [IsFiniteMeasure ν] {V ζ : Ω → Space3} {ψ : Fin 3 → Fin 3 → Ω → ℝ} {P χ : Ω → ℝ} {M : ℝ}
    (hV : MemLp V 2 ν) (hP : MemLp P ((5 : ℝ≥0∞) / 3) ν) (hζ : AEStronglyMeasurable ζ ν) (hζM : ∀ x, ‖ζ x‖ ≤ M)
    (hψ : ∀ i m, AEStronglyMeasurable (ψ i m) ν) (hψM : ∀ i m x, |ψ i m x| ≤ M) (hχ : AEStronglyMeasurable χ ν) (hχM : ∀ x, |χ x| ≤ M) :
    Integrable (nsTerm V ζ ψ P χ) ν ∧ ∫ x, nsTerm V ζ ψ P χ x ∂ν =
      -(∫ x, inner ℝ (V x) (ζ x) ∂ν) - ∑ i : Fin 3, ∑ m : Fin 3, ∫ x, V x i * V x m * ψ i m x ∂ν - ∫ x, P x * χ x ∂ν := by
  have i1 := integrable_linear hV hζ hζM
  have i2 := fun i m => integrable_quadratic hV (hψ i m) (hψM i m) i m
  have i3 := integrable_mul_bounded hP hχ hχM
  have i4 : Integrable (fun x => ∑ i : Fin 3, ∑ m : Fin 3, V x i * V x m * ψ i m x) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => i2 i m
  have i5 : Integrable (fun x => -inner ℝ (V x) (ζ x) - ∑ i : Fin 3, ∑ m : Fin 3, V x i * V x m * ψ i m x) ν := i1.neg.sub i4
  refine ⟨i5.sub i3, ?_⟩
  unfold nsTerm
  have i1' : Integrable (fun x => -inner ℝ (V x) (ζ x)) ν := i1.neg
  rw [integral_sub i5 i3, integral_sub i1' i4, integral_neg, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => i2 i m]
  congr 3
  funext i
  exact integral_finsetSum _ fun m _ => i2 i m

theorem tendsto_nsTerm [IsFiniteMeasure ν] {U : ℕ → Ω → Space3} {U₀ : Ω → Space3} {K : ℝ} (hU : StrongData ν U U₀ K)
    {P : ℕ → Ω → ℝ} {P₀ : Ω → ℝ} (hP : ∀ᶠ n in atTop, MemLp (P n) ((5 : ℝ≥0∞) / 3) ν) (hP₀ : MemLp P₀ ((5 : ℝ≥0∞) / 3) ν)
    (hPw : ∀ φ : Ω → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) ν → Tendsto (fun n => ∫ x, P n x * φ x ∂ν) atTop (𝓝 (∫ x, P₀ x * φ x ∂ν)))
    {ζ : Ω → Space3} {ψ : Fin 3 → Fin 3 → Ω → ℝ} {χ : Ω → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hζ : AEStronglyMeasurable ζ ν) (hζM : ∀ x, ‖ζ x‖ ≤ M)
    (hψ : ∀ i m, AEStronglyMeasurable (ψ i m) ν) (hψM : ∀ i m x, |ψ i m x| ≤ M) (hχ : AEStronglyMeasurable χ ν) (hχM : ∀ x, |χ x| ≤ M) :
    Tendsto (fun n => ∫ x, nsTerm (U n) ζ ψ (P n) χ x ∂ν) atTop (𝓝 (∫ x, nsTerm U₀ ζ ψ P₀ χ x ∂ν)) := by
  rw [(integral_nsTerm hU.mem₀.1 hP₀ hζ hζM hψ hψM hχ hχM).2]
  have h1 := ((hU.tendsto_linear hζ hζM hM0).neg.sub
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun m _ => hU.tendsto_quadratic (hψ i m) (hψM i m) hM0 i m)).sub
    (hPw χ (MemLp.of_bound hχ M (Eventually.of_forall hχM)))
  refine h1.congr' ?_
  filter_upwards [hU.mem, hP] with n hn hn'
  exact (integral_nsTerm hn.1 hn' hζ hζM hψ hψM hχ hχM).2.symm

lemma integral_leiTerm [IsFiniteMeasure ν] {V ζ : Ω → Space3} {G : Fin 3 → Ω → Space3} {P ψ φ : Ω → ℝ} {M : ℝ}
    (hV : MemLp V 2 ν) (hV' : MemLp V ((10 : ℝ≥0∞) / 3) ν) (hG : ∀ i, MemLp (G i) 2 ν) (hP : MemLp P ((5 : ℝ≥0∞) / 3) ν)
    (hζ : AEStronglyMeasurable ζ ν) (hζM : ∀ x, ‖ζ x‖ ≤ M)
    (hψ : AEStronglyMeasurable ψ ν) (hψM : ∀ x, |ψ x| ≤ M) (hφ : AEStronglyMeasurable φ ν) (hφM : ∀ x, |φ x| ≤ M) :
    Integrable (leiTerm V ζ G P ψ φ) ν ∧ ∫ x, leiTerm V ζ G P ψ φ x ∂ν =
      -(1 / 2 : ℝ) * (∫ x, ‖V x‖ ^ 2 * ψ x ∂ν) + ∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2 * φ x ∂ν
        - ((1 / 2 : ℝ) * (∫ x, ‖V x‖ ^ 2 * inner ℝ (V x) (ζ x) ∂ν) + ∫ x, P x * inner ℝ (V x) (ζ x) ∂ν) := by
  have i1 : Integrable (fun x => -(1 / 2 : ℝ) * (‖V x‖ ^ 2 * ψ x)) ν := (integrable_square hV hψ hψM).const_mul _
  have i2 := fun i => integrable_square (hG i) hφ hφM
  have i3 : Integrable (fun x => (1 / 2 : ℝ) * (‖V x‖ ^ 2 * inner ℝ (V x) (ζ x))) ν := (integrable_cubic hV' hζ hζM).const_mul _
  have i4 := integrable_pressure hP hV hV' hζ hζM
  have i5 : Integrable (fun x => ∑ i : Fin 3, ‖G i x‖ ^ 2 * φ x) ν := integrable_finsetSum _ fun i _ => i2 i
  have i6 : Integrable (fun x => -(1 / 2 : ℝ) * (‖V x‖ ^ 2 * ψ x) + ∑ i : Fin 3, ‖G i x‖ ^ 2 * φ x) ν := i1.add i5
  have i7 : Integrable (fun x => (1 / 2 : ℝ) * (‖V x‖ ^ 2 * inner ℝ (V x) (ζ x)) + P x * inner ℝ (V x) (ζ x)) ν := i3.add i4
  have e : leiTerm V ζ G P ψ φ = fun x => -(1 / 2 : ℝ) * (‖V x‖ ^ 2 * ψ x) + ∑ i : Fin 3, ‖G i x‖ ^ 2 * φ x
      - ((1 / 2 : ℝ) * (‖V x‖ ^ 2 * inner ℝ (V x) (ζ x)) + P x * inner ℝ (V x) (ζ x)) := by
    funext x
    unfold leiTerm
    rw [Finset.sum_mul]
    ring
  rw [e]
  refine ⟨i6.sub i7, ?_⟩
  rw [integral_sub i6 i7, integral_add i1 i5, integral_add i3 i4, integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => i2 i]

theorem leiTerm_limit [IsFiniteMeasure ν] {U : ℕ → Ω → Space3} {U₀ : Ω → Space3} {K : ℝ} (hU : StrongData ν U U₀ K)
    {P : ℕ → Ω → ℝ} {P₀ : Ω → ℝ} {KP : ℝ} (hP : ∀ᶠ n in atTop, MemLp (P n) ((5 : ℝ≥0∞) / 3) ν ∧ ∫ x, |P n x| ^ ((5 : ℝ) / 3) ∂ν ≤ KP)
    (hP₀ : MemLp P₀ ((5 : ℝ≥0∞) / 3) ν)
    (hPw : ∀ φ : Ω → ℝ, MemLp φ ((5 : ℝ≥0∞) / 2) ν → Tendsto (fun n => ∫ x, P n x * φ x ∂ν) atTop (𝓝 (∫ x, P₀ x * φ x ∂ν)))
    {G : ℕ → Fin 3 → Ω → Space3} {G₀ : Fin 3 → Ω → Space3} (hG : ∀ᶠ n in atTop, ∀ i, MemLp (G n i) 2 ν) (hG₀ : ∀ i, MemLp (G₀ i) 2 ν)
    (hGw : ∀ i, ∀ φ : Ω → Space3, MemLp φ 2 ν →
      Tendsto (fun n => ∫ x, inner ℝ (G n i x) (φ x) ∂ν) atTop (𝓝 (∫ x, inner ℝ (G₀ i x) (φ x) ∂ν)))
    {ζ : Ω → Space3} {ψ φ : Ω → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hζ : AEStronglyMeasurable ζ ν) (hζM : ∀ x, ‖ζ x‖ ≤ M)
    (hψ : AEStronglyMeasurable ψ ν) (hψM : ∀ x, |ψ x| ≤ M) (hφ : AEStronglyMeasurable φ ν) (hφM : ∀ x, |φ x| ≤ M) (hpos : ∀ᵐ x ∂ν, 0 ≤ φ x)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∫ x, leiTerm (U n) ζ (G n) (P n) ψ φ x ∂ν ≤ e) :
    ∫ x, leiTerm U₀ ζ G₀ P₀ ψ φ x ∂ν ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  rw [zero_add]
  have l1 := hU.tendsto_square hψ hψM hM0
  have l2 := hU.tendsto_cubic hζ hζM hM0
  have l3 := hU.tendsto_pressure hP hPw hζ hζM hM0
  have l4 := (l1.const_mul (-(1 / 2 : ℝ))).sub ((l2.const_mul (1 / 2 : ℝ)).add l3)
  have e1 := l4.eventually (lt_mem_nhds (sub_lt_self _ (show 0 < e / 5 by positivity)))
  have e2 : ∀ᶠ n in atTop, ∀ i : Fin 3, ∫ x, ‖G₀ i x‖ ^ 2 * φ x ∂ν - e / 5 ≤ ∫ x, ‖G n i x‖ ^ 2 * φ x ∂ν :=
    eventually_all.2 fun i => eventually_dirichlet_le (hG.mono fun n hn => hn i) (hG₀ i) (hGw i) hφ hφM hpos (by positivity)
  obtain ⟨n, h1, h2, h3, h4, h5, h6⟩ := (e1.and (e2.and ((h (e / 5) (by positivity)).and (hU.mem.and (hP.and hG))))).exists
  rw [(integral_leiTerm h4.1 h4.2 h6 h5.1 hζ hζM hψ hψM hφ hφM).2] at h3
  rw [(integral_leiTerm hU.mem₀.1 hU.mem₀.2 hG₀ hP₀ hζ hζM hψ hψM hφ hφM).2]
  have g0 := h2 0
  have g1 := h2 1
  have g2 := h2 2
  rw [Fin.sum_univ_three] at h3 ⊢
  linarith

end NavierStokesPrevalence.LerayHopf
