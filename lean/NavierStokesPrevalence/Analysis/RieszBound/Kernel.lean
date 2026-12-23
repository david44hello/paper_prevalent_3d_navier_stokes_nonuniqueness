-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.RieszBound.Conj
public import Mathlib.Basic.Real.Sign
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.RieszBound

open scoped BigOperators ENNReal FourierTransform
open MeasureTheory Filter Topology

/-! # The transform of the truncated Hilbert kernel -/

/-- The odd function `sgn(η) (e^{-2πa|η|} - e^{-2πb|η|})`. -/
noncomputable def dsym (a b η : ℝ) : ℝ :=
  if 0 ≤ η then Real.exp (-(2 * Real.pi * a) * η) - Real.exp (-(2 * Real.pi * b) * η)
  else Real.exp (2 * Real.pi * b * η) - Real.exp (2 * Real.pi * a * η)

theorem continuous_dsym (a b : ℝ) : Continuous (dsym a b) := by
  unfold dsym
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
  intro x hx
  subst hx
  simp

theorem abs_exp_sub_exp_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) : |Real.exp x - Real.exp y| ≤ 1 := by
  have h1 := Real.exp_le_one_iff.2 hx
  have h2 := Real.exp_le_one_iff.2 hy
  rw [abs_le]
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos y]

theorem abs_dsym_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (η : ℝ) : |dsym a b η| ≤ 1 := by
  have hpi := Real.pi_pos
  unfold dsym
  split_ifs with h
  · apply abs_exp_sub_exp_le
    · have : 0 ≤ 2 * Real.pi * a * η := by positivity
      linarith
    · have : 0 ≤ 2 * Real.pi * b * η := by positivity
      linarith
  · push Not at h
    apply abs_exp_sub_exp_le
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le

theorem integrableOn_dsym_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntegrableOn (dsym a b) (Set.Ioi 0) := by
  have hpi := Real.pi_pos
  have h1 : IntegrableOn (fun η : ℝ => Real.exp (-(2 * Real.pi * a) * η) - Real.exp (-(2 * Real.pi * b) * η)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by have : 0 < 2 * Real.pi * a := by positivity
                                  linarith) 0).sub
      (integrableOn_exp_mul_Ioi (by have : 0 < 2 * Real.pi * b := by positivity
                                    linarith) 0)
  refine h1.congr_fun (fun η hη => ?_) measurableSet_Ioi
  simp only [dsym, ite_eq_left (Set.mem_Ioi.1 hη).le]

theorem dsym_eq_of_nonpos {a b η : ℝ} (hη : η ≤ 0) :
    dsym a b η = Real.exp (2 * Real.pi * b * η) - Real.exp (2 * Real.pi * a * η) := by
  rcases hη.eq_or_lt with h | h
  · subst h; simp [dsym]
  · simp only [dsym, ite_eq_right (not_le.2 h)]

theorem integrableOn_dsym_Iic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntegrableOn (dsym a b) (Set.Iic 0) := by
  have hpi := Real.pi_pos
  have h1 : IntegrableOn (fun η : ℝ => Real.exp (2 * Real.pi * b * η) - Real.exp (2 * Real.pi * a * η)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (by positivity) 0).sub (integrableOn_exp_mul_Iic (by positivity) 0)
  exact h1.congr_fun (fun η hη => (dsym_eq_of_nonpos hη).symm) measurableSet_Iic

theorem integrable_dsym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Integrable (dsym a b) := by
  have h := (integrableOn_dsym_Iic ha hb).union (integrableOn_dsym_Ioi ha hb)
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at h

theorem exp_integral_Ioi {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (fun η : ℝ => Complex.exp ((-(2 * Real.pi) * (a + s * Complex.I)) * η)) (Set.Ioi 0) ∧
    ∫ η : ℝ in Set.Ioi 0, Complex.exp ((-(2 * Real.pi) * (a + s * Complex.I)) * η) = 1 / (2 * Real.pi * (a + s * Complex.I)) := by
  have hre : ((-(2 * Real.pi) * (a + s * Complex.I) : ℂ)).re < 0 := by
    have : 0 < 2 * Real.pi * a := by positivity
    simp; linarith
  refine ⟨integrableOn_exp_mul_complex_Ioi hre 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_mul, neg_div_neg_eq]

theorem exp_integral_Iic {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (fun η : ℝ => Complex.exp ((2 * Real.pi * (a - s * Complex.I)) * η)) (Set.Iic 0) ∧
    ∫ η : ℝ in Set.Iic 0, Complex.exp ((2 * Real.pi * (a - s * Complex.I)) * η) = 1 / (2 * Real.pi * (a - s * Complex.I)) := by
  have hre : 0 < ((2 * Real.pi * (a - s * Complex.I) : ℂ)).re := by
    have : 0 < 2 * Real.pi * a := by positivity
    simp; linarith
  refine ⟨integrableOn_exp_mul_complex_Iic hre 0, ?_⟩
  rw [integral_exp_mul_complex_Iic hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem add_mul_I_ne {a : ℝ} (ha : 0 < a) (s : ℝ) : (a : ℂ) + s * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact ha.ne' this

theorem sub_mul_I_ne {a : ℝ} (ha : 0 < a) (s : ℝ) : (a : ℂ) - s * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact ha.ne' this

theorem qker_eq_complex {a : ℝ} (ha : 0 < a) (s : ℝ) :
    1 / (2 * Real.pi * (a + s * Complex.I)) - 1 / (2 * Real.pi * (a - s * Complex.I)) = - Complex.I * (qker a s : ℂ) := by
  have h1 := add_mul_I_ne ha s
  have h2 := sub_mul_I_ne ha s
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h3 : ((s : ℂ) ^ 2 + (a : ℂ) ^ 2) = (a + s * Complex.I) * (a - s * Complex.I) := by
    ring_nf; rw [Complex.I_sq]; ring
  simp only [qker]
  push_cast
  rw [h3]
  field_simp
  ring

theorem fourier_dsym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    ∫ η : ℝ, Complex.exp (((-2 * Real.pi * η * s : ℝ) : ℂ) * Complex.I) * (dsym a b η : ℂ) = - Complex.I * (dker a b s : ℂ) := by
  have hint : Integrable fun η : ℝ => Complex.exp (((-2 * Real.pi * η * s : ℝ) : ℂ) * Complex.I) * (dsym a b η : ℂ) := by
    refine (integrable_dsym ha hb).ofReal.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun η => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  obtain ⟨ia, va⟩ := exp_integral_Ioi ha s
  obtain ⟨ib, vb⟩ := exp_integral_Ioi hb s
  obtain ⟨ja, wa⟩ := exp_integral_Iic ha s
  obtain ⟨jb, wb⟩ := exp_integral_Iic hb s
  have h1 : ∫ η : ℝ in Set.Ioi 0, Complex.exp (((-2 * Real.pi * η * s : ℝ) : ℂ) * Complex.I) * (dsym a b η : ℂ)
      = 1 / (2 * Real.pi * (a + s * Complex.I)) - 1 / (2 * Real.pi * (b + s * Complex.I)) := by
    rw [← va, ← vb, ← integral_sub ia ib]
    refine setIntegral_congr_fun measurableSet_Ioi fun η hη => ?_
    simp only [dsym, ite_eq_left (Set.mem_Ioi.1 hη).le]
    push_cast
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  have h2 : ∫ η : ℝ in Set.Iic 0, Complex.exp (((-2 * Real.pi * η * s : ℝ) : ℂ) * Complex.I) * (dsym a b η : ℂ)
      = 1 / (2 * Real.pi * (b - s * Complex.I)) - 1 / (2 * Real.pi * (a - s * Complex.I)) := by
    rw [← wa, ← wb, ← integral_sub jb ja]
    refine setIntegral_congr_fun measurableSet_Iic fun η hη => ?_
    simp only [dsym_eq_of_nonpos (Set.mem_Iic.1 hη)]
    push_cast
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn, h1, h2]
  have ea := qker_eq_complex ha s
  have eb := qker_eq_complex hb s
  simp only [dker]
  push_cast
  linear_combination ea - eb

theorem dker_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    dker a b s = ((b ^ 2 - a ^ 2) / Real.pi) * (s / (s ^ 2 + b ^ 2)) * (1 / (s ^ 2 + a ^ 2)) := by
  have h1 : s ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : s ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hpi := Real.pi_pos.ne'
  simp only [dker, qker]
  field_simp
  ring

theorem integrable_dker {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Integrable (dker a b) := by
  have h1 : Integrable fun s : ℝ => 1 / (s ^ 2 + a ^ 2) := by
    refine ((integrable_pker ha).const_mul (Real.pi / a)).congr (Eventually.of_forall fun s => ?_)
    have h1 : s ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hpi := Real.pi_pos.ne'
    simp only [pker]
    field_simp
  have h2 : Integrable fun s : ℝ => ((b ^ 2 - a ^ 2) / Real.pi) * (s / (s ^ 2 + b ^ 2)) * (1 / (s ^ 2 + a ^ 2)) := by
    refine h1.bdd_mul (c := |(b ^ 2 - a ^ 2) / Real.pi| * (1 / b)) (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    have h3 : 0 < s ^ 2 + b ^ 2 := by positivity
    rw [abs_div, abs_of_pos h3, div_le_div_iff₀ h3 hb]
    nlinarith [sq_nonneg (|s| - b), sq_abs s]
  exact h2.congr (Eventually.of_forall fun s => (dker_eq ha hb s).symm)

/-- The transform of the truncated Hilbert kernel. -/
theorem transform_dker {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (η : ℝ) :
    ∫ s : ℝ, (dker a b s : ℂ) * Complex.exp (((-2 * Real.pi * (s * η) : ℝ) : ℂ) * Complex.I) = - Complex.I * (dsym a b η : ℂ) := by
  have hF : 𝓕 (fun η : ℝ => (dsym a b η : ℂ)) = fun s : ℝ => - Complex.I * (dker a b s : ℂ) := by
    funext s
    rw [Real.fourier_real_eq_integral_exp_smul, ← fourier_dsym ha hb s]
    simp only [smul_eq_mul]
  have hinv := Continuous.fourierInv_fourier_eq (f := fun η : ℝ => (dsym a b η : ℂ))
    (Complex.continuous_ofReal.comp (continuous_dsym a b)) (integrable_dsym ha hb).ofReal
    (by rw [hF]; exact (integrable_dker ha hb).ofReal.const_mul _)
  have h1 := congrFun hinv η
  rw [hF, Real.fourierInv_eq'] at h1
  simp only [smul_eq_mul] at h1
  have hodd : ∀ s, dker a b (-s) = - dker a b s := by
    intro s; simp only [dker, qker]; rw [neg_sq]; ring
  rw [← h1, ← integral_const_mul, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [hodd]
  have h2 : (((-2 * Real.pi * (-s * η) : ℝ) : ℂ) * Complex.I) = ((2 * Real.pi * inner ℝ s η : ℝ) : ℂ) * Complex.I := by
    congr 2; simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [h2]
  push_cast
  linear_combination (- (dker a b s : ℂ) * Complex.exp (2 * Real.pi * (inner ℝ s η : ℝ) * Complex.I)) * Complex.I_mul_I

theorem tendsto_dsym (η : ℝ) :
    Tendsto (fun n : ℕ => dsym (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) η) atTop (𝓝 (Real.sign η)) := by
  have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpi := Real.pi_pos
  have hsmall : ∀ c : ℝ, Tendsto (fun n : ℕ => Real.exp (c * (1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
    intro c
    have := (Real.continuous_exp.tendsto _).comp (hs.const_mul c)
    simpa [Function.comp_def] using this
  have hbig : ∀ c : ℝ, c < 0 → Tendsto (fun n : ℕ => Real.exp (c * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    intro c hc
    exact Real.tendsto_exp_atBot.comp (hN.const_mul_atTop_of_neg hc)
  rcases lt_trichotomy η 0 with h | h | h
  · rw [Real.sign_of_neg h]
    have h1 := (hbig (2 * Real.pi * η) (mul_neg_of_pos_of_neg (by positivity) h)).sub (hsmall (2 * Real.pi * η))
    rw [zero_sub] at h1
    refine h1.congr fun n => ?_
    rw [dsym_eq_of_nonpos h.le]
    congr 2 <;> ring
  · subst h
    simp [dsym]
  · rw [Real.sign_of_pos h]
    have h1 := (hsmall (-(2 * Real.pi * η))).sub (hbig (-(2 * Real.pi * η)) (by have : 0 < 2 * Real.pi * η := by positivity
                                                                                linarith))
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    simp only [dsym, ite_eq_left h.le]
    congr 2 <;> ring

end NavierStokesPrevalence.RieszBound
