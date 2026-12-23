-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.Fourier
public import NavierStokesPrevalence.Analysis.HeatDrift.Dilation
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.HeatDrift

open scoped BigOperators ContDiff ENNReal ComplexConjugate FourierTransform
open MeasureTheory Filter Topology

/-! # Multiplication operators and compactness of `e^{tΔ} ℙ ∂_k (b ·)` -/

/-- The `L²` Fourier transform of an integrable function is given by the integral. -/
theorem fourier_toLp_ae {g : Space3 → ℂ} (h1 : Integrable g) (h2 : MemLp g 2 (volume : Measure Space3)) :
    ((𝓕 (h2.toLp g) : Lp ℂ 2 (volume : Measure Space3)) : Space3 → ℂ) =ᵐ[volume] 𝓕 g := by
  have hcont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) h1
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two) hcont.locallyIntegrable ?_
  intro φ hφ hφc
  set Φ : SchwartzMap Space3 ℂ := (hφc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ) with hΦ
  have hΦx : ∀ x, Φ x = (φ x : ℂ) := fun x => rfl
  have e1 := congrArg (fun T => T Φ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp g))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e1
  have e2 : ∫ x, (𝓕 (Φ : Space3 → ℂ)) x • g x = ∫ x, Φ x • (𝓕 g) x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure Space3))
      (ν := (volume : Measure Space3)) (L := innerₗ Space3) Real.continuous_fourierChar
      (by exact continuous_inner) Φ.integrable h1
    rw [flip_innerₗ] at h
    exact h
  have e3 : ∫ x, (𝓕 Φ : SchwartzMap Space3 ℂ) x • (h2.toLp g) x = ∫ x, (𝓕 (Φ : Space3 → ℂ)) x • g x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]; rfl
  rw [e3, e2] at e1
  simp only [hΦx] at e1
  simpa [Complex.real_smul] using e1.symm

/-! ## Multiplication by a bounded function -/

/-- Bounded measurable functions. -/
structure IsBddMeas (b : Space3 → ℝ) (C : ℝ) : Prop where
  measurable : Measurable b
  bound : ∀ x, |b x| ≤ C

theorem IsBddMeas.memLp_mul {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C) (f : L2Scalar) :
    MemLp (fun x => b x * f x) 2 (volume : Measure Space3) :=
  (Lp.memLp f).of_le_mul (c := C) (hb.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb.bound x) (norm_nonneg _))

theorem exists_mulB {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C) :
    ∃ A : L2Scalar →L[ℝ] L2Scalar, ‖A‖ ≤ C ∧ ∀ f, A f =ᵐ[volume] fun x => b x * f x := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb.bound 0)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => (hb.memLp_mul f).toLp _
      map_add' := fun f g => Lp.ext ?_
      map_smul' := fun a f => Lp.ext ?_ } C fun f => ?_, LinearMap.mkContinuous_norm_le _ hC _,
      fun f => (hb.memLp_mul f).coeFn_toLp⟩
  · filter_upwards [(hb.memLp_mul (f + g)).coeFn_toLp, (hb.memLp_mul f).coeFn_toLp, (hb.memLp_mul g).coeFn_toLp,
      Lp.coeFn_add ((hb.memLp_mul f).toLp _) ((hb.memLp_mul g).toLp _), Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
  · filter_upwards [(hb.memLp_mul (a • f)).coeFn_toLp, (hb.memLp_mul f).coeFn_toLp,
      Lp.coeFn_smul a ((hb.memLp_mul f).toLp _), Lp.coeFn_smul a f] with x h1 h2 h4 h5
    simp only [RingHom.id_apply]
    rw [h1, h4, Pi.smul_apply, h2, h5, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(hb.memLp_mul f).coeFn_toLp] with x h1
    change ‖(hb.memLp_mul f).toLp _ x‖ ≤ _
    rw [h1, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb.bound x) (norm_nonneg _)

open Classical in
/-- Multiplication by `b`, and zero if `b` is not bounded and measurable. -/
noncomputable def mulB (b : Space3 → ℝ) : L2Scalar →L[ℝ] L2Scalar :=
  if h : ∃ C : ℝ, IsBddMeas b C then (exists_mulB h.choose_spec).choose else 0

theorem mulB_ae {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C) (f : L2Scalar) :
    mulB b f =ᵐ[volume] fun x => b x * f x := by
  have h : ∃ C : ℝ, IsBddMeas b C := ⟨C, hb⟩
  rw [mulB, dite_eq_left h]
  exact (exists_mulB h.choose_spec).choose_spec.2 f

theorem norm_mulB_le {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C) : ‖mulB b‖ ≤ C := by
  obtain ⟨A, hA, hA'⟩ := exists_mulB hb
  have : mulB b = A := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulB_ae hb f, hA' f] with x h1 h2
    rw [h1, h2]
  rw [this]; exact hA

/-! ## Compactness -/

/-- The conjugate character times `b`. -/
theorem memLp_char {b : Space3 → ℝ} (hb : MemLp b 2 (volume : Measure Space3)) (ξ : Space3) :
    MemLp (fun y : Space3 => (Real.fourierChar (inner ℝ y ξ) : ℂ) * (b y : ℂ)) 2 (volume : Measure Space3) := by
  refine hb.of_le_mul (c := 1) ?_ (Eventually.of_forall fun y => ?_)
  · refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hb.aestronglyMeasurable)
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  · rw [norm_mul, Circle.norm_coe, Complex.norm_real]

/-- The function `y ↦ e(⟨y, ξ⟩) b(y)` depends continuously on `ξ` in `L²`. -/
theorem continuous_char {b : Space3 → ℝ} (hb : MemLp b 2 (volume : Measure Space3)) :
    Continuous fun ξ : Space3 => (memLp_char hb ξ).toLp _ := by
  refine continuous_iff_continuousAt.2 fun ξ₀ => ?_
  refine tendsto_Lp_two_of_dominated (g := fun y => ‖b y‖) hb.norm
    (Eventually.of_forall fun ξ => (memLp_char hb ξ).coeFn_toLp) (memLp_char hb ξ₀).coeFn_toLp ?_ ?_ ?_
  · refine Eventually.of_forall fun ξ => Eventually.of_forall fun y => ?_
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, one_mul]
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, one_mul]
  · refine Eventually.of_forall fun y => ?_
    have : Continuous fun ξ : Space3 => (Real.fourierChar (inner ℝ y ξ) : ℂ) * (b y : ℂ) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))).mul
        continuous_const
    exact this.tendsto ξ₀

/-- The pairing `(g, f) ↦ ∫ conj g · f` of complex and real square-integrable functions. -/
noncomputable def pairCR : Lp ℂ 2 (volume : Measure Space3) →L[ℝ] L2Scalar →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (g : Lp ℂ 2 (volume : Measure Space3)) (f : L2Scalar) =>
        inner ℂ g (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3)))
      (fun g h f => inner_add_left (𝕜 := ℂ) g h _)
      (fun c g f => by rw [← algebraMap_smul ℂ c g, inner_smul_left]; simp)
      (fun g f h => by
        rw [show (Complex.ofRealCLM.compLp (f + h) : Lp ℂ 2 (volume : Measure Space3)) =
          Complex.ofRealCLM.compLp f + Complex.ofRealCLM.compLp h from
          (Complex.ofRealCLM.compLpₗ 2 volume).map_add f h, inner_add_right])
      (fun c g f => by
        rw [show (Complex.ofRealCLM.compLp (c • f) : Lp ℂ 2 (volume : Measure Space3)) =
          c • Complex.ofRealCLM.compLp f from (Complex.ofRealCLM.compLpₗ 2 volume).map_smul c f,
          ← algebraMap_smul ℂ c (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3)), inner_smul_right]
        simp)) 1
    (fun g f => by
      refine (norm_inner_le_norm (𝕜 := ℂ) g (Complex.ofRealCLM.compLp f)).trans ?_
      rw [one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
      simp)

theorem pairCR_apply (g : Lp ℂ 2 (volume : Measure Space3)) (f : L2Scalar) :
    pairCR g f = ∫ y, conj (g y) * (f y : ℂ) := by
  change inner ℂ g (Complex.ofRealCLM.compLp f : Lp ℂ 2 (volume : Measure Space3)) = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM f] with y hy
  rw [hy, RCLike.inner_apply, mul_comm]; rfl

/-- `hatL2` as a linear isometry. -/
noncomputable def hatIso : L2Scalar →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure Space3) where
  toFun := hatL2
  map_add' := hatL2_add
  map_smul' c f := by
    rw [hatL2_smul, RingHom.id_apply]
    exact algebraMap_smul ℂ c (hatL2 f)
  norm_map' := norm_hatL2

theorem isCompactOperator_of_hat {X : Type*} [NormedAddCommGroup X] {A : X → L2Scalar}
    (h : IsCompactOperator fun f => hatL2 (A f)) : IsCompactOperator A := by
  obtain ⟨K, hK, hKn⟩ := h
  refine ⟨hatIso ⁻¹' K, hatIso.isometry.isClosedEmbedding.isCompact_preimage hK, ?_⟩
  exact hKn

/-- Multiplication by `b ∈ L²` followed by a multiplier with symbol in `L²` is compact. -/
theorem isCompactOperator_mult_mulB {m : Space3 → ℂ} {B : ℝ} (hm : IsSymbol m B)
    (hm2 : MemLp m 2 (volume : Measure Space3)) {b : Space3 → ℝ} {C : ℝ} (hb : IsBddMeas b C)
    (hb2 : MemLp b 2 (volume : Measure Space3)) : IsCompactOperator ((mult m).comp (mulB b)) := by
  refine isCompactOperator_of_hat ?_
  set F : Space3 → (L2Scalar →L[ℝ] ℂ) := fun ξ => m ξ • pairCR ((memLp_char hb2 ξ).toLp _) with hF
  have hFm : MemLp F 2 (volume : Measure Space3) := by
    refine hm2.of_le_mul (c := ‖(pairCR : Lp ℂ 2 (volume : Measure Space3) →L[ℝ] _)‖ * ‖hb2.toLp b‖) ?_
      (Eventually.of_forall fun ξ => ?_)
    · exact (hm.measurable.aestronglyMeasurable).smul (pairCR.continuous.comp (continuous_char hb2)).aestronglyMeasurable
    · rw [hF, norm_smul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((pairCR.le_opNorm _).trans ?_) (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le ?_) (norm_nonneg _)
      filter_upwards [(memLp_char hb2 ξ).coeFn_toLp, hb2.coeFn_toLp] with y h1 h2
      rw [h1, h2, norm_mul, Circle.norm_coe, Complex.norm_real, one_mul]
  have key : ∀ f : L2Scalar, hatL2 (((mult m).comp (mulB b)) f) = kernelOp (hFm.toLp F) f := by
    intro f
    refine Lp.ext ?_
    have hbf1 : Integrable (fun y : Space3 => ((b y * f y : ℝ) : ℂ)) :=
      (hb2.integrable_mul (Lp.memLp f)).ofReal
    have hbf2 : MemLp (fun y : Space3 => ((b y * f y : ℝ) : ℂ)) 2 (volume : Measure Space3) := (hb.memLp_mul f).ofReal
    have e0 : (Complex.ofRealCLM.compLp (mulB b f) : Lp ℂ 2 (volume : Measure Space3)) = hbf2.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM (mulB b f), hbf2.coeFn_toLp, mulB_ae hb f]
        with y h1 h2 h3
      rw [h1, h2, h3]; rfl
    have e1 := fourier_toLp_ae hbf1 hbf2
    rw [← e0] at e1
    filter_upwards [hatL2_mult hm (mulB b f), e1, kernelOp_ae (hFm.toLp F) f, hFm.coeFn_toLp] with ξ h1 h2 h3 h4
    rw [ContinuousLinearMap.comp_apply, h1, h3, h4, hF]
    change m ξ * (𝓕 (Complex.ofRealCLM.compLp (mulB b f) : Lp ℂ 2 (volume : Measure Space3)) :
      Lp ℂ 2 (volume : Measure Space3)) ξ = m ξ * pairCR _ f
    rw [h2, pairCR_apply, Real.fourier_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(memLp_char hb2 ξ).coeFn_toLp] with y hy
    rw [hy, map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_inv, Circle.smul_def, Circle.coe_inv_eq_conj, smul_eq_mul]
    push_cast; ring
  have := isCompactOperator_kernelOp (hFm.toLp F)
  convert this using 1
  funext f
  exact key f

/-- The symbol `e^{-4π²t|ξ|²} (δ_{ij} - ξ_i ξ_j / |ξ|²) 2πi ξ_k` of `(e^{tΔ} ℙ div)`. -/
noncomputable def driftSym (t : ℝ) (i j k : Fin 3) (ξ : Space3) : ℂ := heatSym t ξ * derivSym k ξ * leraySym i j ξ

theorem isSymbol_driftSym {t : ℝ} (ht : 0 < t) (i j k : Fin 3) :
    IsSymbol (driftSym t i j k) (t ^ (-(1 / 2) : ℝ) * 2) :=
  isSymbol_mul (isSymbol_heat_deriv ht k) (isSymbol_leraySym i j)

theorem heatSym_add (s t : ℝ) (ξ : Space3) : heatSym (s + t) ξ = heatSym s ξ * heatSym t ξ := by
  unfold heatSym
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

theorem memLp_heatSym {t : ℝ} (ht : 0 < t) : MemLp (heatSym t) 2 (volume : Measure Space3) := by
  rw [memLp_two_iff_integrable_sq_norm (isSymbol_heatSym ht.le).measurable.aestronglyMeasurable]
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space3) (b := ((8 * Real.pi ^ 2 * t : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity) 0 0
  refine h.norm.congr (Eventually.of_forall fun ξ => ?_)
  simp only [zero_mul, add_zero]
  rw [Complex.norm_exp, heatSym, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  push_cast; ring

theorem memLp_driftSym {t : ℝ} (ht : 0 < t) (i j k : Fin 3) :
    MemLp (driftSym t i j k) 2 (volume : Measure Space3) := by
  refine (memLp_heatSym (half_pos ht)).of_le_mul (c := (t / 2) ^ (-(1 / 2) : ℝ) * 2)
    (isSymbol_driftSym ht i j k).measurable.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have e : driftSym t i j k ξ = driftSym (t / 2) i j k ξ * heatSym (t / 2) ξ := by
    unfold driftSym
    rw [show heatSym t ξ = heatSym (t / 2) ξ * heatSym (t / 2) ξ by rw [← heatSym_add, add_halves]]
    ring
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_right ((isSymbol_driftSym (half_pos ht) i j k).bound ξ) (norm_nonneg _)

theorem mulB_sub {b b' : Space3 → ℝ} {C C' C'' : ℝ} (hb : IsBddMeas b C) (hb' : IsBddMeas b' C')
    (h : IsBddMeas (fun x => b x - b' x) C'') : mulB (fun x => b x - b' x) = mulB b - mulB b' := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mulB_ae h f, mulB_ae hb f, mulB_ae hb' f, Lp.coeFn_sub (mulB b f) (mulB b' f)] with x h1 h2 h3 h4
  rw [h1, sub_apply, h4, Pi.sub_apply, h2, h3, sub_mul]

/-- The operator `f ↦ e^{tΔ} ℙ ∂_k (b f)` is compact if `b` decays. -/
theorem isCompactOperator_drift {t : ℝ} (ht : 0 < t) (i j k : Fin 3) {b : Space3 → ℝ} (hbm : Measurable b) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ y, |b y| ≤ C / (1 + ‖y‖)) :
    IsCompactOperator ((mult (driftSym t i j k)).comp (mulB b)) := by
  have hbC : IsBddMeas b C := ⟨hbm, fun y => (hb y).trans (div_le_self hC (by linarith [norm_nonneg y]))⟩
  set bn : ℕ → Space3 → ℝ := fun n => (Metric.ball (0 : Space3) n).indicator b with hbn
  have hbnC : ∀ n, IsBddMeas (bn n) C := fun n => by
    refine ⟨hbm.indicator Metric.isOpen_ball.measurableSet, fun x => ?_⟩
    by_cases hx : x ∈ Metric.ball (0 : Space3) n
    · rw [hbn]; simp only; rw [Set.indicator_of_mem hx]; exact hbC.bound x
    · rw [hbn]; simp only; rw [Set.indicator_of_notMem hx, abs_zero]; exact hC
  have hbn2 : ∀ n, MemLp (bn n) 2 (volume : Measure Space3) := fun n => by
    have hfin : (volume : Measure Space3) (Metric.ball (0 : Space3) n) ≠ ⊤ := measure_ball_lt_top.ne
    refine (memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet C (Or.inr hfin)).mono
      (hbnC n).measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Space3) n
    · rw [hbn]; simp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_of_nonneg hC]; exact hbC.bound x
    · rw [hbn]; simp only; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hdiff : ∀ n : ℕ, IsBddMeas (fun x => b x - bn n x) (C / (1 + n)) := fun n => by
    refine ⟨hbm.sub (hbnC n).measurable, fun x => ?_⟩
    by_cases hx : x ∈ Metric.ball (0 : Space3) n
    · rw [hbn]; simp only; rw [Set.indicator_of_mem hx, sub_self, abs_zero]; positivity
    · rw [hbn]; simp only; rw [Set.indicator_of_notMem hx, sub_zero]
      rw [mem_ball_zero_iff, not_lt] at hx
      exact (hb x).trans (by gcongr)
  have hlim : Tendsto (fun n => (mult (driftSym t i j k)).comp (mulB (bn n))) atTop
      (𝓝 ((mult (driftSym t i j k)).comp (mulB b))) := by
    have h0 : Tendsto (fun n => mulB (bn n)) atTop (𝓝 (mulB b)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat C |>.comp
        (tendsto_add_atTop_nat 1))
      rw [norm_sub_rev, ← mulB_sub hbC (hbnC n) (hdiff n)]
      refine (norm_mulB_le (hdiff n)).trans (le_of_eq ?_)
      simp [add_comm]
    exact ((ContinuousLinearMap.compL ℝ L2Scalar L2Scalar L2Scalar (mult (driftSym t i j k))).continuous.tendsto _).comp h0
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall fun n =>
    isCompactOperator_mult_mulB (isSymbol_driftSym ht i j k) (memLp_driftSym ht i j k) (hbnC n) (hbn2 n))

end NavierStokesPrevalence.HeatDrift
