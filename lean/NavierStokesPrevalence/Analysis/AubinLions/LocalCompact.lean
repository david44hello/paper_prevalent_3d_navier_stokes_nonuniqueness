-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.AubinLions.Ehrling
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.AubinLions

open scoped BigOperators ContDiff ENNReal FourierTransform
open MeasureTheory Filter Topology

/-! # The local compactness inequality for weakly differentiable fields -/

/-- A smooth cutoff with its bounds. -/
structure Cutoff (R : ℝ) (χ : Space3 → ℝ) (L : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  tsupp : tsupport χ ⊆ Metric.closedBall 0 (R + 1)
  one : ∀ x ∈ Metric.ball (0 : Space3) R, χ x = 1
  le_one : ∀ x, ‖χ x‖ ≤ 1
  deriv_le : ∀ i x, ‖partialDerivScalar i χ x‖ ≤ L

theorem exists_cutoff {R : ℝ} (hR : 0 < R) : ∃ (χ : Space3 → ℝ) (L : ℝ), 0 ≤ L ∧ Cutoff R χ L := by
  let b : ContDiffBump (0 : Space3) := ⟨R, R + 1, hR, by linarith⟩
  have hs : ContDiff ℝ ∞ (b : Space3 → ℝ) := b.contDiff
  have hc : HasCompactSupport (b : Space3 → ℝ) := b.hasCompactSupport
  have hb : ∀ i : Fin 3, ∃ M, ∀ x, ‖partialDerivScalar i (b : Space3 → ℝ) x‖ ≤ M := by
    intro i
    exact (hc.fderiv_apply ℝ (basis3 i)).exists_bound_of_continuous
      ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  choose M hM using hb
  refine ⟨b, ∑ i, |M i|, by positivity, hs, hc, ?_, ?_, ?_, ?_⟩
  · rw [b.tsupport_eq]
  · intro x hx
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro i x
    exact ((hM i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

section Component

variable {R L : ℝ} {χ : Space3 → ℝ} {u : Space3 → Space3} {g : Space3 → Fin 3 → Space3}

local notation "BB" => Metric.ball (0 : Space3) (R + 2)

theorem Cutoff.zero_off (h : Cutoff R χ L) {x : Space3} (hx : R + 1 < ‖x‖) : χ x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hm => ?_
  have := h.tsupp hm
  rw [mem_closedBall_zero_iff] at this
  linarith

theorem Cutoff.deriv_zero_off (h : Cutoff R χ L) (i : Fin 3) {x : Space3} (hx : R + 1 < ‖x‖) :
    partialDerivScalar i χ x = 0 := by
  unfold partialDerivScalar
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun hm => ?_]
  · rfl
  · have := h.tsupp hm
    rw [mem_closedBall_zero_iff] at this
    linarith

theorem not_mem_BB {x : Space3} (hx : x ∉ BB) : R + 1 < ‖x‖ := by
  rw [mem_ball_zero_iff, not_lt] at hx
  linarith

/-- The localized component of the field. -/
noncomputable def locF (χ : Space3 → ℝ) (u : Space3 → Space3) (k : Fin 3) (x : Space3) : ℂ :=
  ((u x k : ℝ) : ℂ) * (χ x : ℂ)

/-- The localized derivative. -/
noncomputable def locH (χ : Space3 → ℝ) (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3) (k i : Fin 3)
    (x : Space3) : ℂ :=
  ((g x i k : ℝ) : ℂ) * (χ x : ℂ) + ((u x k : ℝ) : ℂ) * (partialDerivScalar i χ x : ℂ)

theorem continuous_partialDerivScalar (h : ContDiff ℝ ∞ χ) (i : Fin 3) : Continuous (partialDerivScalar i χ) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem ball_ne_top (r : ℝ) : volume (Metric.ball (0 : Space3) r) ≠ ⊤ := measure_ball_lt_top.ne

theorem Cutoff.memLp_mul (h : Cutoff R χ L) {w : Space3 → ℝ} (hw : MemLp w 2 (volume.restrict BB)) :
    MemLp (fun x => ((w x : ℝ) : ℂ) * (χ x : ℂ)) 2 (volume : Measure Space3) ∧
      Integrable (fun x => ((w x : ℝ) : ℂ) * (χ x : ℂ)) := by
  have hc : Continuous fun x => (χ x : ℂ) := Complex.continuous_ofReal.comp h.smooth.continuous
  have hb : ∀ x, ‖(χ x : ℂ)‖ ≤ 1 := fun x => by rw [Complex.norm_real]; exact h.le_one x
  have hz : ∀ x, x ∉ BB → (χ x : ℂ) = 0 := fun x hx => by rw [h.zero_off (not_mem_BB hx)]; simp
  exact ⟨memLp_mul_cut measurableSet_ball hw hc hb hz,
    integrable_mul_cut measurableSet_ball (ball_ne_top _) hw hc hb hz⟩

theorem Cutoff.memLp_mul_deriv (h : Cutoff R χ L) (i : Fin 3) {w : Space3 → ℝ}
    (hw : MemLp w 2 (volume.restrict BB)) :
    MemLp (fun x => ((w x : ℝ) : ℂ) * (partialDerivScalar i χ x : ℂ)) 2 (volume : Measure Space3) ∧
      Integrable (fun x => ((w x : ℝ) : ℂ) * (partialDerivScalar i χ x : ℂ)) := by
  have hc : Continuous fun x => (partialDerivScalar i χ x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_partialDerivScalar h.smooth i)
  have hb : ∀ x, ‖(partialDerivScalar i χ x : ℂ)‖ ≤ L := fun x => by rw [Complex.norm_real]; exact h.deriv_le i x
  have hz : ∀ x, x ∉ BB → (partialDerivScalar i χ x : ℂ) = 0 := fun x hx => by
    rw [h.deriv_zero_off i (not_mem_BB hx)]; simp
  exact ⟨memLp_mul_cut measurableSet_ball hw hc hb hz,
    integrable_mul_cut measurableSet_ball (ball_ne_top _) hw hc hb hz⟩

theorem fourier_locH (h : Cutoff R χ L) (hu : MemLp u 2 (volume.restrict BB))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict BB)) (hw : WeakGrad u g) (k i : Fin 3) (ξ : Space3) :
    𝓕 (locH χ u g k i) ξ = 2 * Real.pi * Complex.I * (ξ i : ℂ) * 𝓕 (locF χ u k) ξ := by
  have hbd : ∀ F : Space3 → ℂ, Integrable F → Integrable fun x => Complex.exp (phase ξ x) * F x := fun F hF =>
    hF.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun x => (norm_exp_phase ξ x).le)
  have i1 := hbd _ (h.memLp_mul (comp_memLp (hg i) k)).2
  have i2 := hbd _ (h.memLp_mul_deriv i (comp_memLp hu k)).2
  have i3 : Integrable fun x => Complex.exp (phase ξ x) * locF χ u k x := hbd _ (h.memLp_mul (comp_memLp hu k)).2
  have hts : tsupport (osc χ ξ) ⊆ BB := (tsupport_osc_subset χ ξ).trans
    (h.tsupp.trans (Metric.closedBall_subset_ball (by linarith)))
  have key := hw.complex measurableSet_ball (ball_ne_top (R + 2)) hu hg (contDiff_osc h.smooth ξ)
    (hasCompactSupport_osc h.compact ξ) hts i k
  rw [fourier_eq_phase, fourier_eq_phase]
  have e1 : ∫ x, Complex.exp (phase ξ x) * locH χ u g k i x =
      (∫ x, ((g x i k : ℝ) : ℂ) * osc χ ξ x) +
        ∫ x, Complex.exp (phase ξ x) * (((u x k : ℝ) : ℂ) * (partialDerivScalar i χ x : ℂ)) := by
    rw [← integral_add (i1.congr (Eventually.of_forall fun x => by simp only [osc]; ring)) i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [locH, osc]
    ring
  have e2 : ∫ x, ((u x k : ℝ) : ℂ) * fderiv ℝ (osc χ ξ) x (basis3 i) =
      (∫ x, Complex.exp (phase ξ x) * (((u x k : ℝ) : ℂ) * (partialDerivScalar i χ x : ℂ))) -
        2 * Real.pi * Complex.I * (ξ i : ℂ) * ∫ x, Complex.exp (phase ξ x) * locF χ u k x := by
    rw [← integral_const_mul, ← integral_sub i2 (i3.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [fderiv_osc h.smooth, locF, osc]
    ring
  rw [e1, key, e2]
  ring

/-- The two real tests behind one value of the transform. -/
noncomputable def oscTest (χ : Space3 → ℝ) (k : Fin 3) (ζ : Space3) (b : Bool) (x : Space3) : Space3 :=
  (if b then (osc χ ζ x).re else (osc χ ζ x).im) • basis3 k

theorem isSmoothCompactVec_oscTest (h : Cutoff R χ L) (k : Fin 3) (ζ : Space3) (b : Bool) :
    IsSmoothCompactVec (oscTest χ k ζ b) := by
  cases b
  · exact isSmoothCompactVec_smul (θ := fun x => (osc χ ζ x).im)
      (Complex.imCLM.contDiff.comp (contDiff_osc h.smooth ζ))
      ((hasCompactSupport_osc h.compact ζ).comp_left (g := Complex.im) rfl) k
  · exact isSmoothCompactVec_smul (θ := fun x => (osc χ ζ x).re)
      (Complex.reCLM.contDiff.comp (contDiff_osc h.smooth ζ))
      ((hasCompactSupport_osc h.compact ζ).comp_left (g := Complex.re) rfl) k

theorem norm_sq_fourier_locF (h : Cutoff R χ L) (hu : MemLp u 2 (volume.restrict BB)) (k : Fin 3) (ζ : Space3) :
    ‖𝓕 (locF χ u k) ζ‖ ^ 2 = ∑ b : Bool, (∫ x, (inner ℝ (u x) (oscTest χ k ζ b x) : ℝ)) ^ 2 := by
  have i3 : Integrable fun x => Complex.exp (phase ζ x) * locF χ u k x :=
    (h.memLp_mul (comp_memLp hu k)).2.bdd_mul (c := 1) (by fun_prop)
      (Eventually.of_forall fun x => (norm_exp_phase ζ x).le)
  have e : ∀ x, Complex.exp (phase ζ x) * locF χ u k x = ((u x k : ℝ) : ℂ) * osc χ ζ x := by
    intro x; simp only [locF, osc]; ring
  rw [fourier_eq_phase, Complex.sq_norm, Complex.normSq_apply, Fintype.sum_bool]
  have er : (∫ x, Complex.exp (phase ζ x) * locF χ u k x).re = ∫ x, (inner ℝ (u x) (oscTest χ k ζ true x) : ℝ) := by
    refine (Complex.reCLM.integral_comp_comm i3).symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp [e, oscTest, inner_smul_basis3]
  have em : (∫ x, Complex.exp (phase ζ x) * locF χ u k x).im = ∫ x, (inner ℝ (u x) (oscTest χ k ζ false x) : ℝ) := by
    refine (Complex.imCLM.integral_comp_comm i3).symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp [e, oscTest, inner_smul_basis3]
  rw [er, em]
  ring

/-- Integrals of functions that vanish off the ball. -/
theorem integral_le_ball {F G : Space3 → ℝ} (hF : ∀ x, x ∉ BB → F x = 0) (hF0 : ∀ x, 0 ≤ F x)
    (hG : IntegrableOn G BB) (hle : ∀ x, F x ≤ G x) : ∫ x, F x ≤ ∫ x in BB, G x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  exact integral_mono_of_nonneg (Eventually.of_forall hF0) hG (Eventually.of_forall hle)

theorem integral_locF_le (h : Cutoff R χ L) (hu : MemLp u 2 (volume.restrict BB)) (k : Fin 3) :
    ∫ x, ‖locF χ u k x‖ ^ 2 ≤ ∫ x in BB, (u x k) ^ 2 := by
  refine integral_le_ball (fun x hx => by simp [locF, h.zero_off (not_mem_BB hx)]) (fun x => sq_nonneg _)
    (comp_memLp hu k).integrable_sq fun x => ?_
  rw [locF, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 := h.le_one x
  have : ‖χ x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
  nlinarith [sq_nonneg (u x k)]

theorem integral_locH_le (h : Cutoff R χ L) (hu : MemLp u 2 (volume.restrict BB))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict BB)) (k i : Fin 3) :
    ∫ x, ‖locH χ u g k i x‖ ^ 2 ≤ 2 * (∫ x in BB, (g x i k) ^ 2) + 2 * L ^ 2 * ∫ x in BB, (u x k) ^ 2 := by
  have j1 : IntegrableOn (fun x => 2 * (g x i k) ^ 2) BB := (comp_memLp (hg i) k).integrable_sq.const_mul _
  have j2 : IntegrableOn (fun x => 2 * L ^ 2 * (u x k) ^ 2) BB := (comp_memLp hu k).integrable_sq.const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2]
  refine integral_le_ball
    (fun x hx => by simp [locH, h.zero_off (not_mem_BB hx), h.deriv_zero_off i (not_mem_BB hx)])
    (fun x => sq_nonneg _) (j1.add j2) fun x => ?_
  have h1 := h.le_one x
  have h2 := h.deriv_le i x
  have h3 : ‖locH χ u g k i x‖ ≤ |g x i k| * ‖χ x‖ + |u x k| * ‖partialDerivScalar i χ x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs (u x k)]
  have h4 : ‖locH χ u g k i x‖ ≤ |g x i k| + L * |u x k| := by
    refine h3.trans ?_
    have a1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (g x i k))
    have a2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (u x k))
    linarith
  calc ‖locH χ u g k i x‖ ^ 2 ≤ (|g x i k| + L * |u x k|) ^ 2 := by gcongr
    _ ≤ 2 * |g x i k| ^ 2 + 2 * L ^ 2 * |u x k| ^ 2 := by nlinarith [sq_nonneg (|g x i k| - L * |u x k|)]
    _ = _ := by rw [sq_abs, sq_abs]

/-- The inequality for one component. -/
theorem component_ineq (hR : 0 < R) (h : Cutoff R χ L) (hu : MemLp u 2 (volume.restrict BB))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict BB)) (hw : WeakGrad u g) (k : Fin 3)
    {K : ℝ} (hK : 0 < K) {δ : ℝ} {F : Finset Space3}
    (hF : Metric.closedBall (0 : Space3) K ⊆ ⋃ ζ ∈ F, Metric.ball ζ δ) :
    ∫ x in Metric.ball (0 : Space3) R, (u x k) ^ 2 ≤
      2 * volume.real (Metric.closedBall (0 : Space3) K) *
        (∑ ζ ∈ F, ∑ b : Bool, (∫ x, (inner ℝ (u x) (oscTest χ k ζ b x) : ℝ)) ^ 2) +
      volume.real (Metric.closedBall (0 : Space3) K) * (2 * (2 * Real.pi * (R + 1) * δ) ^ 2 *
          volume.real (Metric.closedBall (0 : Space3) (R + 1))) * (∫ x in BB, (u x k) ^ 2) +
      (K ^ 2)⁻¹ * (2 * (∑ i, ∫ x in BB, (g x i k) ^ 2) + 6 * L ^ 2 * ∫ x in BB, (u x k) ^ 2) := by
  have f1 := h.memLp_mul (comp_memLp hu k)
  have g1 := fun i => h.memLp_mul (comp_memLp (hg i) k)
  have g2 := fun i => h.memLp_mul_deriv i (comp_memLp hu k)
  have main := freq_split (f := locF χ u k) f1.2 f1.1 (ρ := R + 1) (by linarith)
    (fun x hx => by simp [locF, h.zero_off hx]) (h := locH χ u g k)
    (fun i => (g1 i).2.add (g2 i).2) (fun i => (g1 i).1.add (g2 i).1)
    (fun i ξ => fourier_locH h hu hg hw k i ξ) hK hF
  have a0 : ∫ x in Metric.ball (0 : Space3) R, (u x k) ^ 2 ≤ ∫ x, ‖locF χ u k x‖ ^ 2 := by
    rw [setIntegral_congr_fun (g := fun x => ‖locF χ u k x‖ ^ 2) measurableSet_ball fun x hx => ?_]
    · exact setIntegral_le_integral f1.1.norm.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
    · simp [locF, h.one x hx]
  have a1 := integral_locF_le h hu k
  have a2 : ∑ i, ∫ x, ‖locH χ u g k i x‖ ^ 2 ≤
      2 * (∑ i, ∫ x in BB, (g x i k) ^ 2) + 6 * L ^ 2 * ∫ x in BB, (u x k) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => integral_locH_le h hu hg k i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  simp only [norm_sq_fourier_locF h hu] at main
  refine a0.trans (main.trans ?_)
  have hV1 : 0 ≤ volume.real (Metric.closedBall (0 : Space3) K) := measureReal_nonneg
  have hV2 : 0 ≤ volume.real (Metric.closedBall (0 : Space3) (R + 1)) := measureReal_nonneg
  rw [mul_add]
  refine add_le_add (add_le_add (le_of_eq (by ring)) ?_) (mul_le_mul_of_nonneg_left a2 (by positivity))
  calc _ = volume.real (Metric.closedBall (0 : Space3) K) * (2 * (2 * Real.pi * (R + 1) * δ) ^ 2 *
          volume.real (Metric.closedBall (0 : Space3) (R + 1))) * ∫ x, ‖locF χ u k x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)

end Component

theorem setIntegral_norm_sq {u : Space3 → Space3} {B : Set Space3} (hu : MemLp u 2 (volume.restrict B)) :
    ∫ x in B, ‖u x‖ ^ 2 = ∑ k, ∫ x in B, (u x k) ^ 2 := by
  rw [← integral_finsetSum _ fun k _ => (comp_memLp hu k).integrable_sq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [EuclideanSpace.norm_sq_eq]

/-- The local compactness inequality. -/
theorem ehrling {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (η : ι → Space3 → Space3) (C : ℝ), 0 ≤ C ∧ (∀ n, IsSmoothCompactVec (η n)) ∧
      ∀ (u : Space3 → Space3) (g : Space3 → Fin 3 → Space3),
        MemLp u 2 (volume.restrict (Metric.ball (0 : Space3) (R + 2))) →
        (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (Metric.ball (0 : Space3) (R + 2)))) → WeakGrad u g →
        ∫ y in Metric.ball (0 : Space3) R, ‖u y‖ ^ 2 ≤
          ε * ((∫ y in Metric.ball (0 : Space3) (R + 2), ‖u y‖ ^ 2) +
            ∑ i, ∫ y in Metric.ball (0 : Space3) (R + 2), ‖g y i‖ ^ 2) +
          C * ∑ n, (∫ y, (inner ℝ (u y) (η n y) : ℝ)) ^ 2 := by
  obtain ⟨χ, L, hL, h⟩ := exists_cutoff hR
  set K : ℝ := Real.sqrt (2 * (2 + 6 * L ^ 2) / ε) with hKdef
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  have hK2 : (K ^ 2)⁻¹ * (2 + 6 * L ^ 2) = ε / 2 := by
    rw [hKdef, Real.sq_sqrt (by positivity)]
    field_simp
  set V1 := volume.real (Metric.closedBall (0 : Space3) K) with hV1
  set V2 := volume.real (Metric.closedBall (0 : Space3) (R + 1)) with hV2
  have hV1' : 0 ≤ V1 := measureReal_nonneg
  have hV2' : 0 ≤ V2 := measureReal_nonneg
  set Q : ℝ := V1 * (2 * (2 * Real.pi * (R + 1)) ^ 2 * V2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set δ : ℝ := Real.sqrt (ε / (2 * (Q + 1))) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : V1 * (2 * (2 * Real.pi * (R + 1) * δ) ^ 2 * V2) ≤ ε / 2 := by
    have e : V1 * (2 * (2 * Real.pi * (R + 1) * δ) ^ 2 * V2) = Q * δ ^ 2 := by rw [hQ]; ring
    rw [e, hδdef, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨t, -, htf, htc⟩ := (isCompact_closedBall (0 : Space3) K).finite_cover_balls hδ
  set F := htf.toFinset with hFdef
  have hF : Metric.closedBall (0 : Space3) K ⊆ ⋃ ζ ∈ F, Metric.ball ζ δ := by
    simpa [hFdef] using htc
  refine ⟨Fin 3 × F × Bool, inferInstance, fun n => oscTest χ n.1 n.2.1 n.2.2, 2 * V1, by positivity,
    fun n => isSmoothCompactVec_oscTest h _ _ _, fun u g hu hg hw => ?_⟩
  have hu' : MemLp u 2 (volume.restrict (Metric.ball (0 : Space3) R)) :=
    hu.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)
  rw [setIntegral_norm_sq hu', setIntegral_norm_sq hu]
  simp only [fun i => setIntegral_norm_sq (hg i)]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => component_ineq hR h hu hg hw k hK hF
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := F) (α₂ := Bool)]
  have eF : ∀ k, ∑ ζ : F, ∑ b : Bool, (∫ y, (inner ℝ (u y) (oscTest χ k (ζ : Space3) b y) : ℝ)) ^ 2 =
      ∑ ζ ∈ F, ∑ b : Bool, (∫ y, (inner ℝ (u y) (oscTest χ k ζ b y) : ℝ)) ^ 2 := fun k =>
    Finset.sum_coe_sort F fun ζ => ∑ b : Bool, (∫ y, (inner ℝ (u y) (oscTest χ k ζ b y) : ℝ)) ^ 2
  simp only [eF]
  rw [Finset.sum_comm (f := fun k i => ∫ x in Metric.ball (0 : Space3) (R + 2), (g x i k) ^ 2)]
  set A := ∑ k, ∫ x in Metric.ball (0 : Space3) (R + 2), (u x k) ^ 2 with hA
  set G := ∑ i, ∑ k, ∫ x in Metric.ball (0 : Space3) (R + 2), (g x i k) ^ 2 with hG
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
  have b1 := mul_le_mul_of_nonneg_right hδ2 hA0
  have b2 : (K ^ 2)⁻¹ * (2 * G + 6 * L ^ 2 * A) ≤ ε / 2 * (A + G) := by
    rw [← hK2, mul_assoc (K ^ 2)⁻¹]
    have h0 : 0 ≤ (K ^ 2)⁻¹ := by positivity
    have h1 : 2 * G + 6 * L ^ 2 * A ≤ (2 + 6 * L ^ 2) * (A + G) := by
      nlinarith [mul_nonneg (sq_nonneg L) hG0]
    exact mul_le_mul_of_nonneg_left h1 h0
  have b3 : 0 ≤ ε / 2 * G := by positivity
  linarith

end NavierStokesPrevalence.AubinLions
