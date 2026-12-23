-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Analysis.LocalEnergy.L2Tools
public import Mathlib.Analysis.Convolution
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LocalEnergy

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Smooth approximation of square-integrable fields with a square-integrable weak gradient -/

/-- `g` is the weak gradient of `w` on `ℝ³`. -/
def WeakGrad (w : Space3 → Space3) (g : Space3 → Fin 3 → Space3) : Prop :=
  ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
    ∫ x : Space3, inner ℝ (g x i) (η x) = -(∫ x : Space3, inner ℝ (w x) (partialDerivVec i η x))

/-- `(K * w)(x) = ∫ K(x - y) w(y) dy`. -/
noncomputable def smoothing (K : Space3 → ℝ) (w : Space3 → Space3) (x : Space3) : Space3 :=
  ∫ y : Space3, K (x - y) • w y

theorem exists_kernel {r : ℝ} (hr : 0 < r) : ∃ K : Space3 → ℝ, IsSmoothCompactScalar K ∧ (∀ x, 0 ≤ K x) ∧
    ∫ x, K x = 1 ∧ ∀ x, K x ≠ 0 → ‖x‖ < r := by
  let b : ContDiffBump (0 : Space3) := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.nonneg_normed, b.integral_normed,
    fun x hx => ?_⟩
  have h : x ∈ Function.support (b.normed volume) := hx
  rw [b.support_normed_eq] at h
  simpa using h

section Smoothing

variable {K : Space3 → ℝ} {w : Space3 → Space3}

theorem memLp_two_locallyIntegrable (hw : MemLp w 2 volume) : LocallyIntegrable w volume :=
  hw.locallyIntegrable (by norm_num)

theorem smoothing_eq_convolution : smoothing K w =
    convolution w K (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space3 →L[ℝ] Space3).flip volume := by
  ext1 x
  simp [smoothing, convolution_def]

theorem contDiff_smoothing (hK : IsSmoothCompactScalar K) (hw : MemLp w 2 volume) :
    ContDiff ℝ ∞ (smoothing K w) := by
  rw [smoothing_eq_convolution]
  exact hK.2.contDiff_convolution_right _ (memLp_two_locallyIntegrable hw) hK.1

theorem partialDerivVec_smoothing (hK : IsSmoothCompactScalar K) (hw : MemLp w 2 volume) (k : Fin 3) (x : Space3) :
    partialDerivVec k (smoothing K w) x = smoothing (partialDerivScalar k K) w x := by
  have hK1 : ContDiff ℝ 1 K := hK.1.of_le (by simp)
  have h := (hK.2.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space3 →L[ℝ] Space3).flip (memLp_two_locallyIntegrable hw) hK1 x).fderiv
  rw [partialDerivVec, smoothing_eq_convolution, h,
    convolution_precompR_apply _ (memLp_two_locallyIntegrable hw) (hK.2.fderiv ℝ) (hK1.continuous_fderiv one_ne_zero),
    smoothing_eq_convolution]
  rfl

theorem integrable_smoothing (hKc : Continuous K) (hKs : HasCompactSupport K) (hw : MemLp w 2 volume) (x : Space3) :
    Integrable (fun y => K (x - y) • w y) volume :=
  (memLp_two_locallyIntegrable hw).integrable_smul_left_of_hasCompactSupport
    (hKc.comp (continuous_const.sub continuous_id)) (hKs.comp_homeomorph (Homeomorph.subLeft x))

theorem contDiff_partialDerivScalar {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) :
    ContDiff ℝ ∞ (partialDerivScalar k f) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hf.fderiv_right (by simp))

theorem hasCompactSupport_partialDerivScalar {f : Space3 → ℝ} (hf : HasCompactSupport f) (k : Fin 3) :
    HasCompactSupport (partialDerivScalar k f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : Space3 →L[ℝ] ℝ => L (basis3 k)) rfl

theorem isSmoothCompactScalar_partialDerivScalar {f : Space3 → ℝ} (hf : IsSmoothCompactScalar f) (k : Fin 3) :
    IsSmoothCompactScalar (partialDerivScalar k f) :=
  ⟨contDiff_partialDerivScalar hf.1 k, hasCompactSupport_partialDerivScalar hf.2 k⟩

/-- Smoothing commutes with weak derivatives. -/
theorem partialDerivVec_smoothing_weak (hK : IsSmoothCompactScalar K) (hw : MemLp w 2 volume)
    {g : Space3 → Fin 3 → Space3} (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hwg : WeakGrad w g)
    (k : Fin 3) (x : Space3) :
    partialDerivVec k (smoothing K w) x = smoothing K (fun y => g y k) x := by
  rw [partialDerivVec_smoothing hK hw]
  have hK' := isSmoothCompactScalar_partialDerivScalar hK k
  refine ext_inner_left ℝ fun v => ?_
  rw [smoothing, smoothing, ← integral_inner (integrable_smoothing hK'.1.continuous hK'.2 hw x),
    ← integral_inner (integrable_smoothing hK.1.continuous hK.2 (hg k) x)]
  have hη : IsSmoothCompactVec (fun y : Space3 => K (x - y) • v) :=
    ⟨(hK.1.comp (contDiff_const.sub contDiff_id)).smul contDiff_const,
      (hK.2.comp_homeomorph (Homeomorph.subLeft x)).smul_right⟩
  have hd : ∀ y, partialDerivVec k (fun y : Space3 => K (x - y) • v) y = -(partialDerivScalar k K (x - y) • v) := by
    intro y
    have h1 : HasFDerivAt K (fderiv ℝ K (x - y)) (x - y) := (hK.1.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Space3 => x - y) (-(ContinuousLinearMap.id ℝ Space3)) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    have h3 := (h1.comp y h2).smul_const v
    rw [partialDerivVec, show (fun y : Space3 => K (x - y) • v) = fun y => (K ∘ fun y => x - y) y • v from rfl,
      h3.fderiv]
    simp [partialDerivScalar]
  have h := hwg k _ hη
  simp_rw [hd, inner_neg_right, integral_neg, neg_neg] at h
  have e1 : ∀ y, inner ℝ v (partialDerivScalar k K (x - y) • w y) = inner ℝ (w y) (partialDerivScalar k K (x - y) • v) := by
    intro y; rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  have e2 : ∀ y, inner ℝ v (K (x - y) • g y k) = inner ℝ (g y k) (K (x - y) • v) := by
    intro y; rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  simp_rw [e1, e2]
  exact h.symm

theorem lintegral_sq_le_of_isProbability {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f : β → ℝ≥0∞} (hf : AEMeasurable f ν) : (∫⁻ z, f z ∂ν) ^ 2 ≤ ∫⁻ z, f z ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h
  calc (∫⁻ z, f z ∂ν) ^ 2 ≤ ((∫⁻ z, f z ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ z, f z ^ 2 ∂ν := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- The smoothing error is controlled by the translation error at small distances. -/
theorem eLpNorm_smoothing_sub_le (hK : IsSmoothCompactScalar K) (h0 : ∀ x, 0 ≤ K x) (h1 : ∫ x, K x = 1) {r : ℝ}
    (hr : ∀ x, K x ≠ 0 → ‖x‖ < r) (hw : MemLp w 2 volume) {D : ℝ≥0∞}
    (hD : ∀ z : Space3, ‖z‖ < r → eLpNorm (fun x => w (x - z) - w x) 2 volume ≤ D) :
    eLpNorm (fun x => smoothing K w x - w x) 2 volume ≤ D := by
  have hKi : Integrable K volume := hK.1.continuous.integrable_of_hasCompactSupport hK.2
  have hKm : Measurable (fun z => ENNReal.ofReal (K z)) := hK.1.continuous.measurable.ennreal_ofReal
  let ν : Measure Space3 := volume.withDensity fun z => ENNReal.ofReal (K z)
  have hKone : ∫⁻ z, ENNReal.ofReal (K z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall h0), h1, ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨by rw [withDensity_apply _ MeasurableSet.univ]; simpa using hKone⟩
  have hwm := hw.aestronglyMeasurable
  have hjoint : AEStronglyMeasurable (fun q : Space3 × Space3 => w (q.1 - q.2) - w q.1) (volume.prod volume) :=
    (hwm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).sub hwm.comp_fst
  have hshift : ∀ x, AEStronglyMeasurable (fun z => w (x - z)) volume := fun x =>
    hwm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hpt : ∀ x, ‖smoothing K w x - w x‖ₑ ^ 2 ≤ ∫⁻ z, ENNReal.ofReal (K z) * ‖w (x - z) - w x‖ₑ ^ 2 := by
    intro x
    have e1 : smoothing K w x = ∫ z, K z • w (x - z) := by
      have h := integral_sub_left_eq_self (μ := (volume : Measure Space3)) (fun y => K (x - y) • w y) x
      simpa [smoothing, sub_sub_cancel] using h.symm
    have hi : Integrable (fun z => K z • w (x - z)) volume := by
      have h := (integrable_smoothing hK.1.continuous hK.2 hw x).comp_sub_left x
      simpa [sub_sub_cancel] using h
    have e2 : smoothing K w x - w x = ∫ z, K z • (w (x - z) - w x) := by
      simp_rw [smul_sub]
      rw [integral_sub hi (hKi.smul_const _), integral_smul_const, h1, one_smul, e1]
    have hm : AEStronglyMeasurable (fun z => w (x - z) - w x) volume := (hshift x).sub aestronglyMeasurable_const
    calc ‖smoothing K w x - w x‖ₑ ^ 2 ≤ (∫⁻ z, ENNReal.ofReal (K z) * ‖w (x - z) - w x‖ₑ) ^ 2 := by
          rw [e2]
          gcongr
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
          rw [enorm_smul, Real.enorm_of_nonneg (h0 z)]
      _ = (∫⁻ z, ‖w (x - z) - w x‖ₑ ∂ν) ^ 2 := by
          rw [lintegral_withDensity_eq_lintegral_mul₀ hKm.aemeasurable hm.enorm]; rfl
      _ ≤ ∫⁻ z, ‖w (x - z) - w x‖ₑ ^ 2 ∂ν :=
          lintegral_sq_le_of_isProbability (hm.enorm.mono_ac (withDensity_absolutelyContinuous _ _))
      _ = _ := by
          rw [lintegral_withDensity_eq_lintegral_mul₀ hKm.aemeasurable (hm.enorm.pow_const 2)]; rfl
  have hmain : ∫⁻ x, ‖smoothing K w x - w x‖ₑ ^ 2 ≤ D ^ 2 := by
    calc ∫⁻ x, ‖smoothing K w x - w x‖ₑ ^ 2
        ≤ ∫⁻ x, ∫⁻ z, ENNReal.ofReal (K z) * ‖w (x - z) - w x‖ₑ ^ 2 := lintegral_mono hpt
      _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (K z) * ‖w (x - z) - w x‖ₑ ^ 2 := by
          refine lintegral_lintegral_swap ?_
          exact (hKm.comp measurable_snd).aemeasurable.mul (hjoint.enorm.pow_const 2)
      _ ≤ ∫⁻ z, ENNReal.ofReal (K z) * D ^ 2 := by
          refine lintegral_mono fun z => ?_
          by_cases hz : K z = 0
          · simp [hz]
          · have hzm : AEStronglyMeasurable (fun x => w (x - z) - w x) volume :=
              (hwm.comp_measurePreserving (measurePreserving_sub_right volume z)).sub hwm
            change ∫⁻ x, ENNReal.ofReal (K z) * ‖w (x - z) - w x‖ₑ ^ 2 ≤ _
            rw [lintegral_const_mul'' _ (hzm.enorm.pow_const 2)]
            gcongr
            have h := hD z (hr z hz)
            rw [eLpNorm_two_eq hzm] at h
            calc ∫⁻ x, ‖w (x - z) - w x‖ₑ ^ 2 = ((∫⁻ x, ‖w (x - z) - w x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
                  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
              _ ≤ D ^ 2 := by gcongr
      _ = D ^ 2 := by rw [lintegral_mul_const _ hKm, hKone, one_mul]
  have hsm : AEStronglyMeasurable (fun x => smoothing K w x - w x) volume :=
    (contDiff_smoothing hK hw).continuous.aestronglyMeasurable.sub hwm
  rw [eLpNorm_two_eq hsm]
  calc (∫⁻ x, ‖smoothing K w x - w x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ (D ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = D := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end Smoothing

/-- Smoothing with kernels of shrinking support converges in `L²`. -/
theorem tendstoL2_smoothing {K : ℕ → Space3 → ℝ} (hK : ∀ n, IsSmoothCompactScalar (K n)) (h0 : ∀ n x, 0 ≤ K n x)
    (h1 : ∀ n, ∫ x, K n x = 1) (hr : ∀ n x, K n x ≠ 0 → ‖x‖ < 1 / ((n : ℝ) + 1)) {w : Space3 → Space3}
    (hw : MemLp w 2 volume) : TendstoL2 volume atTop (fun n => smoothing (K n) w) w := by
  have hmem : ∀ n, MemLp (smoothing (K n) w) 2 volume := by
    intro n
    have h : MemLp (fun x => smoothing (K n) w x - w x) 2 volume := by
      refine lt_of_le_of_lt (eLpNorm_smoothing_sub_le (hK n) (h0 n) (h1 n) (hr n) hw
        (D := eLpNorm w 2 volume + eLpNorm w 2 volume) fun z _ => ?_) (ENNReal.add_lt_top.2 ⟨hw, hw⟩)
      refine (eLpNorm_sub_le (by norm_num)).trans ?_
      gcongr
      exact (eLpNorm_comp_measurePreserving hw.aestronglyMeasurable (measurePreserving_sub_right volume z)).le
    have h2 : MemLp (fun x => smoothing (K n) w x - w x + w x) 2 volume := h.add hw
    simpa only [sub_add_cancel] using h2
  refine ⟨hmem, hw, ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hs := (tendstoL2_spaceShift hw).lim
  rw [ENNReal.tendsto_nhds_zero] at hs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hs ε hε)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  refine eLpNorm_smoothing_sub_le (hK n) (h0 n) (h1 n) (hr n) hw fun z hz => ?_
  exact hball (by simpa using hz.trans hn)

/-- Smooth fields are dense, together with their gradients. -/
theorem exists_smooth_approx {w : Space3 → Space3} {g : Space3 → Fin 3 → Space3} (hw : MemLp w 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hwg : WeakGrad w g) :
    ∃ W : ℕ → Space3 → Space3, (∀ n, ContDiff ℝ ∞ (W n)) ∧ TendstoL2 volume atTop W w ∧
      ∀ k, TendstoL2 volume atTop (fun n => partialDerivVec k (W n)) (fun x => g x k) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose K hK h0 h1 hr using fun n : ℕ => exists_kernel (hpos n)
  refine ⟨fun n => smoothing (K n) w, fun n => contDiff_smoothing (hK n) hw, tendstoL2_smoothing hK h0 h1 hr hw,
    fun k => ?_⟩
  refine (tendstoL2_smoothing hK h0 h1 hr (hg k)).congr (fun n => ?_) (ae_eq_refl _)
  exact Eventually.of_forall fun x => (partialDerivVec_smoothing_weak (hK n) hw hg hwg k x).symm

end NavierStokesPrevalence.LocalEnergy
