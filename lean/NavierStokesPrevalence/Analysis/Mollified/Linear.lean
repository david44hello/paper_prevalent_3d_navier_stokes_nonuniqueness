-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Mollified.Energy
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Differences of weak solutions, the energy estimate and Gronwall's inequality -/

/-! ## Derivatives of space-time tests -/

lemma partialDerivScalar_slice {f : ℝ × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) (tx : ℝ × Space3) :
    partialDerivScalar k (fun y => f (tx.1, y)) tx.2 = fderiv ℝ f tx (0, basis3 k) := by
  have h1 : HasFDerivAt (fun y : Space3 => (tx.1, y)) (ContinuousLinearMap.inr ℝ ℝ Space3) tx.2 :=
    hasFDerivAt_prodMk_right tx.1 tx.2
  have h2 := ((hf.differentiable (by simp)) (tx.1, tx.2)).hasFDerivAt.comp tx.2 h1
  unfold partialDerivScalar
  rw [show fderiv ℝ (fun y => f (tx.1, y)) tx.2 = _ from h2.fderiv]
  rfl

lemma contDiff_partialDeriv_slice {f : ℝ × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) :
    ContDiff ℝ ∞ (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => f (tx.1, y)) tx.2) := by
  simp only [partialDerivScalar_slice hf]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 k)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))

lemma hasCompactSupport_partialDeriv_slice {f : ℝ × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (k : Fin 3) : HasCompactSupport (fun tx : ℝ × Space3 => partialDerivScalar k (fun y => f (tx.1, y)) tx.2) := by
  simp only [partialDerivScalar_slice hf]
  exact (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × Space3 →L[ℝ] ℝ => L (0, basis3 k)) rfl

lemma contDiff_coord {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (i : Fin 3) :
    ContDiff ℝ ∞ (fun tx => η tx i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη

lemma hasCompactSupport_coord {η : ℝ × Space3 → Space3} (hs : HasCompactSupport η) (i : Fin 3) :
    HasCompactSupport (fun tx => η tx i) := hs.comp_left (g := fun v : Space3 => v i) rfl

lemma timeDerivVec_eq {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (tx : ℝ × Space3) :
    timeDerivVec η tx.1 tx.2 = fderiv ℝ η tx (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, tx.2)) ((1 : ℝ), (0 : Space3)) tx.1 :=
    (hasDerivAt_id tx.1).prodMk (hasDerivAt_const tx.1 tx.2)
  have h2 := ((hη.differentiable (by simp)) (tx.1, tx.2)).hasFDerivAt.comp_hasDerivAt tx.1 h1
  exact h2.deriv

variable {a b : ℝ}

/-- The derivatives of a test function are square integrable. -/
lemma JM.test_partial {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (q : ℝ≥0∞) (i k : Fin 3) :
    JM a b q (fun t x => partialDerivScalar k (fun y => η (t, y) i) x) :=
  JM.of_continuous (contDiff_partialDeriv_slice (contDiff_coord hη i) k).continuous
    (hasCompactSupport_partialDeriv_slice (contDiff_coord hη i) (hasCompactSupport_coord hs i) k)

lemma JM.test_time {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (q : ℝ≥0∞) (i : Fin 3) :
    JM a b q (fun t x => timeDerivVec η t x i) := by
  refine JM.of_continuous (f := fun t x => timeDerivVec η t x i) ?_ ?_
  · simp only [timeDerivVec_eq hη]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ Space3 ((1 : ℝ), (0 : Space3))).continuous.comp (hη.continuous_fderiv (by simp)))
  · simp only [timeDerivVec_eq hη]
    exact (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × Space3 →L[ℝ] Space3 => L (1, 0) i) rfl

lemma JM.test_laplacian {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (q : ℝ≥0∞) (i : Fin 3) :
    JM a b q (fun t x => laplacianVec (fun y => η (t, y)) x i) := by
  have h1 : ∀ k, JM a b q (fun t x => partialDerivScalar k (fun y => partialDerivScalar k (fun z => η (t, z) i) y) x) := fun k =>
    JM.of_continuous
      (contDiff_partialDeriv_slice (contDiff_partialDeriv_slice (contDiff_coord hη i) k) k).continuous
      (hasCompactSupport_partialDeriv_slice (contDiff_partialDeriv_slice (contDiff_coord hη i) k)
        (hasCompactSupport_partialDeriv_slice (contDiff_coord hη i) (hasCompactSupport_coord hs i) k) k)
  have h2 := JM.sum (a := a) (b := b) (p := q) Finset.univ
    (f := fun (k : Fin 3) t x => partialDerivScalar k (fun y => partialDerivScalar k (fun z => η (t, z) i) y) x) fun k _ => h1 k
  exact h2.congr (Eventually.of_forall fun t => Eventually.of_forall fun x => rfl)

lemma JM.test_div {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (q : ℝ≥0∞) :
    JM a b q (fun t x => divVec (fun y => η (t, y)) x) :=
  JM.sum _ fun i _ => JM.test_partial hη hs q i i

/-! ## Weak solutions form a linear class -/

section
variable {G G₁ G₂ : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {v v₁ v₂ : ℝ → EnergySpace}
  {gradV g₁ g₂ : ℝ → Space3 → Fin 3 → Space3} {p p₁ p₂ : ℝ → Space3 → ℝ}

/-- The integrand of the weak equation is integrable. -/
lemma JM.integrand (hab : a < b) (hv : ContinuousOn v (Set.Icc a b)) (hG : ∀ i k : Fin 3, JM a b 2 (fun t x => G t x i k))
    (hp : JM a b 2 p) {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    JM a b 1 (fun t x => -inner ℝ ((v t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, G t x i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) := by
  refine (JM.sub (JM.neg ?_) ?_).sub (JM.mul (r := 1) hp (JM.test_div hη hs 2))
  · simp only [inner_eq_sum, PiLp.add_apply]
    exact JM.sum _ fun i _ => JM.mul (r := 1) (JM.curve hab hv i) ((JM.test_time hη hs 2 i).add (JM.test_laplacian hη hs 2 i))
  · exact JM.sum _ fun i _ => JM.sum _ fun k _ => JM.mul (r := 1) (hG i k) (JM.test_partial hη hs 2 i k)

lemma memLp_slice {f : ℝ → Space3 → Space3} (hf : MemLp (fun tx : ℝ × Space3 => f tx.1 tx.2) 2 (stm a b)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), MemLp (f t) 2 (volume : Measure Space3) := by
  filter_upwards [hf.norm.integrable_sq.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with t h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).2 h1

lemma memLp_test {η : Space3 → Space3} (hη : IsSmoothCompactVec η) : MemLp η 2 (volume : Measure Space3) :=
  hη.1.continuous.memLp_of_hasCompactSupport hη.2

lemma memLp_partialDerivVec {η : Space3 → Space3} (hη : IsSmoothCompactVec η) (i : Fin 3) :
    MemLp (partialDerivVec i η) 2 (volume : Measure Space3) :=
  ((ContinuousLinearMap.apply ℝ Space3 (basis3 i)).continuous.comp
    (hη.1.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
    ((hη.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space3 →L[ℝ] Space3 => L (basis3 i)) rfl)

theorem HeatSol.sub (hab : a < b) (h₁ : HeatSol a b G₁ v₁ g₁ p₁) (h₂ : HeatSol a b G₂ v₂ g₂ p₂) :
    HeatSol a b (fun t x i k => G₁ t x i k - G₂ t x i k) (fun t => v₁ t - v₂ t) (fun t x i => g₁ t x i - g₂ t x i)
      (fun t x => p₁ t x - p₂ t x) where
  cont := h₁.cont.sub h₂.cont
  grad_memLp i := (h₁.grad_memLp i).sub (h₂.grad_memLp i)
  weak_grad := by
    have h3 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i, MemLp (fun x => g₁ t x i) 2 (volume : Measure Space3) :=
      ae_all_iff.2 fun i => memLp_slice (h₁.grad_memLp i)
    have h4 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i, MemLp (fun x => g₂ t x i) 2 (volume : Measure Space3) :=
      ae_all_iff.2 fun i => memLp_slice (h₂.grad_memLp i)
    filter_upwards [h₁.weak_grad, h₂.weak_grad, h3, h4] with t e1 e2 m1 m2 i η hη
    have hs : (fun x => inner ℝ ((v₁ t - v₂ t).1 x) (partialDerivVec i η x)) =ᵐ[volume]
        fun x => inner ℝ ((v₁ t).1 x) (partialDerivVec i η x) - inner ℝ ((v₂ t).1 x) (partialDerivVec i η x) := by
      filter_upwards [Lp.coeFn_sub (v₁ t).1 (v₂ t).1] with x hx
      rw [show (v₁ t - v₂ t).1 x = (v₁ t).1 x - (v₂ t).1 x from hx, inner_sub_left]
    simp only [inner_sub_left]
    rw [integral_congr_ae hs, integral_sub (memLp_integrable_inner (m1 i) (memLp_test hη))
        (memLp_integrable_inner (m2 i) (memLp_test hη)),
      integral_sub (memLp_integrable_inner (Lp.memLp (v₁ t).1) (memLp_partialDerivVec hη i))
        (memLp_integrable_inner (Lp.memLp (v₂ t).1) (memLp_partialDerivVec hη i)), e1 i η hη, e2 i η hη]
    ring
  pressure := h₁.pressure.sub h₂.pressure
  flux i k := (h₁.flux i k).sub (h₂.flux i k)
  eq η hη hs hsupp := by
    have e1 := h₁.eq η hη hs hsupp
    have e2 := h₂.eq η hη hs hsupp
    have e3 := iter_sub (JM.integrand hab h₁.cont h₁.flux (JM.of_memLp h₁.pressure) hη hs)
      (JM.integrand hab h₂.cont h₂.flux (JM.of_memLp h₂.pressure) hη hs)
    rw [iter, iter, iter, e1, e2, sub_zero] at e3
    rw [← e3]
    refine iter_congr (Eventually.of_forall fun t => ?_)
    filter_upwards [Lp.coeFn_sub (v₁ t).1 (v₂ t).1] with x hx
    simp only [show (v₁ t - v₂ t).1 x = (v₁ t).1 x - (v₂ t).1 x from hx, inner_sub_left, sub_mul,
      Finset.sum_sub_distrib]
    ring

/-- The energy identity. -/
theorem HeatSol.energy (hab : a < b) (hs : HeatSol a b G v gradV p) :
    ∀ s ∈ Set.Icc a b, (1 / 2 : ℝ) * ‖v s‖ ^ 2 + iter a s (fun t x => gradNormSq gradV t x) =
      (1 / 2 : ℝ) * ‖v a‖ ^ 2 + iter a s (fun t x => ∑ i : Fin 3, ∑ k : Fin 3, G t x i k * (gradV t x k) i) :=
  hs.energy_drift hab (B := fun _ _ => 0) (C_B := 0) (F := G) aestronglyMeasurable_const (by simp) (by simp) hs.flux
    (by simp [outerProd])

lemma JM.tensorNormSq (hG : ∀ i k : Fin 3, JM a b 2 (fun t x => G t x i k)) :
    JM a b 1 (fun t x => NavierStokesPrevalence.tensorNormSq (G t x)) :=
  JM.sum _ fun i _ => JM.sum _ fun k _ => (hG i k).sq

/-- From the energy identity to the energy estimate. -/
lemma energy_le_of_eq (hG : ∀ i k : Fin 3, JM a b 2 (fun t x => G t x i k))
    (hg : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradV tx.1 tx.2 i) 2 (stm a b)) {A A₀ : ℝ}
    (h : (1 / 2 : ℝ) * A + iter a b (fun t x => gradNormSq gradV t x) =
      (1 / 2 : ℝ) * A₀ + iter a b (fun t x => ∑ i : Fin 3, ∑ k : Fin 3, G t x i k * (gradV t x k) i)) :
    A + iter a b (fun t x => gradNormSq gradV t x) ≤ A₀ + iter a b (fun t x => tensorNormSq (G t x)) := by
  have h1 : iter a b (fun t x => ∑ i : Fin 3, ∑ k : Fin 3, G t x i k * (gradV t x k) i) ≤
      iter a b (fun t x => (1 / 2 : ℝ) * tensorNormSq (G t x) + (1 / 2 : ℝ) * gradNormSq gradV t x) := by
    refine iter_mono (JM.sum _ fun i _ => JM.sum _ fun k _ => JM.mul (r := 1) (hG i k) (JM.gradComp hg k i))
      (((JM.tensorNormSq hG).const_mul _).add ((JM.gradNormSq hg).const_mul _))
      (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_)
    have h2 : (1 / 2 : ℝ) * tensorNormSq (G t x) + (1 / 2 : ℝ) * gradNormSq gradV t x =
        ∑ i : Fin 3, ∑ k : Fin 3, ((1 / 2 : ℝ) * (G t x i k) ^ 2 + (1 / 2 : ℝ) * ((gradV t x k) i) ^ 2) := by
      simp only [tensorNormSq, gradNormSq, norm_sq_eq_sum, Fin.sum_univ_three]
      ring
    rw [h2]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
      nlinarith [sq_nonneg (G t x i k - (gradV t x k) i)]
  rw [iter_add ((JM.tensorNormSq hG).const_mul _) ((JM.gradNormSq hg).const_mul _), iter_const_mul, iter_const_mul] at h1
  linarith

/-- The energy estimate. -/
theorem HeatSol.estimate (hab : a < b) (hs : HeatSol a b G v gradV p) {s : ℝ} (h : s ∈ Set.Icc a b) :
    ‖v s‖ ^ 2 + iter a s (fun t x => gradNormSq gradV t x) ≤ ‖v a‖ ^ 2 + iter a s (fun t x => tensorNormSq (G t x)) :=
  energy_le_of_eq (fun i k => (hs.flux i k).mono le_rfl h.2)
    (fun i => (hs.grad_memLp i).mono_measure (stm_mono le_rfl h.2)) (hs.energy hab s h)

end

/-! ## Gronwall's inequality -/

lemma gronwall {φ : ℝ → ℝ} {A K : ℝ} (hK : 0 ≤ K) (hφ : ContinuousOn φ (Set.Icc a b))
    (h : ∀ t ∈ Set.Icc a b, φ t ≤ A + K * ∫ s in Set.Ioo a t, φ s) :
    ∀ t ∈ Set.Icc a b, φ t ≤ A * Real.exp (K * (t - a)) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let F : ℝ → ℝ := fun t => A + K * ∫ s in a..t, φ s
  have hint : IntervalIntegrable φ volume a b := (hφ.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hF : ContinuousOn F (Set.Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := φ) (a := a) (b := b)
      (by rw [Set.uIcc_of_le hab]; exact hφ.integrableOn_Icc)
    rw [Set.uIcc_of_le hab] at h1
    exact continuousOn_const.add (continuousOn_const.mul h1)
  have hd : ∀ x ∈ Set.Ico a b, HasDerivWithinAt F (K * φ x) (Set.Ici x) x := by
    intro x hx
    have h2 : ContinuousWithinAt φ (Set.Ioi x) x :=
      ((hφ x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
        ⟨Set.Iio b, isOpen_Iio, hx.2, fun y hy => ⟨hx.1.trans (le_of_lt hy.2), le_of_lt hy.1⟩⟩))
    have h3 : HasDerivWithinAt (fun u => ∫ s in a..u, φ s) (φ x) (Set.Ici x) x := by
      refine intervalIntegral.integral_hasDerivWithinAt_right
        (hint.mono_set (by rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hx.2.le)) ?_ h2
      exact ⟨Set.Ioo x b, Ioo_mem_nhdsGT hx.2,
        (hφ.mono fun y hy => ⟨hx.1.trans hy.1.le, hy.2.le⟩).aestronglyMeasurable measurableSet_Ioo⟩
    exact (h3.const_mul K).const_add A
  have hle : ∀ x ∈ Set.Icc a b, φ x ≤ F x := fun x hx => by
    have := h x hx
    rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1] at this
  have h4 := le_gronwallBound_of_liminf_deriv_right_le (f := F) (f' := fun x => K * φ x) (δ := A) (K := K) (ε := 0) hF
    (fun x hx r hr => ((hd x hx).liminf_right_slope_le hr)) (by simp [F])
    (fun x hx => by
      have := mul_le_mul_of_nonneg_left (hle x ⟨hx.1, hx.2.le⟩) hK
      simpa using this) t ht
  rw [gronwallBound_ε0] at h4
  exact (hle t ht).trans h4

end NavierStokesPrevalence.Mollified
