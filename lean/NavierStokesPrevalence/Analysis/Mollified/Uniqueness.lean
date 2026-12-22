-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Mollified.Existence
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Uniqueness, restriction to shorter intervals, and changes on null sets -/

variable {a b b' h CV : ℝ} {ker : MollifierKernel} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}

lemma stm_eq_restrict (a b : ℝ) : stm a b = (volume.prod volume).restrict (Set.Ioo a b ×ˢ (Set.univ : Set Space3)) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

lemma ae_stm_iff {P : ℝ × Space3 → Prop} :
    (∀ᵐ tx ∂(stm a b), P tx) ↔ ∀ᵐ tx ∂((volume : Measure ℝ).prod (volume : Measure Space3)), tx.1 ∈ Set.Ioo a b → P tx := by
  rw [stm_eq_restrict, ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)]
  simp

lemma ae_slices {P : ℝ × Space3 → Prop} (hP : ∀ᵐ tx ∂(stm a b), P tx) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, P (t, x) := Measure.ae_ae_of_ae_prod hP

/-- A square-integrable function whose slices vanish is zero. -/
lemma ae_eq_zero_of_slices {f : ℝ × Space3 → ℝ} (hf : MemLp f 2 (stm a b))
    (h0 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, f (t, x) = 0) : ∀ᵐ tx ∂(stm a b), f tx = 0 := by
  have h1 : Integrable (fun tx => f tx ^ 2) (stm a b) := hf.integrable_sq
  have h2 : ∫ tx, f tx ^ 2 ∂(stm a b) = 0 := by
    rw [integral_prod _ h1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with t ht
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht] with x hx
    simp [hx]
  have h3 := (integral_eq_zero_iff_of_nonneg (fun tx => sq_nonneg (f tx)) h1).1 h2
  filter_upwards [h3] with tx htx
  simpa using htx

lemma grad_ae_eq {g₁ g₂ : ℝ → Space3 → Fin 3 → Space3}
    (h₁ : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g₁ tx.1 tx.2 i) 2 (stm a b))
    (h₂ : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g₂ tx.1 tx.2 i) 2 (stm a b))
    (h : iter a b (fun t x => gradNormSq (fun t x i => g₁ t x i - g₂ t x i) t x) ≤ 0) :
    ∀ᵐ tx ∂(stm a b), g₁ tx.1 tx.2 = g₂ tx.1 tx.2 := by
  let F : ℝ × Space3 → ℝ := fun tx => gradNormSq (fun t x i => g₁ t x i - g₂ t x i) tx.1 tx.2
  have hF : Integrable F (stm a b) := integrable_finsetSum _ fun i _ => ((h₁ i).sub (h₂ i)).norm.integrable_sq
  have h0 : ∀ tx, 0 ≤ F tx := fun tx => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∫ tx, F tx ∂(stm a b) = 0 := by
    refine le_antisymm ?_ (integral_nonneg h0)
    rw [integral_prod _ hF]
    exact h
  filter_upwards [(integral_eq_zero_iff_of_nonneg h0 hF).1 h1] with tx htx
  funext i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 htx i (Finset.mem_univ i)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- Uniqueness of the velocity and of the gradient. -/
theorem unique_flux (hab : a < b) (hh : 0 < h)
    (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm a b))
    {w₁ w₂ : ℝ → EnergySpace} {g₁ g₂ : ℝ → Space3 → Fin 3 → Space3} {p₁ p₂ : ℝ → Space3 → ℝ}
    (h₁ : HeatSol a b (flux ker h V D w₁) w₁ g₁ p₁) (h₂ : HeatSol a b (flux ker h V D w₂) w₂ g₂ p₂)
    (e₁ : EnergyEq a b V D w₁ g₁) (e₂ : EnergyEq a b V D w₂ g₂) (h0 : w₁ a = w₂ a) :
    (∀ t ∈ Set.Icc a b, w₁ t = w₂ t) ∧ ∀ᵐ tx ∂(stm a b), g₁ tx.1 tx.2 = g₂ tx.1 tx.2 := by
  obtain ⟨K, hK, hdep⟩ := exists_dependence_flux ker hab hh hVm hVb hD ‖w₁ a‖
  obtain ⟨d1, d2⟩ := hdep w₁ w₂ g₁ g₂ p₁ p₂ h₁ h₂ e₁ e₂ le_rfl (by rw [h0])
  rw [h0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at d2
  refine ⟨fun t ht => ?_, grad_ae_eq h₁.grad_memLp h₂.grad_memLp d2⟩
  have d3 := d1 t ht
  rw [h0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at d3
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm d3 (sq_nonneg _))))

/-- The pressure is determined by the flux. -/
theorem unique_pressure {G G' : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {p₁ p₂ : ℝ → Space3 → ℝ}
    (h₁ : MemLp (fun tx : ℝ × Space3 => p₁ tx.1 tx.2) 2 (stm a b)) (h₂ : MemLp (fun tx : ℝ × Space3 => p₂ tx.1 tx.2) 2 (stm a b))
    (e₁ : PressureEq a b G p₁) (e₂ : PressureEq a b G' p₂) (hG : ∀ t ∈ Set.Ioo a b, G t = G' t) :
    ∀ᵐ tx ∂(stm a b), p₁ tx.1 tx.2 = p₂ tx.1 tx.2 := by
  have h0 := ae_eq_zero_of_slices (h₁.sub h₂) (by
    filter_upwards [e₁, e₂, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht
    obtain ⟨f₁, hf₁, hp₁⟩ := ht1
    obtain ⟨f₂, hf₂, hp₂⟩ := ht2
    have hff : f₁ = f₂ := by
      funext i k
      refine Lp.ext ?_
      refine (hf₁ i k).trans (EventuallyEq.trans ?_ (hf₂ i k).symm)
      rw [hG t ht]
    subst hff
    filter_upwards [hp₁, hp₂] with x h3 h4
    simp [h3, h4])
  filter_upwards [h0] with tx htx
  exact sub_eq_zero.1 htx

/-! ## Tests vanish off their support -/

lemma timeDerivVec_zero {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) {t : ℝ} {x : Space3} (h : (t, x) ∉ tsupport η) :
    timeDerivVec η t x = 0 := by
  have h1 := timeDerivVec_eq hη (t, x)
  have h2 : fderiv ℝ η (t, x) = 0 := by
    by_contra h3
    exact h (support_fderiv_subset ℝ h3)
  rw [h2] at h1
  simpa using h1

lemma slice_zero {F : Type*} [Zero F] {η : ℝ × Space3 → F} {t : ℝ} (h : ∀ x, (t, x) ∉ tsupport η) :
    (fun y => η (t, y)) = fun _ => 0 := funext fun y => image_eq_zero_of_notMem_tsupport (h y)

lemma partialDerivScalar_const (k : Fin 3) (c : ℝ) (x : Space3) : partialDerivScalar k (fun _ => c) x = 0 := by
  simp [partialDerivScalar]

lemma laplacianScalar_zero (x : Space3) : laplacianScalar (fun _ => 0) x = 0 := by
  rw [laplacianScalar_eq]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [show partialDerivScalar k (fun _ : Space3 => (0 : ℝ)) = fun _ => 0 from funext fun y => partialDerivScalar_const k 0 y]
  exact partialDerivScalar_const k 0 x

/-- The integrand of the weak equation vanishes at times off the support of the test. -/
lemma integrand_zero {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {v : ℝ → EnergySpace} {p : ℝ → Space3 → ℝ}
    {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) {t : ℝ} (h : ∀ x, (t, x) ∉ tsupport η) (x : Space3) :
    (-inner ℝ ((v t).1 x) (timeDerivVec η t x + laplacianVec (fun y => η (t, y)) x)
        - ∑ i : Fin 3, ∑ k : Fin 3, G t x i k * partialDerivScalar k (fun y => η (t, y) i) x
        - p t x * divVec (fun y => η (t, y)) x) = 0 := by
  have h1 : ∀ i, (fun y => η (t, y) i) = fun _ => (0 : ℝ) := fun i => funext fun y => by
    rw [show η (t, y) = 0 from image_eq_zero_of_notMem_tsupport (h y)]; rfl
  have h2 : laplacianVec (fun y => η (t, y)) x = 0 := by
    ext i
    change laplacianScalar (fun y => η (t, y) i) x = 0
    rw [h1 i]; exact laplacianScalar_zero x
  have h3 : divVec (fun y => η (t, y)) x = 0 := by
    unfold divVec
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h1 i]; exact partialDerivScalar_const i 0 x
  rw [timeDerivVec_zero hη (h x), h2, h3]
  simp [h1, partialDerivScalar_const]

lemma notMem_tsupport_of_time {F : Type*} [Zero F] {η : ℝ × Space3 → F} {s : Set ℝ}
    (hs : tsupport η ⊆ s ×ˢ (Set.univ : Set Space3)) {t : ℝ} (ht : t ∉ s) (x : Space3) : (t, x) ∉ tsupport η :=
  fun h => ht (hs h).1

/-! ## Restriction and congruence -/

section
variable {G G' : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {v v' : ℝ → EnergySpace}
  {g g' : ℝ → Space3 → Fin 3 → Space3} {p p' : ℝ → Space3 → ℝ}

lemma HeatSol.mono (hs : HeatSol a b G v g p) (hb : b' ≤ b) : HeatSol a b' G v g p where
  cont := hs.cont.mono (Set.Icc_subset_Icc_right hb)
  grad_memLp i := (hs.grad_memLp i).mono_measure (stm_mono le_rfl hb)
  weak_grad := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hb) hs.weak_grad
  pressure := hs.pressure.mono_measure (stm_mono le_rfl hb)
  flux i k := (hs.flux i k).mono le_rfl hb
  eq η h1 h2 h3 := by
    have hsub : Set.Ioo a b' ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right hb
    rw [← hs.eq η h1 h2 (h3.trans (Set.prod_mono hsub le_rfl))]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht => ?_).symm
    simp only [integrand_zero h1 (notMem_tsupport_of_time h3 ht.2), integral_zero]

lemma EnergyEq.mono {w : ℝ → EnergySpace} (he : EnergyEq a b V D w g) (hb : b' ≤ b) : EnergyEq a b' V D w g :=
  fun s hs => he s ⟨hs.1, hs.2.trans hb⟩

lemma PressureEq.mono (hp : PressureEq a b G p) (hb : b' ≤ b) : PressureEq a b' G p :=
  ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hb) hp

/-- Change of the velocity, the gradient and the pressure on null sets. -/
lemma HeatSol.congr' (hs : HeatSol a b G v g p) (hv : ∀ t ∈ Set.Icc a b, v' t = v t)
    (hg : ∀ᵐ tx ∂(stm a b), g' tx.1 tx.2 = g tx.1 tx.2) (hp : ∀ᵐ tx ∂(stm a b), p' tx.1 tx.2 = p tx.1 tx.2)
    (hG : ∀ t ∈ Set.Ioo a b, G' t = G t) : HeatSol a b G' v' g' p' where
  cont := hs.cont.congr hv
  grad_memLp i := (hs.grad_memLp i).ae_eq (by filter_upwards [hg] with tx htx; rw [htx])
  weak_grad := by
    filter_upwards [hs.weak_grad, ae_slices hg, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht i η hη
    rw [hv t (Set.Ioo_subset_Icc_self ht), ← h1 i η hη]
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    simp only [hx]
  pressure := hs.pressure.ae_eq (by filter_upwards [hp] with tx htx; exact htx.symm)
  flux i k := (hs.flux i k).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hG t ht])
  eq η h1 h2 h3 := by
    rw [← hs.eq η h1 h2 h3]
    refine integral_congr_ae ?_
    filter_upwards [ae_slices hp, ae_restrict_mem measurableSet_Ioo] with t h4 ht
    rw [hv t (Set.Ioo_subset_Icc_self ht), hG t ht]
    refine integral_congr_ae ?_
    filter_upwards [h4] with x hx
    simp only [hx]

end

end NavierStokesPrevalence.Mollified
