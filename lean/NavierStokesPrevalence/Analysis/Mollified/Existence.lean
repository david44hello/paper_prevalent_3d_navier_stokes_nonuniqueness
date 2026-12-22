-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.ForcedHeat
public import NavierStokesPrevalence.Analysis.Mollified.Flux
public import NavierStokesPrevalence.Analysis.Mollified.FixedPoint
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Existence, uniqueness and stability for the mollified equations on a bounded interval -/

/-- The flux of the mollified equations. -/
noncomputable def flux (ker : MollifierKernel) (h : ℝ) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (w : ℝ → EnergySpace) (t : ℝ) (x : Space3) (i k : Fin 3) : ℝ :=
  outerProd ((w t).1 x) (mollify ker h (w t).1 x) i k + linFlux V D w t x i k

variable {a b h M CV : ℝ} {ker : MollifierKernel} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}

lemma fluxM_eq_flux (hM : 0 < M) {w : ℝ → EnergySpace} {t : ℝ} (ht : ‖w t‖ ≤ M) (x : Space3) :
    fluxM ker h M V D w t x = flux ker h V D w t x := by
  funext i k
  simp [fluxM, flux, drift, cut_eq_one hM ht]

/-- The pressure is the double Riesz transform of the flux. -/
def PressureEq (a b : ℝ) (G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (p : ℝ → Space3 → ℝ) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∃ g : Fin 3 → Fin 3 → L2Scalar,
    (∀ i k : Fin 3, g i k =ᵐ[volume] fun x => G t x i k) ∧ p t =ᵐ[volume] doubleRiesz g

section
variable {G G' : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {v v' : ℝ → EnergySpace}
  {gradV : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}

lemma HeatSol.congr (hs : HeatSol a b G v gradV p) (hv : ∀ t ∈ Set.Icc a b, v' t = v t)
    (hG : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, ∀ i k, G' t x i k = G t x i k) :
    HeatSol a b G' v' gradV p where
  cont := hs.cont.congr hv
  grad_memLp := hs.grad_memLp
  weak_grad := by
    filter_upwards [hs.weak_grad, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    rw [hv t (Set.Ioo_subset_Icc_self ht)]
    exact h1
  pressure := hs.pressure
  flux i k := (hs.flux i k).congr (by
    filter_upwards [hG] with t ht
    filter_upwards [ht] with x hx using hx i k)
  eq η h1 h2 h3 := by
    rw [← hs.eq η h1 h2 h3]
    refine integral_congr_ae ?_
    filter_upwards [hG, ae_restrict_mem measurableSet_Ioo] with t h4 ht
    rw [hv t (Set.Ioo_subset_Icc_self ht)]
    refine integral_congr_ae ?_
    filter_upwards [h4] with x hx
    simp only [hx]

lemma PressureEq.congr (hp : PressureEq a b G p)
    (hG : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, ∀ i k, G' t x i k = G t x i k) :
    PressureEq a b G' p := by
  filter_upwards [hp, hG] with t ht h1
  obtain ⟨g, hg, hpg⟩ := ht
  refine ⟨g, fun i k => (hg i k).trans ?_, hpg⟩
  filter_upwards [h1] with x hx using (hx i k).symm

/-- The linear problem has a solution for every slicewise square-integrable flux. -/
lemma exists_heatSol (hab : a < b) (hG : ∀ i k : Fin 3, JM a b 2 (fun t x => G t x i k)) (z : EnergySpace) :
    ∃ (v : ℝ → EnergySpace) (gradV : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
      HeatSol a b G v gradV p ∧ v a = z ∧ PressureEq a b G p := by
  choose F hF hGF using hG
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, ∀ i k, G t x i k = F i k (t, x) := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ i k : Fin 3, (fun x => G t x i k) =ᵐ[volume] fun x => F i k (t, x) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun k => hGF i k
    filter_upwards [h1] with t ht
    exact ae_all_iff.2 fun i => ae_all_iff.2 fun k => ht i k
  obtain ⟨v, g, p, h1, h2, h3, h4, h5, h6, -, h8⟩ := forcedHeat_solution a b hab (fun t x i k => F i k (t, x)) hF z
  have hs : HeatSol a b (fun t x i k => F i k (t, x)) v g p :=
    ⟨h1, h3, h4, h5, fun i k => JM.of_memLp (f := fun t x => F i k (t, x)) (hF i k), h6⟩
  have hp : PressureEq a b (fun t x i k => F i k (t, x)) p := h8
  exact ⟨v, g, p, hs.congr (fun _ _ => rfl) hae, h2, hp.congr hae⟩

end

/-! ## Stability -/

/-- Two solutions whose fluxes are built from two curves. -/
theorem exists_stability (ker : MollifierKernel) (hh : 0 < h) (hM : 0 < M) (CV : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a b : ℝ) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (w₁ w₂ v₁ v₂ : ℝ → EnergySpace)
      (g₁ g₂ : ℝ → Space3 → Fin 3 → Space3) (p₁ p₂ : ℝ → Space3 → ℝ), a < b → (∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV) →
      ContinuousOn w₁ (Set.Icc a b) → ContinuousOn w₂ (Set.Icc a b) →
      HeatSol a b (fluxM ker h M V D w₁) v₁ g₁ p₁ → HeatSol a b (fluxM ker h M V D w₂) v₂ g₂ p₂ →
      ∀ s ∈ Set.Icc a b, ‖v₁ s - v₂ s‖ ^ 2 + iter a s (fun t x => gradNormSq (fun t x i => g₁ t x i - g₂ t x i) t x) ≤
        ‖v₁ a - v₂ a‖ ^ 2 + K * ∫ t in Set.Ioo a s, ‖w₁ t - w₂ t‖ ^ 2 := by
  obtain ⟨K, hK, hbd⟩ := exists_flux_lipschitz (h := h) (M := M) ker hh hM CV
  refine ⟨K, hK, fun a b V D w₁ w₂ v₁ v₂ g₁ g₂ p₁ p₂ hab hV hw₁ hw₂ h₁ h₂ s hsab => ?_⟩
  have h1 := (h₁.sub hab h₂).estimate hab hsab
  refine h1.trans (add_le_add le_rfl ?_)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _) ?_ ?_
  · have hc : ContinuousOn (fun t => K * ‖w₁ t - w₂ t‖ ^ 2) (Set.Icc a s) :=
      (continuousOn_const.mul ((hw₁.sub hw₂).norm.pow 2)).mono (Set.Icc_subset_Icc_right hsab.2)
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hbd V D w₁ w₂ t (hV t ⟨ht.1.le, ht.2.le.trans hsab.2⟩)

/-- Continuous dependence on the initial value. -/
theorem exists_dependence (ker : MollifierKernel) (hh : 0 < h) (hM : 0 < M) (CV a b : ℝ) (hab : a < b) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (w₁ w₂ : ℝ → EnergySpace)
      (g₁ g₂ : ℝ → Space3 → Fin 3 → Space3) (p₁ p₂ : ℝ → Space3 → ℝ), (∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV) →
      HeatSol a b (fluxM ker h M V D w₁) w₁ g₁ p₁ → HeatSol a b (fluxM ker h M V D w₂) w₂ g₂ p₂ →
      (∀ s ∈ Set.Icc a b, ‖w₁ s - w₂ s‖ ^ 2 ≤ K * ‖w₁ a - w₂ a‖ ^ 2) ∧
        iter a b (fun t x => gradNormSq (fun t x i => g₁ t x i - g₂ t x i) t x) ≤ K * ‖w₁ a - w₂ a‖ ^ 2 := by
  obtain ⟨K, hK, hst⟩ := exists_stability (h := h) (M := M) ker hh hM CV
  set E := Real.exp (K * (b - a)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hK (sub_nonneg.2 hab.le))
  have hKE : 0 ≤ K * (b - a) * E := by
    have := sub_nonneg.2 hab.le
    positivity
  refine ⟨E + K * (b - a) * E, by positivity, fun V D w₁ w₂ g₁ g₂ p₁ p₂ hV h₁ h₂ => ?_⟩
  have h1 := hst a b V D w₁ w₂ w₁ w₂ g₁ g₂ p₁ p₂ hab hV h₁.cont h₂.cont h₁ h₂
  have hnn : ∀ s, 0 ≤ iter a s (fun t x => gradNormSq (fun t x i => g₁ t x i - g₂ t x i) t x) := fun s =>
    iter_nonneg fun t x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcont : ContinuousOn (fun t => ‖w₁ t - w₂ t‖ ^ 2) (Set.Icc a b) := (h₁.cont.sub h₂.cont).norm.pow 2
  have h2 : ∀ s ∈ Set.Icc a b, ‖w₁ s - w₂ s‖ ^ 2 ≤ E * ‖w₁ a - w₂ a‖ ^ 2 := by
    intro s hs
    have h3 := gronwall (φ := fun t => ‖w₁ t - w₂ t‖ ^ 2) (A := ‖w₁ a - w₂ a‖ ^ 2) hK hcont (fun t ht => by linarith [h1 t ht, hnn t]) s hs
    refine h3.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hK
  refine ⟨fun s hs => (h2 s hs).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), ?_⟩
  have h4 : ∫ t in Set.Ioo a b, ‖w₁ t - w₂ t‖ ^ 2 ≤ (b - a) * (E * ‖w₁ a - w₂ a‖ ^ 2) := by
    have h5 : ∫ t in Set.Ioo a b, ‖w₁ t - w₂ t‖ ^ 2 ≤ ∫ _ in Set.Ioo a b, E * ‖w₁ a - w₂ a‖ ^ 2 := by
      refine setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (integrableOn_const (by simp)) measurableSet_Ioo fun t ht => h2 t (Set.Ioo_subset_Icc_self ht)
    refine h5.trans (le_of_eq ?_)
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), smul_eq_mul]
  have h6 := h1 b ⟨hab.le, le_rfl⟩
  have h7 := mul_le_mul_of_nonneg_left h4 hK
  have h8 : 0 ≤ ‖w₁ b - w₂ b‖ ^ 2 := sq_nonneg _
  have h9 : ‖w₁ a - w₂ a‖ ^ 2 ≤ E * ‖w₁ a - w₂ a‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hE1
  calc _ ≤ ‖w₁ a - w₂ a‖ ^ 2 + K * ∫ t in Set.Ioo a b, ‖w₁ t - w₂ t‖ ^ 2 := by linarith
    _ ≤ E * ‖w₁ a - w₂ a‖ ^ 2 + K * ((b - a) * (E * ‖w₁ a - w₂ a‖ ^ 2)) := by linarith
    _ = _ := by ring

/-! ## The a priori bound -/

/-- The energy identity without the contribution of the mollified field. -/
def EnergyEq (a b : ℝ) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (w : ℝ → EnergySpace)
    (g : ℝ → Space3 → Fin 3 → Space3) : Prop :=
  ∀ s ∈ Set.Icc a b, (1 / 2 : ℝ) * ‖w s‖ ^ 2 + iter a s (fun t x => gradNormSq g t x) =
    (1 / 2 : ℝ) * ‖w a‖ ^ 2 + iter a s (fun t x => ∑ i : Fin 3, ∑ k : Fin 3, linFlux V D w t x i k * (g t x k) i)

/-- The constant of the a priori bound. -/
noncomputable def aprioriConst (a b CV : ℝ) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (r : ℝ) : ℝ :=
  (r ^ 2 + 2 * iter a b (fun t x => tensorNormSq (D t x))) * Real.exp (8 * CV ^ 2 * (b - a))

theorem apriori_bound (hab : a < b) (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm a b))
    {w : ℝ → EnergySpace} {g : ℝ → Space3 → Fin 3 → Space3} (hw : ContinuousOn w (Set.Icc a b))
    (hg : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => g tx.1 tx.2 i) 2 (stm a b)) (he : EnergyEq a b V D w g)
    {r : ℝ} (hr : ‖w a‖ ≤ r) :
    ∀ s ∈ Set.Icc a b, ‖w s‖ ^ 2 ≤ aprioriConst a b CV D r := by
  have hDj : ∀ i k : Fin 3, JM a b 2 (fun t x => D t x i k) := fun i k => JM.of_memLp (f := fun t x => D t x i k) (hD i k)
  have hD0 : ∀ t x, 0 ≤ tensorNormSq (D t x) := fun t x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hA : ∀ s ∈ Set.Icc a b, ‖w s‖ ^ 2 ≤
      (r ^ 2 + 2 * iter a b (fun t x => tensorNormSq (D t x))) + 8 * CV ^ 2 * ∫ t in Set.Ioo a s, ‖w t‖ ^ 2 := by
    intro s hs
    have h1 := energy_le_of_eq (a := a) (b := s) (G := linFlux V D w)
      (fun i k => (JM.linFlux hab hVm hVb hD hw i k).mono le_rfl hs.2)
      (fun i => (hg i).mono_measure (stm_mono le_rfl hs.2)) (he s hs)
    have hj1 := ((JM.curveNormSq hab hw).const_mul (8 * CV ^ 2)).mono le_rfl hs.2
    have hj2 := ((JM.tensorNormSq hDj).const_mul 2).mono le_rfl hs.2
    have h2 : iter a s (fun t x => tensorNormSq (linFlux V D w t x)) ≤
        iter a s (fun t x => 8 * CV ^ 2 * ‖(w t).1 x‖ ^ 2 + 2 * tensorNormSq (D t x)) := by
      refine iter_mono ((JM.tensorNormSq (JM.linFlux hab hVm hVb hD hw)).mono le_rfl hs.2) (hj1.add hj2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Eventually.of_forall fun x => tensorNormSq_linFlux_le (hVb t ⟨ht.1.le, ht.2.le.trans hs.2⟩ x)
    rw [iter_add hj1 hj2, iter_const_mul, iter_const_mul] at h2
    have h3 : iter a s (fun t x => ‖(w t).1 x‖ ^ 2) = ∫ t in Set.Ioo a s, ‖w t‖ ^ 2 := by
      simp only [iter, ← energy_norm_sq]
    have h4 : iter a s (fun t x => tensorNormSq (D t x)) ≤ iter a b (fun t x => tensorNormSq (D t x)) :=
      setIntegral_mono_set (JM.tensorNormSq hDj).integrableOn (Eventually.of_forall fun t => integral_nonneg fun x => hD0 t x)
        (Set.Ioo_subset_Ioo_right hs.2).eventuallyLE
    have h5 : 0 ≤ iter a s (fun t x => gradNormSq g t x) :=
      iter_nonneg fun t x => Finset.sum_nonneg fun i _ => sq_nonneg _
    have h6 : ‖w a‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rw [h3] at h2
    linarith
  intro s hs
  have hK : 0 ≤ 8 * CV ^ 2 := by positivity
  refine (gronwall (φ := fun t => ‖w t‖ ^ 2) hK (hw.norm.pow 2) hA s hs).trans ?_
  have hnn : 0 ≤ r ^ 2 + 2 * iter a b (fun t x => tensorNormSq (D t x)) := by
    have := iter_nonneg (a := a) (b := b) hD0
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hK)) hnn

/-- The energy identity of solutions with the retracted mollified field. -/
theorem energyEq_fluxM (hab : a < b) (hh : 0 < h) (hM : 0 < M)
    (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm a b))
    {w : ℝ → EnergySpace} {g : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hs : HeatSol a b (fluxM ker h M V D w) w g p) : EnergyEq a b V D w g := by
  obtain ⟨C, hC⟩ := exists_drift_bound (ker := ker) hh hM hs.cont
  exact hs.energy_drift hab (aestronglyMeasurable_drift hh hM hs.cont) hC (fun t _ => drift_div_free hh t)
    (JM.linFlux hab hVm hVb hD hs.cont) (Eventually.of_forall fun t => Eventually.of_forall fun x i k => rfl)

/-! ## Existence -/

/-- The energy space is complete. -/
theorem completeSpace_energySpace : CompleteSpace EnergySpace := by
  have hset : (SolenoidalSubmodule : Set L2Field) =
      ⋂ (φ : { φ : Space3 → ℝ // IsSmoothCompactScalar φ }),
        { u : L2Field | ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = 0 } := by
    ext u
    simp [SolenoidalSubmodule, IsWeaklyDivFree]
  have hcl : IsClosed (SolenoidalSubmodule : Set L2Field) := by
    rw [hset]
    refine isClosed_iInter fun φ => ?_
    have hg : MemLp (gradScalar φ.1) 2 (volume : Measure Space3) :=
      (continuous_gradScalar_of_smooth φ.2.1).memLp_of_hasCompactSupport (hasCompactSupport_gradScalar φ.2)
    let gLp : L2Field := hg.toLp (gradScalar φ.1)
    have hfn : ∀ u : L2Field, ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = inner ℝ u gLp := by
      intro u
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    rw [show { u : L2Field | ∫ x : Space3, inner ℝ (u x) (gradScalar φ.1 x) = 0 } =
        (fun u : L2Field => inner ℝ u gLp) ⁻¹' {0} by ext u; simp [hfn u]]
    exact isClosed_singleton.preimage (continuous_id.inner continuous_const)
  exact hcl.completeSpace_coe

/-- Solutions with the retracted mollified field. -/
theorem exists_solution_fluxM (hab : a < b) (hh : 0 < h) (hM : 0 < M)
    (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm a b)) (z : EnergySpace) :
    ∃ (w : ℝ → EnergySpace) (g : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
      HeatSol a b (fluxM ker h M V D w) w g p ∧ w a = z ∧ PressureEq a b (fluxM ker h M V D w) p := by
  let ext : C(Set.Icc a b, EnergySpace) → ℝ → EnergySpace := fun w s => w (Set.projIcc a b hab.le s)
  have hext : ∀ w, Continuous (ext w) := fun w => w.continuous.comp continuous_projIcc
  have hex := fun w : C(Set.Icc a b, EnergySpace) => exists_heatSol hab (G := fluxM ker h M V D (ext w))
    (JM.fluxM hab hh hM hVm hVb hD (hext w).continuousOn) z
  choose v g p hs hz hp using hex
  let Φ : C(Set.Icc a b, EnergySpace) → C(Set.Icc a b, EnergySpace) := fun w =>
    ⟨fun t => v w t, continuousOn_iff_continuous_domRestrict.1 (hs w).cont⟩
  obtain ⟨K, hK, hst⟩ := exists_stability (h := h) (M := M) ker hh hM CV
  have : CompleteSpace EnergySpace := completeSpace_energySpace
  obtain ⟨w, hw⟩ := exists_volterra_fixedPoint hab.le Φ hK (fun w w' t => by
    have h1 := hst a b V D (ext w) (ext w') (v w) (v w') (g w) (g w') (p w) (p w') hab hVb (hext w).continuousOn
      (hext w').continuousOn (hs w) (hs w') t t.2
    rw [hz w, hz w', sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h1
    have h2 : 0 ≤ iter a t (fun s x => gradNormSq (fun s x i => g w s x i - g w' s x i) s x) :=
      iter_nonneg fun s x => Finset.sum_nonneg fun i _ => sq_nonneg _
    exact (le_add_of_nonneg_right h2).trans h1)
  have hfix : ∀ t ∈ Set.Icc a b, v w t = ext w t := fun t ht => by
    have h1 : Φ w ⟨t, ht⟩ = w ⟨t, ht⟩ := by rw [hw]
    change v w t = w (Set.projIcc a b hab.le t)
    rw [Set.projIcc_of_mem hab.le ht]
    exact h1
  have hfl : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, ∀ i k,
      fluxM ker h M V D (v w) t x i k = fluxM ker h M V D (ext w) t x i k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine Eventually.of_forall fun x i k => ?_
    simp only [fluxM, linFlux, drift, hfix t (Set.Ioo_subset_Icc_self ht)]
  exact ⟨v w, g w, p w, (hs w).congr (fun _ _ => rfl) hfl, hz w, (hp w).congr hfl⟩

/-- Existence for the mollified equations on a bounded interval. -/
theorem exists_solution (hab : a < b) (hh : 0 < h)
    (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm a b)) (z : EnergySpace) :
    ∃ (w : ℝ → EnergySpace) (g : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
      HeatSol a b (flux ker h V D w) w g p ∧ w a = z ∧ PressureEq a b (flux ker h V D w) p ∧ EnergyEq a b V D w g := by
  set M := Real.sqrt (aprioriConst a b CV D ‖z‖) + 1 with hMdef
  have hM : 0 < M := by positivity
  obtain ⟨w, g, p, hs, hz, hp⟩ := exists_solution_fluxM (ker := ker) hab hh hM hVm hVb hD z
  have he := energyEq_fluxM hab hh hM hVm hVb hD hs
  have hb := apriori_bound hab hVm hVb hD hs.cont hs.grad_memLp he (r := ‖z‖) (by rw [hz])
  have hMb : ∀ t ∈ Set.Icc a b, ‖w t‖ ≤ M := fun t ht => by
    have := Real.sqrt_le_sqrt (hb t ht)
    rw [Real.sqrt_sq (norm_nonneg _)] at this
    linarith
  have hfl : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ᵐ x : Space3, ∀ i k,
      flux ker h V D w t x i k = fluxM ker h M V D w t x i k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Eventually.of_forall fun x i k => by rw [fluxM_eq_flux hM (hMb t (Set.Ioo_subset_Icc_self ht))]
  exact ⟨w, g, p, hs.congr (fun _ _ => rfl) hfl, hz, hp.congr hfl, he⟩

/-- A solution that stays in the ball of radius `M` solves the equations with the retraction. -/
lemma HeatSol.to_fluxM {w : ℝ → EnergySpace} {g : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ} (hM : 0 < M)
    (hs : HeatSol a b (Mollified.flux ker h V D w) w g p) (hb : ∀ t ∈ Set.Icc a b, ‖w t‖ ≤ M) :
    HeatSol a b (fluxM ker h M V D w) w g p := by
  refine hs.congr (fun _ _ => rfl) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact Eventually.of_forall fun x i k => by rw [fluxM_eq_flux hM (hb t (Set.Ioo_subset_Icc_self ht))]

/-- Continuous dependence for solutions with initial values in a ball. -/
theorem exists_dependence_flux (ker : MollifierKernel) (hab : a < b) (hh : 0 < h)
    (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm a b)) (r : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (w₁ w₂ : ℝ → EnergySpace) (g₁ g₂ : ℝ → Space3 → Fin 3 → Space3) (p₁ p₂ : ℝ → Space3 → ℝ),
      HeatSol a b (flux ker h V D w₁) w₁ g₁ p₁ → HeatSol a b (flux ker h V D w₂) w₂ g₂ p₂ →
      EnergyEq a b V D w₁ g₁ → EnergyEq a b V D w₂ g₂ → ‖w₁ a‖ ≤ r → ‖w₂ a‖ ≤ r →
      (∀ s ∈ Set.Icc a b, ‖w₁ s - w₂ s‖ ^ 2 ≤ K * ‖w₁ a - w₂ a‖ ^ 2) ∧
        iter a b (fun t x => gradNormSq (fun t x i => g₁ t x i - g₂ t x i) t x) ≤ K * ‖w₁ a - w₂ a‖ ^ 2 := by
  set M := Real.sqrt (aprioriConst a b CV D r) + 1 with hMdef
  have hM : 0 < M := by positivity
  obtain ⟨K, hK, hdep⟩ := exists_dependence (h := h) (M := M) ker hh hM CV a b hab
  refine ⟨K, hK, fun w₁ w₂ g₁ g₂ p₁ p₂ h₁ h₂ e₁ e₂ r₁ r₂ => ?_⟩
  have hMb : ∀ (w : ℝ → EnergySpace) (g : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ),
      HeatSol a b (flux ker h V D w) w g p → EnergyEq a b V D w g → ‖w a‖ ≤ r → ∀ t ∈ Set.Icc a b, ‖w t‖ ≤ M := by
    intro w g p hs he hr t ht
    have := Real.sqrt_le_sqrt (apriori_bound hab hVm hVb hD hs.cont hs.grad_memLp he hr t ht)
    rw [Real.sqrt_sq (norm_nonneg _)] at this
    linarith
  exact hdep V D w₁ w₂ g₁ g₂ p₁ p₂ hVb (h₁.to_fluxM hM (hMb _ _ _ h₁ e₁ r₁)) (h₂.to_fluxM hM (hMb _ _ _ h₂ e₂ r₂))

end NavierStokesPrevalence.Mollified
