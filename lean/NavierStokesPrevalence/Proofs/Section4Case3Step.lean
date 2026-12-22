-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section2Cutoff
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31Full
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalBound
public import NavierStokesPrevalence.Proofs.Section4Rescaling
public import NavierStokesPrevalence.Proofs.Section4RescalingB
public import NavierStokesPrevalence.Proofs.Section4Case3Bounds
public import NavierStokesPrevalence.Proofs.Section4Case3Rescaled

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Case 3 Single-Step Rescaled PDE, Energy, `L^{10/3}`, and Equicontinuity -/

/-- Exact chain-rule identities for the parabolic rescaling `η_orig(q, x) = η(q / r², r⁻¹ • (x - x0))`. -/
lemma rescaled_test_derivs (η : ℝ × Space3 → Space3) (hη : ContDiff ℝ ∞ η)
    {r : ℝ} (hr : 0 < r) (x0 : Space3) :
    let η_orig : ℝ × Space3 → Space3 := fun qx => η (qx.1 / r ^ 2, r⁻¹ • (qx.2 - x0))
    ContDiff ℝ ∞ η_orig ∧
    (∀ s : ℝ, ∀ y : Space3,
      timeDerivVec η_orig (r ^ 2 * s) (x0 + r • y) = (r ^ 2)⁻¹ • timeDerivVec η s y) ∧
    (∀ s : ℝ, ∀ y : Space3, ∀ i k : Fin 3,
      partialDerivScalar k (fun x => η_orig (r ^ 2 * s, x) i) (x0 + r • y) =
        r⁻¹ * partialDerivScalar k (fun y' => η (s, y') i) y) ∧
    (∀ s : ℝ, ∀ y : Space3,
      laplacianVec (fun x => η_orig (r ^ 2 * s, x)) (x0 + r • y) =
        (r ^ 2)⁻¹ • laplacianVec (fun y' => η (s, y')) y) ∧
    (∀ s : ℝ, ∀ y : Space3,
      divVec (fun x => η_orig (r ^ 2 * s, x)) (x0 + r • y) =
        r⁻¹ * divVec (fun y' => η (s, y')) y) := by
  dsimp only
  let η_orig : ℝ × Space3 → Space3 := fun qx => η (qx.1 / r ^ 2, r⁻¹ • (qx.2 - x0))
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsm : ContDiff ℝ ∞ η_orig := by
    have h1 : ContDiff ℝ ∞ (fun qx : ℝ × Space3 => qx.1 / r ^ 2) := contDiff_fst.div_const (r ^ 2)
    have h2 : ContDiff ℝ ∞ (fun qx : ℝ × Space3 => r⁻¹ • (qx.2 - x0)) :=
      (r⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff.comp (contDiff_snd.sub contDiff_const)
    exact hη.comp (h1.prodMk h2)
  have htd : ∀ s : ℝ, ∀ y : Space3,
      timeDerivVec η_orig (r ^ 2 * s) (x0 + r • y) = (r ^ 2)⁻¹ • timeDerivVec η s y := by
    intro s y
    unfold timeDerivVec
    have hpt : (fun t : ℝ => η_orig (t, x0 + r • y)) =
        (fun τ : ℝ => η (τ, y)) ∘ (fun t : ℝ => t / r ^ 2) := by
      ext t; simp [η_orig, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne']
    rw [hpt]
    have hd1 : DifferentiableAt ℝ (fun τ : ℝ => η (τ, y)) s :=
      (hη.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s
    have hd2 : HasDerivAt (fun t : ℝ => t / r ^ 2) (r ^ 2)⁻¹ (r ^ 2 * s) := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (r ^ 2 * s)).div_const (r ^ 2)
    have harg : r ^ 2 * s / r ^ 2 = s := mul_div_cancel_left₀ s hr2.ne'
    have hcomp := ((harg ▸ hd1.hasDerivAt).scomp (r ^ 2 * s) hd2).deriv
    rw [hcomp, harg]
  have hpd : ∀ s : ℝ, ∀ y : Space3, ∀ i k : Fin 3,
      partialDerivScalar k (fun x => η_orig (r ^ 2 * s, x) i) (x0 + r • y) =
        r⁻¹ * partialDerivScalar k (fun y' => η (s, y') i) y := by
    intro s y i k
    unfold partialDerivScalar
    have hfn : (fun x : Space3 => η_orig (r ^ 2 * s, x) i) =
        (fun y' : Space3 => η (s, y') i) ∘ (fun x : Space3 => r⁻¹ • (x - x0)) := by
      ext x; simp [η_orig, mul_div_cancel_left₀ s hr2.ne']
    rw [hfn]
    have hd1 : DifferentiableAt ℝ (fun y' : Space3 => η (s, y') i) y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη.comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp)) y
    have hd2 : HasFDerivAt (fun x : Space3 => r⁻¹ • (x - x0)) (r⁻¹ • ContinuousLinearMap.id ℝ Space3) (x0 + r • y) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (x0 + r • y)).sub_const x0).const_smul r⁻¹
    have harg : r⁻¹ • (x0 + r • y - x0) = y := by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hfd := ((harg ▸ hd1.hasFDerivAt).comp (x0 + r • y) hd2).fderiv
    rw [hfd, harg]; simp [smul_eq_mul]
  have hlap : ∀ s : ℝ, ∀ y : Space3,
      laplacianVec (fun x => η_orig (r ^ 2 * s, x)) (x0 + r • y) =
        (r ^ 2)⁻¹ • laplacianVec (fun y' => η (s, y')) y := by
    intro s y; ext i
    unfold laplacianVec laplacianScalar
    change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun x => η_orig (r ^ 2 * s, x) i)) (x0 + r • y) =
      (r ^ 2)⁻¹ * ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y' => η (s, y') i)) y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfn1 : partialDerivScalar k (fun x => η_orig (r ^ 2 * s, x) i) =
        (fun y' : Space3 => r⁻¹ * partialDerivScalar k (fun z => η (s, z) i) y') ∘ (fun x : Space3 => r⁻¹ • (x - x0)) := by
      ext x
      have hx : x = x0 + r • (r⁻¹ • (x - x0)) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
      conv_lhs => rw [hx]
      exact hpd s (r⁻¹ • (x - x0)) i k
    have hpd_sm : ContDiff ℝ ∞ (fun y' : Space3 => r⁻¹ * partialDerivScalar k (fun z => η (s, z) i) y') := by
      have hsc : ContDiff ℝ ∞ (fun z : Space3 => η (s, z) i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη.comp (contDiff_const.prodMk contDiff_id))
      exact contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hsc.fderiv_right (by simp)))
    unfold partialDerivScalar at hfn1 ⊢
    rw [hfn1]
    have hd1 : DifferentiableAt ℝ (fun y' : Space3 => r⁻¹ * fderiv ℝ (fun z => η (s, z) i) y' (basis3 k)) y :=
      hpd_sm.differentiable (by simp) y
    have hd2 : HasFDerivAt (fun x : Space3 => r⁻¹ • (x - x0)) (r⁻¹ • ContinuousLinearMap.id ℝ Space3) (x0 + r • y) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (x0 + r • y)).sub_const x0).const_smul r⁻¹
    have harg : r⁻¹ • (x0 + r • y - x0) = y := by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hfd := ((harg ▸ hd1.hasFDerivAt).comp (x0 + r • y) hd2).fderiv
    have hfd_cm : fderiv ℝ (fun y' : Space3 => r⁻¹ * fderiv ℝ (fun z => η (s, z) i) y' (basis3 k)) y =
        r⁻¹ • fderiv ℝ (fun y' : Space3 => fderiv ℝ (fun z => η (s, z) i) y' (basis3 k)) y := by
      have hdiff0 : DifferentiableAt ℝ (fun y' : Space3 => fderiv ℝ (fun z => η (s, z) i) y' (basis3 k)) y := by
        have hsc : ContDiff ℝ ∞ (fun z : Space3 => η (s, z) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hη.comp (contDiff_const.prodMk contDiff_id))
        exact ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
          (hsc.fderiv_right (m := ∞) (by simp))).differentiable (by simp) y
      exact (hdiff0.hasFDerivAt.const_mul r⁻¹).fderiv
    rw [hfd, harg, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, hfd_cm, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hdiv : ∀ s : ℝ, ∀ y : Space3,
      divVec (fun x => η_orig (r ^ 2 * s, x)) (x0 + r • y) =
        r⁻¹ * divVec (fun y' => η (s, y')) y := by
    intro s y; unfold divVec
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hpd s y i i
  exact ⟨hsm, htd, hpd, hlap, hdiv⟩

/-- Rescaled weak spatial gradient identity for `gradZ(s, y, k) = r^{2 - 2a} • gradW(r² s, x0 + r y, k)`
and `zH(s) = rescaleCenterH a r hr x0 (w (r² s))`. -/
lemma rescaled_weak_grad_and_memLp2
    {a ε t r : ℝ} (_hε : 0 < ε) (_hεt : ε < t) (ht1 : t ≤ 1) (hr : 0 < r) (x0 : Space3)
    {w : ℝ → EnergySpace} {gradW : ℝ → Space3 → Fin 3 → Space3}
    (hgrad_mem : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (hweak : ∀ᵐ q ∂(volume.restrict (Set.Ioo ε 1)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ x : Space3, inner ℝ (gradW q x i) (η x) =
          -(∫ x : Space3, inner ℝ ((w q).1 x) (partialDerivVec i η x))) :
    let σ : ℝ := ε / r ^ 2
    let S : ℝ := t / r ^ 2
    let zH : ℝ → EnergySpace := fun s => rescaleCenterH a r hr x0 (w (r ^ 2 * s))
    let gradZ : ℝ → Space3 → Fin 3 → Space3 := fun s y k => r ^ (2 - 2 * a) • gradW (r ^ 2 * s) (x0 + r • y) k
    (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
          -(∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y))) := by
  dsimp only
  let σ : ℝ := ε / r ^ 2
  let S : ℝ := t / r ^ 2
  let zH : ℝ → EnergySpace := fun s => rescaleCenterH a r hr x0 (w (r ^ 2 * s))
  let gradZ : ℝ → Space3 → Fin 3 → Space3 := fun s y k => r ^ (2 - 2 * a) • gradW (r ^ 2 * s) (x0 + r • y) k
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hIoo_sub : Set.Ioo ε t ⊆ Set.Ioo ε 1 := Set.Ioo_subset_Ioo_right ht1
  have hqmp_t : QuasiMeasurePreserving (fun s : ℝ => r ^ 2 * s)
      (volume.restrict (Set.Ioo σ S)) (volume.restrict (Set.Ioo ε t)) := by
    have hm_mul : Measurable (fun s : ℝ => r ^ 2 * s) := (continuous_const.mul continuous_id).measurable
    refine ⟨hm_mul, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
    rw [Measure.map_apply hm_mul hE, Measure.restrict_apply (hE.preimage hm_mul)]
    have hpre : (fun s : ℝ => r ^ 2 * s) ⁻¹' E ∩ Set.Ioo σ S = (r ^ 2)⁻¹ • (E ∩ Set.Ioo ε t) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨r ^ 2 * s, ⟨h1, ?_, ?_⟩, inv_mul_cancel_left₀ hr2.ne' s⟩
        · have := mul_lt_mul_of_pos_left h2 hr2; dsimp [σ] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
        · have := mul_lt_mul_of_pos_left h3 hr2; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
      · rintro ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
        refine ⟨by rwa [mul_inv_cancel_left₀ hr2.ne'], ?_, ?_⟩
        · dsimp [σ]; rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left hq2 (inv_pos.mpr hr2)
        · dsimp [S]; rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left hq3 (inv_pos.mpr hr2)
    rw [hpre, Measure.addHaar_smul volume]
    rw [Measure.restrict_apply hE] at hE0
    rw [hE0, mul_zero]
  have hqmp_x : QuasiMeasurePreserving (fun y : Space3 => x0 + r • y) volume volume := by
    have hmp1 := measurePreserving_add_left (volume : Measure Space3) x0
    have hqmp2 : QuasiMeasurePreserving (fun y : Space3 => r • y) volume volume :=
      ⟨(continuous_const_smul r).measurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 => by
        rw [Measure.map_apply (continuous_const_smul r).measurable hE]
        have hpre : (fun y : Space3 => r • y) ⁻¹' E = r⁻¹ • E := by
          ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
          constructor
          · intro hy; exact ⟨r • y, hy, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
          · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        rw [hpre, Measure.addHaar_smul volume, hE0, mul_zero]⟩
    exact hmp1.quasiMeasurePreserving.comp hqmp2
  have hqmp_prod : QuasiMeasurePreserving (fun tx : ℝ × Space3 => (r ^ 2 * tx.1, x0 + r • tx.2))
      ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) :=
    (hqmp_t.mono_right (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hIoo_sub le_rfl))).prodMap hqmp_x
  constructor
  · intro i
    have hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => gradW (r ^ 2 * tx.1) (x0 + r • tx.2) i)
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) :=
      (hgrad_mem i).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_prod
    have hsq_orig : Integrable (fun tx : ℝ × Space3 => ‖gradW tx.1 tx.2 i‖ ^ 2)
        ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) :=
      ((memLp_two_iff_integrable_sq_norm (hgrad_mem i).aestronglyMeasurable).mp (hgrad_mem i)).mono_measure
        (Measure.prod_mono (Measure.restrict_mono hIoo_sub le_rfl) le_rfl)
    have hsq_sc : Integrable (fun tx : ℝ × Space3 => ‖gradW (r ^ 2 * tx.1) (x0 + r • tx.2) i‖ ^ 2)
        ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) := by
      refine (integrable_prod_iff (hm.norm.pow 2)).mpr ⟨?_, ?_⟩
      · have h1 := (integrable_prod_iff hsq_orig.aestronglyMeasurable).mp hsq_orig |>.1
        filter_upwards [hqmp_t.ae h1] with s hs
        exact (hs.comp_add_left x0).comp_smul hr.ne'
      · have h2 : Integrable (fun q : ℝ => ∫ x : Space3, ‖gradW q x i‖ ^ 2) (volume.restrict (Set.Ioo ε t)) :=
          hsq_orig.integral_prod_left
        have hcomp : Integrable (fun s : ℝ => r ^ (-(3 : ℝ)) * ∫ x : Space3, ‖gradW (r ^ 2 * s) x i‖ ^ 2)
            (volume.restrict (Set.Ioo σ S)) := by
          have h3 : Integrable (fun q : ℝ => Set.indicator (Set.Ioo ε t) (fun q' => ∫ x : Space3, ‖gradW q' x i‖ ^ 2) q) volume :=
            (integrable_indicator_iff measurableSet_Ioo).mpr h2
          have h4 := (h3.comp_mul_left' hr2.ne').const_mul (r ^ (-(3 : ℝ)))
          have hind : (fun s : ℝ => r ^ (-(3 : ℝ)) * Set.indicator (Set.Ioo ε t) (fun q' => ∫ x : Space3, ‖gradW q' x i‖ ^ 2) (r ^ 2 * s)) =
              Set.indicator (Set.Ioo σ S) (fun s => r ^ (-(3 : ℝ)) * ∫ x : Space3, ‖gradW (r ^ 2 * s) x i‖ ^ 2) := by
            ext s
            have hiff : r ^ 2 * s ∈ Set.Ioo ε t ↔ s ∈ Set.Ioo σ S := by
              simp only [Set.mem_Ioo, σ, S, lt_div_iff₀' hr2, div_lt_iff₀' hr2]
            by_cases hs : s ∈ Set.Ioo σ S <;> simp [Set.indicator, hs, hiff]
          rw [hind] at h4
          exact (integrable_indicator_iff measurableSet_Ioo).mp h4
        refine hcomp.congr (Filter.Eventually.of_forall fun s => ?_)
        dsimp only [Pi.pow_apply]
        have hpt : (fun y : Space3 => ‖‖gradW (r ^ 2 * s) (x0 + r • y) i‖ ^ 2‖) =
            fun y => ‖gradW (r ^ 2 * s) (x0 + r • y) i‖ ^ 2 :=
          funext fun y => Real.norm_of_nonneg (sq_nonneg _)
        rw [hpt, space3_smul_integral r hr (fun z => ‖gradW (r ^ 2 * s) (x0 + z) i‖ ^ 2), smul_eq_mul,
          integral_add_left_eq_self (fun x => ‖gradW (r ^ 2 * s) x i‖ ^ 2) x0]
    exact ((memLp_two_iff_integrable_sq_norm hm).mpr hsq_sc).const_smul (r ^ (2 - 2 * a))
  · filter_upwards [hqmp_t.ae (ae_restrict_of_ae_restrict_of_subset hIoo_sub hweak)] with s hs i η hη
    let ψ : Space3 → Space3 := fun x => η (r⁻¹ • (x - x0))
    have hψ : IsSmoothCompactVec ψ := by
      refine ⟨hη.1.comp ((r⁻¹ • ContinuousLinearMap.id ℝ Space3).contDiff.comp (contDiff_id.sub contDiff_const)), ?_⟩
      let hm : Homeomorph Space3 Space3 :=
        (Homeomorph.subRight x0).trans (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit)
      exact hη.2.comp_homeomorph hm
    have hpd_eq : ∀ x : Space3, partialDerivVec i ψ x = r⁻¹ • partialDerivVec i η (r⁻¹ • (x - x0)) := by
      intro x; unfold partialDerivVec
      have hd1 : DifferentiableAt ℝ η (r⁻¹ • (x - x0)) := hη.1.differentiable (by simp) _
      have hd2 : HasFDerivAt (fun z : Space3 => r⁻¹ • (z - x0)) (r⁻¹ • ContinuousLinearMap.id ℝ Space3) x :=
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x0).const_smul r⁻¹
      have hfd := (hd1.hasFDerivAt.comp x hd2).fderiv
      change fderiv ℝ (η ∘ fun z : Space3 => r⁻¹ • (z - x0)) x (basis3 i) = _
      rw [hfd]; simp
    have hlhs : ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
        r ^ (2 - 2 * a) * (r ^ (-(3 : ℝ)) * ∫ x : Space3, inner ℝ (gradW (r ^ 2 * s) x i) (ψ x)) := by
      have h1 : (fun y : Space3 => inner ℝ (gradZ s y i) (η y)) =
          fun y => r ^ (2 - 2 * a) * inner ℝ (gradW (r ^ 2 * s) (x0 + r • y) i) (ψ (x0 + r • y)) := by
        ext y; dsimp [gradZ, ψ]; rw [real_inner_smul_left, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [h1, integral_const_mul, space3_smul_integral r hr (fun z => inner ℝ (gradW (r ^ 2 * s) (x0 + z) i) (ψ (x0 + z))),
        smul_eq_mul, integral_add_left_eq_self (fun x => inner ℝ (gradW (r ^ 2 * s) x i) (ψ x)) x0]
    have hrhs : ∫ y : Space3, inner ℝ ((zH s).1 y) (partialDerivVec i η y) =
        r ^ (1 - 2 * a) * (r ^ (-(3 : ℝ)) * (r * ∫ x : Space3, inner ℝ ((w (r ^ 2 * s)).1 x) (partialDerivVec i ψ x))) := by
      have hae := rescaleCenterH_ae a r hr x0 (w (r ^ 2 * s))
      have h1 : (fun y : Space3 => inner ℝ ((zH s).1 y) (partialDerivVec i η y)) =ᵐ[volume]
          fun y => r ^ (1 - 2 * a) * inner ℝ ((w (r ^ 2 * s)).1 (x0 + r • y)) (partialDerivVec i η y) :=
        hae.mono fun y hy => by dsimp only [zH] at hy ⊢; rw [hy, real_inner_smul_left]
      rw [integral_congr_ae h1, integral_const_mul]
      have h2 : (fun y : Space3 => inner ℝ ((w (r ^ 2 * s)).1 (x0 + r • y)) (partialDerivVec i η y)) =
          fun y => r * inner ℝ ((w (r ^ 2 * s)).1 (x0 + r • y)) (partialDerivVec i ψ (x0 + r • y)) := by
        ext y
        rw [hpd_eq (x0 + r • y), add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
          real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      rw [h2, integral_const_mul,
        space3_smul_integral r hr (fun z => inner ℝ ((w (r ^ 2 * s)).1 (x0 + z)) (partialDerivVec i ψ (x0 + z))),
        smul_eq_mul, integral_add_left_eq_self (fun x => inner ℝ ((w (r ^ 2 * s)).1 x) (partialDerivVec i ψ x)) x0]
      ring
    rw [hlhs, hrhs, hs i ψ hψ]
    have hpow : r ^ (1 - 2 * a) * r = r ^ (2 - 2 * a) := by
      conv_lhs => arg 2; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr]; congr 1; ring
    calc r ^ (2 - 2 * a) * (r ^ (-(3 : ℝ)) * -(∫ x : Space3, inner ℝ ((w (r ^ 2 * s)).1 x) (partialDerivVec i ψ x)))
        = -(r ^ (2 - 2 * a) * (r ^ (-(3 : ℝ)) * ∫ x : Space3, inner ℝ ((w (r ^ 2 * s)).1 x) (partialDerivVec i ψ x))) := by ring
      _ = -(r ^ (1 - 2 * a) * r * (r ^ (-(3 : ℝ)) * ∫ x : Space3, inner ℝ ((w (r ^ 2 * s)).1 x) (partialDerivVec i ψ x))) := by rw [hpow]
      _ = _ := by ring

/-- Continuity of `multiDefectTensor` on `(ε, t) × ℝ³` for `0 < ε`. -/
lemma multiDefectTensor_continuousOn
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) {ε t : ℝ} (hε : 0 < ε) (i k : Fin 3) :
    ContinuousOn (fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 i k)
      (Set.Ioo ε t ×ˢ (Set.univ : Set Space3)) := by
  have hsr : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt tx.1)⁻¹) (Set.Ioo ε t ×ˢ Set.univ) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun tx htx => (Real.sqrt_pos.mpr (lt_trans hε htx.1.1)).ne'
  have hu : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 => uStar c tx.1 (tx.2 - cfg.centers j)) (Set.Ioo ε t ×ˢ Set.univ) := fun j =>
    hsr.smul (c.U_smooth.continuous.comp_continuousOn (hsr.smul (continuous_snd.sub continuous_const).continuousOn))
  have hX : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 => XMode c (b j).1 tx.1 (tx.2 - cfg.centers j)) (Set.Ioo ε t ×ˢ Set.univ) := fun j =>
    (continuousOn_const.mul (continuous_fst.continuousOn.rpow_const fun tx htx => Or.inl (lt_trans hε htx.1.1).ne')).smul
      (c.Phi_smooth.continuous.comp_continuousOn (hsr.smul (continuous_snd.sub continuous_const).continuousOn))
  have hW : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii j)) (tx.2 - cfg.centers j)) (Set.Ioo ε t ×ˢ Set.univ) := fun j =>
    ((cutoffTail_contDiff' c θ (cfg.radii_pos j)).continuous.comp (continuous_snd.sub continuous_const)).continuousOn
  have hdW : ∀ j : Fin m, ContinuousOn (fun tx : ℝ × Space3 =>
      partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii j)) y i) (tx.2 - cfg.centers j)) (Set.Ioo ε t ×ˢ Set.univ) := fun j => by
    have hsm : ContDiff ℝ ∞ (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii j)) y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (cutoffTail_contDiff' c θ (cfg.radii_pos j))
    have hcont : Continuous (partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate (cfg.radii j)) y i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp (hsm.continuous_fderiv (by simp))
    exact (hcont.comp (continuous_snd.sub continuous_const)).continuousOn
  have hc : ∀ (f : ℝ × Space3 → Space3) (idx : Fin 3), ContinuousOn f (Set.Ioo ε t ×ˢ Set.univ) →
      ContinuousOn (fun tx => f tx idx) (Set.Ioo ε t ×ˢ Set.univ) :=
    fun f idx hf => (EuclideanSpace.proj (𝕜 := ℝ) idx).continuous.comp_continuousOn hf
  unfold multiDefectTensor
  refine (continuousOn_finsetSum _ fun j _ => ?_).add
    (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ => ?_)
  · unfold defectTensor outerProd
    exact ((((hdW j).add ((hc _ i (hX j)).mul (hc _ k (hX j)))).sub
      ((hc _ i ((hu j).add (hX j))).mul (hc _ k (hW j)))).sub
      ((hc _ i (hW j)).mul (hc _ k ((hu j).add (hX j))))).add
      ((hc _ i (hW j)).mul (hc _ k (hW j)))
  · by_cases hjl : j = l
    · simp only [hjl, ↓reduceIte]; exact continuousOn_const
    · simp only [hjl, ↓reduceIte]; unfold outerProd
      exact (hc _ i (((hu j).add (hX j)).sub (hW j))).mul (hc _ k (((hu l).add (hX l)).sub (hW l)))

lemma rescaled_multiApproxProfile_continuousOn
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (x0 : Space3) {r σ S : ℝ} (hr : 0 < r) (hσ_pos : 0 < σ) :
    ContinuousOn (fun tx : ℝ × Space3 => r • multiApproxProfile c θ cfg b (r ^ 2 * tx.1) (x0 + r • tx.2))
      (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) := by
  unfold multiApproxProfile
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  refine ContinuousOn.const_smul (continuousOn_finsetSum Finset.univ fun l _ => ?_) r
  have hq_pos : ∀ tx ∈ Set.Ioo σ S ×ˢ (Set.univ : Set Space3), 0 < r ^ 2 * tx.1 := fun tx htx =>
    mul_pos hr2 (lt_trans hσ_pos htx.1.1)
  have hsqrt_c : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt (r ^ 2 * tx.1))⁻¹) (Set.Ioo σ S ×ˢ Set.univ) :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).continuousOn.inv₀ fun tx htx =>
      (Real.sqrt_pos.mpr (hq_pos tx htx)).ne'
  have harg_c : ContinuousOn (fun tx : ℝ × Space3 => (Real.sqrt (r ^ 2 * tx.1))⁻¹ • (x0 + r • tx.2 - cfg.centers l))
      (Set.Ioo σ S ×ˢ Set.univ) :=
    hsqrt_c.smul ((continuous_const.add (continuous_const_smul r |>.comp continuous_snd)).sub continuous_const).continuousOn
  have hU_c := hsqrt_c.smul (c.U_smooth.continuous.comp_continuousOn harg_c)
  have hrpow_c : ContinuousOn (fun tx : ℝ × Space3 => (b l).1 * (r ^ 2 * tx.1) ^ (c.lam - (1 : ℝ) / 2))
      (Set.Ioo σ S ×ˢ Set.univ) :=
    continuousOn_const.mul ((continuous_const.mul continuous_fst).continuousOn.rpow_const fun tx htx => Or.inl (hq_pos tx htx).ne')
  have hPhi_c := hrpow_c.smul (c.Phi_smooth.continuous.comp_continuousOn harg_c)
  have hW_c : ContinuousOn (fun tx : ℝ × Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii l)) (x0 + r • tx.2 - cfg.centers l))
      (Set.Ioo σ S ×ˢ Set.univ) :=
    ((cutoffTail_contDiff' c θ (cfg.radii_pos l)).continuous.comp
      ((continuous_const.add (continuous_const_smul r |>.comp continuous_snd)).sub continuous_const)).continuousOn
  exact (hU_c.add hPhi_c).sub hW_c

lemma rescaled_multiApproxProfile_continuous_slice
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) {m : ℕ} (cfg : SeparatedCenters m)
    (b : Fin m → Set.Icc (-1 : ℝ) 1) (x0 : Space3) {r s : ℝ} :
    Continuous (fun y : Space3 => r • multiApproxProfile c θ cfg b (r ^ 2 * s) (x0 + r • y)) := by
  unfold multiApproxProfile
  refine Continuous.const_smul (continuous_finsetSum (Finset.univ : Finset (Fin m)) fun l _ => ?_) r
  have harg : Continuous (fun y : Space3 => (Real.sqrt (r ^ 2 * s))⁻¹ • (x0 + r • y - cfg.centers l)) := by
    fun_prop
  have hU : Continuous (fun y : Space3 => (Real.sqrt (r ^ 2 * s))⁻¹ • c.U ((Real.sqrt (r ^ 2 * s))⁻¹ • (x0 + r • y - cfg.centers l))) :=
    (continuous_const_smul ((Real.sqrt (r ^ 2 * s))⁻¹)).comp (c.U_smooth.continuous.comp harg)
  have hPhi : Continuous (fun y : Space3 => ((b l).1 * (r ^ 2 * s) ^ (c.lam - (1 : ℝ) / 2)) • c.Phi ((Real.sqrt (r ^ 2 * s))⁻¹ • (x0 + r • y - cfg.centers l))) :=
    (continuous_const_smul ((b l).1 * (r ^ 2 * s) ^ (c.lam - (1 : ℝ) / 2))).comp (c.Phi_smooth.continuous.comp harg)
  have hW : Continuous (fun y : Space3 => cutoffTail c.U0 (θ.dilate (cfg.radii l)) (x0 + r • y - cfg.centers l)) :=
    (cutoffTail_contDiff' c θ (cfg.radii_pos l)).continuous.comp (by fun_prop)
  exact (hU.add hPhi).sub hW

set_option maxHeartbeats 1200000 in
/-- Complete single-step rescaled PDE + centered bounds + global `G_sc` interval `L²` bound +
local energy identity for one regularized solution at scale `r ∈ (0, 1]` with `σ < S ≤ 1`. -/
lemma rescaled_single_step_pde_and_bounds
    (c : CIJPProfileData) (ns : MollifiedNSFacts)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (i0 : Fin m) :
    ∃ C_G C_D : ℝ, 0 < C_G ∧ 0 < C_D ∧
      ∀ (b : Fin m → Set.Icc (-1 : ℝ) 1) (M ε h t r : ℝ)
        (w0 : EnergySpace) (w : ℝ → EnergySpace)
        (gradW : ℝ → Space3 → Fin 3 → Space3) (p_raw : ℝ → Space3 → ℝ),
        0 < M → ∀ (hε : 0 < ε) (hεt : ε < t), t ≤ 1 → 0 < h → h ≤ Real.sqrt ε →
        ∀ (hr_ge : Real.sqrt t ≤ r), r ≤ 1 →
        IsRegularizedSolution ker (multiApproxProfile c θ cfg b)
          (multiDefectTensor c θ cfg b) w0 ε h w gradW p_raw →
        (∀ k : Fin m, ∀ q ∈ Set.Icc ε t,
          supCenteredEnergy w gradW (cfg.centers k) a ε q ≤ M ^ 2) →
        let σ : ℝ := ε / r ^ 2
        let S : ℝ := t / r ^ 2
        let zH : ℝ → EnergySpace := fun s => rescaleCenterH a r (lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans hε hεt)) hr_ge) (cfg.centers i0) (w (r ^ 2 * s))
        let gradZ : ℝ → Space3 → Fin 3 → Space3 := fun s y k => r ^ (2 - 2 * a) • gradW (r ^ 2 * s) (cfg.centers i0 + r • y) k
        let V_sc : ℝ → Space3 → Space3 := fun s y => r • multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)
        let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => r ^ (2 - 2 * a) * multiDefectTensor c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y) i k
        let p_sc : ℝ → Space3 → ℝ := fun s y => r ^ (2 - 2 * a) * p_raw (r ^ 2 * s) (cfg.centers i0 + r • y)
        ∃ z_rep : ℝ → Space3 → Space3,
          let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
            outerProd (z_rep s y) (V_sc s y) i k + outerProd (V_sc s y) (z_rep s y) i k + D_sc s y i k
          let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
            r ^ (2 * a) * outerProd (z_rep s y) (mollify ker (h / r) (z_rep s) y) i k
          -- (1) Regularity & representation
          ContinuousOn zH (Set.Icc σ S) ∧
          MemLp (fun tx : ℝ × Space3 => z_rep tx.1 tx.2) 2
            ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) ∧
          (∀ s ∈ Set.Icc σ S, z_rep s =ᵐ[volume] (zH s).1) ∧
          (∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradZ tx.1 tx.2 i) 2
            ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
          (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
            ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
              ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
                -(∫ y : Space3, inner ℝ (z_rep s y) (partialDerivVec i η y))) ∧
          -- (2) Centered energy identity & ball bounds
          (centeredEnergy w gradW (cfg.centers i0) a ε r t =
            sSup { val : ℝ | ∃ s ∈ Set.Icc σ S, val = ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep s y‖ ^ 2 } +
            ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) 1, gradNormSq gradZ s y) ∧
          (∀ s ∈ Set.Icc σ S, ∀ ρ : ℝ, Real.sqrt s ≤ ρ → 0 < ρ →
            ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) ∧
          (∀ ρ : ℝ, 1 ≤ ρ →
            ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq gradZ s y ≤
              M ^ 2 * ρ ^ (2 * ((1 : ℝ) / 2 + 2 * a))) ∧
          -- (3) Global `G_sc` and `D_sc` `L²` interval bounds
          (∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_sc tx.1 tx.2 i k) 2
            ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3))) ∧
          (∀ s1 s2 : ℝ, σ ≤ s1 → s1 ≤ s2 → s2 ≤ S →
            ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (G_sc s y) ≤
              C_G * (M ^ 2 * (s2 ^ ((1 : ℝ) / 2 + 2 * a) - s1 ^ ((1 : ℝ) / 2 + 2 * a)) +
                r ^ (2 - 2 * ((1 : ℝ) / 2 + 2 * a)) * (s2 - s1))) ∧
          (∀ s1 s2 : ℝ, σ ≤ s1 → s1 ≤ s2 → s2 ≤ S →
            ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (D_sc s y) ≤
              C_D * r ^ (2 - 2 * ((1 : ℝ) / 2 + 2 * a)) * (s2 - s1)) ∧
          -- (4) Pressure `MemLp 2`, distributional equation, Riesz decomposition, and local energy identity
          MemLp (fun tx : ℝ × Space3 => p_sc tx.1 tx.2) 2
            ((volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)) ∧
          (∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
            tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
            ∫ s in Set.Ioo σ S, ∫ y : Space3,
              (-inner ℝ (z_rep s y) (timeDerivVec η s y + laplacianVec (fun z => η (s, z)) y)
                - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η (s, z) i) y
                - p_sc s y * divVec (fun z => η (s, z)) y) = 0) ∧
          (∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
            p_sc s =ᵐ[volume] fun y => ns.rieszPressure (B_sc s) y + ns.rieszPressure (G_sc s) y) ∧
          (∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            ∀ s ∈ Set.Icc σ S,
              ((1 / 2 : ℝ) * ∫ y : Space3, φ (s, y) * ‖z_rep s y‖ ^ 2) +
                (∫ q in Set.Ioo σ s, ∫ y : Space3, φ (q, y) * gradNormSq gradZ q y) =
              ((1 / 2 : ℝ) * ∫ y : Space3, φ (σ, y) * ‖z_rep σ y‖ ^ 2) +
                (∫ q in Set.Ioo σ s, ∫ y : Space3,
                  ((1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
                      (timeDerivScalar φ q y + laplacianScalar (fun z => φ (q, z)) y
                        + inner ℝ (r ^ (2 * a) • mollify ker (h / r) (z_rep q) y) (gradScalar (fun z => φ (q, z)) y))
                    + ∑ i : Fin 3, ∑ k : Fin 3,
                        G_sc q y i k * (φ (q, y) * (gradZ q y k) i +
                          (z_rep q y i) * partialDerivScalar k (fun z => φ (q, z)) y)
                    + p_sc q y * inner ℝ (z_rep q y) (gradScalar (fun z => φ (q, z)) y)))) := by
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  have hd_pos : 0 < d := by dsimp [d]; linarith [c.lam_bounds.1, ha1]
  rcases dyadic_multiApproxProfile_w_bound c θ cfg ha1 ha2 with ⟨C_drift, hC_drift, hCd⟩
  rcases multiDefectTensor_L2_bound c θ cfg with ⟨C_D, hC_D, hCD⟩
  let C_G : ℝ := max (6 * C_drift / d) (3 * C_D) + 1
  refine ⟨C_G, C_D, by positivity, hC_D, ?_⟩
  intro b M ε h t r w0 w gradW p_raw hM hε hεt ht1 hh hhε hr_ge hr_le1 hreg hboot
  dsimp only
  have hr : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_trans hε hεt)) hr_ge
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let σ : ℝ := ε / r ^ 2
  let S : ℝ := t / r ^ 2
  have hσ_pos : 0 < σ := div_pos hε hr2
  have hσS : σ < S := div_lt_div_of_pos_right hεt hr2
  have hS_le1 : S ≤ 1 := by
    rw [div_le_one hr2]
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg t) hr_ge 2
    rwa [Real.sq_sqrt (lt_trans hε hεt).le] at h1
  let zH : ℝ → EnergySpace := fun s => rescaleCenterH a r hr (cfg.centers i0) (w (r ^ 2 * s))
  let gradZ : ℝ → Space3 → Fin 3 → Space3 := fun s y k => r ^ (2 - 2 * a) • gradW (r ^ 2 * s) (cfg.centers i0 + r • y) k
  let V_sc : ℝ → Space3 → Space3 := fun s y => r • multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)
  let D_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k => r ^ (2 - 2 * a) * multiDefectTensor c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y) i k
  let p_sc : ℝ → Space3 → ℝ := fun s y => r ^ (2 - 2 * a) * p_raw (r ^ 2 * s) (cfg.centers i0 + r • y)
  -- `zH` is continuous on `[σ, S]` since `rescaleCenterH` is a scalar isometry!
  have hzH_cont : ContinuousOn zH (Set.Icc σ S) := by
    rw [Metric.continuousOn_iff]
    intro s hs δ hδ
    have hq_mem : r ^ 2 * s ∈ Set.Icc ε 1 := by
      refine ⟨?_, le_trans ?_ ht1⟩
      · have := mul_le_mul_of_nonneg_left hs.1 hr2.le; dsimp [σ] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
      · have := mul_le_mul_of_nonneg_left hs.2 hr2.le; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
    have hsc_pos : 0 < r ^ (-d) := Real.rpow_pos_of_pos hr (-d)
    rcases Metric.continuousOn_iff.mp hreg.continuous_H (r ^ 2 * s) hq_mem (δ / r ^ (-d)) (div_pos hδ hsc_pos)
      with ⟨ρ, hρ, hρ_bd⟩
    refine ⟨ρ / r ^ 2, div_pos hρ hr2, fun s' hs' hd => ?_⟩
    have hq'_mem : r ^ 2 * s' ∈ Set.Icc ε 1 := by
      refine ⟨?_, le_trans ?_ ht1⟩
      · have := mul_le_mul_of_nonneg_left hs'.1 hr2.le; dsimp [σ] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
      · have := mul_le_mul_of_nonneg_left hs'.2 hr2.le; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
    have hdist_q : dist (r ^ 2 * s') (r ^ 2 * s) < ρ := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr2]
      rw [Real.dist_eq, lt_div_iff₀ hr2] at hd; linarith
    have hw_lt : ‖w (r ^ 2 * s') - w (r ^ 2 * s)‖ < δ / r ^ (-d) := by
      simpa [dist_eq_norm] using hρ_bd (r ^ 2 * s') hq'_mem hdist_q
    have hlin : zH s' - zH s = rescaleCenterH a r hr (cfg.centers i0) (w (r ^ 2 * s') - w (r ^ 2 * s)) := by
      apply Subtype.ext; apply Lp.ext
      have hm_aff : Measurable (fun y : Space3 => cfg.centers i0 + r • y) :=
        (continuous_const.add (continuous_const_smul r)).measurable
      have hqmp_aff : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i0 + r • y) volume volume :=
        ⟨hm_aff, Measure.AbsolutelyContinuous.mk fun E hE hE0 => by
          rw [Measure.map_apply hm_aff hE]
          have h1 := (measurePreserving_add_left (volume : Measure Space3) (cfg.centers i0)).measure_preimage hE.nullMeasurableSet
          have hpre : (fun y : Space3 => cfg.centers i0 + r • y) ⁻¹' E = r⁻¹ • ((fun z : Space3 => cfg.centers i0 + z) ⁻¹' E) := by
            ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
            constructor
            · intro hy; exact ⟨r • y, hy, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
            · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          rw [hpre, Measure.addHaar_smul volume, h1, hE0, mul_zero]⟩
      filter_upwards [Lp.coeFn_sub (zH s').1 (zH s).1,
        rescaleCenterH_ae a r hr (cfg.centers i0) (w (r ^ 2 * s')),
        rescaleCenterH_ae a r hr (cfg.centers i0) (w (r ^ 2 * s)),
        rescaleCenterH_ae a r hr (cfg.centers i0) (w (r ^ 2 * s') - w (r ^ 2 * s)),
        hqmp_aff.ae (Lp.coeFn_sub (w (r ^ 2 * s')).1 (w (r ^ 2 * s)).1)]
        with y hy_sub hy1 hy2 hy3 hy4
      dsimp only [zH] at hy_sub hy1 hy2 hy3 hy4 ⊢
      change ((zH s').1 - (zH s).1 : L2Field) y = _
      rw [hy_sub, Pi.sub_apply, hy1, hy2, hy3, ← smul_sub]
      congr 1; exact hy4.symm
    rw [dist_eq_norm, hlin]
    have hnorm_eq : ‖rescaleCenterH a r hr (cfg.centers i0) (w (r ^ 2 * s') - w (r ^ 2 * s))‖ =
        r ^ (-d) * ‖w (r ^ 2 * s') - w (r ^ 2 * s)‖ := by
      have hsq := rescaleCenterH_norm_sq a r hr (cfg.centers i0) (w (r ^ 2 * s') - w (r ^ 2 * s))
      have hpow : (r ^ (-d)) ^ 2 = r ^ (-(2 * d)) := by
        rw [← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le]; congr 1; norm_num; ring
      have hsq2 : ‖rescaleCenterH a r hr (cfg.centers i0) (w (r ^ 2 * s') - w (r ^ 2 * s))‖ ^ 2 =
          (r ^ (-d) * ‖w (r ^ 2 * s') - w (r ^ 2 * s)‖) ^ 2 := by
        rw [hsq, mul_pow, hpow]
      nlinarith [norm_nonneg (rescaleCenterH a r hr (cfg.centers i0) (w (r ^ 2 * s') - w (r ^ 2 * s))),
        mul_nonneg hsc_pos.le (norm_nonneg (w (r ^ 2 * s') - w (r ^ 2 * s)))]
    rw [hnorm_eq]
    calc r ^ (-d) * ‖w (r ^ 2 * s') - w (r ^ 2 * s)‖
        < r ^ (-d) * (δ / r ^ (-d)) := mul_lt_mul_of_pos_left hw_lt hsc_pos
      _ = δ := mul_div_cancel₀ δ hsc_pos.ne'
  -- Jointly measurable `MemLp 2` representative `z_rep` of `zH` on `[σ, S]`.
  rcases exists_joint_measurable_rep_of_continuousOn hσS (continuous_subtype_val.comp_continuousOn hzH_cont)
    with ⟨z_rep, hz_rep_mem, hz_rep_ae0⟩
  have hz_rep_ae : ∀ s ∈ Set.Icc σ S, z_rep s =ᵐ[volume] (zH s).1 := hz_rep_ae0
  refine ⟨z_rep, ?_⟩
  let G_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
    outerProd (z_rep s y) (V_sc s y) i k + outerProd (V_sc s y) (z_rep s y) i k + D_sc s y i k
  let B_sc : ℝ → Space3 → Fin 3 → Fin 3 → ℝ := fun s y i k =>
    r ^ (2 * a) * outerProd (z_rep s y) (mollify ker (h / r) (z_rep s) y) i k
  have ⟨hgradZ_mem, hgradZ_weak_zH⟩ := rescaled_weak_grad_and_memLp2 (a := a) hε hεt ht1 hr (cfg.centers i0)
    hreg.grad_memLp2 hreg.weak_grad
  have hgradZ_weak : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      ∀ i : Fin 3, ∀ η : Space3 → Space3, IsSmoothCompactVec η →
        ∫ y : Space3, inner ℝ (gradZ s y i) (η y) =
          -(∫ y : Space3, inner ℝ (z_rep s y) (partialDerivVec i η y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgradZ_weak_zH] with s hs hws i η hη
    rw [hws i η hη]
    congr 1
    exact integral_congr_ae ((hz_rep_ae s (Set.Ioo_subset_Icc_self hs)).symm.mono fun y hy => by dsimp only [zH] at hy ⊢; rw [hy])
  -- Helper: ball scaling for `z_rep s` and `gradZ`.
  have hz_ball_eq : ∀ s ∈ Set.Icc σ S, ∀ ρ : ℝ, 0 < ρ →
      ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep s y‖ ^ 2 =
        r ^ (-(2 * d)) * ∫ x in Metric.ball (cfg.centers i0) (r * ρ), ‖(w (r ^ 2 * s)).1 x‖ ^ 2 := by
    intro s hs ρ _
    have hae := (hz_rep_ae s hs).trans (rescaleCenterH_ae a r hr (cfg.centers i0) (w (r ^ 2 * s)))
    have h1 : ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep s y‖ ^ 2 =
        ∫ y in Metric.ball (0 : Space3) ρ, (r ^ (1 - 2 * a)) ^ 2 * ‖(w (r ^ 2 * s)).1 (cfg.centers i0 + r • y)‖ ^ 2 := by
      refine integral_congr_ae (ae_restrict_of_ae (hae.mono fun y hy => ?_))
      dsimp only at hy ⊢
      rw [hy, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_pow]
    rw [h1, integral_const_mul, integral_ball_rescale_eq (R := ρ) hr (cfg.centers i0) (fun x => ‖(w (r ^ 2 * s)).1 x‖ ^ 2),
      smul_eq_mul, ← mul_assoc]
    have hpow : (r ^ (1 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ)) = r ^ (-(2 * d)) := by
      rw [← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1; dsimp [d]; norm_num; ring
    rw [hpow]
  have hgrad_ball_eq : ∀ ρ : ℝ, 0 < ρ →
      ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq gradZ s y =
        r ^ (-(2 * d)) * ∫ q in Set.Ioo ε t, ∫ x in Metric.ball (cfg.centers i0) (r * ρ), gradNormSq gradW q x := by
    intro ρ _
    have hpt : ∀ s : ℝ, ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq gradZ s y =
        (r ^ (2 - 2 * a)) ^ 2 * (r ^ (-(3 : ℝ)) * ∫ x in Metric.ball (cfg.centers i0) (r * ρ), gradNormSq gradW (r ^ 2 * s) x) := by
      intro s
      have h1 : (fun y : Space3 => gradNormSq gradZ s y) =
          fun y => (r ^ (2 - 2 * a)) ^ 2 * gradNormSq gradW (r ^ 2 * s) (cfg.centers i0 + r • y) := by
        ext y; unfold gradNormSq gradZ
        simp_rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_pow, ← Finset.mul_sum]
      rw [h1, integral_const_mul, integral_ball_rescale_eq (R := ρ) hr (cfg.centers i0) (fun x => gradNormSq gradW (r ^ 2 * s) x), smul_eq_mul]
    simp_rw [hpt, integral_const_mul]
    rw [integral_Ioo_rescale_eq (σ := σ) (S := S) hr (fun q => ∫ x in Metric.ball (cfg.centers i0) (r * ρ), gradNormSq gradW q x), smul_eq_mul]
    rw [show r ^ 2 * σ = ε by dsimp [σ]; exact mul_div_cancel₀ _ hr2.ne',
      show r ^ 2 * S = t by dsimp [S]; exact mul_div_cancel₀ _ hr2.ne']
    have hpow : (r ^ (2 - 2 * a)) ^ 2 * (r ^ (-(3 : ℝ)) * (r ^ 2)⁻¹) = r ^ (-(2 * d)) := by
      rw [← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 2,
        ← Real.rpow_neg hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1; dsimp [d]; norm_num; ring
    calc (r ^ (2 - 2 * a)) ^ 2 * (r ^ (-(3 : ℝ)) * ((r ^ 2)⁻¹ * ∫ q in Set.Ioo ε t, ∫ x in Metric.ball (cfg.centers i0) (r * ρ), gradNormSq gradW q x))
        = ((r ^ (2 - 2 * a)) ^ 2 * (r ^ (-(3 : ℝ)) * (r ^ 2)⁻¹)) * ∫ q in Set.Ioo ε t, ∫ x in Metric.ball (cfg.centers i0) (r * ρ), gradNormSq gradW q x := by ring
      _ = r ^ (-(2 * d)) * ∫ q in Set.Ioo ε t, ∫ x in Metric.ball (cfg.centers i0) (r * ρ), gradNormSq gradW q x := by rw [hpow]
  -- (2a) Centered energy identity at `ρ = 1`.
  have hE_eq : centeredEnergy w gradW (cfg.centers i0) a ε r t =
      sSup { val : ℝ | ∃ s ∈ Set.Icc σ S, val = ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep s y‖ ^ 2 } +
      ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) 1, gradNormSq gradZ s y := by
    unfold centeredEnergy
    rw [hgrad_ball_eq 1 zero_lt_one, mul_one, mul_add]
    congr 1
    let S1 : Set ℝ := { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ x in Metric.ball (cfg.centers i0) r, ‖(w q).1 x‖ ^ 2 }
    let S2 : Set ℝ := { val : ℝ | ∃ s ∈ Set.Icc σ S, val = ∫ y in Metric.ball (0 : Space3) 1, ‖z_rep s y‖ ^ 2 }
    have hS1_ne : S1.Nonempty := ⟨_, ε, Set.left_mem_Icc.mpr hεt.le, rfl⟩
    have hS1_bdd : BddAbove S1 := centeredEnergy_inner_bddAbove hreg (cfg.centers i0) hεt.le ht1 r
    have hS2_eq : S2 = (fun x => r ^ (-(2 * d)) * x) '' S1 := by
      ext val; constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨∫ x in Metric.ball (cfg.centers i0) r, ‖(w (r ^ 2 * s)).1 x‖ ^ 2, ⟨r ^ 2 * s, ?_, rfl⟩, ?_⟩
        · constructor
          · have := mul_le_mul_of_nonneg_left hs.1 hr2.le; dsimp [σ] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
          · have := mul_le_mul_of_nonneg_left hs.2 hr2.le; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
        · rw [hz_ball_eq s hs 1 zero_lt_one, mul_one]
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨q / r ^ 2, ⟨div_le_div_of_nonneg_right hq.1 hr2.le, div_le_div_of_nonneg_right hq.2 hr2.le⟩, ?_⟩
        have hs_mem : q / r ^ 2 ∈ Set.Icc σ S := ⟨div_le_div_of_nonneg_right hq.1 hr2.le, div_le_div_of_nonneg_right hq.2 hr2.le⟩
        rw [hz_ball_eq (q / r ^ 2) hs_mem 1 zero_lt_one, mul_one, mul_div_cancel₀ _ hr2.ne']
    have hS2_ne : S2.Nonempty := by rw [hS2_eq]; exact hS1_ne.image _
    have hS2_bdd : BddAbove S2 := by
      rw [hS2_eq]; rcases hS1_bdd with ⟨B, hB⟩
      exact ⟨r ^ (-(2 * d)) * B, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hB hx) (Real.rpow_nonneg hr.le _)⟩
    refine le_antisymm ?_ ?_
    · have hle : ∀ x ∈ S1, r ^ (-(2 * d)) * x ≤ sSup S2 := fun x hx =>
        le_csSup hS2_bdd (by rw [hS2_eq]; exact ⟨x, hx, rfl⟩)
      have h1 : sSup S1 ≤ (r ^ (-(2 * d)))⁻¹ * sSup S2 :=
        csSup_le hS1_ne fun x hx => (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hr _)).mpr (hle x hx)
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le (-(2 * d)))
      rw [mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne'] at hmul
      exact hmul
    · refine csSup_le hS2_ne ?_
      change ∀ b ∈ S2, b ≤ r ^ (-(2 * d)) * sSup S1
      rw [hS2_eq]; rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hS1_bdd hx) (Real.rpow_nonneg hr.le _)
  -- (2b) Centered ball bounds for `z_rep` and `gradZ`.
  have ha_gt : -(1 / 4 : ℝ) < a := by linarith [c.lam_bounds.1]
  have hz_ball_bd : ∀ s ∈ Set.Icc σ S, ∀ ρ : ℝ, Real.sqrt s ≤ ρ → 0 < ρ →
      ∫ y in Metric.ball (0 : Space3) ρ, ‖z_rep s y‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * d) := by
    intro s hs ρ hρ hρ_pos
    have hq_mem : r ^ 2 * s ∈ Set.Icc ε t := by
      constructor
      · have := mul_le_mul_of_nonneg_left hs.1 hr2.le; dsimp [σ] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
      · have := mul_le_mul_of_nonneg_left hs.2 hr2.le; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
    have hrr : Real.sqrt (r ^ 2 * s) ≤ r * ρ := by
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
      exact mul_le_mul_of_nonneg_left hρ hr.le
    have hb := (ball_L2_and_grad_le_of_supCenteredEnergy hreg (cfg.centers i0) ha_gt
      hε hq_mem.1 (le_trans hq_mem.2 ht1) hrr (hboot i0 (r ^ 2 * s) hq_mem)).1
      (r ^ 2 * s) (Set.right_mem_Icc.mpr hq_mem.1)
    rw [hz_ball_eq s hs ρ hρ_pos]
    calc r ^ (-(2 * d)) * ∫ x in Metric.ball (cfg.centers i0) (r * ρ), ‖(w (r ^ 2 * s)).1 x‖ ^ 2
        ≤ r ^ (-(2 * d)) * (M ^ 2 * (r * ρ) ^ (2 * d)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr.le _)
      _ = M ^ 2 * ρ ^ (2 * d) := by
          rw [Real.mul_rpow hr.le hρ_pos.le]
          have hcan : r ^ (-(2 * d)) * r ^ (2 * d) = 1 := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
          calc r ^ (-(2 * d)) * (M ^ 2 * (r ^ (2 * d) * ρ ^ (2 * d)))
              = M ^ 2 * ((r ^ (-(2 * d)) * r ^ (2 * d)) * ρ ^ (2 * d)) := by ring
            _ = M ^ 2 * ρ ^ (2 * d) := by rw [hcan, one_mul]
  have hgrad_ball_bd : ∀ ρ : ℝ, 1 ≤ ρ →
      ∫ s in Set.Ioo σ S, ∫ y in Metric.ball (0 : Space3) ρ, gradNormSq gradZ s y ≤ M ^ 2 * ρ ^ (2 * d) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := by linarith
    have hrr : Real.sqrt t ≤ r * ρ := le_trans hr_ge (by nlinarith)
    have hb := (ball_L2_and_grad_le_of_supCenteredEnergy hreg (cfg.centers i0) ha_gt
      hε hεt.le ht1 hrr (hboot i0 t (Set.right_mem_Icc.mpr hεt.le))).2
    rw [hgrad_ball_eq ρ hρ_pos]
    calc r ^ (-(2 * d)) * ∫ q in Set.Ioo ε t, ∫ x in Metric.ball (cfg.centers i0) (r * ρ), gradNormSq gradW q x
        ≤ r ^ (-(2 * d)) * (M ^ 2 * (r * ρ) ^ (2 * d)) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr.le _)
      _ = M ^ 2 * ρ ^ (2 * d) := by
          rw [Real.mul_rpow hr.le hρ_pos.le]
          have hcan : r ^ (-(2 * d)) * r ^ (2 * d) = 1 := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
          calc r ^ (-(2 * d)) * (M ^ 2 * (r ^ (2 * d) * ρ ^ (2 * d)))
              = M ^ 2 * ((r ^ (-(2 * d)) * r ^ (2 * d)) * ρ ^ (2 * d)) := by ring
            _ = M ^ 2 * ρ ^ (2 * d) := by rw [hcan, one_mul]
  -- (3) Global `G_sc` and `D_sc` `L²` interval bounds.
  let μσS : Measure (ℝ × Space3) := (volume.restrict (Set.Ioo σ S)).prod (volume : Measure Space3)
  have hV_sc_cont : ContinuousOn (fun tx : ℝ × Space3 => V_sc tx.1 tx.2) (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) :=
    rescaled_multiApproxProfile_continuousOn c θ cfg b (cfg.centers i0) hr hσ_pos
  have hV_sc_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => V_sc tx.1 tx.2) μσS := by
    have h1 : μσS = (volume : Measure (ℝ × Space3)).restrict (Set.Ioo σ S ×ˢ Set.univ) := by
      dsimp [μσS]; rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    rw [h1]; exact hV_sc_cont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hD_sc_meas : ∀ i k : Fin 3, AEStronglyMeasurable (fun tx : ℝ × Space3 => D_sc tx.1 tx.2 i k) μσS := by
    intro i k
    have hD_contOn := multiDefectTensor_continuousOn c θ cfg b (t := t) hε i k
    have hmap_cont : Continuous (fun tx : ℝ × Space3 => (r ^ 2 * tx.1, cfg.centers i0 + r • tx.2)) :=
      (continuous_const.mul continuous_fst).prodMk (continuous_const.add ((continuous_const_smul r).comp continuous_snd))
    have hmaps : Set.MapsTo (fun tx : ℝ × Space3 => (r ^ 2 * tx.1, cfg.centers i0 + r • tx.2))
        (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) (Set.Ioo ε t ×ˢ (Set.univ : Set Space3)) := by
      rintro ⟨s, y⟩ ⟨⟨hs1, hs2⟩, _⟩
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · have := mul_lt_mul_of_pos_left hs1 hr2; dsimp [σ] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
      · have := mul_lt_mul_of_pos_left hs2 hr2; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
    have hcomp : ContinuousOn ((fun tx : ℝ × Space3 => multiDefectTensor c θ cfg b tx.1 tx.2 i k) ∘
        fun tx : ℝ × Space3 => (r ^ 2 * tx.1, cfg.centers i0 + r • tx.2))
        (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) :=
      hD_contOn.comp hmap_cont.continuousOn hmaps
    have hD_sc_cont : ContinuousOn (fun tx : ℝ × Space3 => D_sc tx.1 tx.2 i k) (Set.Ioo σ S ×ˢ (Set.univ : Set Space3)) := by
      exact hcomp.const_mul (r ^ (2 - 2 * a))
    have h1 : μσS = (volume : Measure (ℝ × Space3)).restrict (Set.Ioo σ S ×ˢ Set.univ) := by
      dsimp [μσS]; rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    rw [h1]
    exact hD_sc_cont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hG_sc_meas : ∀ i k : Fin 3, AEStronglyMeasurable (fun tx : ℝ × Space3 => G_sc tx.1 tx.2 i k) μσS := by
    intro i k
    have hzi : AEStronglyMeasurable (fun tx : ℝ × Space3 => z_rep tx.1 tx.2 i) μσS :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_rep_mem.aestronglyMeasurable
    have hzk : AEStronglyMeasurable (fun tx : ℝ × Space3 => z_rep tx.1 tx.2 k) μσS :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hz_rep_mem.aestronglyMeasurable
    have hVi : AEStronglyMeasurable (fun tx : ℝ × Space3 => V_sc tx.1 tx.2 i) μσS :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hV_sc_meas
    have hVk : AEStronglyMeasurable (fun tx : ℝ × Space3 => V_sc tx.1 tx.2 k) μσS :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hV_sc_meas
    exact ((hzi.mul hVk).add (hVi.mul hzk)).add (hD_sc_meas i k)
  -- Pointwise-in-`s` integral bounds for `D_sc s` and `G_sc s`.
  have hD_sp : ∀ s ∈ Set.Ioo σ S,
      Integrable (fun y : Space3 => tensorNormSq (D_sc s y)) volume ∧
      ∫ y : Space3, tensorNormSq (D_sc s y) ≤ C_D * r ^ (2 - 2 * d) := by
    intro s hs
    have hq_pos : 0 < r ^ 2 * s := mul_pos hr2 (lt_trans hσ_pos hs.1)
    have hq_le1 : r ^ 2 * s ≤ 1 := by
      have : r ^ 2 * s < t := by have := mul_lt_mul_of_pos_left hs.2 hr2; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
      linarith
    have hDs := hCD b (r ^ 2 * s) hq_pos hq_le1
    have hpt : (fun y : Space3 => tensorNormSq (D_sc s y)) =
        fun y => (r ^ (2 - 2 * a)) ^ 2 * tensorNormSq (multiDefectTensor c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)) := by
      ext y; unfold tensorNormSq D_sc
      simp_rw [mul_pow, ← Finset.mul_sum]
    have horig_int : Integrable (fun x : Space3 => tensorNormSq (multiDefectTensor c θ cfg b (r ^ 2 * s) x)) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq (hDs.1 i k).aestronglyMeasurable).mp (hDs.1 i k)
    have hint : Integrable (fun y : Space3 => tensorNormSq (D_sc s y)) volume := by
      rw [hpt]; exact ((horig_int.comp_add_left (cfg.centers i0)).comp_smul hr.ne').const_mul _
    refine ⟨hint, ?_⟩
    rw [hpt, integral_const_mul, space3_smul_integral r hr (fun z => tensorNormSq (multiDefectTensor c θ cfg b (r ^ 2 * s) (cfg.centers i0 + z))),
      smul_eq_mul, integral_add_left_eq_self (fun x => tensorNormSq (multiDefectTensor c θ cfg b (r ^ 2 * s) x)) (cfg.centers i0)]
    have hpow : (r ^ (2 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ)) = r ^ (2 - 2 * d) := by
      rw [← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1; dsimp [d]; norm_num; ring
    calc (r ^ (2 - 2 * a)) ^ 2 * (r ^ (-(3 : ℝ)) * ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b (r ^ 2 * s) x))
        = r ^ (2 - 2 * d) * ∫ x : Space3, tensorNormSq (multiDefectTensor c θ cfg b (r ^ 2 * s) x) := by rw [← mul_assoc, hpow]
      _ ≤ r ^ (2 - 2 * d) * C_D := mul_le_mul_of_nonneg_left hDs.2 (Real.rpow_nonneg hr.le _)
      _ = C_D * r ^ (2 - 2 * d) := mul_comm _ _
  have hG_sp : ∀ s ∈ Set.Ioo σ S,
      Integrable (fun y : Space3 => tensorNormSq (G_sc s y)) volume ∧
      ∫ y : Space3, tensorNormSq (G_sc s y) ≤ 6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D * r ^ (2 - 2 * d) := by
    intro s hs
    have hq_pos : 0 < r ^ 2 * s := mul_pos hr2 (lt_trans hσ_pos hs.1)
    have hq_mem : r ^ 2 * s ∈ Set.Icc ε t := by
      constructor
      · have := mul_le_mul_of_nonneg_left hs.1.le hr2.le; dsimp [σ] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
      · have := mul_le_mul_of_nonneg_left hs.2.le hr2.le; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
    have hball_q : ∀ k : Fin m, ∀ ρ : ℝ, Real.sqrt (r ^ 2 * s) ≤ ρ →
        ∫ x in Metric.ball (cfg.centers k) ρ, ‖(w (r ^ 2 * s)).1 x‖ ^ 2 ≤ M ^ 2 * ρ ^ (2 * d) := fun k ρ hρ =>
      (ball_L2_and_grad_le_of_supCenteredEnergy hreg (cfg.centers k) ha_gt hε hq_mem.1 (le_trans hq_mem.2 ht1)
        hρ (hboot k (r ^ 2 * s) hq_mem)).1 (r ^ 2 * s) (Set.right_mem_Icc.mpr hq_mem.1)
    have hdrift_q := hCd b M (r ^ 2 * s) (w (r ^ 2 * s)) hM.le hq_pos (le_trans hq_mem.2 ht1) hball_q
    have hD_s := hD_sp s hs
    have hpt_G : ∀ y : Space3, tensorNormSq (G_sc s y) ≤ 6 * (‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2) + 3 * tensorNormSq (D_sc s y) := by
      intro y; unfold tensorNormSq G_sc outerProd
      have hc : ∀ (v : Space3) (idx : Fin 3), (v idx) ^ 2 ≤ ‖v‖ ^ 2 := fun v idx => by
        simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le v idx) 2
      have hsum_eq : ∑ i : Fin 3, ∑ k : Fin 3, (z_rep s y i * V_sc s y k) ^ 2 = ‖z_rep s y‖ ^ 2 * ‖V_sc s y‖ ^ 2 := by
        have h1 : ∑ i : Fin 3, (z_rep s y i) ^ 2 = ‖z_rep s y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        have h2 : ∑ k : Fin 3, (V_sc s y k) ^ 2 = ‖V_sc s y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        calc _ = (∑ i : Fin 3, (z_rep s y i) ^ 2) * (∑ k : Fin 3, (V_sc s y k) ^ 2) := by simp [Fin.sum_univ_three]; ring
          _ = _ := by rw [h1, h2]
      have hsum_eq2 : ∑ i : Fin 3, ∑ k : Fin 3, (V_sc s y i * z_rep s y k) ^ 2 = ‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2 := by
        have h1 : ∑ i : Fin 3, (V_sc s y i) ^ 2 = ‖V_sc s y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        have h2 : ∑ k : Fin 3, (z_rep s y k) ^ 2 = ‖z_rep s y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        calc _ = (∑ i : Fin 3, (V_sc s y i) ^ 2) * (∑ k : Fin 3, (z_rep s y k) ^ 2) := by simp [Fin.sum_univ_three]; ring
          _ = _ := by rw [h1, h2]
      calc ∑ i : Fin 3, ∑ k : Fin 3, (z_rep s y i * V_sc s y k + V_sc s y i * z_rep s y k + D_sc s y i k) ^ 2
          ≤ ∑ i : Fin 3, ∑ k : Fin 3, (3 * (z_rep s y i * V_sc s y k) ^ 2 + 3 * (V_sc s y i * z_rep s y k) ^ 2 + 3 * (D_sc s y i k) ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
              nlinarith [sq_nonneg (z_rep s y i * V_sc s y k - V_sc s y i * z_rep s y k),
                sq_nonneg (z_rep s y i * V_sc s y k - D_sc s y i k), sq_nonneg (V_sc s y i * z_rep s y k - D_sc s y i k)]
        _ = 3 * (∑ i : Fin 3, ∑ k : Fin 3, (z_rep s y i * V_sc s y k) ^ 2) +
            3 * (∑ i : Fin 3, ∑ k : Fin 3, (V_sc s y i * z_rep s y k) ^ 2) +
            3 * (∑ i : Fin 3, ∑ k : Fin 3, (D_sc s y i k) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 6 * (‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2) + 3 * ∑ i : Fin 3, ∑ k : Fin 3, (D_sc s y i k) ^ 2 := by
            rw [hsum_eq, hsum_eq2]; ring
    have hae_Vz : (fun y : Space3 => ‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2) =ᵐ[volume]
        fun y => (r ^ (2 - 2 * a)) ^ 2 * (‖multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)‖ ^ 2 *
          ‖(w (r ^ 2 * s)).1 (cfg.centers i0 + r • y)‖ ^ 2) := by
      filter_upwards [(hz_rep_ae s (Set.Ioo_subset_Icc_self hs)).trans
        (rescaleCenterH_ae a r hr (cfg.centers i0) (w (r ^ 2 * s)))] with y hy
      rw [hy]; dsimp [V_sc]
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_pow, mul_pow]
      have hpow : r ^ 2 * (r ^ (1 - 2 * a)) ^ 2 = (r ^ (2 - 2 * a)) ^ 2 := by
        rw [← mul_pow]; congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr]; congr 1; ring
      calc r ^ 2 * ‖multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)‖ ^ 2 *
            ((r ^ (1 - 2 * a)) ^ 2 * ‖(w (r ^ 2 * s)).1 (cfg.centers i0 + r • y)‖ ^ 2)
          = (r ^ 2 * (r ^ (1 - 2 * a)) ^ 2) * (‖multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)‖ ^ 2 *
              ‖(w (r ^ 2 * s)).1 (cfg.centers i0 + r • y)‖ ^ 2) := by ring
        _ = _ := by rw [hpow]
    have hVz_int : Integrable (fun y : Space3 => ‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2) volume :=
      (((hdrift_q.1.comp_add_left (cfg.centers i0)).comp_smul hr.ne').const_mul _).congr hae_Vz.symm
    have hVz_bd : ∫ y : Space3, ‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2 ≤ C_drift * M ^ 2 * s ^ (d - 1) := by
      rw [integral_congr_ae hae_Vz, integral_const_mul,
        space3_smul_integral r hr (fun z => ‖multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + z)‖ ^ 2 *
          ‖(w (r ^ 2 * s)).1 (cfg.centers i0 + z)‖ ^ 2),
        smul_eq_mul, integral_add_left_eq_self (fun x => ‖multiApproxProfile c θ cfg b (r ^ 2 * s) x‖ ^ 2 *
          ‖(w (r ^ 2 * s)).1 x‖ ^ 2) (cfg.centers i0)]
      have hpow1 : (r ^ (2 - 2 * a)) ^ 2 * r ^ (-(3 : ℝ)) = r ^ (2 - 2 * d) := by
        rw [← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]; congr 1; dsimp [d]; norm_num; ring
      have hpow2 : r ^ (2 - 2 * d) * (r ^ 2 * s) ^ (d - 1) = s ^ (d - 1) := by
        rw [Real.mul_rpow (sq_nonneg r) (lt_trans hσ_pos hs.1).le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
          ← mul_assoc, ← Real.rpow_add hr, show 2 - 2 * d + (2 : ℕ) * (d - 1) = 0 by norm_num; ring, Real.rpow_zero, one_mul]
      calc (r ^ (2 - 2 * a)) ^ 2 * (r ^ (-(3 : ℝ)) * ∫ x : Space3, ‖multiApproxProfile c θ cfg b (r ^ 2 * s) x‖ ^ 2 * ‖(w (r ^ 2 * s)).1 x‖ ^ 2)
          = r ^ (2 - 2 * d) * ∫ x : Space3, ‖multiApproxProfile c θ cfg b (r ^ 2 * s) x‖ ^ 2 * ‖(w (r ^ 2 * s)).1 x‖ ^ 2 := by rw [← mul_assoc, hpow1]
        _ ≤ r ^ (2 - 2 * d) * (C_drift * M ^ 2 * (r ^ 2 * s) ^ (d - 1)) := mul_le_mul_of_nonneg_left hdrift_q.2 (Real.rpow_nonneg hr.le _)
        _ = C_drift * M ^ 2 * (r ^ (2 - 2 * d) * (r ^ 2 * s) ^ (d - 1)) := by ring
        _ = C_drift * M ^ 2 * s ^ (d - 1) := by rw [hpow2]
    have hV_c_s : Continuous (V_sc s) :=
      rescaled_multiApproxProfile_continuous_slice c θ cfg b (cfg.centers i0)
    have hG_s_meas : AEStronglyMeasurable (fun y : Space3 => tensorNormSq (G_sc s y)) volume := by
      have hzm : AEStronglyMeasurable (z_rep s) volume :=
        (Lp.memLp (zH s).1).aestronglyMeasurable.congr (hz_rep_ae s (Set.Ioo_subset_Icc_self hs)).symm
      have hDs_m : ∀ i k : Fin 3, AEStronglyMeasurable (fun y : Space3 => D_sc s y i k) volume := fun i k => by
        have h1 := ((hCD b (r ^ 2 * s) hq_pos (le_trans hq_mem.2 ht1)).1 i k).aestronglyMeasurable
        have hqmp_x : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i0 + r • y) volume volume :=
          (measurePreserving_add_left (volume : Measure Space3) (cfg.centers i0)).quasiMeasurePreserving.comp
            ⟨(continuous_const_smul r).measurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 => by
              rw [Measure.map_apply (continuous_const_smul r).measurable hE]
              have hpre : (fun y : Space3 => r • y) ⁻¹' E = r⁻¹ • E := by
                ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
                constructor
                · intro hy; exact ⟨r • y, hy, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
                · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
              rw [hpre, Measure.addHaar_smul volume, hE0, mul_zero]⟩
        have hcomp : AEStronglyMeasurable (fun y : Space3 => multiDefectTensor c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y) i k) volume :=
          h1.comp_quasiMeasurePreserving hqmp_x
        exact hcomp.const_mul (r ^ (2 - 2 * a))
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hzm).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hV_c_s).aestronglyMeasurable : AEStronglyMeasurable _ volume)).add
          ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hV_c_s).aestronglyMeasurable : AEStronglyMeasurable _ volume).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hzm))).add (hDs_m i k) |>.pow 2
    have hG_s_int : Integrable (fun y : Space3 => tensorNormSq (G_sc s y)) volume := by
      refine ((hVz_int.const_mul 6).add (hD_s.1.const_mul 3)).mono' hG_s_meas (Filter.Eventually.of_forall fun y => ?_)
      change ‖tensorNormSq (G_sc s y)‖ ≤ 6 * (‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2) + 3 * tensorNormSq (D_sc s y)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hpt_G y
    refine ⟨hG_s_int, ?_⟩
    calc ∫ y : Space3, tensorNormSq (G_sc s y)
        ≤ ∫ y : Space3, (6 * (‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2) + 3 * tensorNormSq (D_sc s y)) :=
          integral_mono hG_s_int ((hVz_int.const_mul 6).add (hD_s.1.const_mul 3)) hpt_G
      _ = 6 * (∫ y : Space3, ‖V_sc s y‖ ^ 2 * ‖z_rep s y‖ ^ 2) + 3 * (∫ y : Space3, tensorNormSq (D_sc s y)) := by
          rw [integral_add (hVz_int.const_mul 6) (hD_s.1.const_mul 3), integral_const_mul, integral_const_mul]
      _ ≤ 6 * (C_drift * M ^ 2 * s ^ (d - 1)) + 3 * (C_D * r ^ (2 - 2 * d)) := by gcongr; exact hD_s.2
      _ = 6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D * r ^ (2 - 2 * d) := by ring
  have hG_joint_int : Integrable (fun tx : ℝ × Space3 => tensorNormSq (G_sc tx.1 tx.2)) μσS := by
    have hm_ts : AEStronglyMeasurable (fun tx : ℝ × Space3 => tensorNormSq (G_sc tx.1 tx.2)) μσS :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hG_sc_meas i k).pow 2
    have hpow_int : IntegrableOn (fun s : ℝ => s ^ (d - 1)) (Set.Ioo σ S) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hσS.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Set.Ioo_subset_Ioc_self
    have hdom_t : IntegrableOn (fun s : ℝ => 6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D * r ^ (2 - 2 * d)) (Set.Ioo σ S) :=
      (hpow_int.const_mul _).add (integrableOn_const_lt_top _ measure_Ioo_lt_top)
    refine (integrable_prod_iff hm_ts).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (hG_sp s hs).1
    · refine hdom_t.mono' hm_ts.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1 : (fun y : Space3 => ‖tensorNormSq (G_sc s y)‖) = fun y => tensorNormSq (G_sc s y) :=
        funext fun y => Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), h1]
      exact (hG_sp s hs).2
  have hG_sc_mem : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => G_sc tx.1 tx.2 i k) 2 μσS := by
    intro i k
    refine (memLp_two_iff_integrable_sq (hG_sc_meas i k)).mpr ?_
    refine hG_joint_int.mono' ((hG_sc_meas i k).pow 2) (Filter.Eventually.of_forall fun tx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold tensorNormSq
    exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hG_interval_bd : ∀ s1 s2 : ℝ, σ ≤ s1 → s1 ≤ s2 → s2 ≤ S →
      ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (G_sc s y) ≤
        C_G * (M ^ 2 * (s2 ^ d - s1 ^ d) + r ^ (2 - 2 * d) * (s2 - s1)) := by
    intro s1 s2 hs1 hs12 hs2
    have hsub : Set.Ioo s1 s2 ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo hs1 hs2
    have hpow_int : IntegrableOn (fun s : ℝ => s ^ (d - 1)) (Set.Ioo s1 s2) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs12).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Set.Ioo_subset_Ioc_self
    have hpow_eq : ∫ s in Set.Ioo s1 s2, s ^ (d - 1) = (s2 ^ d - s1 ^ d) / d := by
      have heq : ∫ s in Set.Ioo s1 s2, s ^ (d - 1) = ∫ s in s1..s2, s ^ (d - 1) := by
        rw [intervalIntegral.integral_of_le hs12, integral_Ioc_eq_integral_Ioo]
      rw [heq, integral_rpow (Or.inl (by linarith : -1 < d - 1)), show d - 1 + 1 = d by ring]
    have hconst_eq : ∫ _ in Set.Ioo s1 s2, (3 * C_D * r ^ (2 - 2 * d)) = 3 * C_D * r ^ (2 - 2 * d) * (s2 - s1) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs12), smul_eq_mul]; ring
    have hdom_t : IntegrableOn (fun s : ℝ => 6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D * r ^ (2 - 2 * d)) (Set.Ioo s1 s2) :=
      (hpow_int.const_mul _).add (integrableOn_const_lt_top _ measure_Ioo_lt_top)
    calc ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (G_sc s y)
        ≤ ∫ s in Set.Ioo s1 s2, (6 * C_drift * M ^ 2 * s ^ (d - 1) + 3 * C_D * r ^ (2 - 2 * d)) :=
          setIntegral_mono_on (IntegrableOn.mono_set hG_joint_int.integral_prod_left hsub) hdom_t measurableSet_Ioo
            fun s hs => (hG_sp s (hsub hs)).2
      _ = (6 * C_drift / d) * M ^ 2 * (s2 ^ d - s1 ^ d) + 3 * C_D * r ^ (2 - 2 * d) * (s2 - s1) := by
          rw [integral_add (hpow_int.const_mul _) (integrableOn_const_lt_top _ measure_Ioo_lt_top),
            integral_const_mul, hpow_eq, hconst_eq]; ring
      _ ≤ C_G * (M ^ 2 * (s2 ^ d - s1 ^ d) + r ^ (2 - 2 * d) * (s2 - s1)) := by
          have h1 : 6 * C_drift / d ≤ C_G := le_trans (le_max_left _ _) (by dsimp [C_G]; linarith)
          have h2 : 3 * C_D ≤ C_G := le_trans (le_max_right _ _) (by dsimp [C_G]; linarith)
          have hd_diff : 0 ≤ s2 ^ d - s1 ^ d :=
            sub_nonneg.mpr (Real.rpow_le_rpow (le_trans hσ_pos.le hs1) hs12 hd_pos.le)
          have hr_nn : 0 ≤ r ^ (2 - 2 * d) * (s2 - s1) := mul_nonneg (Real.rpow_nonneg hr.le _) (sub_nonneg.mpr hs12)
          nlinarith [sq_nonneg M, mul_nonneg (sq_nonneg M) hd_diff]
  have hD_interval_bd : ∀ s1 s2 : ℝ, σ ≤ s1 → s1 ≤ s2 → s2 ≤ S →
      ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (D_sc s y) ≤
        C_D * r ^ (2 - 2 * d) * (s2 - s1) := by
    intro s1 s2 hs1 hs12 hs2
    have hsub : Set.Ioo s1 s2 ⊆ Set.Ioo σ S := Set.Ioo_subset_Ioo hs1 hs2
    have hm_D : AEStronglyMeasurable (fun tx : ℝ × Space3 => tensorNormSq (D_sc tx.1 tx.2)) μσS :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hD_sc_meas i k).pow 2
    have hD_joint : Integrable (fun tx : ℝ × Space3 => tensorNormSq (D_sc tx.1 tx.2)) μσS := by
      refine (integrable_prod_iff hm_D).mpr ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (hD_sp s hs).1
      · refine (integrableOn_const_lt_top (C_D * r ^ (2 - 2 * d)) measure_Ioo_lt_top).mono' hm_D.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have h1 : (fun y : Space3 => ‖tensorNormSq (D_sc s y)‖) = fun y => tensorNormSq (D_sc s y) :=
          funext fun y => Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), h1]; exact (hD_sp s hs).2
    have hconst_eq : ∫ _ in Set.Ioo s1 s2, (C_D * r ^ (2 - 2 * d)) = C_D * r ^ (2 - 2 * d) * (s2 - s1) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs12), smul_eq_mul]; ring
    calc ∫ s in Set.Ioo s1 s2, ∫ y : Space3, tensorNormSq (D_sc s y)
        ≤ ∫ _ in Set.Ioo s1 s2, (C_D * r ^ (2 - 2 * d)) :=
          setIntegral_mono_on (IntegrableOn.mono_set hD_joint.integral_prod_left hsub)
            (integrableOn_const_lt_top _ measure_Ioo_lt_top) measurableSet_Ioo fun s hs => (hD_sp s (hsub hs)).2
      _ = C_D * r ^ (2 - 2 * d) * (s2 - s1) := hconst_eq
  -- (4) Pressure `MemLp 2`, rescaled distributional eq, Riesz splitting, and local energy identity.
  have hp_sc_mem : MemLp (fun tx : ℝ × Space3 => p_sc tx.1 tx.2) 2 μσS := by
    have hIoo_sub : Set.Ioo ε t ⊆ Set.Ioo ε 1 := Set.Ioo_subset_Ioo_right ht1
    have hqmp_t : QuasiMeasurePreserving (fun s : ℝ => r ^ 2 * s)
        (volume.restrict (Set.Ioo σ S)) (volume.restrict (Set.Ioo ε t)) := by
      have hm_mul : Measurable (fun s : ℝ => r ^ 2 * s) := (continuous_const.mul continuous_id).measurable
      refine ⟨hm_mul, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
      rw [Measure.map_apply hm_mul hE, Measure.restrict_apply (hE.preimage hm_mul)]
      have hpre : (fun s : ℝ => r ^ 2 * s) ⁻¹' E ∩ Set.Ioo σ S = (r ^ 2)⁻¹ • (E ∩ Set.Ioo ε t) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨r ^ 2 * s, ⟨h1, ?_, ?_⟩, inv_mul_cancel_left₀ hr2.ne' s⟩
          · have := mul_lt_mul_of_pos_left h2 hr2; dsimp [σ] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
          · have := mul_lt_mul_of_pos_left h3 hr2; dsimp [S] at this; rwa [mul_div_cancel₀ _ hr2.ne'] at this
        · rintro ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
          refine ⟨by rwa [mul_inv_cancel_left₀ hr2.ne'], ?_, ?_⟩
          · dsimp [σ]; rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left hq2 (inv_pos.mpr hr2)
          · dsimp [S]; rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left hq3 (inv_pos.mpr hr2)
      rw [hpre, Measure.addHaar_smul volume]; rw [Measure.restrict_apply hE] at hE0; rw [hE0, mul_zero]
    have hqmp_x : QuasiMeasurePreserving (fun y : Space3 => cfg.centers i0 + r • y) volume volume :=
      (measurePreserving_add_left (volume : Measure Space3) (cfg.centers i0)).quasiMeasurePreserving.comp
        ⟨(continuous_const_smul r).measurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 => by
          rw [Measure.map_apply (continuous_const_smul r).measurable hE]
          have hpre : (fun y : Space3 => r • y) ⁻¹' E = r⁻¹ • E := by
            ext y; simp only [Set.mem_preimage, Set.mem_smul_set]
            constructor
            · intro hy; exact ⟨r • y, hy, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
            · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          rw [hpre, Measure.addHaar_smul volume, hE0, mul_zero]⟩
    have hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => p_raw (r ^ 2 * tx.1) (cfg.centers i0 + r • tx.2)) μσS :=
      hreg.pressure_memLp2.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((hqmp_t.mono_right (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hIoo_sub le_rfl))).prodMap hqmp_x)
    have hsq_orig : Integrable (fun tx : ℝ × Space3 => (p_raw tx.1 tx.2) ^ 2)
        ((volume.restrict (Set.Ioo ε t)).prod (volume : Measure Space3)) :=
      ((memLp_two_iff_integrable_sq hreg.pressure_memLp2.aestronglyMeasurable).mp hreg.pressure_memLp2).mono_measure
        (Measure.prod_mono (Measure.restrict_mono hIoo_sub le_rfl) le_rfl)
    have hsq_sc : Integrable (fun tx : ℝ × Space3 => (p_raw (r ^ 2 * tx.1) (cfg.centers i0 + r • tx.2)) ^ 2) μσS := by
      refine (integrable_prod_iff (hm.pow 2)).mpr ⟨?_, ?_⟩
      · filter_upwards [hqmp_t.ae ((integrable_prod_iff hsq_orig.aestronglyMeasurable).mp hsq_orig |>.1)] with s hs
        exact (hs.comp_add_left (cfg.centers i0)).comp_smul hr.ne'
      · have h2 : Integrable (fun q : ℝ => ∫ x : Space3, (p_raw q x) ^ 2) (volume.restrict (Set.Ioo ε t)) :=
          hsq_orig.integral_prod_left
        have hcomp : Integrable (fun s : ℝ => r ^ (-(3 : ℝ)) * ∫ x : Space3, (p_raw (r ^ 2 * s) x) ^ 2)
            (volume.restrict (Set.Ioo σ S)) := by
          have h3 := ((integrable_indicator_iff measurableSet_Ioo).mpr h2).comp_mul_left' hr2.ne' |>.const_mul (r ^ (-(3 : ℝ)))
          have hind : (fun s : ℝ => r ^ (-(3 : ℝ)) * Set.indicator (Set.Ioo ε t) (fun q' => ∫ x : Space3, (p_raw q' x) ^ 2) (r ^ 2 * s)) =
              Set.indicator (Set.Ioo σ S) (fun s => r ^ (-(3 : ℝ)) * ∫ x : Space3, (p_raw (r ^ 2 * s) x) ^ 2) := by
            ext s
            have hiff : r ^ 2 * s ∈ Set.Ioo ε t ↔ s ∈ Set.Ioo σ S := by
              simp only [Set.mem_Ioo, σ, S, lt_div_iff₀' hr2, div_lt_iff₀' hr2]
            by_cases hs : s ∈ Set.Ioo σ S <;> simp [Set.indicator, hs, hiff]
          rw [hind] at h3; exact (integrable_indicator_iff measurableSet_Ioo).mp h3
        refine hcomp.congr (Filter.Eventually.of_forall fun s => ?_)
        dsimp only [Pi.pow_apply]
        have hpt : (fun y : Space3 => ‖(p_raw (r ^ 2 * s) (cfg.centers i0 + r • y)) ^ 2‖) =
            fun y => (p_raw (r ^ 2 * s) (cfg.centers i0 + r • y)) ^ 2 := funext fun _ => Real.norm_of_nonneg (sq_nonneg _)
        rw [hpt, space3_smul_integral r hr (fun z => (p_raw (r ^ 2 * s) (cfg.centers i0 + z)) ^ 2), smul_eq_mul,
          integral_add_left_eq_self (fun x => (p_raw (r ^ 2 * s) x) ^ 2) (cfg.centers i0)]
    exact ((memLp_two_iff_integrable_sq hm).mpr hsq_sc).const_mul (r ^ (2 - 2 * a))
  -- Boundedness, measurability, and solenoidality of `B_drift s y := r^{2a} • mollify ker (h/r) (z_rep s) y`.
  let B_drift : ℝ → Space3 → Space3 := fun s y => r ^ (2 * a) • mollify ker (h / r) (z_rep s) y
  have hhr_pos : 0 < h / r := div_pos hh hr
  have hB_drift_eq_zH : ∀ s ∈ Set.Icc σ S, ∀ y : Space3,
      B_drift s y = r ^ (2 * a) • mollify ker (h / r) (zH s).1 y := fun s hs y => by
    dsimp [B_drift]; congr 1; unfold mollify
    exact integral_congr_ae ((hz_rep_ae s hs).mono fun u hu => by dsimp only at hu ⊢; rw [hu])
  have hB_drift_bd : ∃ C_B : ℝ, ∀ s ∈ Set.Icc σ S, ∀ y : Space3, ‖B_drift s y‖ ≤ C_B := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hzH_cont with ⟨Mz, hMz⟩
    let K : Space3 → ℝ := fun u => (h / r) ^ (-(3 : ℝ)) * ker.j ((h / r)⁻¹ • u)
    have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul (h / r)⁻¹))
    have hK_s : HasCompactSupport K :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) (h / r))
        (Set.Subset.trans (mollifier_kernel_support_subset ker hhr_pos) Metric.ball_subset_closedBall)
    have hK2 : MemLp K 2 volume := hK_c.memLp_of_hasCompactSupport hK_s
    refine ⟨r ^ (2 * a) * (‖hK2.toLp K‖ * max Mz 0), fun s hs y => ?_⟩
    rw [hB_drift_eq_zH s hs y, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
    have hnorm_le : ‖mollify ker (h / r) (zH s).1 y‖ ≤ ∫ u : Space3, |K (y - u)| * ‖(zH s).1 u‖ := by
      unfold mollify
      refine le_trans (norm_integral_le_integral_norm _) (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)))
      dsimp only; rw [norm_smul, Real.norm_eq_abs]
    have hKu : MemLp (fun u : Space3 => |K (y - u)|) 2 volume :=
      (hK2.comp_measurePreserving (Measure.measurePreserving_sub_left volume y)).norm
    let f1 := hKu.toLp _
    let f2 := (Lp.memLp (zH s).1).norm.toLp _
    have h12 : ∫ u : Space3, |K (y - u)| * ‖(zH s).1 u‖ = inner ℝ f1 f2 := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hKu.coeFn_toLp, (Lp.memLp (zH s).1).norm.coeFn_toLp] with u hu1 hu2
      rw [hu1, hu2, real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
    have hn1 : ‖f1‖ = ‖hK2.toLp K‖ := by
      have hsq : ‖f1‖ ^ 2 = ‖hK2.toLp K‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        calc ∫ u : Space3, inner ℝ (f1 u) (f1 u) = ∫ u : Space3, (K (y - u)) ^ 2 := by
              refine integral_congr_ae (hKu.coeFn_toLp.mono fun u hu => by dsimp only at hu ⊢; rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq_abs])
          _ = ∫ u : Space3, (K u) ^ 2 := integral_sub_left_eq_self (fun u => (K u) ^ 2) volume y
          _ = ∫ u : Space3, inner ℝ ((hK2.toLp K) u) ((hK2.toLp K) u) := by
              refine integral_congr_ae (hK2.coeFn_toLp.mono fun u hu => by dsimp only at hu ⊢; rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      nlinarith [norm_nonneg f1, norm_nonneg (hK2.toLp K)]
    have hn2 : ‖f2‖ = ‖zH s‖ := by
      have hsq : ‖f2‖ ^ 2 = ‖zH s‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, energySpace_norm_sq_eq' (zH s)]
        refine integral_congr_ae ((Lp.memLp (zH s).1).norm.coeFn_toLp.mono fun u hu => by
          dsimp only at hu ⊢; rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      nlinarith [norm_nonneg f2, norm_nonneg (zH s)]
    calc ‖mollify ker (h / r) (zH s).1 y‖ ≤ inner ℝ f1 f2 := h12 ▸ hnorm_le
      _ ≤ |inner ℝ f1 f2| := le_abs_self _
      _ ≤ ‖f1‖ * ‖f2‖ := abs_real_inner_le_norm f1 f2
      _ = ‖hK2.toLp K‖ * ‖zH s‖ := by rw [hn1, hn2]
      _ ≤ ‖hK2.toLp K‖ * max Mz 0 := mul_le_mul_of_nonneg_left (le_trans (hMz s hs) (le_max_left _ _)) (norm_nonneg _)
  have hB_drift_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => B_drift tx.1 tx.2) μσS := by
    let K : Space3 → ℝ := fun u => (h / r) ^ (-(3 : ℝ)) * ker.j ((h / r)⁻¹ • u)
    have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul (h / r)⁻¹))
    have h1 : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => K (p.1.2 - p.2) • z_rep p.1.1 p.2)
        (μσS.prod (volume : Measure Space3)) := by
      have hm1 : AEStronglyMeasurable (fun p : (ℝ × Space3) × Space3 => K (p.1.2 - p.2)) (μσS.prod volume) :=
        (hK_c.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable
      have hqmp : QuasiMeasurePreserving (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) (μσS.prod volume) μσS := by
        have hm_p : Measurable (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) :=
          (continuous_fst.comp continuous_fst).measurable.prodMk continuous_snd.measurable
        refine ⟨hm_p, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
        rw [Measure.map_apply hm_p hE]
        let e : (ℝ × Space3) × Space3 ≃ᵐ (ℝ × Space3) × Space3 :=
          { toFun := fun p => ((p.1.1, p.2), p.1.2)
            invFun := fun p => ((p.1.1, p.2), p.1.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            measurable_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable
            measurable_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst) |>.measurable }
        have hpre : (fun p : (ℝ × Space3) × Space3 => (p.1.1, p.2)) ⁻¹' E = e ⁻¹' (E ×ˢ Set.univ) := by ext; simp [e]
        have hmp : MeasurePreserving e (μσS.prod volume) (μσS.prod volume) := by
          dsimp [μσS, e]
          have h1 := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioo σ S)) (volume : Measure Space3) (volume : Measure Space3)
          have h2 := Measure.measurePreserving_swap (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
          exact (h1.symm.comp ((MeasurePreserving.id _).prod h2)).comp h1
        rw [hpre, hmp.measure_preimage (hE.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, hE0, zero_mul]
      exact hm1.smul (hz_rep_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    exact h1.integral_prod_right'.const_smul (r ^ (2 * a))
  have hB_drift_div : ∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ y : Space3, inner ℝ (B_drift s y) (gradScalar φ y) = 0 := by
    intro s hs φ hφ
    have h1 : (fun y : Space3 => inner ℝ (B_drift s y) (gradScalar φ y)) =
        fun y => r ^ (2 * a) * inner ℝ (mollify ker (h / r) (zH s).1 y) (gradScalar φ y) := by
      ext y; rw [hB_drift_eq_zH s hs y, real_inner_smul_left]
    rw [h1, integral_const_mul, isWeaklyDivFree_mollify ker hhr_pos (zH s) φ hφ, mul_zero]
  have hB_sc_mem : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => B_sc tx.1 tx.2 i k) 2 μσS := by
    intro i k
    rcases hB_drift_bd with ⟨C_B, hC_B⟩
    have hm : AEStronglyMeasurable (fun tx : ℝ × Space3 => B_sc tx.1 tx.2 i k) μσS :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hz_rep_mem.aestronglyMeasurable).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hB_drift_meas) |>.congr
          (Filter.Eventually.of_forall fun tx => by dsimp [B_sc, B_drift, outerProd]; ring)
    refine (hz_rep_mem.norm.const_mul (max C_B 0)).mono' hm ?_
    have hae_s : ∀ᵐ tx ∂μσS, tx.1 ∈ Set.Ioo σ S :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae_s] with tx htx
    change |B_sc tx.1 tx.2 i k| ≤ max C_B 0 * ‖z_rep tx.1 tx.2‖
    have hrew : B_sc tx.1 tx.2 i k = z_rep tx.1 tx.2 i * B_drift tx.1 tx.2 k := by
      dsimp [B_sc, B_drift, outerProd]; ring
    rw [hrew, abs_mul, mul_comm]
    exact mul_le_mul (le_trans (PiLp.norm_apply_le (B_drift tx.1 tx.2) k) (le_trans (hC_B tx.1 (Set.Ioo_subset_Icc_self htx) tx.2) (le_max_left _ _)))
      (PiLp.norm_apply_le (z_rep tx.1 tx.2) i) (abs_nonneg _) (le_max_right _ _)
  -- Rescaled distributional equation (all smooth compact `η` supported in `(σ, S) × ℝ³`).
  have hdist_sc : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
      ∫ s in Set.Ioo σ S, ∫ y : Space3,
        (-inner ℝ (z_rep s y) (timeDerivVec η s y + laplacianVec (fun z => η (s, z)) y)
          - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η (s, z) i) y
          - p_sc s y * divVec (fun z => η (s, z)) y) = 0 := by
    intro η hη_sm hη_supp hη_sub
    let η_orig : ℝ × Space3 → Space3 := fun qx => η (qx.1 / r ^ 2, r⁻¹ • (qx.2 - cfg.centers i0))
    have ⟨hηo_sm, htd, hpd, hlap, hdiv⟩ := rescaled_test_derivs η hη_sm hr (cfg.centers i0)
    let hm_homeo : Homeomorph (ℝ × Space3) (ℝ × Space3) :=
      Homeomorph.prodCongr
        (Homeomorph.mulRight₀ (r ^ 2)⁻¹ (inv_ne_zero hr2.ne'))
        ((Homeomorph.subRight (cfg.centers i0)).trans (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit))
    have hηo_eq : η_orig = η ∘ hm_homeo := by
      ext ⟨q, x⟩; simp [η_orig, hm_homeo, div_eq_mul_inv]
    have hηo_supp : HasCompactSupport η_orig := by rw [hηo_eq]; exact hη_supp.comp_homeomorph hm_homeo
    have hηo_sub_t : tsupport η_orig ⊆ Set.Ioo ε t ×ˢ (Set.univ : Set Space3) := by
      rw [hηo_eq, tsupport_comp_eq_preimage _ hm_homeo]
      rintro ⟨q, x⟩ hqx
      have hm1 := hη_sub hqx
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · have h1 : σ < q * (r ^ 2)⁻¹ := hm1.1.1
        have := mul_lt_mul_of_pos_right h1 hr2; dsimp [σ] at this
        rwa [div_mul_cancel₀ _ hr2.ne', inv_mul_cancel_right₀ hr2.ne'] at this
      · have h1 : q * (r ^ 2)⁻¹ < S := hm1.1.2
        have := mul_lt_mul_of_pos_right h1 hr2; dsimp [S] at this
        rwa [div_mul_cancel₀ _ hr2.ne', inv_mul_cancel_right₀ hr2.ne'] at this
    have horig_zero := hreg.distributional_eq η_orig hηo_sm hηo_supp
      (Set.Subset.trans hηo_sub_t (Set.prod_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl))
    -- Restrict the outer integral from `(ε, 1)` to `(ε, t)` since `η_orig` vanishes outside `(ε, t)`.
    have hvanish_out : ∀ q : ℝ, q ∉ Set.Ioo ε t →
        (∫ x : Space3,
          (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun y => η_orig (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) i k
                  + outerProd ((w q).1 x) (multiApproxProfile c θ cfg b q x) i k
                  + outerProd (multiApproxProfile c θ cfg b q x) ((w q).1 x) i k
                  + multiDefectTensor c θ cfg b q x i k) *
                  partialDerivScalar k (fun y => η_orig (q, y) i) x
            - p_raw q x * divVec (fun y => η_orig (q, y)) x)) = 0 := by
      intro q hq
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      have hnot : (q, x) ∉ tsupport η_orig := fun h => hq (hηo_sub_t h).1
      have hU_open : IsOpen (tsupport η_orig)ᶜ := (isClosed_tsupport _).isOpen_compl
      have hnb : (tsupport η_orig)ᶜ ∈ 𝓝 (q, x) := hU_open.mem_nhds hnot
      have htd0 : timeDerivVec η_orig q x = 0 := by
        have hev : (fun t' : ℝ => η_orig (t', x)) =ᶠ[𝓝 q] (fun _ => (0 : Space3)) := by
          filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hnb] with t' ht'
          exact image_eq_zero_of_notMem_tsupport ht'
        unfold timeDerivVec; rw [hev.deriv_eq]; simp
      have hpd0 : ∀ i k : Fin 3, partialDerivScalar k (fun y => η_orig (q, y) i) x = 0 := fun i k => by
        have hev : (fun y : Space3 => η_orig (q, y) i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnb] with y hy
          have hy' : (q, y) ∉ tsupport η_orig := hy
          change η_orig (q, y) i = 0
          rw [image_eq_zero_of_notMem_tsupport hy']; rfl
        unfold partialDerivScalar; rw [hev.fderiv_eq]; simp
      have hlap0 : laplacianVec (fun y => η_orig (q, y)) x = 0 := by
        ext i; unfold laplacianVec laplacianScalar
        change ∑ k : Fin 3, partialDerivScalar k (partialDerivScalar k (fun y => η_orig (q, y) i)) x = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hev2 : partialDerivScalar k (fun y => η_orig (q, y) i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnb] with y hy
          have hevy : (fun z : Space3 => η_orig (q, z) i) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
            filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hy)] with z hz
            have hz' : (q, z) ∉ tsupport η_orig := hz
            change η_orig (q, z) i = 0
            rw [image_eq_zero_of_notMem_tsupport hz']; rfl
          unfold partialDerivScalar; rw [hevy.fderiv_eq]; simp
        change fderiv ℝ (partialDerivScalar k (fun y => η_orig (q, y) i)) x (basis3 k) = 0
        rw [hev2.fderiv_eq]; simp
      have hdiv0 : divVec (fun y => η_orig (q, y)) x = 0 := by
        unfold divVec; exact Finset.sum_eq_zero fun i _ => hpd0 i i
      simp [htd0, hlap0, hpd0, hdiv0]
    have horig_t : ∫ q in Set.Ioo ε t, ∫ x : Space3,
          (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun y => η_orig (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) i k
                  + outerProd ((w q).1 x) (multiApproxProfile c θ cfg b q x) i k
                  + outerProd (multiApproxProfile c θ cfg b q x) ((w q).1 x) i k
                  + multiDefectTensor c θ cfg b q x i k) *
                  partialDerivScalar k (fun y => η_orig (q, y) i) x
            - p_raw q x * divVec (fun y => η_orig (q, y)) x) = 0 := by
      have heq_ind : Set.indicator (Set.Ioo ε 1) (fun q => ∫ x : Space3,
          (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun y => η_orig (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) i k
                  + outerProd ((w q).1 x) (multiApproxProfile c θ cfg b q x) i k
                  + outerProd (multiApproxProfile c θ cfg b q x) ((w q).1 x) i k
                  + multiDefectTensor c θ cfg b q x i k) *
                  partialDerivScalar k (fun y => η_orig (q, y) i) x
            - p_raw q x * divVec (fun y => η_orig (q, y)) x)) =
        Set.indicator (Set.Ioo ε t) (fun q => ∫ x : Space3,
          (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun y => η_orig (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) i k
                  + outerProd ((w q).1 x) (multiApproxProfile c θ cfg b q x) i k
                  + outerProd (multiApproxProfile c θ cfg b q x) ((w q).1 x) i k
                  + multiDefectTensor c θ cfg b q x i k) *
                  partialDerivScalar k (fun y => η_orig (q, y) i) x
            - p_raw q x * divVec (fun y => η_orig (q, y)) x)) := by
        ext q
        by_cases hqt : q ∈ Set.Ioo ε t
        · simp [Set.indicator, hqt, Set.Ioo_subset_Ioo_right ht1 hqt]
        · by_cases hq1 : q ∈ Set.Ioo ε 1 <;> simp [Set.indicator, hqt, hq1, hvanish_out q hqt]
      rw [← integral_indicator measurableSet_Ioo, ← heq_ind, integral_indicator measurableSet_Ioo]
      exact horig_zero
    -- Change variables `q = r² s, x = x0 + r y` on `(σ, S) × ℝ³`!
    have hscale_eq : ∫ s in Set.Ioo σ S, ∫ y : Space3,
          (-inner ℝ (z_rep s y) (timeDerivVec η s y + laplacianVec (fun z => η (s, z)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η (s, z) i) y
            - p_sc s y * divVec (fun z => η (s, z)) y) =
        r ^ (-(2 * a + 2)) * ∫ q in Set.Ioo ε t, ∫ x : Space3,
          (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun y => η_orig (q, y)) x)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((w q).1 x) (mollify ker h (w q).1 x) i k
                  + outerProd ((w q).1 x) (multiApproxProfile c θ cfg b q x) i k
                  + outerProd (multiApproxProfile c θ cfg b q x) ((w q).1 x) i k
                  + multiDefectTensor c θ cfg b q x i k) *
                  partialDerivScalar k (fun y => η_orig (q, y) i) x
            - p_raw q x * divVec (fun y => η_orig (q, y)) x) := by
      have hslice : ∀ s ∈ Set.Ioo σ S,
          ∫ y : Space3,
            (-inner ℝ (z_rep s y) (timeDerivVec η s y + laplacianVec (fun z => η (s, z)) y)
              - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η (s, z) i) y
              - p_sc s y * divVec (fun z => η (s, z)) y) =
          r ^ (3 - 2 * a) * (r ^ (-(3 : ℝ)) * ∫ x : Space3,
            (-inner ℝ ((w (r ^ 2 * s)).1 x) (timeDerivVec η_orig (r ^ 2 * s) x + laplacianVec (fun y => η_orig (r ^ 2 * s, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w (r ^ 2 * s)).1 x) (mollify ker h (w (r ^ 2 * s)).1 x) i k
                    + outerProd ((w (r ^ 2 * s)).1 x) (multiApproxProfile c θ cfg b (r ^ 2 * s) x) i k
                    + outerProd (multiApproxProfile c θ cfg b (r ^ 2 * s) x) ((w (r ^ 2 * s)).1 x) i k
                    + multiDefectTensor c θ cfg b (r ^ 2 * s) x i k) *
                    partialDerivScalar k (fun y => η_orig (r ^ 2 * s, y) i) x
              - p_raw (r ^ 2 * s) x * divVec (fun y => η_orig (r ^ 2 * s, y)) x)) := by
        intro s hs
        have hz_ae := (hz_rep_ae s (Set.Ioo_subset_Icc_self hs)).trans
          (rescaleCenterH_ae a r hr (cfg.centers i0) (w (r ^ 2 * s)))
        have hmoll_eq : ∀ y : Space3, mollify ker (h / r) (z_rep s) y =
            r ^ (1 - 2 * a) • mollify ker h (w (r ^ 2 * s)).1 (cfg.centers i0 + r • y) := by
          intro y
          have h1 : mollify ker (h / r) (z_rep s) y =
              mollify ker (h / r) (fun z => r ^ (1 - 2 * a) • (w (r ^ 2 * s)).1 (cfg.centers i0 + r • z)) y := by
            unfold mollify; exact integral_congr_ae (hz_ae.mono fun z hz => by dsimp only at hz ⊢; rw [hz])
          rw [h1]; exact mollify_rescale_eq ker hh hr (cfg.centers i0) (w (r ^ 2 * s)).1 y
        have hae_int : (fun y : Space3 =>
            -inner ℝ (z_rep s y) (timeDerivVec η s y + laplacianVec (fun z => η (s, z)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η (s, z) i) y
            - p_sc s y * divVec (fun z => η (s, z)) y) =ᵐ[volume]
          fun y => r ^ (3 - 2 * a) *
            (-inner ℝ ((w (r ^ 2 * s)).1 (cfg.centers i0 + r • y))
                (timeDerivVec η_orig (r ^ 2 * s) (cfg.centers i0 + r • y) +
                 laplacianVec (fun z => η_orig (r ^ 2 * s, z)) (cfg.centers i0 + r • y))
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w (r ^ 2 * s)).1 (cfg.centers i0 + r • y)) (mollify ker h (w (r ^ 2 * s)).1 (cfg.centers i0 + r • y)) i k
                    + outerProd ((w (r ^ 2 * s)).1 (cfg.centers i0 + r • y)) (multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)) i k
                    + outerProd (multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y)) ((w (r ^ 2 * s)).1 (cfg.centers i0 + r • y)) i k
                    + multiDefectTensor c θ cfg b (r ^ 2 * s) (cfg.centers i0 + r • y) i k) *
                    partialDerivScalar k (fun z => η_orig (r ^ 2 * s, z) i) (cfg.centers i0 + r • y)
              - p_raw (r ^ 2 * s) (cfg.centers i0 + r • y) * divVec (fun z => η_orig (r ^ 2 * s, z)) (cfg.centers i0 + r • y)) := by
          filter_upwards [hz_ae] with y hy
          dsimp only [B_sc, G_sc, V_sc, D_sc, p_sc, outerProd]
          rw [hy, hmoll_eq y, htd s y, hlap s y, hdiv s y, ← smul_add, real_inner_smul_left, real_inner_smul_right]
          have hp1 : r ^ (1 - 2 * a) = r ^ (3 - 2 * a) * (r ^ 2)⁻¹ := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]; congr 1; norm_num; ring
          have hp2 : r ^ (2 * a) * (r ^ (1 - 2 * a) * r ^ (1 - 2 * a)) = r ^ (3 - 2 * a) * r⁻¹ := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
          have hp3 : r ^ (1 - 2 * a) * r = r ^ (3 - 2 * a) * r⁻¹ := by
            conv_lhs => arg 2; rw [← Real.rpow_one r]
            rw [← Real.rpow_add hr, ← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
          have hp4 : r ^ (2 - 2 * a) = r ^ (3 - 2 * a) * r⁻¹ := by
            rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
          simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          rw [hpd s y 0 0, hpd s y 0 1, hpd s y 0 2, hpd s y 1 0, hpd s y 1 1, hpd s y 1 2, hpd s y 2 0, hpd s y 2 1, hpd s y 2 2]
          rw [hp1, hp4]
          have hp2' : r ^ (2 * a) * (r ^ (3 - 2 * a) * (r ^ 2)⁻¹ * (r ^ (3 - 2 * a) * (r ^ 2)⁻¹)) = r ^ (3 - 2 * a) * r⁻¹ := by
            rw [← hp1]; exact hp2
          have hp3' : r ^ (3 - 2 * a) * (r ^ 2)⁻¹ * r = r ^ (3 - 2 * a) * r⁻¹ := by
            rw [← hp1]; exact hp3
          have hlin_sum : ∀ A1 A2 A3 A4 A5 A6 A7 B1 : ℝ,
              (r ^ (2 * a) * ((r ^ (3 - 2 * a) * (r ^ 2)⁻¹ * A1) * (r ^ (3 - 2 * a) * (r ^ 2)⁻¹ * A2)) +
                ((r ^ (3 - 2 * a) * (r ^ 2)⁻¹ * A3) * (r * A4) +
                 (r * A5) * (r ^ (3 - 2 * a) * (r ^ 2)⁻¹ * A6) +
                 r ^ (3 - 2 * a) * r⁻¹ * A7)) * B1 =
              r ^ (3 - 2 * a) * ((A1 * A2 + A3 * A4 + A5 * A6 + A7) * (r⁻¹ * B1)) := fun A1 A2 A3 A4 A5 A6 A7 B1 => by
            calc _ = (r ^ (2 * a) * (r ^ (3 - 2 * a) * (r ^ 2)⁻¹ * (r ^ (3 - 2 * a) * (r ^ 2)⁻¹))) * (A1 * A2 * B1) +
                  (r ^ (3 - 2 * a) * (r ^ 2)⁻¹ * r) * ((A3 * A4 + A5 * A6) * B1) +
                  (r ^ (3 - 2 * a) * r⁻¹) * (A7 * B1) := by ring
              _ = (r ^ (3 - 2 * a) * r⁻¹) * (A1 * A2 * B1) + (r ^ (3 - 2 * a) * r⁻¹) * ((A3 * A4 + A5 * A6) * B1) +
                  (r ^ (3 - 2 * a) * r⁻¹) * (A7 * B1) := by rw [hp2', hp3']
              _ = _ := by ring
          simp only [hlin_sum]; ring
        rw [integral_congr_ae hae_int, integral_const_mul,
          space3_smul_integral r hr (fun z =>
            (-inner ℝ ((w (r ^ 2 * s)).1 (cfg.centers i0 + z))
                (timeDerivVec η_orig (r ^ 2 * s) (cfg.centers i0 + z) +
                 laplacianVec (fun y => η_orig (r ^ 2 * s, y)) (cfg.centers i0 + z))
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w (r ^ 2 * s)).1 (cfg.centers i0 + z)) (mollify ker h (w (r ^ 2 * s)).1 (cfg.centers i0 + z)) i k
                    + outerProd ((w (r ^ 2 * s)).1 (cfg.centers i0 + z)) (multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + z)) i k
                    + outerProd (multiApproxProfile c θ cfg b (r ^ 2 * s) (cfg.centers i0 + z)) ((w (r ^ 2 * s)).1 (cfg.centers i0 + z)) i k
                    + multiDefectTensor c θ cfg b (r ^ 2 * s) (cfg.centers i0 + z) i k) *
                    partialDerivScalar k (fun y => η_orig (r ^ 2 * s, y) i) (cfg.centers i0 + z)
              - p_raw (r ^ 2 * s) (cfg.centers i0 + z) * divVec (fun y => η_orig (r ^ 2 * s, y)) (cfg.centers i0 + z))),
          smul_eq_mul,
          integral_add_left_eq_self (fun x =>
            (-inner ℝ ((w (r ^ 2 * s)).1 x)
                (timeDerivVec η_orig (r ^ 2 * s) x + laplacianVec (fun y => η_orig (r ^ 2 * s, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w (r ^ 2 * s)).1 x) (mollify ker h (w (r ^ 2 * s)).1 x) i k
                    + outerProd ((w (r ^ 2 * s)).1 x) (multiApproxProfile c θ cfg b (r ^ 2 * s) x) i k
                    + outerProd (multiApproxProfile c θ cfg b (r ^ 2 * s) x) ((w (r ^ 2 * s)).1 x) i k
                    + multiDefectTensor c θ cfg b (r ^ 2 * s) x i k) *
                    partialDerivScalar k (fun y => η_orig (r ^ 2 * s, y) i) x
              - p_raw (r ^ 2 * s) x * divVec (fun y => η_orig (r ^ 2 * s, y)) x)) (cfg.centers i0)]
      rw [setIntegral_congr_fun measurableSet_Ioo hslice, integral_const_mul, integral_const_mul,
        integral_Ioo_rescale_eq (σ := σ) (S := S) hr (fun q => ∫ x : Space3,
            (-inner ℝ ((w q).1 x) (timeDerivVec η_orig q x + laplacianVec (fun y => η_orig (q, y)) x)
              - ∑ i : Fin 3, ∑ k : Fin 3,
                  (outerProd ((w q).1 x) (mollify ker h (w q).1 x) i k
                    + outerProd ((w q).1 x) (multiApproxProfile c θ cfg b q x) i k
                    + outerProd (multiApproxProfile c θ cfg b q x) ((w q).1 x) i k
                    + multiDefectTensor c θ cfg b q x i k) *
                    partialDerivScalar k (fun y => η_orig (q, y) i) x
              - p_raw q x * divVec (fun y => η_orig (q, y)) x)), smul_eq_mul,
        show r ^ 2 * σ = ε by dsimp [σ]; exact mul_div_cancel₀ _ hr2.ne',
        show r ^ 2 * S = t by dsimp [S]; exact mul_div_cancel₀ _ hr2.ne']
      have hpow : r ^ (3 - 2 * a) * (r ^ (-(3 : ℝ)) * (r ^ 2)⁻¹) = r ^ (-(2 * a + 2)) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 1; norm_num; ring
      rw [← mul_assoc, ← mul_assoc, mul_assoc (r ^ (3 - 2 * a)), hpow]
    rw [hscale_eq, horig_t, mul_zero]
  -- Riesz decomposition of `p_sc` via `ns.pressure_eq_riesz` and `ns.rieszPressure_add`.
  have hp_sc_riesz : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)),
      p_sc s =ᵐ[volume] fun y => ns.rieszPressure (B_sc s) y + ns.rieszPressure (G_sc s) y := by
    have hdist_zH : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
        ∫ s in Set.Ioo σ S, ∫ y : Space3,
          (-inner ℝ ((zH s).1 y) (timeDerivVec η s y + laplacianVec (fun z => η (s, z)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3, (B_sc s y i k + G_sc s y i k) * partialDerivScalar k (fun z => η (s, z) i) y
            - p_sc s y * divVec (fun z => η (s, z)) y) = 0 := by
      intro η h1 h2 h3
      rw [← hdist_sc η h1 h2 h3]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_congr_ae ?_
      filter_upwards [hz_rep_ae s (Set.Ioo_subset_Icc_self hs)] with y hy; rw [hy]
    have hpeq := ns.pressure_eq_riesz σ S zH (fun s y i k => B_sc s y i k + G_sc s y i k) p_sc hσS
      (fun i k => (hB_sc_mem i k).add (hG_sc_mem i k)) hp_sc_mem hdist_zH
    have hB_sl : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i k : Fin 3, MemLp (fun y : Space3 => B_sc s y i k) 2 volume := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
      have hsq := (memLp_two_iff_integrable_sq (hB_sc_mem i k).aestronglyMeasurable).mp (hB_sc_mem i k)
      filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
        ae_slice_aestronglyMeasurable (f := fun s y => B_sc s y i k) (hB_sc_mem i k).aestronglyMeasurable] with s hs_int hs_m
      exact (memLp_two_iff_integrable_sq hs_m).mpr hs_int
    have hG_sl : ∀ᵐ s ∂(volume.restrict (Set.Ioo σ S)), ∀ i k : Fin 3, MemLp (fun y : Space3 => G_sc s y i k) 2 volume := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
      have hsq := (memLp_two_iff_integrable_sq (hG_sc_mem i k).aestronglyMeasurable).mp (hG_sc_mem i k)
      filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
        ae_slice_aestronglyMeasurable (f := fun s y => G_sc s y i k) (hG_sc_mem i k).aestronglyMeasurable] with s hs_int hs_m
      exact (memLp_two_iff_integrable_sq hs_m).mpr hs_int
    filter_upwards [hpeq, hB_sl, hG_sl] with s hs hBs hGs
    exact hs.trans (ns.rieszPressure_add (B_sc s) (G_sc s) (fun i k => Or.inl (hBs i k)) (fun i k => Or.inl (hGs i k)))
  -- Local energy identity via `ns.parabolic_local_energy_identity` on `(zH, gradZ, B_drift, G_sc, p_sc)`.
  have hlei : ∀ φ : ℝ × Space3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ s ∈ Set.Icc σ S,
        ((1 / 2 : ℝ) * ∫ y : Space3, φ (s, y) * ‖z_rep s y‖ ^ 2) +
          (∫ q in Set.Ioo σ s, ∫ y : Space3, φ (q, y) * gradNormSq gradZ q y) =
        ((1 / 2 : ℝ) * ∫ y : Space3, φ (σ, y) * ‖z_rep σ y‖ ^ 2) +
          (∫ q in Set.Ioo σ s, ∫ y : Space3,
            ((1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
                (timeDerivScalar φ q y + laplacianScalar (fun z => φ (q, z)) y
                  + inner ℝ (r ^ (2 * a) • mollify ker (h / r) (z_rep q) y) (gradScalar (fun z => φ (q, z)) y))
              + ∑ i : Fin 3, ∑ k : Fin 3,
                  G_sc q y i k * (φ (q, y) * (gradZ q y k) i +
                    (z_rep q y i) * partialDerivScalar k (fun z => φ (q, z)) y)
              + p_sc q y * inner ℝ (z_rep q y) (gradScalar (fun z => φ (q, z)) y))) := by
    have hdist_lei : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
        ∫ s in Set.Ioo σ S, ∫ y : Space3,
          (-inner ℝ ((zH s).1 y) (timeDerivVec η s y + laplacianVec (fun z => η (s, z)) y)
            - ∑ i : Fin 3, ∑ k : Fin 3,
                (outerProd ((zH s).1 y) (B_drift s y) i k + G_sc s y i k) *
                  partialDerivScalar k (fun z => η (s, z) i) y
            - p_sc s y * divVec (fun z => η (s, z)) y) = 0 := by
      intro η h1 h2 h3
      rw [← hdist_sc η h1 h2 h3]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_congr_ae ?_
      filter_upwards [hz_rep_ae s (Set.Ioo_subset_Icc_self hs)] with y hy
      rw [hy]; congr 2; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1; dsimp [B_sc, B_drift, outerProd]; rw [hy]; ring
    have hraw := ns.parabolic_local_energy_identity σ S zH gradZ B_drift G_sc p_sc hσS
      hzH_cont hgradZ_mem hgradZ_weak_zH hB_drift_meas hB_drift_bd hB_drift_div hG_sc_mem hp_sc_mem hdist_lei
    intro φ hφ_sm hφ_supp s hs
    have h1 := hraw φ hφ_sm hφ_supp s hs
    have heq_s : ∫ y : Space3, φ (s, y) * ‖z_rep s y‖ ^ 2 = ∫ y : Space3, φ (s, y) * ‖(zH s).1 y‖ ^ 2 :=
      integral_congr_ae ((hz_rep_ae s hs).mono fun y hy => by dsimp only at hy ⊢; rw [hy])
    have heq_σ : ∫ y : Space3, φ (σ, y) * ‖z_rep σ y‖ ^ 2 = ∫ y : Space3, φ (σ, y) * ‖(zH σ).1 y‖ ^ 2 :=
      integral_congr_ae ((hz_rep_ae σ (Set.left_mem_Icc.mpr hσS.le)).mono fun y hy => by dsimp only at hy ⊢; rw [hy])
    have heq_rhs : ∫ q in Set.Ioo σ s, ∫ y : Space3,
          ((1 / 2 : ℝ) * ‖z_rep q y‖ ^ 2 *
              (timeDerivScalar φ q y + laplacianScalar (fun z => φ (q, z)) y
                + inner ℝ (r ^ (2 * a) • mollify ker (h / r) (z_rep q) y) (gradScalar (fun z => φ (q, z)) y))
            + ∑ i : Fin 3, ∑ k : Fin 3,
                G_sc q y i k * (φ (q, y) * (gradZ q y k) i +
                  (z_rep q y i) * partialDerivScalar k (fun z => φ (q, z)) y)
            + p_sc q y * inner ℝ (z_rep q y) (gradScalar (fun z => φ (q, z)) y)) =
        ∫ q in Set.Ioo σ s, ∫ y : Space3,
          ((1 / 2 : ℝ) * ‖(zH q).1 y‖ ^ 2 *
              (timeDerivScalar φ q y + laplacianScalar (fun z => φ (q, z)) y
                + inner ℝ (B_drift q y) (gradScalar (fun z => φ (q, z)) y))
            + ∑ i : Fin 3, ∑ k : Fin 3,
                G_sc q y i k * (φ (q, y) * (gradZ q y k) i +
                  ((zH q).1 y i) * partialDerivScalar k (fun z => φ (q, z)) y)
            + p_sc q y * inner ℝ ((zH q).1 y) (gradScalar (fun z => φ (q, z)) y)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun q hq => integral_congr_ae ?_
      have hq_mem : q ∈ Set.Icc σ S := ⟨hq.1.le, le_trans hq.2.le hs.2⟩
      filter_upwards [hz_rep_ae q hq_mem] with y hy
      rw [hy]
    rw [heq_s, heq_σ, heq_rhs]; exact h1
  exact ⟨hzH_cont, hz_rep_mem, hz_rep_ae, hgradZ_mem, hgradZ_weak, hE_eq, hz_ball_bd, hgrad_ball_bd,
    hG_sc_mem, hG_interval_bd, hD_interval_bd, hp_sc_mem, hdist_sc, hp_sc_riesz, hlei⟩

end NavierStokesPrevalence
