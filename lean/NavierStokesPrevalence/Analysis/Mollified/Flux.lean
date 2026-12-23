-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Mollified.Linear
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The flux of the mollified equations, with a cutoff at large norm -/

/-- The factor `M / max(M, ‖u‖)` that retracts the energy space to the ball of radius `M`. -/
noncomputable def cut (M : ℝ) (u : EnergySpace) : ℝ := M / max M ‖u‖

/-- The mollified transporting field, retracted. -/
noncomputable def drift (ker : MollifierKernel) (h M : ℝ) (w : ℝ → EnergySpace) (t : ℝ) (x : Space3) : Space3 :=
  (cut M (w t)) ^ 2 • mollify ker h (w t).1 x

/-- The part of the flux without the mollified field. -/
noncomputable def linFlux (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (w : ℝ → EnergySpace)
    (t : ℝ) (x : Space3) (i k : Fin 3) : ℝ :=
  outerProd ((w t).1 x) (V t x) i k + outerProd (V t x) ((w t).1 x) i k + D t x i k

/-- The whole flux with the cutoff. -/
noncomputable def fluxM (ker : MollifierKernel) (h M : ℝ) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (w : ℝ → EnergySpace) (t : ℝ) (x : Space3) (i k : Fin 3) : ℝ :=
  outerProd ((w t).1 x) (drift ker h M w t x) i k + linFlux V D w t x i k

/-! ## The retraction -/

lemma cut_nonneg {M : ℝ} (hM : 0 < M) (u : EnergySpace) : 0 ≤ cut M u :=
  div_nonneg hM.le (hM.le.trans (le_max_left _ _))

lemma cut_le_one {M : ℝ} (hM : 0 < M) (u : EnergySpace) : cut M u ≤ 1 :=
  (div_le_one (lt_max_of_lt_left hM)).2 (le_max_left _ _)

lemma cut_eq_one {M : ℝ} (hM : 0 < M) {u : EnergySpace} (hu : ‖u‖ ≤ M) : cut M u = 1 := by
  rw [cut, max_eq_left hu, div_self hM.ne']

lemma norm_cut_smul_le {M : ℝ} (hM : 0 < M) (u : EnergySpace) : ‖cut M u • u‖ ≤ M := by
  have hm : 0 < max M ‖u‖ := lt_max_of_lt_left hM
  rw [norm_smul, Real.norm_of_nonneg (cut_nonneg hM u), cut, div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM.le

lemma norm_cut_sub_le {M : ℝ} (hM : 0 < M) (u v : EnergySpace) : ‖cut M u • u - cut M v • v‖ ≤ 2 * ‖u - v‖ := by
  have hu : 0 < max M ‖u‖ := lt_max_of_lt_left hM
  have hv : 0 < max M ‖v‖ := lt_max_of_lt_left hM
  have h1 : cut M u • u - cut M v • v = cut M u • (u - v) + (cut M u - cut M v) • v := by
    module
  have h2 : |cut M u - cut M v| * ‖v‖ ≤ ‖u - v‖ := by
    have h3 : cut M u - cut M v = M * (max M ‖v‖ - max M ‖u‖) / (max M ‖u‖ * max M ‖v‖) := by
      unfold cut; field_simp
    have h4 : |max M ‖v‖ - max M ‖u‖| ≤ ‖u - v‖ := by
      calc |max M ‖v‖ - max M ‖u‖| ≤ |‖v‖ - ‖u‖| := by
            simpa [max_comm M] using abs_max_sub_max_le_abs ‖v‖ ‖u‖ M
        _ ≤ ‖v - u‖ := abs_norm_sub_norm_le _ _
        _ = ‖u - v‖ := norm_sub_rev _ _
    rw [h3, abs_div, abs_mul, abs_of_pos hM, abs_of_pos (mul_pos hu hv), div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos hu hv)]
    have h5 : M * |max M ‖v‖ - max M ‖u‖| ≤ max M ‖u‖ * ‖u - v‖ :=
      mul_le_mul (le_max_left _ _) h4 (abs_nonneg _) hu.le
    calc M * |max M ‖v‖ - max M ‖u‖| * ‖v‖ ≤ max M ‖u‖ * ‖u - v‖ * max M ‖v‖ :=
          mul_le_mul h5 (le_max_right _ _) (norm_nonneg _) (by positivity)
      _ = ‖u - v‖ * (max M ‖u‖ * max M ‖v‖) := by ring
  rw [h1]
  calc ‖cut M u • (u - v) + (cut M u - cut M v) • v‖ ≤ ‖cut M u • (u - v)‖ + ‖(cut M u - cut M v) • v‖ := norm_add_le _ _
    _ = cut M u * ‖u - v‖ + |cut M u - cut M v| * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (cut_nonneg hM u), Real.norm_eq_abs]
    _ ≤ 1 * ‖u - v‖ + ‖u - v‖ := add_le_add (mul_le_mul_of_nonneg_right (cut_le_one hM u) (norm_nonneg _)) h2
    _ = 2 * ‖u - v‖ := by ring

variable {a b : ℝ}

lemma continuousOn_cut {M : ℝ} (hM : 0 < M) {s : Set ℝ} {w : ℝ → EnergySpace} (hw : ContinuousOn w s) :
    ContinuousOn (fun t => cut M (w t)) s :=
  continuousOn_const.div (continuousOn_const.sup hw.norm) fun _ _ => (lt_max_of_lt_left hM).ne'

/-! ## Pointwise algebra -/

lemma tensor_diff_le (u u' B B' : Space3) :
    ∑ i : Fin 3, ∑ k : Fin 3, (u i * B k - u' i * B' k) ^ 2 ≤ 2 * ‖u - u'‖ ^ 2 * ‖B‖ ^ 2 + 2 * ‖u'‖ ^ 2 * ‖B - B'‖ ^ 2 := by
  have h1 : 2 * ‖u - u'‖ ^ 2 * ‖B‖ ^ 2 + 2 * ‖u'‖ ^ 2 * ‖B - B'‖ ^ 2 =
      ∑ i : Fin 3, ∑ k : Fin 3, (2 * ((u i - u' i) * B k) ^ 2 + 2 * (u' i * (B k - B' k)) ^ 2) := by
    simp only [norm_sq_eq_sum, PiLp.sub_apply, Fin.sum_univ_three]
    ring
  rw [h1]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  nlinarith [sq_nonneg ((u i - u' i) * B k - u' i * (B k - B' k))]

lemma tensor_sym_le (z V : Space3) :
    ∑ i : Fin 3, ∑ k : Fin 3, (z i * V k + V i * z k) ^ 2 ≤ 4 * ‖V‖ ^ 2 * ‖z‖ ^ 2 := by
  have h1 : 4 * ‖V‖ ^ 2 * ‖z‖ ^ 2 =
      ∑ i : Fin 3, ∑ k : Fin 3, (2 * (z i * V k) ^ 2 + 2 * (V i * z k) ^ 2) := by
    simp only [norm_sq_eq_sum, Fin.sum_univ_three]
    ring
  rw [h1]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  nlinarith [sq_nonneg (z i * V k - V i * z k)]

lemma tensor_add_le (X Y : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ k : Fin 3, (X i k + Y i k) ^ 2 ≤
      2 * ∑ i : Fin 3, ∑ k : Fin 3, (X i k) ^ 2 + 2 * ∑ i : Fin 3, ∑ k : Fin 3, (Y i k) ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  nlinarith [sq_nonneg (X i k - Y i k)]

lemma integral_three (α β γ : ℝ) (u v z : EnergySpace) :
    ∫ x : Space3, (α * ‖u.1 x‖ ^ 2 + β * ‖v.1 x‖ ^ 2 + γ * ‖z.1 x‖ ^ 2) = α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 + γ * ‖z‖ ^ 2 := by
  have h1 := (integrable_norm_sq u).const_mul α
  have h2 := (integrable_norm_sq v).const_mul β
  have h3 := (integrable_norm_sq z).const_mul γ
  have e1 : ∫ x : Space3, (α * ‖u.1 x‖ ^ 2 + β * ‖v.1 x‖ ^ 2 + γ * ‖z.1 x‖ ^ 2) =
      (∫ x : Space3, (α * ‖u.1 x‖ ^ 2 + β * ‖v.1 x‖ ^ 2)) + ∫ x : Space3, γ * ‖z.1 x‖ ^ 2 := integral_add (h1.add h2) h3
  have e2 : ∫ x : Space3, (α * ‖u.1 x‖ ^ 2 + β * ‖v.1 x‖ ^ 2) =
      (∫ x : Space3, α * ‖u.1 x‖ ^ 2) + ∫ x : Space3, β * ‖v.1 x‖ ^ 2 := integral_add h1 h2
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, ← energy_norm_sq, ← energy_norm_sq,
    ← energy_norm_sq]

/-! ## Measurability -/

section
variable {ker : MollifierKernel} {h M CV : ℝ} {V : ℝ → Space3 → Space3} {D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ}
  {w w' : ℝ → EnergySpace}

lemma JM.bdd_coord (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV) (k : Fin 3) : JM a b ∞ (fun t x => V t x k) :=
  JM.of_bdd (C := CV) ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hVm) fun t ht x => by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans (hVb t (Set.Ioo_subset_Icc_self ht) x)

lemma JM.linFlux (hab : a < b) (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm a b))
    (hw : ContinuousOn w (Set.Icc a b)) (i k : Fin 3) :
    JM a b 2 (fun t x => Mollified.linFlux V D w t x i k) :=
  ((JM.mul (r := 2) (JM.curve hab hw i) (JM.bdd_coord hVm hVb k)).add
    (JM.mul (r := 2) (JM.bdd_coord hVm hVb i) (JM.curve hab hw k))).add
    (JM.of_memLp (f := fun t x => D t x i k) (hD i k))

lemma JM.drift (hh : 0 < h) (hM : 0 < M) (hw : ContinuousOn w (Set.Icc a b)) (k : Fin 3) :
    JM a b ∞ (fun t x => Mollified.drift ker h M w t x k) :=
  JM.time_mul ((continuousOn_cut hM hw).pow 2) (JM.mollify ker hh hw k)

lemma JM.fluxM (hab : a < b) (hh : 0 < h) (hM : 0 < M)
    (hVm : AEStronglyMeasurable (fun tx : ℝ × Space3 => V tx.1 tx.2) (stm a b))
    (hVb : ∀ t ∈ Set.Icc a b, ∀ x, ‖V t x‖ ≤ CV)
    (hD : ∀ i k : Fin 3, MemLp (fun tx : ℝ × Space3 => D tx.1 tx.2 i k) 2 (stm a b))
    (hw : ContinuousOn w (Set.Icc a b)) (i k : Fin 3) :
    JM a b 2 (fun t x => Mollified.fluxM ker h M V D w t x i k) :=
  (JM.mul (r := 2) (JM.curve hab hw i) (JM.drift hh hM hw k)).add (JM.linFlux hab hVm hVb hD hw i k)

lemma continuousOn_drift (hh : 0 < h) (hM : 0 < M) (hw : ContinuousOn w (Set.Icc a b)) :
    ContinuousOn (fun tx : ℝ × Space3 => drift ker h M w tx.1 tx.2) (Set.Icc a b ×ˢ (Set.univ : Set Space3)) :=
  (((continuousOn_cut hM hw).pow 2).comp continuousOn_fst fun _ htx => htx.1).smul (continuousOn_mollify ker hh hw)

lemma aestronglyMeasurable_drift (hh : 0 < h) (hM : 0 < M) (hw : ContinuousOn w (Set.Icc a b)) :
    AEStronglyMeasurable (fun tx : ℝ × Space3 => drift ker h M w tx.1 tx.2) (stm a b) := by
  have h2 : (stm a b) = (volume.prod volume).restrict (Set.Ioo a b ×ˢ (Set.univ : Set Space3)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h2]
  exact ((continuousOn_drift hh hM hw).mono (Set.prod_mono Set.Ioo_subset_Icc_self le_rfl)).aestronglyMeasurable
    (measurableSet_Ioo.prod MeasurableSet.univ)

lemma exists_drift_bound (hh : 0 < h) (hM : 0 < M) (hw : ContinuousOn w (Set.Icc a b)) :
    ∃ C, ∀ t ∈ Set.Icc a b, ∀ x, ‖drift ker h M w t x‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := norm_mollify_le_const_mul_norm ker hh
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine ⟨C * N, fun t ht x => ?_⟩
  have h1 : (cut M (w t)) ^ 2 ≤ 1 := pow_le_one₀ (cut_nonneg hM _) (cut_le_one hM _)
  rw [drift, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  calc (cut M (w t)) ^ 2 * ‖mollify ker h (w t).1 x‖ ≤ 1 * (C * ‖(w t).1‖) :=
        mul_le_mul h1 (hbd _ _) (norm_nonneg _) zero_le_one
    _ ≤ C * N := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hN t ht) hC.le

lemma drift_div_free (hh : 0 < h) (t : ℝ) (φ : Space3 → ℝ) (hφ : IsSmoothCompactScalar φ) :
    ∫ x : Space3, inner ℝ (drift ker h M w t x) (gradScalar φ x) = 0 := by
  simp only [drift, real_inner_smul_left, integral_const_mul]
  rw [isWeaklyDivFree_mollify ker hh (w t) φ hφ, mul_zero]

/-! ## Bounds for the flux -/

/-- The Lipschitz bound of the flux on a time slice. -/
lemma exists_flux_lipschitz (ker : MollifierKernel) (hh : 0 < h) (hM : 0 < M) (CV : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ) (w w' : ℝ → EnergySpace) (t : ℝ),
      (∀ x, ‖V t x‖ ≤ CV) →
      ∫ x : Space3, tensorNormSq (fun i k => fluxM ker h M V D w t x i k - fluxM ker h M V D w' t x i k) ≤
        K * ‖w t - w' t‖ ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := norm_mollify_le_const_mul_norm ker hh
  refine ⟨32 * C ^ 2 * M ^ 2 + 8 * CV ^ 2, by positivity, fun V D w w' t hV => ?_⟩
  set u := w t
  set u' := w' t
  set c := cut M u
  set c' := cut M u'
  have hn : ‖c • u - c' • u'‖ ^ 2 ≤ 4 * ‖u - u'‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_cut_sub_le hM u u') 2
    calc _ ≤ (2 * ‖u - u'‖) ^ 2 := this
      _ = _ := by ring
  have hn' : ‖c' • u'‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_cut_smul_le hM u') 2
  let R : Space3 → ℝ := fun x => 4 * C ^ 2 * M ^ 2 * ‖(c • u - c' • u').1 x‖ ^ 2 +
    4 * C ^ 2 * ‖c • u - c' • u'‖ ^ 2 * ‖(c' • u').1 x‖ ^ 2 + 8 * CV ^ 2 * ‖(u - u').1 x‖ ^ 2
  have hR : Integrable R := (((integrable_norm_sq _).const_mul _).add ((integrable_norm_sq _).const_mul _)).add
    ((integrable_norm_sq _).const_mul _)
  have hRi : ∫ x, R x = 4 * C ^ 2 * M ^ 2 * ‖c • u - c' • u'‖ ^ 2 +
      4 * C ^ 2 * ‖c • u - c' • u'‖ ^ 2 * ‖c' • u'‖ ^ 2 + 8 * CV ^ 2 * ‖u - u'‖ ^ 2 :=
    integral_three _ _ _ _ _ _
  have hpt : ∀ᵐ x : Space3, tensorNormSq (fun i k => fluxM ker h M V D w t x i k - fluxM ker h M V D w' t x i k) ≤ R x := by
    filter_upwards [Lp.coeFn_sub (c • u).1 (c' • u').1, Lp.coeFn_smul c u.1, Lp.coeFn_smul c' u'.1, Lp.coeFn_sub u.1 u'.1]
      with x h1 h2 h3 h4
    have e1 : (c • u - c' • u').1 x = (c • u).1 x - (c' • u').1 x := h1
    have e2 : (c • u).1 x = c • u.1 x := h2
    have e3 : (c' • u').1 x = c' • u'.1 x := h3
    have e4 : (u - u').1 x = u.1 x - u'.1 x := h4
    have hB : ‖mollify ker h (c • u).1 x‖ ^ 2 ≤ C ^ 2 * M ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((hbd _ _).trans (mul_le_mul_of_nonneg_left (norm_cut_smul_le hM u) hC.le)) 2
    have hBB : ‖mollify ker h (c • u).1 x - mollify ker h (c' • u').1 x‖ ^ 2 ≤ C ^ 2 * ‖c • u - c' • u'‖ ^ 2 := by
      rw [← mollify_energy_sub ker hh, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd _ _) 2
    have hVs : ‖V t x‖ ^ 2 ≤ CV ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hV x) 2
    have s1 : ∀ i k, fluxM ker h M V D w t x i k - fluxM ker h M V D w' t x i k =
        ((c • u).1 x i * mollify ker h (c • u).1 x k - (c' • u').1 x i * mollify ker h (c' • u').1 x k) +
          ((u - u').1 x i * V t x k + V t x i * (u - u').1 x k) := by
      intro i k
      rw [mollify_energy_smul, mollify_energy_smul, e2, e3, e4]
      simp only [fluxM, linFlux, drift, outerProd, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    simp only [tensorNormSq, s1]
    refine (tensor_add_le _ _).trans ?_
    have t1 := tensor_diff_le ((c • u).1 x) ((c' • u').1 x) (mollify ker h (c • u).1 x) (mollify ker h (c' • u').1 x)
    have t2 := tensor_sym_le ((u - u').1 x) (V t x)
    rw [← e1] at t1
    have t3 : 2 * ‖(c • u - c' • u').1 x‖ ^ 2 * ‖mollify ker h (c • u).1 x‖ ^ 2 ≤
        2 * ‖(c • u - c' • u').1 x‖ ^ 2 * (C ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_left hB (by positivity)
    have t4 : 2 * ‖(c' • u').1 x‖ ^ 2 * ‖mollify ker h (c • u).1 x - mollify ker h (c' • u').1 x‖ ^ 2 ≤
        2 * ‖(c' • u').1 x‖ ^ 2 * (C ^ 2 * ‖c • u - c' • u'‖ ^ 2) := mul_le_mul_of_nonneg_left hBB (by positivity)
    have t5 : 4 * ‖V t x‖ ^ 2 * ‖(u - u').1 x‖ ^ 2 ≤ 4 * CV ^ 2 * ‖(u - u').1 x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    simp only [R]
    nlinarith
  calc _ ≤ ∫ x, R x := integral_mono_of_nonneg
        (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _) hR hpt
    _ = _ := hRi
    _ ≤ (32 * C ^ 2 * M ^ 2 + 8 * CV ^ 2) * ‖u - u'‖ ^ 2 := by
      have q1 : 4 * C ^ 2 * M ^ 2 * ‖c • u - c' • u'‖ ^ 2 ≤ 4 * C ^ 2 * M ^ 2 * (4 * ‖u - u'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      have q2 : 4 * C ^ 2 * ‖c • u - c' • u'‖ ^ 2 * ‖c' • u'‖ ^ 2 ≤ 4 * C ^ 2 * (4 * ‖u - u'‖ ^ 2) * M ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) hn' (sq_nonneg _) (by positivity)
      nlinarith

/-- The size of the part of the flux without the mollified field. -/
lemma tensorNormSq_linFlux_le {t : ℝ} {x : Space3} (hV : ‖V t x‖ ≤ CV) :
    tensorNormSq (linFlux V D w t x) ≤ 8 * CV ^ 2 * ‖(w t).1 x‖ ^ 2 + 2 * tensorNormSq (D t x) := by
  have h1 := tensor_add_le (fun i k => (w t).1 x i * V t x k + V t x i * (w t).1 x k) (D t x)
  have h2 := tensor_sym_le ((w t).1 x) (V t x)
  have hVs : ‖V t x‖ ^ 2 ≤ CV ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
  have h3 : 4 * ‖V t x‖ ^ 2 * ‖(w t).1 x‖ ^ 2 ≤ 4 * CV ^ 2 * ‖(w t).1 x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [tensorNormSq, linFlux, outerProd] at *
  linarith

end

end NavierStokesPrevalence.Mollified
