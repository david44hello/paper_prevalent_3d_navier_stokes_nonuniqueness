-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.LocalEnergy
public import NavierStokesPrevalence.Analysis.Interpolation
public import NavierStokesPrevalence.Analysis.Mollified.Uniqueness
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Mollified

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # The pure mollified equations on a half-line -/

variable {a b h : ℝ} {ker : MollifierKernel}

/-! ## Scalar tests -/

lemma timeDerivScalar_eq {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (tx : ℝ × Space3) :
    timeDerivScalar φ tx.1 tx.2 = fderiv ℝ φ tx (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, tx.2)) ((1 : ℝ), (0 : Space3)) tx.1 :=
    (hasDerivAt_id tx.1).prodMk (hasDerivAt_const tx.1 tx.2)
  have h2 := ((hφ.differentiable (by simp)) (tx.1, tx.2)).hasFDerivAt.comp_hasDerivAt tx.1 h1
  exact h2.deriv

lemma JM.scalar_time {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (q : ℝ≥0∞) :
    JM a b q (fun t x => timeDerivScalar φ t x) := by
  refine JM.of_continuous (f := fun t x => timeDerivScalar φ t x) ?_ ?_
  · simp only [timeDerivScalar_eq hφ]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space3))).continuous.comp (hφ.continuous_fderiv (by simp))
  · simp only [timeDerivScalar_eq hφ]
    exact (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × Space3 →L[ℝ] ℝ => L (1, 0)) rfl

lemma JM.scalar_partial {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (q : ℝ≥0∞) (k : Fin 3) :
    JM a b q (fun t x => partialDerivScalar k (fun y => φ (t, y)) x) :=
  JM.of_continuous (contDiff_partialDeriv_slice hφ k).continuous (hasCompactSupport_partialDeriv_slice hφ hs k)

lemma JM.scalar_laplacian {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (q : ℝ≥0∞) :
    JM a b q (fun t x => laplacianScalar (fun y => φ (t, y)) x) := by
  have h1 := JM.sum (a := a) (b := b) (p := q) Finset.univ
    (f := fun (k : Fin 3) t x => partialDerivScalar k (fun y => partialDerivScalar k (fun z => φ (t, z)) y) x) fun k _ =>
      JM.of_continuous (contDiff_partialDeriv_slice (contDiff_partialDeriv_slice hφ k) k).continuous
        (hasCompactSupport_partialDeriv_slice (contDiff_partialDeriv_slice hφ k)
          (hasCompactSupport_partialDeriv_slice hφ hs k) k)
  exact h1.congr (Eventually.of_forall fun t => Eventually.of_forall fun x => rfl)

lemma scalar_derivs_zero {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (h : ∀ x, (t, x) ∉ tsupport φ) (x : Space3) :
    φ (t, x) = 0 ∧ timeDerivScalar φ t x = 0 ∧ laplacianScalar (fun y => φ (t, y)) x = 0 ∧
      gradScalar (fun y => φ (t, y)) x = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport (h x), ?_, ?_, ?_⟩
  · have h1 := timeDerivScalar_eq hφ (t, x)
    rw [fderiv_of_notMem_tsupport ℝ (h x)] at h1
    simpa using h1
  · rw [slice_zero h]; exact laplacianScalar_zero x
  · rw [slice_zero h]
    ext i
    exact partialDerivScalar_const i 0 x

/-! ## Cubic integrability -/

lemma cube_le (r : ℝ) (hr : 0 ≤ r) : r ^ 3 ≤ r ^ 2 + r ^ ((10 : ℝ) / 3) := by
  rcases le_total r 1 with h1 | h1
  · have h2 : 0 ≤ r ^ ((10 : ℝ) / 3) := Real.rpow_nonneg hr _
    nlinarith [sq_nonneg r]
  · have h2 : r ^ 3 ≤ r ^ ((10 : ℝ) / 3) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    exact h2.trans (le_add_of_nonneg_left (sq_nonneg r))

/-- The cubic terms of a weak solution are integrable. -/
lemma JM.cubic (hab : a < b) {G : ℝ → Space3 → Fin 3 → Fin 3 → ℝ} {u : ℝ → EnergySpace} {g : ℝ → Space3 → Fin 3 → Space3}
    {p : ℝ → Space3 → ℝ} (hs : HeatSol a b G u g p) (k : Fin 3) :
    JM a b 1 (fun t x => ‖(u t).1 x‖ ^ 2 * (u t).1 x k) := by
  obtain ⟨v, hv, hvu⟩ := exists_joint_measurable_rep_of_continuousOn hab (u := fun t => (u t).1)
    (continuous_subtype_val.comp_continuousOn hs.cont)
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hs.cont
  obtain ⟨C, hC, hGN⟩ := exists_gagliardo_nirenberg_3d_global
  have h1 := (hGN a b (N ^ 2) (iter a b fun t x => NavierStokesPrevalence.gradNormSq g t x) u v g hab (sq_nonneg _)
    (iter_nonneg fun t x => Finset.sum_nonneg fun i _ => sq_nonneg _) hs.cont hv.aestronglyMeasurable hvu hs.grad_memLp
    hs.weak_grad (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hN t (Set.Ioo_subset_Icc_self ht)) 2) le_rfl).1
  have h2 : Integrable (fun tx : ℝ × Space3 => ‖v tx.1 tx.2‖ ^ ((10 : ℝ) / 3)) (stm a b) := by
    have h3 := h1.integrable_norm_rpow (by simp) (ENNReal.div_ne_top (by simp) (by simp))
    simpa using h3
  have h3 : Integrable (fun tx : ℝ × Space3 => ‖v tx.1 tx.2‖ ^ 2) (stm a b) := hv.norm.integrable_sq
  have hvm := hv.aestronglyMeasurable
  have h4 : Integrable (fun tx : ℝ × Space3 => ‖v tx.1 tx.2‖ ^ 2 * v tx.1 tx.2 k) (stm a b) := by
    refine (h3.add h2).mono' ((hvm.norm.pow 2).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hvm)) (Eventually.of_forall fun tx => ?_)
    have h5 : ‖v tx.1 tx.2 k‖ ≤ ‖v tx.1 tx.2‖ := PiLp.norm_apply_le _ k
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖v tx.1 tx.2‖ ^ 2 * ‖v tx.1 tx.2 k‖ ≤ ‖v tx.1 tx.2‖ ^ 2 * ‖v tx.1 tx.2‖ :=
          mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = ‖v tx.1 tx.2‖ ^ 3 := by ring
      _ ≤ _ := cube_le _ (norm_nonneg _)
  refine ⟨_, memLp_one_iff_integrable.2 h4, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  filter_upwards [hvu t (Set.Ioo_subset_Icc_self ht)] with x hx
  simp only [hx]

/-! ## The pure equations: `V = 0`, `D = 0` -/

/-- The flux `u ⊗ J_h u`. -/
noncomputable abbrev flux0 (ker : MollifierKernel) (h : ℝ) (u : ℝ → EnergySpace) : ℝ → Space3 → Fin 3 → Fin 3 → ℝ :=
  flux ker h (fun _ _ => 0) (fun _ _ _ _ => 0) u

lemma flux0_eq (u : ℝ → EnergySpace) (t : ℝ) (x : Space3) (i k : Fin 3) :
    flux0 ker h u t x i k = outerProd ((u t).1 x) (mollify ker h (u t).1 x) i k := by
  simp [flux0, flux, linFlux, outerProd]

lemma flux0_congr {u v : ℝ → EnergySpace} {t : ℝ} (huv : u t = v t) : flux0 ker h u t = flux0 ker h v t := by
  funext x i k
  rw [flux0_eq, flux0_eq, huv]

/-- A solution of the pure mollified equations on `[a, b]`. -/
structure PureSol (ker : MollifierKernel) (h a b : ℝ) (u : ℝ → EnergySpace) (g : ℝ → Space3 → Fin 3 → Space3)
    (p : ℝ → Space3 → ℝ) : Prop where
  sol : HeatSol a b (flux0 ker h u) u g p
  energy : EnergyEq a b (fun _ _ => 0) (fun _ _ _ _ => 0) u g

lemma PureSol.energy_eq {u : ℝ → EnergySpace} {g : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hs : PureSol ker h a b u g p) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖u t‖ ^ 2 + 2 * iter a t (fun t x => gradNormSq g t x) = ‖u a‖ ^ 2 := by
  have h1 := hs.energy t ht
  have h2 : iter a t (fun t x => ∑ i : Fin 3, ∑ k : Fin 3,
      linFlux (fun _ _ => 0) (fun _ _ _ _ => 0) u t x i k * (g t x k) i) = 0 := by
    simp [iter, linFlux, outerProd]
  rw [h2] at h1
  linarith

/-- The localized energy identity. -/
theorem PureSol.local_energy (hab : a < b) (hh : 0 < h) {u : ℝ → EnergySpace} {g : ℝ → Space3 → Fin 3 → Space3}
    {p : ℝ → Space3 → ℝ} (hs : PureSol ker h a b u g p) {φ : ℝ × Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ Set.Ioo a b ×ˢ (Set.univ : Set Space3)) :
    iter a b (fun t x => -(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq g t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
      iter a b (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ (mollify ker h (u t).1 x - (u t).1 x)
        (gradScalar (fun y => φ (t, y)) x)) := by
  have hsol := hs.sol
  have hbd : ∃ C_B : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : Space3, ‖mollify ker h (u t).1 x‖ ≤ C_B := by
    obtain ⟨C, hC, hbd⟩ := norm_mollify_le_const_mul_norm ker hh
    obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.cont
    exact ⟨C * N, fun t ht x => (hbd _ _).trans (mul_le_mul_of_nonneg_left (hN t ht) hC.le)⟩
  have hBm : AEStronglyMeasurable (fun tx : ℝ × Space3 => mollify ker h (u tx.1).1 tx.2) (stm a b) := by
    rw [stm_eq_restrict]
    exact ((continuousOn_mollify ker hh hsol.cont).mono (Set.prod_mono Set.Ioo_subset_Icc_self le_rfl)).aestronglyMeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have key := parabolic_local_energy_identity_proved a b u g (fun t x => mollify ker h (u t).1 x) (fun _ _ _ _ => 0) p hab
    hsol.cont hsol.grad_memLp hsol.weak_grad hBm hbd (fun t _ => isWeaklyDivFree_mollify ker hh (u t))
    (fun i k => MemLp.zero') hsol.pressure (fun η h1 h2 h3 => by
      have h4 := hsol.eq η h1 h2 h3
      simp only [flux0_eq] at h4
      simpa only [add_zero] using h4) φ hφ hφs b ⟨hab.le, le_rfl⟩
  have hza : ∀ x, φ (a, x) = 0 := fun x =>
    image_eq_zero_of_notMem_tsupport (notMem_tsupport_of_time hφt (fun h => lt_irrefl _ h.1) x)
  have hzb : ∀ x, φ (b, x) = 0 := fun x =>
    image_eq_zero_of_notMem_tsupport (notMem_tsupport_of_time hφt (fun h => lt_irrefl _ h.2) x)
  simp only [hza, hzb, zero_mul, integral_zero, mul_zero, zero_add, Finset.sum_const_zero, add_zero] at key
  -- the integrable pieces
  have ju := fun i => JM.curve hab hsol.cont i
  have ju2 := JM.curveNormSq hab hsol.cont
  have jd := fun k => JM.scalar_partial (a := a) (b := b) hφ hφs ∞ k
  have jE : JM a b 1 (fun t x => φ (t, x) * gradNormSq g t x) :=
    JM.mul (p := ∞) (q := 1) (JM.of_continuous hφ.continuous hφs) (JM.gradNormSq hsol.grad_memLp)
  have jA : JM a b 1 (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)) :=
    JM.mul (p := 1) (q := ∞) (ju2.const_mul _) ((JM.scalar_time hφ hφs ∞).add (JM.scalar_laplacian hφ hφs ∞))
  have hgs : ∀ t x k, gradScalar (fun y => φ (t, y)) x k = partialDerivScalar k (fun y => φ (t, y)) x := fun t x k => rfl
  have jQ : JM a b 1 (fun t x => p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) := by
    simp only [inner_eq_sum, hgs]
    exact JM.mul (p := 2) (q := 2) (JM.of_memLp hsol.pressure) (JM.sum _ fun k _ => JM.mul (p := 2) (q := ∞) (ju k) (jd k))
  have jR : JM a b 1 (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ (mollify ker h (u t).1 x) (gradScalar (fun y => φ (t, y)) x)) := by
    simp only [inner_eq_sum, hgs]
    exact JM.mul (p := 1) (q := ∞) (ju2.const_mul _)
      (JM.sum _ fun k _ => JM.mul (p := ∞) (q := ∞) (JM.mollify ker hh hsol.cont k) (jd k))
  have jS : JM a b 1 (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) := by
    have h1 : JM a b 1 (fun t x => ∑ k : Fin 3, (1 / 2 : ℝ) *
        ((‖(u t).1 x‖ ^ 2 * (u t).1 x k) * partialDerivScalar k (fun y => φ (t, y)) x)) :=
      JM.sum _ fun k _ => (JM.mul (p := 1) (q := ∞) (JM.cubic hab hsol k) (jd k)).const_mul _
    refine h1.congr (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_)
    simp only [inner_eq_sum, hgs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e1 : iter a b (fun t x => φ (t, x) * gradNormSq g t x) =
      iter a b (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)) +
        iter a b (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ (mollify ker h (u t).1 x) (gradScalar (fun y => φ (t, y)) x)) +
          iter a b (fun t x => p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) := by
    rw [← iter_add jA jR, ← iter_add (jA.add jR) jQ]
    simp only [iter, ← mul_add]
    exact key
  have e2 : iter a b (fun t x => -(1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)
        + gradNormSq g t x * φ (t, x)
        - ((1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 + p t x) * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) =
      iter a b (fun t x => φ (t, x) * gradNormSq g t x) -
        iter a b (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x)) -
          iter a b (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) -
            iter a b (fun t x => p t x * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) := by
    rw [← iter_sub jE jA, ← iter_sub (jE.sub jA) jS, ← iter_sub ((jE.sub jA).sub jS) jQ]
    refine iter_congr (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_)
    ring
  have e3 : iter a b (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ (mollify ker h (u t).1 x - (u t).1 x)
        (gradScalar (fun y => φ (t, y)) x)) =
      iter a b (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ (mollify ker h (u t).1 x) (gradScalar (fun y => φ (t, y)) x)) -
        iter a b (fun t x => (1 / 2 : ℝ) * ‖(u t).1 x‖ ^ 2 * inner ℝ ((u t).1 x) (gradScalar (fun y => φ (t, y)) x)) := by
    rw [← iter_sub jR jS]
    refine iter_congr (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_)
    simp only [inner_sub_left]
    ring
  rw [e2, e1, e3]
  ring

/-! ## Gluing -/

/-- One curve that solves the pure equations on every interval `[T₀, T₀ + N + 1]`. -/
theorem exists_pure_global (ker : MollifierKernel) (hh : 0 < h) (T₀ : ℝ) (u₀ : EnergySpace) :
    ∃ (u : ℝ → EnergySpace) (g : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ), u T₀ = u₀ ∧
      ∀ N : ℕ, PureSol ker h T₀ (T₀ + N + 1) u g p := by
  let c : ℕ → ℝ := fun N => T₀ + N + 1
  have hc : ∀ N, T₀ < c N := fun N => by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [c]; linarith
  have hcm : ∀ {n m : ℕ}, n ≤ m → c n ≤ c m := fun {n m} hnm => by
    have : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    simp only [c]; linarith
  have hVm : ∀ N, AEStronglyMeasurable (fun _ : ℝ × Space3 => (0 : Space3)) (stm T₀ (c N)) := fun N =>
    aestronglyMeasurable_const
  have hVb : ∀ N, ∀ t ∈ Set.Icc T₀ (c N), ∀ _ : Space3, ‖(0 : Space3)‖ ≤ (0 : ℝ) := fun N t _ _ => by simp
  have hD : ∀ N, ∀ _ _ : Fin 3, MemLp (fun _ : ℝ × Space3 => (0 : ℝ)) 2 (stm T₀ (c N)) := fun N _ _ => MemLp.zero'
  have hex := fun N => exists_solution (ker := ker) (V := fun _ _ => 0) (D := fun _ _ _ _ => 0) (hc N) hh (hVm N) (hVb N) (hD N) u₀
  choose w g p hs hz hp he using hex
  -- agreement on common intervals
  have hun : ∀ {n m : ℕ}, n ≤ m → (∀ t ∈ Set.Icc T₀ (c n), w n t = w m t) ∧
      (∀ᵐ tx ∂(stm T₀ (c n)), g n tx.1 tx.2 = g m tx.1 tx.2) ∧ ∀ᵐ tx ∂(stm T₀ (c n)), p n tx.1 tx.2 = p m tx.1 tx.2 := by
    intro n m hnm
    obtain ⟨h1, h2⟩ := unique_flux (hc n) hh (hVm n) (hVb n) (hD n) (hs n) ((hs m).mono (hcm hnm)) (he n)
      ((he m).mono (hcm hnm)) ((hz n).trans (hz m).symm)
    refine ⟨h1, h2, unique_pressure (hs n).pressure ((hs m).mono (hcm hnm)).pressure (hp n) ((hp m).mono (hcm hnm)) ?_⟩
    exact fun t ht => flux0_congr (ker := ker) (h := h) (h1 t (Set.Ioo_subset_Icc_self ht))
  let ν : ℝ → ℕ := fun t => ⌊t - T₀⌋₊
  have hν : ∀ t, t < c (ν t) := fun t => by
    have := Nat.lt_floor_add_one (t - T₀)
    simp only [c, ν]; linarith
  have hνN : ∀ {N : ℕ} {t : ℝ}, t ∈ Set.Ioo T₀ (c N) → ν t ≤ N := fun {N t} ht => by
    refine Nat.lt_succ_iff.1 ((Nat.floor_lt (sub_nonneg.2 ht.1.le)).2 ?_)
    have := ht.2
    simp only [c] at this
    push_cast; linarith
  -- the glued functions
  have hu : ∀ N, ∀ t ∈ Set.Icc T₀ (c N), w (ν t) t = w N t := fun N t ht => by
    rcases le_total (ν t) N with h1 | h1
    · exact (hun h1).1 t ⟨ht.1, (hν t).le⟩
    · exact ((hun h1).1 t ht).symm
  have hgl : ∀ N : ℕ, ∀ᵐ tx ∂(stm T₀ (c N)),
      g (ν tx.1) tx.1 tx.2 = g N tx.1 tx.2 ∧ p (ν tx.1) tx.1 tx.2 = p N tx.1 tx.2 := by
    intro N
    have h1 : ∀ n : ℕ, ∀ᵐ tx ∂((volume : Measure ℝ).prod (volume : Measure Space3)), n ≤ N → tx.1 ∈ Set.Ioo T₀ (c n) →
        g n tx.1 tx.2 = g N tx.1 tx.2 ∧ p n tx.1 tx.2 = p N tx.1 tx.2 := by
      intro n
      by_cases hn : n ≤ N
      · filter_upwards [ae_stm_iff.1 (hun hn).2.1, ae_stm_iff.1 (hun hn).2.2] with tx h2 h3 _ ht using ⟨h2 ht, h3 ht⟩
      · exact Eventually.of_forall fun tx h => absurd h hn
    rw [ae_stm_iff]
    filter_upwards [ae_all_iff.2 h1] with tx h2 ht
    exact h2 (ν tx.1) (hνN ht) ⟨ht.1, hν tx.1⟩
  refine ⟨fun t => w (ν t) t, fun t => g (ν t) t, fun t => p (ν t) t, ?_, fun N => ⟨?_, ?_⟩⟩
  · exact (hu 0 T₀ ⟨le_rfl, (hc 0).le⟩).trans (hz 0)
  · refine (hs N).congr' (hu N) ?_ ?_ fun t ht => ?_
    · filter_upwards [hgl N] with tx htx using htx.1
    · filter_upwards [hgl N] with tx htx using htx.2
    · exact flux0_congr (ker := ker) (h := h) (hu N t (Set.Ioo_subset_Icc_self ht))
  · intro s hs'
    have h1 := he N s hs'
    have h2 : iter T₀ s (fun t x => gradNormSq (fun t => g (ν t) t) t x) = iter T₀ s (fun t x => gradNormSq (g N) t x) := by
      refine iter_congr ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hs'.2) (ae_slices (hgl N))] with t ht
      filter_upwards [ht] with x hx
      have hx' : g (ν t) t x = g N t x := hx.1
      simp only [gradNormSq, hx']
    have h3 : ∀ (v : ℝ → EnergySpace) (f : ℝ → Space3 → Fin 3 → Space3), iter T₀ s (fun t x => ∑ i : Fin 3, ∑ k : Fin 3,
        linFlux (fun _ _ => 0) (fun _ _ _ _ => 0) v t x i k * (f t x k) i) = 0 := fun v f => by
      simp [iter, linFlux, outerProd]
    rw [h3] at h1 ⊢
    rw [h2]
    dsimp only
    rw [hu N s hs', hu N T₀ ⟨le_rfl, (hc N).le⟩]
    exact h1

end NavierStokesPrevalence.Mollified
