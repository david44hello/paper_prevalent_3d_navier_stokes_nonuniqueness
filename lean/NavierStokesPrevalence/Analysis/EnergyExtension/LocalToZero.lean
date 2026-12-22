-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.EnergyExtension.EnergyClass
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Extension of the local energy inequality down to `t = 0` -/

/-- Bump centered at `1/2` with radii `1/8` and `1/4`, supported in `(1/4, 3/4)`. -/
noncomputable def unitShiftBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Unit-mass smooth nonnegative 1D bump supported in `(1/4, 3/4)`. -/
noncomputable def smoothBump1D : ℝ → ℝ := unitShiftBump.normed volume

lemma smoothBump1D_props :
    ContDiff ℝ ∞ smoothBump1D ∧
    (∀ s : ℝ, 0 ≤ smoothBump1D s) ∧
    (∀ s : ℝ, s ≤ (1 / 4 : ℝ) → smoothBump1D s = 0) ∧
    (∀ s : ℝ, (3 / 4 : ℝ) ≤ s → smoothBump1D s = 0) ∧
    (∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s = 1) ∧
    (∫ s : ℝ, smoothBump1D s = 1) := by
  have hsm : ContDiff ℝ ∞ smoothBump1D := unitShiftBump.contDiff.div_const _
  have hnn : ∀ s : ℝ, 0 ≤ smoothBump1D s := unitShiftBump.nonneg_normed
  have hsupp : Function.support smoothBump1D = Metric.ball (1 / 2 : ℝ) (1 / 4) :=
    unitShiftBump.support_normed_eq
  have hzl : ∀ s : ℝ, s ≤ (1 / 4 : ℝ) → smoothBump1D s = 0 := by
    intro s hs
    by_contra hne
    have hmem : s ∈ Metric.ball (1 / 2 : ℝ) (1 / 4) := by
      rw [← hsupp]; exact hne
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    linarith
  have hzg : ∀ s : ℝ, (3 / 4 : ℝ) ≤ s → smoothBump1D s = 0 := by
    intro s hs
    by_contra hne
    have hmem : s ∈ Metric.ball (1 / 2 : ℝ) (1 / 4) := by
      rw [← hsupp]; exact hne
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    linarith
  have hint : ∫ s : ℝ, smoothBump1D s = 1 := unitShiftBump.integral_normed
  have hIoo : ∫ s in Set.Ioo (0 : ℝ) 1, smoothBump1D s = 1 := by
    rw [← hint]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs
    rcases hs with h1 | h2
    · exact hzl s (by linarith)
    · exact hzg s (by linarith)
  exact ⟨hsm, hnn, hzl, hzg, hIoo, hint⟩

/-- Smooth 1D step function: `0` on `(-∞, 1/4]`, `1` on `[3/4, ∞)`, values in `[0, 1]`,
with derivative `smoothBump1D`. -/
noncomputable def smoothStep (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, smoothBump1D s

lemma smoothStep_props :
    ContDiff ℝ ∞ smoothStep ∧
    (∀ t : ℝ, HasDerivAt smoothStep (smoothBump1D t) t) ∧
    (∀ t : ℝ, t ≤ (1 / 4 : ℝ) → smoothStep t = 0) ∧
    (∀ t : ℝ, (3 / 4 : ℝ) ≤ t → smoothStep t = 1) ∧
    (∀ t : ℝ, 0 ≤ smoothStep t ∧ smoothStep t ≤ 1) := by
  rcases smoothBump1D_props with ⟨hsm, hnn, hzl, hzg, hIoo, _⟩
  have hderiv : ∀ t : ℝ, HasDerivAt smoothStep (smoothBump1D t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hsm.continuous.intervalIntegrable 0 t)
      (hsm.continuous.stronglyMeasurableAtFilter _ _) hsm.continuous.continuousAt
  have hcontDiff : ContDiff ℝ ∞ smoothStep := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    have heq : deriv smoothStep = smoothBump1D := funext fun t => (hderiv t).deriv
    rwa [heq]
  have hzero : ∀ t : ℝ, t ≤ (1 / 4 : ℝ) → smoothStep t = 0 := fun t ht => by
    unfold smoothStep
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      have hs_le : s ≤ 1 / 4 := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hs; linarith [hs.2]
        · rw [Set.uIcc_of_ge ht0] at hs; linarith [hs.2]
      exact hzl s hs_le]
    exact intervalIntegral.integral_zero
  have hone : ∀ t : ℝ, (3 / 4 : ℝ) ≤ t → smoothStep t = 1 := fun t ht => by
    unfold smoothStep
    have hsplit : ∫ s in (0 : ℝ)..t, smoothBump1D s =
        (∫ s in (0 : ℝ)..1, smoothBump1D s) + (∫ s in (1 : ℝ)..t, smoothBump1D s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hsm.continuous.intervalIntegrable 0 1) (hsm.continuous.intervalIntegrable 1 t)).symm
    rw [hsplit, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hIoo]
    have hrem : ∫ s in (1 : ℝ)..t, smoothBump1D s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
        have hs_ge : 3 / 4 ≤ s := by
          rcases le_total 1 t with h1t | ht1
          · rw [Set.uIcc_of_le h1t] at hs; linarith [hs.1]
          · rw [Set.uIcc_of_ge ht1] at hs; linarith [hs.1]
        exact hzg s hs_ge]
      exact intervalIntegral.integral_zero
    rw [hrem, add_zero]
  have hbd : ∀ t : ℝ, 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := fun t => by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hzero t (by linarith)]; norm_num
    · have h1 : 0 ≤ smoothStep t := by
        unfold smoothStep
        rw [intervalIntegral.integral_of_le ht0.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s _ => hnn s
      have h2 : smoothStep t ≤ 1 := by
        rcases le_or_gt t 1 with ht1 | ht1
        · unfold smoothStep
          rw [intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo, ← hIoo]
          exact setIntegral_mono_set
            (hsm.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
            (Filter.Eventually.of_forall hnn)
            (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_right ht1))
        · rw [hone t (by linarith)]
      exact ⟨h1, h2⟩
  exact ⟨hcontDiff, hderiv, hzero, hone, hbd⟩

/-- Topological support of `fderiv ℝ g` is contained in `tsupport g`. -/
lemma tsupport_fderiv_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) :
    tsupport (fderiv ℝ g) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro x hx
  by_contra hnot
  have heq : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  apply hx
  rw [heq.fderiv_eq]
  exact fderiv_const_apply (0 : F)

/-- A continuous function vanishing outside a compact set is globally bounded. -/
lemma exists_bound_of_continuous_of_support_subset_isCompact {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] {K : Set α} (hK : IsCompact K) {f : α → E}
    (hf : Continuous f) (hsupp : ∀ x : α, x ∉ K → f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : α, ‖f x‖ ≤ C := by
  rcases hK.exists_bound_of_continuousOn hf.continuousOn with ⟨C0, hC0⟩
  refine ⟨max C0 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC0 x hx).trans (le_max_left _ _)
  · simp [hsupp x hx]

/-- Joint smoothness and uniform bounds for `φ`, `∂_t φ`, `∇_x φ`, and `Δ_x φ`
for any smooth compactly supported space-time test `φ`. -/
lemma smooth_compact_spacetime_test_bounds {φ : ℝ × Space3 → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Continuous (fun tx : ℝ × Space3 => timeDerivScalar φ tx.1 tx.2) ∧
    Continuous (fun tx : ℝ × Space3 => gradScalar (fun y => φ (tx.1, y)) tx.2) ∧
    Continuous (fun tx : ℝ × Space3 => laplacianScalar (fun y => φ (tx.1, y)) tx.2) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Space3),
      |φ (t, x)| ≤ C ∧
      |timeDerivScalar φ t x| ≤ C ∧
      ‖gradScalar (fun y => φ (t, y)) x‖ ≤ C ∧
      |laplacianScalar (fun y => φ (t, y)) x| ≤ C := by
  have ht_eq : ∀ (t : ℝ) (x : Space3),
      timeDerivScalar φ t x = fderiv ℝ φ (t, x) ((1 : ℝ), (0 : Space3)) := by
    intro t x
    have h1 : HasFDerivAt φ (fderiv ℝ φ (t, x)) (t, x) :=
      (hφ_cd.differentiable (by simp) (t, x)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Space3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (h1.comp_hasDerivAt t h2).deriv
  have hslice_eq : ∀ {ψ : ℝ × Space3 → ℝ}, ContDiff ℝ ∞ ψ → ∀ (i : Fin 3) (t : ℝ) (x : Space3),
      partialDerivScalar i (fun y : Space3 => ψ (t, y)) x =
        fderiv ℝ ψ (t, x) ((0 : ℝ), basis3 i) := by
    intro ψ hψ i t x
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ (t, x)) (t, x) :=
      (hψ.differentiable (by simp) (t, x)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Space3 => (t, y))
        (ContinuousLinearMap.inr ℝ ℝ Space3) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp := (h1.comp x h2).fderiv
    unfold partialDerivScalar
    change (fderiv ℝ (ψ ∘ Prod.mk t) x) (basis3 i) = _
    rw [hcomp]
    rfl
  have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ_cd.fderiv_right (m := ∞) (by simp)
  have ht_cd : ContDiff ℝ ∞ (fun tx : ℝ × Space3 => timeDerivScalar φ tx.1 tx.2) := by
    have heq : (fun tx : ℝ × Space3 => timeDerivScalar φ tx.1 tx.2) =
        fun tx => fderiv ℝ φ tx ((1 : ℝ), (0 : Space3)) :=
      funext fun tx => ht_eq tx.1 tx.2
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space3))).contDiff.comp hfd_cd
  let d1 : Fin 3 → ℝ × Space3 → ℝ := fun i tx =>
    partialDerivScalar i (fun y : Space3 => φ (tx.1, y)) tx.2
  have hd1_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (d1 i) := by
    intro i
    have heq : d1 i = fun tx => fderiv ℝ φ tx ((0 : ℝ), basis3 i) :=
      funext fun tx => hslice_eq hφ_cd i tx.1 tx.2
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 i)).contDiff.comp hfd_cd
  have hgrad_cont : Continuous (fun tx : ℝ × Space3 => gradScalar (fun y => φ (tx.1, y)) tx.2) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i => (hd1_cd i).continuous)
  let d2 : Fin 3 → ℝ × Space3 → ℝ := fun i tx =>
    partialDerivScalar i (fun y : Space3 => d1 i (tx.1, y)) tx.2
  have hd2_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (d2 i) := by
    intro i
    have heq : d2 i = fun tx => fderiv ℝ (d1 i) tx ((0 : ℝ), basis3 i) :=
      funext fun tx => hslice_eq (hd1_cd i) i tx.1 tx.2
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basis3 i)).contDiff.comp
      ((hd1_cd i).fderiv_right (m := ∞) (by simp))
  have hlap_eq : (fun tx : ℝ × Space3 => laplacianScalar (fun y => φ (tx.1, y)) tx.2) =
      fun tx => ∑ i : Fin 3, d2 i tx := by
    ext tx
    rfl
  have hlap_cont : Continuous (fun tx : ℝ × Space3 => laplacianScalar (fun y => φ (tx.1, y)) tx.2) := by
    rw [hlap_eq]
    exact continuous_finsetSum Finset.univ fun i _ => (hd2_cd i).continuous
  -- Vanishing outside `tsupport φ`
  have hK : IsCompact (tsupport φ) := hφ_supp.isCompact
  have hfd_zero : ∀ tx : ℝ × Space3, tx ∉ tsupport φ → fderiv ℝ φ tx = 0 := fun tx htx =>
    image_eq_zero_of_notMem_tsupport (fun h => htx (tsupport_fderiv_subset φ h))
  have hd1_supp : ∀ i : Fin 3, tsupport (d1 i) ⊆ tsupport φ := by
    intro i
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro tx htx
    by_contra hnot
    apply htx
    change partialDerivScalar i (fun y => φ (tx.1, y)) tx.2 = 0
    rw [hslice_eq hφ_cd i tx.1 tx.2, hfd_zero tx hnot]
    simp
  have hd2_zero : ∀ (i : Fin 3) (tx : ℝ × Space3), tx ∉ tsupport φ → d2 i tx = 0 := by
    intro i tx htx
    have hnot1 : tx ∉ tsupport (d1 i) := fun h => htx (hd1_supp i h)
    have hnot2 : tx ∉ tsupport (fderiv ℝ (d1 i)) :=
      fun h => hnot1 (tsupport_fderiv_subset (d1 i) h)
    change partialDerivScalar i (fun y => d1 i (tx.1, y)) tx.2 = 0
    rw [hslice_eq (hd1_cd i) i tx.1 tx.2, image_eq_zero_of_notMem_tsupport hnot2]
    simp
  rcases exists_bound_of_continuous_of_support_subset_isCompact hK hφ_cd.continuous
    (fun tx htx => image_eq_zero_of_notMem_tsupport htx) with ⟨C0, hC0_nn, hC0⟩
  rcases exists_bound_of_continuous_of_support_subset_isCompact hK ht_cd.continuous
    (fun tx htx => by rw [ht_eq, hfd_zero tx htx]; simp) with ⟨C1, _, hC1⟩
  rcases exists_bound_of_continuous_of_support_subset_isCompact hK hgrad_cont
    (fun tx htx => by
      ext i
      change partialDerivScalar i (fun y => φ (tx.1, y)) tx.2 = 0
      rw [hslice_eq hφ_cd i tx.1 tx.2, hfd_zero tx htx]
      simp) with ⟨C2, _, hC2⟩
  rcases exists_bound_of_continuous_of_support_subset_isCompact hK hlap_cont
    (fun tx htx => by
      change (fun p : ℝ × Space3 => laplacianScalar (fun y => φ (p.1, y)) p.2) tx = 0
      rw [hlap_eq]
      simp [hd2_zero _ tx htx]) with ⟨C3, _, hC3⟩
  let C : ℝ := max (max C0 C1) (max C2 C3)
  refine ⟨ht_cd.continuous, hgrad_cont, hlap_cont, C, ?_, fun t x => ?_⟩
  · exact le_trans hC0_nn (le_trans (le_max_left C0 C1) (le_max_left _ _))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Real.norm_eq_abs] using
        (hC0 (t, x)).trans (le_trans (le_max_left C0 C1) (le_max_left _ _))
    · simpa only [Real.norm_eq_abs] using
        (hC1 (t, x)).trans (le_trans (le_max_right C0 C1) (le_max_left _ _))
    · exact (hC2 (t, x)).trans (le_trans (le_max_left C2 C3) (le_max_right _ _))
    · simpa only [Real.norm_eq_abs] using
        (hC3 (t, x)).trans (le_trans (le_max_right C2 C3) (le_max_right _ _))

/-- Exists a finite time horizon `T ≥ 2` beyond which a compactly supported space-time function
and all its first/second derivatives vanish identically. -/
lemma exists_time_horizon_spacetime {φ : ℝ × Space3 → ℝ} (hφ_supp : HasCompactSupport φ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ t : ℝ, T - 1 < t → ∀ x : Space3, φ =ᶠ[𝓝 (t, x)] 0 := by
  have hcomp : IsCompact (Prod.fst '' tsupport φ) :=
    hφ_supp.isCompact.image continuous_fst
  rcases hcomp.bddAbove with ⟨T0, hT0⟩
  refine ⟨max 2 (T0 + 2), le_max_left _ _, fun t ht x => ?_⟩
  have hopen : IsOpen { p : ℝ × Space3 | max 2 (T0 + 2) - 1 < p.1 } :=
    isOpen_lt continuous_const continuous_fst
  filter_upwards [hopen.mem_nhds ht] with p hp
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hle : p.1 ≤ T0 := hT0 ⟨p, hmem, rfl⟩
  have hT0_lt : T0 + 2 ≤ max 2 (T0 + 2) := le_max_right _ _
  have hp' : max 2 (T0 + 2) - 1 < p.1 := hp
  linarith

/-- Unconditional restriction of an integral over `(0, ∞)` to `(0, T)` when the integrand
vanishes for all `t ≥ T`. -/
lemma setIntegral_Ioi_eq_Ioo_of_ge_zero {T : ℝ} (_hT : 0 < T) {F : ℝ → ℝ}
    (hF : ∀ t : ℝ, T ≤ t → F t = 0) :
    (∫ t in Set.Ioi (0 : ℝ), F t) = ∫ t in Set.Ioo (0 : ℝ) T, F t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  ext t
  simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioc]
  split_ifs with h1 h2 h2
  · rfl
  · push Not at h2
    exact hF t (h2 h1).le
  · exfalso; exact h1 h2.1
  · rfl

/-- Constant-multiple rule for `partialDerivScalar`, `gradScalar`, and `laplacianScalar`. -/
lemma partialDerivScalar_const_mul {ψ : Space3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (c : ℝ) (i : Fin 3) (x : Space3) :
    partialDerivScalar i (fun y : Space3 => c * ψ y) x = c * partialDerivScalar i ψ x := by
  have h := ((hψ.differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv
  unfold partialDerivScalar
  rw [h]
  simp

lemma gradScalar_const_mul {ψ : Space3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (x : Space3) :
    gradScalar (fun y : Space3 => c * ψ y) x = c • gradScalar ψ x := by
  ext i
  change partialDerivScalar i (fun y : Space3 => c * ψ y) x = c * partialDerivScalar i ψ x
  exact partialDerivScalar_const_mul hψ c i x

lemma laplacianScalar_const_mul {ψ : Space3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (x : Space3) :
    laplacianScalar (fun y : Space3 => c * ψ y) x = c * laplacianScalar ψ x := by
  unfold laplacianScalar divVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : (fun y : Space3 => gradScalar (fun z : Space3 => c * ψ z) y i) =
      fun y => c * partialDerivScalar i ψ y := by
    ext y
    exact partialDerivScalar_const_mul hψ c i y
  rw [hinner]
  have hcd_i : ContDiff ℝ ∞ (fun y : Space3 => partialDerivScalar i ψ y) :=
    (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).contDiff.comp (hψ.fderiv_right (m := ∞) (by simp))
  exact partialDerivScalar_const_mul hcd_i c i x

/-- Local energy integrand using an arbitrary space-time velocity field `w`. -/
noncomputable def leiIntegrand (w : ℝ → Space3 → Space3)
    (gradU : ℝ → Space3 → Fin 3 → Space3) (p : ℝ → Space3 → ℝ)
    (φ : ℝ × Space3 → ℝ) (t : ℝ) (x : Space3) : ℝ :=
  -(1 / 2 : ℝ) * ‖w t x‖ ^ 2 * (timeDerivScalar φ t x + laplacianScalar (fun y => φ (t, y)) x) +
    gradNormSq gradU t x * φ (t, x) -
    ((1 / 2 : ℝ) * ‖w t x‖ ^ 2 + p t x) * inner ℝ (w t x) (gradScalar (fun y => φ (t, y)) x)

/-- Joint space-time integrability of `leiIntegrand r gradU p φ` on `(0, T) × ℝ³`. -/
lemma integrable_leiIntegrand
    {r : ℝ → Space3 → Space3} {gradU : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    {T : ℝ}
    (hr_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => r tx.1 tx.2) (SpaceTimeMeasure T))
    (hr_int2 : Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 2) (SpaceTimeMeasure T))
    (hr_int3 : Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 3) (SpaceTimeMeasure T))
    (hpr_int : Integrable (fun tx : ℝ × Space3 => |p tx.1 tx.2| * ‖r tx.1 tx.2‖)
      (SpaceTimeMeasure T))
    (hgrad_int : Integrable (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2)
      (SpaceTimeMeasure T))
    (hp_meas : AEStronglyMeasurable (fun tx : ℝ × Space3 => p tx.1 tx.2) (SpaceTimeMeasure T))
    {φ : ℝ × Space3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun tx : ℝ × Space3 => leiIntegrand r gradU p φ tx.1 tx.2)
      (SpaceTimeMeasure T) := by
  rcases smooth_compact_spacetime_test_bounds hφ_cd hφ_supp with
    ⟨ht_cont, hgrad_cont, hlap_cont, C, hC_nn, hC⟩
  have h1 : Integrable
      (fun tx : ℝ × Space3 =>
        -(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 *
          (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2))
      (SpaceTimeMeasure T) := by
    have hm : AEStronglyMeasurable
        (fun tx : ℝ × Space3 =>
          -(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 *
            (timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2))
        (SpaceTimeMeasure T) :=
      ((hr_meas.norm.pow 2).const_mul (-(1 / 2 : ℝ))).mul
        (ht_cont.aestronglyMeasurable.add hlap_cont.aestronglyMeasurable)
    refine (hr_int2.const_mul C).mono' hm (Eventually.of_forall fun tx => ?_)
    rcases hC tx.1 tx.2 with ⟨_, hCt, _, hCl⟩
    have hhalf : |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hhalf, abs_of_nonneg (sq_nonneg _)]
    have hsum : |timeDerivScalar φ tx.1 tx.2 + laplacianScalar (fun y => φ (tx.1, y)) tx.2| ≤
        2 * C := by
      refine (abs_add_le _ _).trans ?_
      linarith
    nlinarith [sq_nonneg ‖r tx.1 tx.2‖]
  have h2 : Integrable
      (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2 * φ tx)
      (SpaceTimeMeasure T) := by
    have hm : AEStronglyMeasurable
        (fun tx : ℝ × Space3 => gradNormSq gradU tx.1 tx.2 * φ tx) (SpaceTimeMeasure T) :=
      hgrad_int.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable
    refine (hgrad_int.const_mul C).mono' hm (Eventually.of_forall fun tx => ?_)
    rcases hC tx.1 tx.2 with ⟨hCφ, _, _, _⟩
    have hgnn : 0 ≤ gradNormSq gradU tx.1 tx.2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgnn, mul_comm C]
    exact mul_le_mul_of_nonneg_left hCφ hgnn
  have h3 : Integrable
      (fun tx : ℝ × Space3 =>
        ((1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + p tx.1 tx.2) *
          inner ℝ (r tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2))
      (SpaceTimeMeasure T) := by
    have hm : AEStronglyMeasurable
        (fun tx : ℝ × Space3 =>
          ((1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + p tx.1 tx.2) *
            inner ℝ (r tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2))
        (SpaceTimeMeasure T) :=
      (((hr_meas.norm.pow 2).const_mul (1 / 2 : ℝ)).add hp_meas).mul
        (hr_meas.inner hgrad_cont.aestronglyMeasurable)
    have hmaj : Integrable
        (fun tx : ℝ × Space3 =>
          ((1 / 2 : ℝ) * C) * ‖r tx.1 tx.2‖ ^ 3 + C * (|p tx.1 tx.2| * ‖r tx.1 tx.2‖))
        (SpaceTimeMeasure T) :=
      (hr_int3.const_mul ((1 / 2 : ℝ) * C)).add (hpr_int.const_mul C)
    refine hmaj.mono' hm (Eventually.of_forall fun tx => ?_)
    rcases hC tx.1 tx.2 with ⟨_, _, hCg, _⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hcs : |inner ℝ (r tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)| ≤
        ‖r tx.1 tx.2‖ * C :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hCg (norm_nonneg _))
    have habs1 : |(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + p tx.1 tx.2| ≤
        (1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + |p tx.1 tx.2| := by
      refine (abs_add_le _ _).trans ?_
      have hnn : 0 ≤ (1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 := by positivity
      rw [abs_of_nonneg hnn]
    calc |(1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + p tx.1 tx.2| *
          |inner ℝ (r tx.1 tx.2) (gradScalar (fun y => φ (tx.1, y)) tx.2)|
        ≤ ((1 / 2 : ℝ) * ‖r tx.1 tx.2‖ ^ 2 + |p tx.1 tx.2|) * (‖r tx.1 tx.2‖ * C) :=
          mul_le_mul habs1 hcs (abs_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ) * C) * ‖r tx.1 tx.2‖ ^ 3 + C * (|p tx.1 tx.2| * ‖r tx.1 tx.2‖) := by
          ring
  exact (h1.add h2).sub h3

/-- Continuity at `t = 0⁺` of the weighted slice energy `Y(t) = ∫ ‖u(t,x)‖² φ(t,x) dx`
from strong attainment `u(t) → u_in` in `H`. -/
lemma tendsto_weighted_energy_zero
    {u : ℝ → EnergySpace} {u_in : EnergySpace}
    (htr : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in))
    {φ : ℝ × Space3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Filter.Tendsto
      (fun t : ℝ => ∫ x : Space3, ‖((u t).1 : Space3 → Space3) x‖ ^ 2 * φ (t, x))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φ (0, x))) := by
  rcases smooth_compact_spacetime_test_bounds hφ_cd hφ_supp with ⟨_, _, _, C, hC_nn, hC⟩
  have hint_w : ∀ (w : EnergySpace) (t : ℝ),
      Integrable (fun x : Space3 => ‖(w.1 : Space3 → Space3) x‖ ^ 2 * φ (t, x))
        (volume : Measure Space3) := by
    intro w t
    have hm : AEStronglyMeasurable
        (fun x : Space3 => ‖(w.1 : Space3 → Space3) x‖ ^ 2 * φ (t, x)) volume :=
      ((Lp.memLp w.1).aestronglyMeasurable.norm.pow 2).mul
        (hφ_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    refine ((Lp.memLp w.1).norm.integrable_sq.mul_const C).mono' hm
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC t x).1 (sq_nonneg _)
  have huc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cd.continuous
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Split `Y(t) - Y(0) = I₁(t) + I₂(t)`.
  have hlim_sub : Filter.Tendsto (fun t : ℝ => ‖u t - u_in‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htr
  -- 1. Uniform continuity of `φ` bounds `I₂(t) = ∫ ‖u_in‖² (φ(t,x) - φ(0,x))`.
  let η₂ : ℝ := (ε / 4) / (‖u_in‖ ^ 2 + 1)
  have hη₂_pos : 0 < η₂ := by positivity
  rcases Metric.uniformContinuous_iff.mp huc η₂ hη₂_pos with ⟨δ₁, hδ₁_pos, hδ₁⟩
  -- 2. Strong convergence `u(t) → u_in` bounds `I₁(t) = ∫ (‖u(t)‖² - ‖u_in‖²) φ(t,x)`.
  have hev_norm : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖u t - u_in‖ < min 1 ((ε / 4) / ((C + 1) * (2 * ‖u_in‖ + 2))) := by
    refine hlim_sub.eventually (gt_mem_nhds ?_)
    positivity
  have hev_t : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < δ₁ :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ₁_pos)
  filter_upwards [self_mem_nhdsWithin, hev_norm, hev_t] with t ht_pos hnorm ht_lt
  rw [Set.mem_Ioi] at ht_pos
  rw [Real.dist_eq]
  have hsplit :
      (∫ x : Space3, ‖((u t).1 : Space3 → Space3) x‖ ^ 2 * φ (t, x)) -
        (∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φ (0, x)) =
      (∫ x : Space3,
        (‖((u t).1 : Space3 → Space3) x‖ ^ 2 - ‖(u_in.1 : Space3 → Space3) x‖ ^ 2) * φ (t, x)) +
      (∫ x : Space3,
        ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (φ (t, x) - φ (0, x))) := by
    have ha := integral_sub (hint_w (u t) t) (hint_w u_in t)
    have hb := integral_sub (hint_w u_in t) (hint_w u_in 0)
    have ha' : (∫ x : Space3,
        (‖((u t).1 : Space3 → Space3) x‖ ^ 2 - ‖(u_in.1 : Space3 → Space3) x‖ ^ 2) * φ (t, x)) =
        (∫ x : Space3, ‖((u t).1 : Space3 → Space3) x‖ ^ 2 * φ (t, x)) -
          (∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φ (t, x)) := by
      rw [← ha]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hb' : (∫ x : Space3,
        ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (φ (t, x) - φ (0, x))) =
        (∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φ (t, x)) -
          (∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φ (0, x)) := by
      rw [← hb]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [ha', hb']
    ring
  rw [hsplit]
  -- Bound `I₁(t)` via Cauchy-Schwarz in `L²` / Young inequality with parameter `κ > 0`.
  let d : EnergySpace := u t - u_in
  let s : EnergySpace := u t + u_in
  have hd_lt1 : ‖d‖ < 1 := lt_of_lt_of_le hnorm (min_le_left _ _)
  have hd_lt2 : ‖d‖ < (ε / 4) / ((C + 1) * (2 * ‖u_in‖ + 2)) :=
    lt_of_lt_of_le hnorm (min_le_right _ _)
  have hs_le : ‖s‖ ≤ 2 * ‖u_in‖ + 1 := by
    have h1 : ‖u t‖ ≤ ‖u_in‖ + ‖d‖ := by
      have heq : u t = u_in + d := by simp [d]
      rw [heq]
      exact norm_add_le _ _
    have h2 : ‖s‖ ≤ ‖u t‖ + ‖u_in‖ := norm_add_le _ _
    linarith
  have hI1 : |∫ x : Space3,
      (‖((u t).1 : Space3 → Space3) x‖ ^ 2 - ‖(u_in.1 : Space3 → Space3) x‖ ^ 2) * φ (t, x)| ≤
      ε / 4 := by
    by_cases hd0 : ‖d‖ = 0
    · have hdeq : u t = u_in := sub_eq_zero.mp (norm_eq_zero.mp hd0)
      simp [hdeq]
      positivity
    · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      let κ : ℝ := ‖d‖ / (2 * ‖u_in‖ + 2)
      have hκ_pos : 0 < κ := by positivity
      have hmaj_int : Integrable
          (fun x : Space3 =>
            C * ((2 * κ)⁻¹ * ‖(d.1 : Space3 → Space3) x‖ ^ 2 +
              (κ / 2) * ‖(s.1 : Space3 → Space3) x‖ ^ 2))
          (volume : Measure Space3) :=
        (((Lp.memLp d.1).norm.integrable_sq.const_mul (2 * κ)⁻¹).add
          ((Lp.memLp s.1).norm.integrable_sq.const_mul (κ / 2))).const_mul C
      have hpt : ∀ᵐ x : Space3,
          ‖(‖((u t).1 : Space3 → Space3) x‖ ^ 2 - ‖(u_in.1 : Space3 → Space3) x‖ ^ 2) *
            φ (t, x)‖ ≤
          C * ((2 * κ)⁻¹ * ‖(d.1 : Space3 → Space3) x‖ ^ 2 +
            (κ / 2) * ‖(s.1 : Space3 → Space3) x‖ ^ 2) := by
        filter_upwards [Lp.coeFn_sub (u t).1 u_in.1, Lp.coeFn_add (u t).1 u_in.1] with
          x hsub hadd
        have hdx : (d.1 : Space3 → Space3) x = (u t).1 x - u_in.1 x := hsub
        have hsx : (s.1 : Space3 → Space3) x = (u t).1 x + u_in.1 x := hadd
        have hid : ‖((u t).1 : Space3 → Space3) x‖ ^ 2 - ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 =
            inner ℝ ((d.1 : Space3 → Space3) x) ((s.1 : Space3 → Space3) x) := by
          rw [hdx, hsx, inner_sub_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            real_inner_comm (u_in.1 x) ((u t).1 x)]
          ring
        rw [Real.norm_eq_abs, abs_mul, hid]
        have h1 : |inner ℝ ((d.1 : Space3 → Space3) x) ((s.1 : Space3 → Space3) x)| ≤
            ‖(d.1 : Space3 → Space3) x‖ * ‖(s.1 : Space3 → Space3) x‖ :=
          abs_real_inner_le_norm _ _
        have h2 : ‖(d.1 : Space3 → Space3) x‖ * ‖(s.1 : Space3 → Space3) x‖ ≤
            (2 * κ)⁻¹ * ‖(d.1 : Space3 → Space3) x‖ ^ 2 +
              (κ / 2) * ‖(s.1 : Space3 → Space3) x‖ ^ 2 := by
          have hsq : 0 ≤ (‖(d.1 : Space3 → Space3) x‖ - κ * ‖(s.1 : Space3 → Space3) x‖) ^ 2 :=
            sq_nonneg _
          have hmul : 2 * κ * (‖(d.1 : Space3 → Space3) x‖ * ‖(s.1 : Space3 → Space3) x‖) ≤
              ‖(d.1 : Space3 → Space3) x‖ ^ 2 + κ ^ 2 * ‖(s.1 : Space3 → Space3) x‖ ^ 2 := by
            nlinarith
          have h2κ : 0 < 2 * κ := by positivity
          rw [← mul_le_mul_iff_right₀ h2κ]
          calc 2 * κ * (‖(d.1 : Space3 → Space3) x‖ * ‖(s.1 : Space3 → Space3) x‖)
              ≤ ‖(d.1 : Space3 → Space3) x‖ ^ 2 + κ ^ 2 * ‖(s.1 : Space3 → Space3) x‖ ^ 2 := hmul
            _ = 2 * κ * ((2 * κ)⁻¹ * ‖(d.1 : Space3 → Space3) x‖ ^ 2 +
                  (κ / 2) * ‖(s.1 : Space3 → Space3) x‖ ^ 2) := by
                field_simp [hκ_pos.ne']
        calc |inner ℝ ((d.1 : Space3 → Space3) x) ((s.1 : Space3 → Space3) x)| * |φ (t, x)|
            ≤ ((2 * κ)⁻¹ * ‖(d.1 : Space3 → Space3) x‖ ^ 2 +
                (κ / 2) * ‖(s.1 : Space3 → Space3) x‖ ^ 2) * C :=
              mul_le_mul (h1.trans h2) (hC t x).1 (abs_nonneg _) (by positivity)
          _ = C * ((2 * κ)⁻¹ * ‖(d.1 : Space3 → Space3) x‖ ^ 2 +
                (κ / 2) * ‖(s.1 : Space3 → Space3) x‖ ^ 2) := by ring
      have hint_le : |∫ x : Space3,
          (‖((u t).1 : Space3 → Space3) x‖ ^ 2 - ‖(u_in.1 : Space3 → Space3) x‖ ^ 2) * φ (t, x)| ≤
          ∫ x : Space3,
            C * ((2 * κ)⁻¹ * ‖(d.1 : Space3 → Space3) x‖ ^ 2 +
              (κ / 2) * ‖(s.1 : Space3 → Space3) x‖ ^ 2) := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono_ae ((hint_w (u t) t).sub (hint_w u_in t) |>.congr
            (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)).norm hmaj_int hpt)
      have heval : (∫ x : Space3,
          C * ((2 * κ)⁻¹ * ‖(d.1 : Space3 → Space3) x‖ ^ 2 +
            (κ / 2) * ‖(s.1 : Space3 → Space3) x‖ ^ 2)) =
          C * ((2 * κ)⁻¹ * ‖d‖ ^ 2 + (κ / 2) * ‖s‖ ^ 2) := by
        rw [integral_const_mul,
          integral_add ((Lp.memLp d.1).norm.integrable_sq.const_mul _)
            ((Lp.memLp s.1).norm.integrable_sq.const_mul _),
          integral_const_mul, integral_const_mul,
          ← norm_sq_energySpace d, ← norm_sq_energySpace s]
      rw [heval] at hint_le
      refine hint_le.trans ?_
      have hts1 : (2 * κ)⁻¹ * ‖d‖ ^ 2 = (1 / 2 : ℝ) * ‖d‖ * (2 * ‖u_in‖ + 2) := by
        dsimp only [κ]
        have hden : (2 * ‖u_in‖ + 2) ≠ 0 := by positivity
        field_simp [hd_pos.ne', hden]
      have hts2 : (κ / 2) * ‖s‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖d‖ * (2 * ‖u_in‖ + 2) := by
        dsimp only [κ]
        have hs2 : ‖s‖ ^ 2 ≤ (2 * ‖u_in‖ + 2) ^ 2 := by
          nlinarith [norm_nonneg s, norm_nonneg u_in]
        have hden_pos : 0 < 2 * ‖u_in‖ + 2 := by positivity
        calc (‖d‖ / (2 * ‖u_in‖ + 2) / 2) * ‖s‖ ^ 2
            ≤ (‖d‖ / (2 * ‖u_in‖ + 2) / 2) * (2 * ‖u_in‖ + 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hs2 (by positivity)
          _ = (1 / 2 : ℝ) * ‖d‖ * (2 * ‖u_in‖ + 2) := by
              field_simp [hden_pos.ne']
      have hCsum : C * ((2 * κ)⁻¹ * ‖d‖ ^ 2 + (κ / 2) * ‖s‖ ^ 2) ≤
          (C + 1) * (2 * ‖u_in‖ + 2) * ‖d‖ := by
        have hsum_le : (2 * κ)⁻¹ * ‖d‖ ^ 2 + (κ / 2) * ‖s‖ ^ 2 ≤
            ‖d‖ * (2 * ‖u_in‖ + 2) := by linarith
        calc C * ((2 * κ)⁻¹ * ‖d‖ ^ 2 + (κ / 2) * ‖s‖ ^ 2)
            ≤ C * (‖d‖ * (2 * ‖u_in‖ + 2)) := mul_le_mul_of_nonneg_left hsum_le hC_nn
          _ ≤ (C + 1) * (‖d‖ * (2 * ‖u_in‖ + 2)) := by
              nlinarith [norm_nonneg d, norm_nonneg u_in]
          _ = (C + 1) * (2 * ‖u_in‖ + 2) * ‖d‖ := by ring
      have hd_bd : (C + 1) * (2 * ‖u_in‖ + 2) * ‖d‖ ≤ ε / 4 := by
        have hden_pos : 0 < (C + 1) * (2 * ‖u_in‖ + 2) := by positivity
        exact (le_div_iff₀' hden_pos).mp hd_lt2.le
      exact hCsum.trans hd_bd
  -- Bound `I₂(t)` via uniform continuity of `φ`.
  have hI2 : |∫ x : Space3,
      ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (φ (t, x) - φ (0, x))| ≤ ε / 4 := by
    have hpt2 : ∀ x : Space3,
        ‖‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (φ (t, x) - φ (0, x))‖ ≤
        ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * η₂ := by
      intro x
      have hd_tx : dist (t, x) (0, x) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
          abs_of_pos ht_pos]
        exact ht_lt
      have hφ_diff : |φ (t, x) - φ (0, x)| ≤ η₂ := by
        rw [← Real.dist_eq]
        exact (hδ₁ hd_tx).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hφ_diff (sq_nonneg _)
    have hint_le : |∫ x : Space3,
        ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (φ (t, x) - φ (0, x))| ≤
        ∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * η₂ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono (((hint_w u_in t).sub (hint_w u_in 0)).congr
          (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)).norm
          ((Lp.memLp u_in.1).norm.integrable_sq.mul_const η₂) hpt2)
    rw [integral_mul_const, ← norm_sq_energySpace u_in] at hint_le
    refine hint_le.trans ?_
    dsimp only [η₂]
    have hden_pos : 0 < ‖u_in‖ ^ 2 + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg ‖u_in‖]
  calc |(∫ x : Space3,
          (‖((u t).1 : Space3 → Space3) x‖ ^ 2 - ‖(u_in.1 : Space3 → Space3) x‖ ^ 2) * φ (t, x)) +
        (∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (φ (t, x) - φ (0, x)))|
      ≤ |∫ x : Space3,
          (‖((u t).1 : Space3 → Space3) x‖ ^ 2 - ‖(u_in.1 : Space3 → Space3) x‖ ^ 2) * φ (t, x)| +
        |∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * (φ (t, x) - φ (0, x))| :=
        abs_add_le _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add hI1 hI2
    _ < ε := by linarith

/-- Approximate identity at `0⁺`: `∫_0^T ε⁻¹ smoothBump1D(t/ε) Y(t) dt → Y₀` as `ε ↓ 0`
whenever `Y` is integrable on `(0, T)` and `Y(t) → Y₀` as `t ↓ 0`. -/
lemma tendsto_bump1D_right_zero {T : ℝ} (hT : 1 < T) {Y : ℝ → ℝ} {Y₀ : ℝ}
    (hY_int : IntegrableOn Y (Set.Ioo (0 : ℝ) T) volume)
    (hY_lim : Filter.Tendsto Y (nhdsWithin 0 (Set.Ioi 0)) (nhds Y₀)) :
    Filter.Tendsto
      (fun n : ℕ =>
        ∫ t in Set.Ioo (0 : ℝ) T,
          ((n : ℝ) + 1) * smoothBump1D (((n : ℝ) + 1) * t) * Y t)
      Filter.atTop (nhds Y₀) := by
  rcases smoothBump1D_props with ⟨hsm, hnn, hzl, hzg, hIoo, _⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [Metric.tendsto_nhdsWithin_nhds] at hY_lim
  rcases hY_lim (η / 2) (half_pos hη) with ⟨δ, hδ_pos, hδ⟩
  rcases exists_nat_gt (max 1 (δ⁻¹)) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  let c : ℝ := (n : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  let ε : ℝ := c⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hc_pos
  have hc_gt : max 1 (δ⁻¹) < c := by
    have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    dsimp only [c]
    linarith
  have hε_lt_T : ε < T := by
    have h1 : 1 < c := lt_of_le_of_lt (le_max_left 1 (δ⁻¹)) hc_gt
    have h2 : ε < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hε_lt_δ : ε < δ := by
    have h1 : δ⁻¹ < c := lt_of_le_of_lt (le_max_right 1 (δ⁻¹)) hc_gt
    exact (inv_lt_comm₀ hδ_pos hc_pos).mp h1
  -- Restrict `(0, T)` to `(0, ε)`.
  have htrunc : (∫ t in Set.Ioo (0 : ℝ) T, c * smoothBump1D (c * t) * Y t) =
      ∫ t in Set.Ioo (0 : ℝ) ε, c * smoothBump1D (c * t) * Y t := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext t
    simp only [Set.indicator, Set.mem_Ioo]
    split_ifs with h1 h2 h2
    · rfl
    · push Not at h2
      have hge : ε ≤ t := h2 h1.1
      have hct : (3 / 4 : ℝ) ≤ c * t := by
        have h1' : 1 = c * ε := (mul_inv_cancel₀ hc_pos.ne').symm
        have h2' : c * ε ≤ c * t := mul_le_mul_of_nonneg_left hge hc_pos.le
        linarith
      rw [hzg (c * t) hct]
      ring
    · exfalso; exact h1 ⟨h2.1, h2.2.trans hε_lt_T⟩
    · rfl
  -- Mass of `c * smoothBump1D (c * t)` on `(0, ε)` is `1`.
  have hmass : (∫ t in Set.Ioo (0 : ℝ) ε, c * smoothBump1D (c * t)) = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε_pos.le]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun s : ℝ => smoothBump1D s)
      hc_pos.ne' (a := (0 : ℝ)) (b := ε)
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hce : c * ε = 1 := mul_inv_cancel₀ hc_pos.ne'
    have h1 := intervalIntegral.integral_const_mul (μ := volume) c
      (fun t : ℝ => smoothBump1D (c * t)) (a := 0) (b := ε)
    rw [h1, hcomp, hce, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact hIoo
  have hY_int_ε : IntegrableOn Y (Set.Ioo (0 : ℝ) ε) volume :=
    hY_int.mono_set (Set.Ioo_subset_Ioo_right hε_lt_T.le)
  have hker_cont : Continuous (fun t : ℝ => c * smoothBump1D (c * t)) :=
    continuous_const.mul (hsm.continuous.comp (continuous_const.mul continuous_id))
  have hker_int : IntegrableOn (fun t : ℝ => c * smoothBump1D (c * t)) (Set.Ioo (0 : ℝ) ε) volume :=
    hker_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := ε)).exists_bound_of_continuousOn
      (f := fun t : ℝ => c * smoothBump1D (c * t)) hker_cont.continuousOn with
    ⟨Ck, hCk⟩
  have hprod_int : IntegrableOn (fun t : ℝ => c * smoothBump1D (c * t) * Y t)
      (Set.Ioo (0 : ℝ) ε) volume := by
    refine (hY_int_ε.norm.const_mul (max Ck 0)).mono'
      (hker_cont.aestronglyMeasurable.mul hY_int_ε.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hCk t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)) (norm_nonneg _)
  rw [htrunc, Real.dist_eq]
  have hdiff : (∫ t in Set.Ioo (0 : ℝ) ε, c * smoothBump1D (c * t) * Y t) - Y₀ =
      ∫ t in Set.Ioo (0 : ℝ) ε, (c * smoothBump1D (c * t)) * (Y t - Y₀) := by
    have hY0 : Y₀ = ∫ t in Set.Ioo (0 : ℝ) ε, (c * smoothBump1D (c * t)) * Y₀ := by
      rw [integral_mul_const, hmass, one_mul]
    nth_rw 1 [hY0]
    rw [← integral_sub hprod_int (hker_int.mul_const Y₀)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
  rw [hdiff, ← Real.norm_eq_abs]
  have hbd : ‖∫ t in Set.Ioo (0 : ℝ) ε, (c * smoothBump1D (c * t)) * (Y t - Y₀)‖ ≤
      ∫ t in Set.Ioo (0 : ℝ) ε, (c * smoothBump1D (c * t)) * (η / 2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae
      ((hprod_int.sub (hker_int.mul_const Y₀)).congr
        (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)).norm
      (hker_int.mul_const (η / 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hker_nn : 0 ≤ c * smoothBump1D (c * t) := mul_nonneg hc_pos.le (hnn _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans hε_lt_δ
    have hY_near : |Y t - Y₀| ≤ η / 2 := by
      rw [← Real.dist_eq]
      exact (hδ ht.1 ht_dist).le
    exact mul_le_mul_of_nonneg_left hY_near hker_nn
  rw [integral_mul_const, hmass, one_mul] at hbd
  linarith

/-- Extending `SatisfiesLocalEnergyInequalityPos` down to `t = 0` using
smooth time cutoffs `smoothStep(t/ε) φ(t, x)` and strong attainment `u(t) → u_in`. -/
lemma lei_to_zero
    {u : ℝ → EnergySpace} {gradU : ℝ → Space3 → Fin 3 → Space3}
    {p : ℝ → Space3 → ℝ} {u_in : EnergySpace}
    (hE : EnergyClass u gradU p)
    (hp_meas : ∀ T : ℝ, 0 < T →
      AEStronglyMeasurable (fun tx : ℝ × Space3 => p tx.1 tx.2) (SpaceTimeMeasure T))
    (htr : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u_in))
    (hlei_pos : SatisfiesLocalEnergyInequalityPos u gradU p) :
    SatisfiesLocalEnergyInequality u gradU p u_in := by
  intro φ hφ_cd hφ_supp hφ_nn
  rcases smoothStep_props with ⟨hstep_cd, hstep_deriv, hstep_zero, hstep_one, hstep_bd⟩
  rcases smoothBump1D_props with ⟨hbump_cd, hbump_nn, _, _, _, _⟩
  rcases exists_time_horizon_spacetime hφ_supp with ⟨T, hT2, hT_zero⟩
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  rcases hE T hT_pos with ⟨r, hr_ae, hr_meas, hr_int2, hr_int3, hpr_int, hgrad_int⟩
  rcases smooth_compact_spacetime_test_bounds hφ_cd hφ_supp with ⟨_, _, _, Cφ, _, hCφ⟩
  -- Any test `ψ` vanishing for `t > T - 1` has `leiIntegrand` identically zero for `t ≥ T`.
  have hzero_ge_T : ∀ (ψ : ℝ × Space3 → ℝ),
      (∀ t : ℝ, T - 1 < t → ∀ x : Space3, ψ =ᶠ[𝓝 (t, x)] 0) →
      ∀ t : ℝ, T ≤ t → (∫ x : Space3, leiIntegrand (fun s => (u s).1) gradU p ψ t x) = 0 := by
    intro ψ hψz t ht
    have hgt : T - 1 < t := by linarith
    have hall : (fun x : Space3 => leiIntegrand (fun s => (u s).1) gradU p ψ t x) = fun _ => 0 := by
      ext x
      have hev := hψz t hgt x
      have hval : ψ (t, x) = 0 := hev.self_of_nhds
      have hslice_zero : (fun y : Space3 => ψ (t, y)) = fun _ => 0 :=
        funext fun y => (hψz t hgt y).self_of_nhds
      have htd : timeDerivScalar ψ t x = 0 := by
        have h1 : (fun s : ℝ => ψ (s, x)) =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) :=
          hev.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)
        unfold timeDerivScalar
        rw [h1.deriv_eq, deriv_const]
      have hgd : gradScalar (fun y => ψ (t, y)) x = 0 := by
        rw [hslice_zero]
        ext i
        change fderiv ℝ (fun _ : Space3 => (0 : ℝ)) x (basis3 i) = 0
        simp
      have hlp : laplacianScalar (fun y => ψ (t, y)) x = 0 := by
        rw [hslice_zero]
        unfold laplacianScalar divVec
        have hg0 : gradScalar (fun _ : Space3 => (0 : ℝ)) = fun _ => 0 := by
          ext y i
          change fderiv ℝ (fun _ : Space3 => (0 : ℝ)) y (basis3 i) = 0
          simp
        rw [hg0]
        simp [partialDerivScalar]
      simp [leiIntegrand, hval, htd, hgd, hlp]
    rw [hall, integral_zero]
  -- Rewrite LHS integral for `φ` as a product integral of `leiIntegrand r` on `SpaceTimeMeasure T`.
  have hL_int : Integrable (fun tx : ℝ × Space3 => leiIntegrand r gradU p φ tx.1 tx.2)
      (SpaceTimeMeasure T) :=
    integrable_leiIntegrand hr_meas hr_int2 hr_int3 hpr_int hgrad_int (hp_meas T hT_pos)
      hφ_cd hφ_supp
  have hφ_Ioi_eq :
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3, leiIntegrand (fun s => (u s).1) gradU p φ t x) =
      ∫ tx : ℝ × Space3, leiIntegrand r gradU p φ tx.1 tx.2 ∂(SpaceTimeMeasure T) := by
    rw [setIntegral_Ioi_eq_Ioo_of_ge_zero hT_pos (hzero_ge_T φ hT_zero), SpaceTimeMeasure,
      integral_prod _ hL_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    refine integral_congr_ae ?_
    filter_upwards [hr_ae t ht] with x hx
    simp only [leiIntegrand, hx]
  -- Weighted energy `Y(t) = ∫ ‖u(t,x)‖² φ(t,x) dx`.
  let Y : ℝ → ℝ := fun t => ∫ x : Space3, ‖((u t).1 : Space3 → Space3) x‖ ^ 2 * φ (t, x)
  let Y₀ : ℝ := ∫ x : Space3, ‖(u_in.1 : Space3 → Space3) x‖ ^ 2 * φ (0, x)
  have hr2φ_int : Integrable (fun tx : ℝ × Space3 => ‖r tx.1 tx.2‖ ^ 2 * φ tx)
      (SpaceTimeMeasure T) := by
    refine (hr_int2.mul_const Cφ).mono'
      ((hr_meas.norm.pow 2).mul hφ_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun tx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hCφ tx.1 tx.2).1 (sq_nonneg _)
  have hY_eq_r : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Y t = ∫ x : Space3, ‖r t x‖ ^ 2 * φ (t, x) := by
    intro t ht
    refine integral_congr_ae ?_
    filter_upwards [hr_ae t ht] with x hx
    rw [hx]
  have hY_int : IntegrableOn Y (Set.Ioo (0 : ℝ) T) volume := by
    have h1 : Integrable (fun t : ℝ => ∫ x : Space3, ‖‖r t x‖ ^ 2 * φ (t, x)‖)
        (volume.restrict (Set.Ioo (0 : ℝ) T)) := hr2φ_int.integral_norm_prod_left
    refine h1.mono' ?_ ?_
    · refine hr2φ_int.aestronglyMeasurable.integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hY_eq_r t ht).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hY_eq_r t ht]
      exact norm_integral_le_integral_norm _
  -- Sequence of cutoffs `φ_n(t, x) = smoothStep((n+1)*t) * φ(t, x)`.
  let φSeq : ℕ → ℝ × Space3 → ℝ := fun n tx => smoothStep (((n : ℝ) + 1) * tx.1) * φ tx
  have hineq_n : ∀ n : ℕ,
      (∫ tx : ℝ × Space3,
          smoothStep (((n : ℝ) + 1) * tx.1) * leiIntegrand r gradU p φ tx.1 tx.2
          ∂(SpaceTimeMeasure T)) ≤
      (1 / 2 : ℝ) *
        ∫ t in Set.Ioo (0 : ℝ) T,
          ((n : ℝ) + 1) * smoothBump1D (((n : ℝ) + 1) * t) * Y t := by
    intro n
    let c : ℝ := (n : ℝ) + 1
    have hc_pos : 0 < c := by positivity
    have hφn_cd : ContDiff ℝ ∞ (φSeq n) :=
      (hstep_cd.comp (contDiff_const.mul contDiff_fst)).mul hφ_cd
    have hφn_supp : HasCompactSupport (φSeq n) :=
      HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun tx htx => by
        by_contra hnot
        exact htx (by simp [φSeq, image_eq_zero_of_notMem_tsupport hnot])
    have hφn_tsupp : tsupport (φSeq n) ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3) := by
      intro tx htx
      refine ⟨?_, trivial⟩
      rw [Set.mem_Ioi]
      by_contra hle
      push Not at hle
      have hlt : tx.1 < (4 * c)⁻¹ := by
        have hpos : 0 < (4 * c)⁻¹ := by positivity
        linarith
      have hopen : IsOpen { p : ℝ × Space3 | p.1 < (4 * c)⁻¹ } :=
        isOpen_lt continuous_fst continuous_const
      have hev0 : φSeq n =ᶠ[𝓝 tx] 0 := by
        filter_upwards [hopen.mem_nhds hlt] with p hp
        have hp' : p.1 < (4 * c)⁻¹ := hp
        have hcp : c * p.1 ≤ 1 / 4 := by
          have h1 : c * p.1 < c * (4 * c)⁻¹ := mul_lt_mul_of_pos_left hp' hc_pos
          have h2 : c * (4 * c)⁻¹ = (1 / 4 : ℝ) := by field_simp [hc_pos.ne']
          linarith
        change smoothStep (c * p.1) * φ p = 0
        rw [hstep_zero (c * p.1) hcp, zero_mul]
      have hnot : tx ∉ tsupport (φSeq n) := by
        rw [notMem_tsupport_iff_eventuallyEq]
        exact hev0
      exact hnot htx
    have hφn_nn : ∀ t : ℝ, 0 < t → ∀ x : Space3, 0 ≤ φSeq n (t, x) := fun t ht x =>
      mul_nonneg (hstep_bd (c * t)).1 (hφ_nn t ht.le x)
    have hpos_n :
        (∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
          leiIntegrand (fun s => (u s).1) gradU p (φSeq n) t x) ≤ 0 :=
      hlei_pos (φSeq n) hφn_cd hφn_supp hφn_tsupp hφn_nn
    have hφn_zero_T : ∀ t : ℝ, T - 1 < t → ∀ x : Space3, φSeq n =ᶠ[𝓝 (t, x)] 0 := by
      intro t ht x
      filter_upwards [hT_zero t ht x] with p hp
      change smoothStep (c * p.1) * φ p = 0
      rw [hp, Pi.zero_apply, mul_zero]
    rw [setIntegral_Ioi_eq_Ioo_of_ge_zero hT_pos (hzero_ge_T (φSeq n) hφn_zero_T)] at hpos_n
    -- Replace `(u t).1` by `r t` and expand `leiIntegrand r gradU p (φSeq n)`.
    have hslice_cd : ∀ t : ℝ, ContDiff ℝ ∞ (fun y : Space3 => φ (t, y)) := fun t =>
      hφ_cd.comp (contDiff_const.prodMk contDiff_id)
    have hexpand : ∀ (t : ℝ) (x : Space3),
        leiIntegrand r gradU p (φSeq n) t x =
          -(1 / 2 : ℝ) * (c * smoothBump1D (c * t) * (‖r t x‖ ^ 2 * φ (t, x))) +
            smoothStep (c * t) * leiIntegrand r gradU p φ t x := by
      intro t x
      have htd : timeDerivScalar (φSeq n) t x =
          (c * smoothBump1D (c * t)) * φ (t, x) + smoothStep (c * t) * timeDerivScalar φ t x := by
        have h1 : HasDerivAt (fun s : ℝ => smoothStep (c * s)) (c * smoothBump1D (c * t)) t := by
          have hc_id : HasDerivAt (fun s : ℝ => c * s) c t := by
            simpa using (hasDerivAt_id t).const_mul c
          have hcomp := (hstep_deriv (c * t)).comp t hc_id
          rw [mul_comm (smoothBump1D (c * t)) c] at hcomp
          exact hcomp
        have h2 : HasDerivAt (fun s : ℝ => φ (s, x)) (timeDerivScalar φ t x) t :=
          ((hφ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
        exact (h1.mul h2).deriv
      have hgd : gradScalar (fun y => φSeq n (t, y)) x =
          smoothStep (c * t) • gradScalar (fun y => φ (t, y)) x :=
        gradScalar_const_mul (hslice_cd t) (smoothStep (c * t)) x
      have hlp : laplacianScalar (fun y => φSeq n (t, y)) x =
          smoothStep (c * t) * laplacianScalar (fun y => φ (t, y)) x :=
        laplacianScalar_const_mul (hslice_cd t) (smoothStep (c * t)) x
      dsimp only [leiIntegrand]
      rw [htd, hgd, hlp, real_inner_smul_right]
      have hφeq : φSeq n (t, x) = smoothStep (c * t) * φ (t, x) := rfl
      rw [hφeq]
      ring
    -- Both summands are jointly integrable on `SpaceTimeMeasure T`.
    have hterm1_int : Integrable
        (fun tx : ℝ × Space3 =>
          -(1 / 2 : ℝ) * (c * smoothBump1D (c * tx.1) * (‖r tx.1 tx.2‖ ^ 2 * φ tx)))
        (SpaceTimeMeasure T) := by
      rcases exists_bound_of_continuous_of_support_subset_isCompact
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hbump_cd.continuous
        (fun s hs => by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with h1 | h2
          · exact smoothBump1D_props.2.2.1 s (by linarith)
          · exact smoothBump1D_props.2.2.2.1 s (by linarith)) with ⟨Cb, hCb_nn, hCb⟩
      refine (hr2φ_int.norm.const_mul ((1 / 2 : ℝ) * (c * Cb))).mono'
        (((continuous_const.mul (hbump_cd.continuous.comp
          (continuous_const.mul continuous_fst))).aestronglyMeasurable.mul
            hr2φ_int.aestronglyMeasurable).const_mul (-(1 / 2 : ℝ)))
        (Eventually.of_forall fun tx => ?_)
      have hhalf : |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, hhalf, abs_of_pos hc_pos,
        abs_of_nonneg (hbump_nn _), ← Real.norm_eq_abs]
      have hb_le : smoothBump1D (c * tx.1) ≤ Cb := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hbump_nn _)] using hCb (c * tx.1)
      have h1 : c * smoothBump1D (c * tx.1) * ‖‖r tx.1 tx.2‖ ^ 2 * φ tx‖ ≤
          (c * Cb) * ‖‖r tx.1 tx.2‖ ^ 2 * φ tx‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le hc_pos.le) (norm_nonneg _)
      linarith
    have hterm2_int : Integrable
        (fun tx : ℝ × Space3 => smoothStep (c * tx.1) * leiIntegrand r gradU p φ tx.1 tx.2)
        (SpaceTimeMeasure T) := by
      refine hL_int.norm.mono'
        ((hstep_cd.continuous.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable.mul
          hL_int.aestronglyMeasurable)
        (Eventually.of_forall fun tx => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hstep_bd (c * tx.1)).1, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hstep_bd (c * tx.1)).2
    have hφn_int : Integrable
        (fun tx : ℝ × Space3 => leiIntegrand r gradU p (φSeq n) tx.1 tx.2)
        (SpaceTimeMeasure T) :=
      (hterm1_int.add hterm2_int).congr (Eventually.of_forall fun tx => (hexpand tx.1 tx.2).symm)
    have hiter_eq :
        (∫ t in Set.Ioo (0 : ℝ) T, ∫ x : Space3,
          leiIntegrand (fun s => (u s).1) gradU p (φSeq n) t x) =
        ∫ tx : ℝ × Space3, leiIntegrand r gradU p (φSeq n) tx.1 tx.2 ∂(SpaceTimeMeasure T) := by
      rw [SpaceTimeMeasure, integral_prod _ hφn_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      refine integral_congr_ae ?_
      filter_upwards [hr_ae t ht] with x hx
      simp only [leiIntegrand, hx]
    rw [hiter_eq] at hpos_n
    have hsplit_st :
        (∫ tx : ℝ × Space3, leiIntegrand r gradU p (φSeq n) tx.1 tx.2 ∂(SpaceTimeMeasure T)) =
        -(1 / 2 : ℝ) *
          (∫ t in Set.Ioo (0 : ℝ) T, c * smoothBump1D (c * t) * Y t) +
        (∫ tx : ℝ × Space3,
          smoothStep (c * tx.1) * leiIntegrand r gradU p φ tx.1 tx.2 ∂(SpaceTimeMeasure T)) := by
      have hcongr :
          (∫ tx : ℝ × Space3, leiIntegrand r gradU p (φSeq n) tx.1 tx.2 ∂(SpaceTimeMeasure T)) =
          (∫ tx : ℝ × Space3,
            (-(1 / 2 : ℝ) * (c * smoothBump1D (c * tx.1) * (‖r tx.1 tx.2‖ ^ 2 * φ tx)) +
              smoothStep (c * tx.1) * leiIntegrand r gradU p φ tx.1 tx.2)
            ∂(SpaceTimeMeasure T)) :=
        integral_congr_ae (Eventually.of_forall fun tx => hexpand tx.1 tx.2)
      rw [hcongr, integral_add hterm1_int hterm2_int, integral_const_mul]
      congr 2
      have h1_bare : Integrable
          (fun tx : ℝ × Space3 => c * smoothBump1D (c * tx.1) * (‖r tx.1 tx.2‖ ^ 2 * φ tx))
          (SpaceTimeMeasure T) := by
        have h := hterm1_int.const_mul (-2 : ℝ)
        refine h.congr (Eventually.of_forall fun tx => by ring)
      rw [SpaceTimeMeasure, integral_prod _ h1_bare]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      dsimp only
      rw [integral_const_mul, ← hY_eq_r t ht]
    rw [hsplit_st] at hpos_n
    linarith
  -- Pass `n → ∞`: LHS tends to `∫ leiIntegrand r gradU p φ`, RHS tends to `(1/2) * Y₀`.
  have hlhs_lim : Filter.Tendsto
      (fun n : ℕ =>
        ∫ tx : ℝ × Space3,
          smoothStep (((n : ℝ) + 1) * tx.1) * leiIntegrand r gradU p φ tx.1 tx.2
          ∂(SpaceTimeMeasure T))
      Filter.atTop
      (nhds (∫ tx : ℝ × Space3, leiIntegrand r gradU p φ tx.1 tx.2 ∂(SpaceTimeMeasure T))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun tx : ℝ × Space3 => ‖leiIntegrand r gradU p φ tx.1 tx.2‖) ?_ hL_int.norm ?_ ?_
    · intro n
      exact ((hstep_cd.continuous.comp
        (continuous_const.mul continuous_fst)).aestronglyMeasurable.mul
          hL_int.aestronglyMeasurable)
    · intro n
      refine Eventually.of_forall fun tx => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hstep_bd _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hstep_bd _).2
    · have ht_pos_ae : ∀ᵐ tx : ℝ × Space3 ∂(SpaceTimeMeasure T), 0 < tx.1 := by
        have h1 : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) T)), 0 < t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact ht.1
        exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
      filter_upwards [ht_pos_ae] with tx htx_pos
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (tx.1⁻¹)) fun n hn => ?_
      have hge : (3 / 4 : ℝ) ≤ ((n : ℝ) + 1) * tx.1 := by
        have h1 : tx.1⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        have h2 : 1 ≤ ((n : ℝ) + 1) * tx.1 := by
          have h3 : tx.1⁻¹ * tx.1 ≤ ((n : ℝ) + 1) * tx.1 :=
            mul_le_mul_of_nonneg_right (by linarith) htx_pos.le
          rwa [inv_mul_cancel₀ htx_pos.ne'] at h3
        linarith
      rw [hstep_one _ hge, one_mul]
  have hrhs_lim : Filter.Tendsto
      (fun n : ℕ =>
        (1 / 2 : ℝ) *
          ∫ t in Set.Ioo (0 : ℝ) T,
            ((n : ℝ) + 1) * smoothBump1D (((n : ℝ) + 1) * t) * Y t)
      Filter.atTop (nhds ((1 / 2 : ℝ) * Y₀)) :=
    (tendsto_bump1D_right_zero hT1 hY_int
      (tendsto_weighted_energy_zero htr hφ_cd hφ_supp)).const_mul (1 / 2 : ℝ)
  change (∫ t in Set.Ioi (0 : ℝ), ∫ x : Space3,
      leiIntegrand (fun s => (u s).1) gradU p φ t x) ≤ (1 / 2 : ℝ) * Y₀
  rw [hφ_Ioi_eq]
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hineq_n)

end NavierStokesPrevalence
