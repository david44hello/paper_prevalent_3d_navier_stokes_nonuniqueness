-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.LerayHopf

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Space-time test functions and their derivatives -/

/-- Continuous functions that vanish off a compact set `S`. -/
def VanishesOff {F : Type*} [TopologicalSpace F] [Zero F] (S : Set (ℝ × Space3)) (f : ℝ × Space3 → F) : Prop :=
  Continuous f ∧ ∀ z ∉ S, f z = 0

/-- Smooth functions that vanish off a closed set `S`. -/
def SmoothOff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set (ℝ × Space3)) (f : ℝ × Space3 → F) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ z ∉ S, f z = 0

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set (ℝ × Space3)} {f : ℝ × Space3 → F}

lemma SmoothOff.vanishesOff (hf : SmoothOff S f) : VanishesOff S f := ⟨hf.1.continuous, hf.2⟩

lemma SmoothOff.dir (hS : IsClosed S) (hf : SmoothOff S f) (v : ℝ × Space3) : SmoothOff S fun z => fderiv ℝ f z v := by
  refine ⟨(hf.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const, fun z hz => ?_⟩
  have h : f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hS.isOpen_compl.mem_nhds hz] with y hy using hf.2 y hy
  have h1 : fderiv ℝ f z = 0 := by rw [h.fderiv_eq, fderiv_fun_const]; rfl
  change fderiv ℝ f z v = 0
  rw [h1]
  rfl

lemma SmoothOff.coord {f : ℝ × Space3 → Space3} (hf : SmoothOff S f) (i : Fin 3) : SmoothOff S fun z => f z i := by
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf.1, fun z hz => ?_⟩
  change f z i = 0
  rw [hf.2 z hz]
  rfl

lemma fderiv_slice (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) (x v : Space3) :
    fderiv ℝ (fun y => f (t, y)) x v = fderiv ℝ f (t, x) (0, v) := by
  have h1 : HasFDerivAt f (fderiv ℝ f (t, x)) (t, x) := (hf.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Space3 => ((t, y) : ℝ × Space3)) (ContinuousLinearMap.inr ℝ ℝ Space3) x := hasFDerivAt_prodMk_right t x
  have h3 := (h1.comp x h2).fderiv
  change fderiv ℝ (f ∘ fun y => (t, y)) x v = _
  rw [h3]
  rfl

lemma deriv_slice (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) (x : Space3) :
    deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
  have h1 : HasFDerivAt f (fderiv ℝ f (t, x)) (t, x) := (hf.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (fun s : ℝ => ((s, x) : ℝ × Space3)) (ContinuousLinearMap.inl ℝ ℝ Space3) t := hasFDerivAt_prodMk_left t x
  have h3 := (h1.comp t h2).hasDerivAt.deriv
  change deriv (f ∘ fun s => (s, x)) t = _
  rw [h3]
  rfl

end Calculus

section Fields

variable {S : Set (ℝ × Space3)}

lemma vanishesOff_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × Space3 → ℝ} (h : ∀ i, VanishesOff S (f i)) :
    VanishesOff S fun z => ∑ i ∈ s, f i z :=
  ⟨continuous_finsetSum _ fun i _ => (h i).1, fun z hz => Finset.sum_eq_zero fun i _ => (h i).2 z hz⟩

lemma VanishesOff.add {F : Type*} [NormedAddCommGroup F] {f g : ℝ × Space3 → F} (hf : VanishesOff S f) (hg : VanishesOff S g) :
    VanishesOff S fun z => f z + g z :=
  ⟨hf.1.add hg.1, fun z hz => by change f z + g z = 0; rw [hf.2 z hz, hg.2 z hz, add_zero]⟩

lemma vanishesOff_vec {f : ℝ × Space3 → Space3} (h : ∀ i, VanishesOff S fun z => f z i) : VanishesOff S f :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => (h i).1), fun z hz => by
    ext i
    exact (h i).2 z hz⟩

lemma partialDerivScalar_slice {f : ℝ × Space3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) (t : ℝ) (x : Space3) :
    partialDerivScalar i (fun y => f (t, y)) x = fderiv ℝ f (t, x) (0, basis3 i) := fderiv_slice hf t x _

lemma vanishesOff_partial (hS : IsClosed S) {f : ℝ × Space3 → ℝ} (hf : SmoothOff S f) (i : Fin 3) :
    SmoothOff S fun z : ℝ × Space3 => partialDerivScalar i (fun y => f (z.1, y)) z.2 := by
  have h := hf.dir hS (0, basis3 i)
  have e : (fun z : ℝ × Space3 => partialDerivScalar i (fun y => f (z.1, y)) z.2) = fun z => fderiv ℝ f z (0, basis3 i) :=
    funext fun z => partialDerivScalar_slice hf.1 i z.1 z.2
  rw [e]
  exact h

lemma vanishesOff_grad (hS : IsClosed S) {f : ℝ × Space3 → ℝ} (hf : SmoothOff S f) :
    VanishesOff S fun z : ℝ × Space3 => gradScalar (fun y => f (z.1, y)) z.2 :=
  vanishesOff_vec fun i => (vanishesOff_partial hS hf i).vanishesOff

lemma vanishesOff_laplacian (hS : IsClosed S) {f : ℝ × Space3 → ℝ} (hf : SmoothOff S f) :
    VanishesOff S fun z : ℝ × Space3 => laplacianScalar (fun y => f (z.1, y)) z.2 :=
  vanishesOff_sum Finset.univ fun i => (vanishesOff_partial hS (vanishesOff_partial hS hf i) i).vanishesOff

lemma vanishesOff_time (hS : IsClosed S) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × Space3 → F} (hf : SmoothOff S f) :
    VanishesOff S fun z : ℝ × Space3 => deriv (fun s : ℝ => f (s, z.2)) z.1 := by
  have h := hf.dir hS (1, 0)
  have e : (fun z : ℝ × Space3 => deriv (fun s : ℝ => f (s, z.2)) z.1) = fun z => fderiv ℝ f z (1, 0) :=
    funext fun z => deriv_slice hf.1 z.1 z.2
  rw [e]
  exact h.vanishesOff

lemma vanishesOff_div (hS : IsClosed S) {f : ℝ × Space3 → Space3} (hf : SmoothOff S f) :
    VanishesOff S fun z : ℝ × Space3 => divVec (fun y => f (z.1, y)) z.2 :=
  vanishesOff_sum Finset.univ fun i => (vanishesOff_partial hS (hf.coord i) i).vanishesOff

lemma vanishesOff_laplacianVec (hS : IsClosed S) {f : ℝ × Space3 → Space3} (hf : SmoothOff S f) :
    VanishesOff S fun z : ℝ × Space3 => laplacianVec (fun y => f (z.1, y)) z.2 :=
  vanishesOff_vec fun i => vanishesOff_laplacian hS (hf.coord i)

/-- Continuous functions vanishing off a compact set are bounded. -/
lemma VanishesOff.bounded {F : Type*} [NormedAddCommGroup F] (hS : IsCompact S) {f : ℝ × Space3 → F} (hf : VanishesOff S f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.1.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ S
  · exact (hM z hz).trans (le_max_left _ _)
  · rw [hf.2 z hz, norm_zero]; exact le_max_right _ _

/-- A compact set of positive times lies in a bounded cylinder away from time zero. -/
lemma exists_cylinder (hS : IsCompact S) (h : S ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Space3)) :
    ∃ a b R : ℝ, 0 < a ∧ a < b ∧ 0 < R ∧ S ⊆ Set.Ioo a b ×ˢ Metric.ball (0 : Space3) R := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 2, 1, by norm_num, by norm_num, by norm_num, Set.empty_subset _⟩
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne continuous_fst.continuousOn
  have hz0 : 0 < z.1 := (h hz).1
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball (0 : ℝ × Space3)
  have hR' : ∀ w ∈ S, ‖w‖ < R := fun w hw => by simpa using hR hw
  have hzR : z.1 < R := (le_abs_self _).trans_lt ((norm_fst_le z).trans_lt (hR' z hz))
  refine ⟨z.1 / 2, R, R, by positivity, by linarith, hz0.trans hzR, fun w hw => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have : z.1 ≤ w.1 := hmin hw
    linarith
  · exact (le_abs_self _).trans_lt ((norm_fst_le w).trans_lt (hR' w hw))
  · rw [mem_ball_zero_iff]
    exact (norm_snd_le w).trans_lt (hR' w hw)

end Fields

/-! ## Spatial tests -/

lemma isSmoothCompactVec_partial {η : Space3 → Space3} (hη : IsSmoothCompactVec η) (i : Fin 3) : IsSmoothCompactVec (partialDerivVec i η) :=
  ⟨(hη.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const, hη.2.fderiv_apply ℝ _⟩

/-- Locally integrable fields with the same pairings with test fields agree almost everywhere. -/
lemma ae_eq_of_tests {f f' : Space3 → Space3} (hf : LocallyIntegrable f volume) (hf' : LocallyIntegrable f' volume)
    (h : ∀ η : Space3 → Space3, IsSmoothCompactVec η → ∫ x, inner ℝ (f x) (η x) = ∫ x, inner ℝ (f' x) (η x)) : f =ᵐ[volume] f' := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hf' fun φ hφ hφc => ?_
  have hi : ∀ {w : Space3 → Space3}, LocallyIntegrable w volume → Integrable (fun x => φ x • w x) volume := fun hw =>
    hw.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  refine ext_inner_right ℝ fun w => ?_
  have hη : IsSmoothCompactVec fun x => φ x • w := ⟨hφ.smul contDiff_const, hφc.smul_right⟩
  have e : ∀ {v : Space3 → Space3}, LocallyIntegrable v volume → inner ℝ (∫ x, φ x • v x) w = ∫ x, inner ℝ (v x) (φ x • w) := by
    intro v hv
    rw [real_inner_comm, ← integral_inner (hi hv)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_smul_right, real_inner_comm]
  rw [e hf, e hf']
  exact h _ hη

lemma locallyIntegrable_of_balls {f : Space3 → Space3} (h : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (Metric.ball (0 : Space3) R))) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_ball (0 : Space3)
  have h1 : MemLp f 2 (volume.restrict (Metric.ball (0 : Space3) (max R 1))) := h _ (by positivity)
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) (max R 1))) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h2 : IntegrableOn f (Metric.ball (0 : Space3) (max R 1)) volume := h1.integrable one_le_two
  exact h2.mono_set (hR.trans (Metric.ball_subset_ball (le_max_left _ _)))

end NavierStokesPrevalence.LerayHopf
