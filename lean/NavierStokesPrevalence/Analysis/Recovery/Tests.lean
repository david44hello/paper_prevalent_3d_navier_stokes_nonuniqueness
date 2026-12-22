-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.Recovery

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Derivatives of space-time test fields as joint derivatives -/

/-- The pairing of two square-integrable fields is integrable. -/
lemma integrable_inner_memLp {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → Space3} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun tx => inner ℝ (f tx) (g tx)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with tx h1 h2
  rw [h1, h2]

/-- The spatial derivative `∂_k f` of a function of `(s, y)`, as a joint derivative. -/
noncomputable def jointDeriv (k : Fin 3) (f : ℝ × Space3 → ℝ) (tx : ℝ × Space3) : ℝ := fderiv ℝ f tx (0, basis3 k)

/-- The time derivative of a field of `(s, y)`, as a joint derivative. -/
noncomputable def jointTime (η : ℝ × Space3 → Space3) (tx : ℝ × Space3) : Space3 := fderiv ℝ η tx (1, 0)

/-- The adjoint heat operator `(∂_t + Δ) η`. -/
noncomputable def heatAdj (η : ℝ × Space3 → Space3) (tx : ℝ × Space3) : Space3 :=
  timeDerivVec η tx.1 tx.2 + laplacianVec (fun x => η (tx.1, x)) tx.2

lemma contDiff_comp_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : E → Space3} (hη : ContDiff ℝ ∞ η)
    (i : Fin 3) : ContDiff ℝ ∞ (fun tx => η tx i) :=
  (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp hη

lemma tsupport_comp_apply_subset {E : Type} [TopologicalSpace E] (η : E → Space3) (i : Fin 3) :
    tsupport (fun tx => η tx i) ⊆ tsupport η := by
  refine closure_mono ?_
  intro tx htx h0
  exact htx (by simp [h0])

lemma hasCompactSupport_comp_apply {E : Type} [TopologicalSpace E] {η : E → Space3} (hη : HasCompactSupport η)
    (i : Fin 3) : HasCompactSupport (fun tx => η tx i) :=
  hη.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_apply_subset η i)

lemma contDiff_jointDeriv {f : ℝ × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) : ContDiff ℝ ∞ (jointDeriv k f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma tsupport_jointDeriv_subset (f : ℝ × Space3 → ℝ) (k : Fin 3) : tsupport (jointDeriv k f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

lemma partialDerivScalar_slice {f : ℝ × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) (s : ℝ) (y : Space3) :
    partialDerivScalar k (fun x => f (s, x)) y = jointDeriv k f (s, y) := by
  have hd : HasFDerivAt f (fderiv ℝ f (s, y)) (s, y) := (hf.differentiable (by simp) (s, y)).hasFDerivAt
  have hc := hd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)
  have : fderiv ℝ (fun x => f (s, x)) y = (fderiv ℝ f (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space3) := hc.fderiv
  simp [partialDerivScalar, jointDeriv, this]

lemma timeDerivVec_eq {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (s : ℝ) (y : Space3) :
    timeDerivVec η s y = jointTime η (s, y) := by
  have hd : HasFDerivAt η (fderiv ℝ η (s, y)) (s, y) := (hη.differentiable (by simp) (s, y)).hasFDerivAt
  have hc := hd.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s y)
  have h2 : HasDerivAt (fun q => η (q, y)) (((fderiv ℝ η (s, y)).comp (ContinuousLinearMap.inl ℝ ℝ Space3)) 1) s :=
    hc.hasDerivAt
  simpa [timeDerivVec, jointTime] using h2.deriv

lemma laplacianVec_slice {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (s : ℝ) (y : Space3) (i : Fin 3) :
    laplacianVec (fun x => η (s, x)) y i = ∑ k : Fin 3, jointDeriv k (jointDeriv k (fun tx => η tx i)) (s, y) := by
  change laplacianScalar (fun x => η (s, x) i) y = _
  unfold laplacianScalar divVec
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (fun x => gradScalar (fun x => η (s, x) i) x k) = fun x => jointDeriv k (fun tx => η tx i) (s, x) := by
    funext x
    change partialDerivScalar k (fun x => η (s, x) i) x = _
    exact partialDerivScalar_slice (contDiff_comp_apply hη i) k s x
  rw [h1]
  exact partialDerivScalar_slice (contDiff_jointDeriv (contDiff_comp_apply hη i) k) k s y

lemma heatAdj_apply {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (tx : ℝ × Space3) (i : Fin 3) :
    heatAdj η tx i = jointTime η tx i + ∑ k : Fin 3, jointDeriv k (jointDeriv k (fun tx => η tx i)) tx := by
  obtain ⟨s, y⟩ := tx
  simp [heatAdj, timeDerivVec_eq hη, laplacianVec_slice hη]

lemma continuous_jointTime {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) : Continuous (jointTime η) :=
  (hη.continuous_fderiv (by simp)).clm_apply continuous_const

lemma continuous_heatAdj {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) : Continuous (heatAdj η) := by
  have hc : ∀ i : Fin 3, Continuous fun tx => heatAdj η tx i := by
    intro i
    simp_rw [heatAdj_apply hη]
    refine ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).continuous.comp (continuous_jointTime hη)).add ?_
    exact continuous_finsetSum _ fun k _ =>
      (contDiff_jointDeriv (contDiff_jointDeriv (contDiff_comp_apply hη i) k) k).continuous
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi hc)

lemma heatAdj_eq_zero {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) {tx : ℝ × Space3} (htx : tx ∉ tsupport η) :
    heatAdj η tx = 0 := by
  ext i
  rw [heatAdj_apply hη]
  have h1 : jointTime η tx = 0 := by
    refine image_eq_zero_of_notMem_tsupport (f := jointTime η) fun h => htx ?_
    exact tsupport_fderiv_apply_subset ℝ _ h
  have h2 : ∀ k : Fin 3, jointDeriv k (jointDeriv k (fun tx => η tx i)) tx = 0 := fun k =>
    image_eq_zero_of_notMem_tsupport fun h => htx (tsupport_comp_apply_subset η i
      (tsupport_jointDeriv_subset _ k (tsupport_jointDeriv_subset _ k h)))
  simp [h1, h2]

lemma hasCompactSupport_heatAdj {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    HasCompactSupport (heatAdj η) :=
  HasCompactSupport.intro hs.isCompact fun _ htx => heatAdj_eq_zero hη htx

lemma jointDeriv_comp_eq_zero {η : ℝ × Space3 → Space3} (i k : Fin 3) {tx : ℝ × Space3} (htx : tx ∉ tsupport η) :
    jointDeriv k (fun tx => η tx i) tx = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => htx (tsupport_comp_apply_subset η i (tsupport_jointDeriv_subset _ k h))

lemma hasCompactSupport_jointDeriv_comp {η : ℝ × Space3 → Space3} (hs : HasCompactSupport η) (i k : Fin 3) :
    HasCompactSupport (jointDeriv k (fun tx => η tx i)) :=
  HasCompactSupport.intro hs.isCompact fun _ htx => jointDeriv_comp_eq_zero i k htx

/-! ## Parabolic scaling of tests -/

/-- The parabolic scaling `(s, y) ↦ (r s, c y)`. -/
noncomputable def paraScale (r c : ℝ) : ℝ × Space3 →L[ℝ] ℝ × Space3 :=
  (r • ContinuousLinearMap.fst ℝ ℝ Space3).prod (c • ContinuousLinearMap.snd ℝ ℝ Space3)

lemma paraScale_apply (r c : ℝ) (tx : ℝ × Space3) : paraScale r c tx = (r * tx.1, c • tx.2) := rfl

lemma paraScale_mk (r c s : ℝ) (y : Space3) : paraScale r c (s, y) = (r * s, c • y) := rfl

lemma fderiv_comp_paraScale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × Space3 → F}
    (hf : ContDiff ℝ ∞ f) (r c : ℝ) (tx v : ℝ × Space3) :
    fderiv ℝ (fun q => f (paraScale r c q)) tx v = fderiv ℝ f (paraScale r c tx) (paraScale r c v) := by
  have hd := (hf.differentiable (by simp) (paraScale r c tx)).hasFDerivAt.comp tx (paraScale r c).hasFDerivAt
  have : fderiv ℝ (fun q => f (paraScale r c q)) tx = (fderiv ℝ f (paraScale r c tx)).comp (paraScale r c) := hd.fderiv
  rw [this]; rfl

lemma jointDeriv_paraScale {f : ℝ × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (r c : ℝ) (k : Fin 3) (tx : ℝ × Space3) :
    jointDeriv k (fun q => f (paraScale r c q)) tx = c * jointDeriv k f (paraScale r c tx) := by
  unfold jointDeriv
  rw [fderiv_comp_paraScale hf]
  have : paraScale r c (0, basis3 k) = c • ((0 : ℝ), basis3 k) := by simp [paraScale_apply]
  rw [this, map_smul, smul_eq_mul]

lemma jointTime_paraScale {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) (r c : ℝ) (tx : ℝ × Space3) :
    jointTime (fun q => η (paraScale r c q)) tx = r • jointTime η (paraScale r c tx) := by
  unfold jointTime
  rw [fderiv_comp_paraScale hη]
  have : paraScale r c (1, 0) = r • ((1 : ℝ), (0 : Space3)) := by simp [paraScale_apply]
  rw [this, map_smul]

lemma contDiff_paraScale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × Space3 → F}
    (hf : ContDiff ℝ ∞ f) (r c : ℝ) : ContDiff ℝ ∞ (fun q => f (paraScale r c q)) :=
  hf.comp (paraScale r c).contDiff

lemma heatAdj_paraScale {η : ℝ × Space3 → Space3} (hη : ContDiff ℝ ∞ η) {r c : ℝ} (hrc : c * c = r) (tx : ℝ × Space3) :
    heatAdj (fun q => η (paraScale r c q)) tx = r • heatAdj η (paraScale r c tx) := by
  ext i
  rw [heatAdj_apply (contDiff_paraScale hη r c), jointTime_paraScale hη]
  simp only [PiLp.smul_apply]
  rw [heatAdj_apply hη, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi := contDiff_comp_apply hη i
  have h1 : jointDeriv k (fun q => η (paraScale r c q) i) =
      fun q => c * jointDeriv k (fun q => η q i) (paraScale r c q) := funext fun q => jointDeriv_paraScale hi r c k q
  have h2 : jointDeriv k (fun q => c * jointDeriv k (fun q => η q i) (paraScale r c q)) tx =
      c * jointDeriv k (fun q => jointDeriv k (fun q => η q i) (paraScale r c q)) tx := by
    unfold jointDeriv
    rw [fderiv_const_mul]
    · rfl
    · exact (contDiff_paraScale (contDiff_jointDeriv hi k) r c).differentiable (by simp) tx
  rw [h1, h2, jointDeriv_paraScale (contDiff_jointDeriv hi k), ← hrc, smul_eq_mul, mul_assoc]

/-! ## Gradients and dilations in space -/

lemma gradScalar_comp_smul (φ : Space3 → ℝ) (c : ℝ) (y : Space3) :
    gradScalar (fun x => φ (c • x)) y = c • gradScalar φ (c • y) := by
  ext i
  change fderiv ℝ (fun x => φ (c • x)) y (basis3 i) = c * fderiv ℝ φ (c • y) (basis3 i)
  rw [fderiv_comp_smul]
  rfl

lemma isSmoothCompactScalar_comp_smul {φ : Space3 → ℝ} (hφ : IsSmoothCompactScalar φ) {c : ℝ} (hc : c ≠ 0) :
    IsSmoothCompactScalar (fun x => φ (c • x)) :=
  ⟨hφ.1.comp (contDiff_const_smul c), hφ.2.comp_smul hc⟩

lemma continuous_slice {η : ℝ × Space3 → Space3} (hη : Continuous η) (s : ℝ) : Continuous fun y => η (s, y) :=
  hη.comp (Continuous.prodMk_right s)

lemma hasCompactSupport_slice {F : Type} [Zero F] {f : ℝ × Space3 → F} (hf : HasCompactSupport f) (s : ℝ) :
    HasCompactSupport fun y => f (s, y) := by
  refine HasCompactSupport.intro (hf.isCompact.image continuous_snd) fun y hy => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨(s, y), h, rfl⟩

end NavierStokesPrevalence.Recovery
