-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.Interpolation
public import NavierStokesPrevalence.Analysis.BallInterpolation.WeakGradient
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence.BallInterpolation

open scoped BigOperators ContDiff ENNReal NNReal
open MeasureTheory Filter Topology

/-! # Reflection of smooth fields across a sphere

A `C¹` field `v` is extended from the ball `B_r` to `ℝ³` by `x ↦ χ(x) v(r² x / |x|²)` for `|x| > r`, where `χ` is a
cutoff that vanishes for `|x| ≥ 2r`. The extension is Lipschitz with compact support, and its norms are controlled by
the norms of `v` on `B_r`. -/

/-! ## The folding map -/

/-- The map that is the identity on the closed ball of radius `r` and the inversion in its sphere outside. -/
noncomputable def foldMap (r : ℝ) (x : Space3) : Space3 := if ‖x‖ ≤ r then x else (r ^ 2 / ‖x‖ ^ 2) • x

lemma foldMap_of_le {r : ℝ} {x : Space3} (h : ‖x‖ ≤ r) : foldMap r x = x := by
  unfold foldMap; simp [h]

lemma foldMap_of_lt {r : ℝ} {x : Space3} (h : r < ‖x‖) : foldMap r x = (r ^ 2 / ‖x‖ ^ 2) • x := by
  unfold foldMap; simp [not_le.2 h]

lemma foldMap_eq_inversion {r : ℝ} {x : Space3} (h : r < ‖x‖) :
    foldMap r x = EuclideanGeometry.inversion (0 : Space3) r x := by
  rw [foldMap_of_lt h, EuclideanGeometry.inversion]
  simp [div_pow]

lemma dist_foldMap_mixed {r : ℝ} (hr : 0 < r) {x y : Space3} (hx : ‖x‖ ≤ r) (hy : r < ‖y‖) :
    ‖x - (r ^ 2 / ‖y‖ ^ 2) • y‖ ≤ ‖x - y‖ := by
  have hy0 : 0 < ‖y‖ := hr.trans hy
  set c := r ^ 2 / ‖y‖ ^ 2 with hc
  have hcy : c * ‖y‖ ^ 2 = r ^ 2 := by rw [hc]; field_simp
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hr.le hy.le 2
  have hc0 : 0 ≤ c := by positivity
  have hin : inner ℝ x y ≤ r * ‖y‖ := (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hx hy0.le)
  have h1 : ‖x - c • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (c * inner ℝ x y) + c * r ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hc0, ← hcy]; ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1, h2]
  have h3 : (1 - c) * (2 * inner ℝ x y) ≤ (1 - c) * (2 * (r * ‖y‖)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (1 - c) * (2 * (r * ‖y‖)) ≤ (1 - c) * (‖y‖ ^ 2 + r ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖y‖ - r)]) (by linarith)
  nlinarith

lemma ne_zero_of_lt_norm {r : ℝ} (hr : 0 < r) {x : Space3} (h : r < ‖x‖) : x ≠ 0 :=
  norm_pos_iff.1 (hr.trans h)

lemma lipschitzWith_foldMap {r : ℝ} (hr : 0 < r) : LipschitzWith 1 (foldMap r) := by
  refine LipschitzWith.mk_one fun x y => ?_
  rcases le_or_gt ‖x‖ r with hx | hx <;> rcases le_or_gt ‖y‖ r with hy | hy
  · rw [foldMap_of_le hx, foldMap_of_le hy]
  · rw [foldMap_of_le hx, foldMap_of_lt hy, dist_eq_norm, dist_eq_norm]
    exact dist_foldMap_mixed hr hx hy
  · rw [foldMap_of_le hy, foldMap_of_lt hx, dist_comm, dist_comm x y, dist_eq_norm, dist_eq_norm]
    exact dist_foldMap_mixed hr hy hx
  · rw [foldMap_eq_inversion hx, foldMap_eq_inversion hy, EuclideanGeometry.dist_inversion_inversion
      (ne_zero_of_lt_norm hr hx) (ne_zero_of_lt_norm hr hy), dist_zero_right, dist_zero_right]
    refine mul_le_of_le_one_left dist_nonneg ?_
    have hx0 := hr.trans hx
    have hy0 := hr.trans hy
    rw [div_le_one (by positivity), sq]
    exact mul_le_mul hx.le hy.le hr.le hx0.le

/-! ## The cutoff -/

/-- A Lipschitz cutoff: one on the ball of radius `r`, zero outside the ball of radius `2r`. -/
noncomputable def foldCut (r : ℝ) (x : Space3) : ℝ := max 0 (min 1 (2 - ‖x‖ / r))

lemma foldCut_nonneg (r : ℝ) (x : Space3) : 0 ≤ foldCut r x := le_max_left _ _

lemma foldCut_le_one (r : ℝ) (x : Space3) : foldCut r x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma foldCut_of_le {r : ℝ} (hr : 0 < r) {x : Space3} (h : ‖x‖ ≤ r) : foldCut r x = 1 := by
  have h1 : ‖x‖ / r ≤ 1 := (div_le_one hr).2 h
  rw [foldCut, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma foldCut_of_ge {r : ℝ} (hr : 0 < r) {x : Space3} (h : 2 * r ≤ ‖x‖) : foldCut r x = 0 := by
  have h1 : 2 ≤ ‖x‖ / r := (le_div_iff₀ hr).2 h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma lipschitzWith_foldCut {r : ℝ} (hr : 0 < r) : LipschitzWith (Real.toNNReal r⁻¹) (foldCut r) := by
  have h1 : LipschitzWith (Real.toNNReal r⁻¹) (fun x : Space3 => 2 - ‖x‖ / r) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hr.le), Real.dist_eq, dist_eq_norm]
    have h2 : 2 - ‖x‖ / r - (2 - ‖y‖ / r) = r⁻¹ * (‖y‖ - ‖x‖) := by ring
    rw [h2, abs_mul, abs_of_pos (inv_pos.2 hr), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (inv_nonneg.2 hr.le)
  exact (h1.const_min 1).const_max 0

/-! ## The extension -/

/-- The extension of `v` from the ball of radius `r` by reflection and cutoff. -/
noncomputable def foldExt (r : ℝ) (v : Space3 → Space3) (x : Space3) : Space3 := foldCut r x • v (foldMap r x)

lemma foldExt_of_le {r : ℝ} (hr : 0 < r) (v : Space3 → Space3) {x : Space3} (h : ‖x‖ ≤ r) : foldExt r v x = v x := by
  rw [foldExt, foldCut_of_le hr h, foldMap_of_le h, one_smul]

lemma foldExt_of_ge {r : ℝ} (hr : 0 < r) (v : Space3 → Space3) {x : Space3} (h : 2 * r ≤ ‖x‖) : foldExt r v x = 0 := by
  rw [foldExt, foldCut_of_ge hr h, zero_smul]

lemma norm_foldExt_le (r : ℝ) (v : Space3 → Space3) (x : Space3) : ‖foldExt r v x‖ ≤ ‖v (foldMap r x)‖ := by
  rw [foldExt, norm_smul, Real.norm_of_nonneg (foldCut_nonneg r x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (foldCut_le_one r x)

lemma hasCompactSupport_foldExt {r : ℝ} (hr : 0 < r) (v : Space3 → Space3) : HasCompactSupport (foldExt r v) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) (2 * r)) fun x hx => foldExt_of_ge hr v ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

lemma exists_lipschitzWith_foldExt {r : ℝ} (hr : 0 < r) {v : Space3 → Space3} (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) : ∃ K : ℝ≥0, LipschitzWith K (foldExt r v) := by
  obtain ⟨K, hK⟩ := hv.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hv.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hf : LipschitzWith K (fun x => v (foldMap r x)) := by
    have h := hK.comp (lipschitzWith_foldMap hr)
    rwa [mul_one] at h
  refine ⟨K + Real.toNNReal r⁻¹ * Real.toNNReal M, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 : foldExt r v x - foldExt r v y = foldCut r x • (v (foldMap r x) - v (foldMap r y)) +
      (foldCut r x - foldCut r y) • v (foldMap r y) := by
    unfold foldExt; rw [smul_sub, sub_smul]; abel
  have h2 := hf.dist_le_mul x y
  have h3 := (lipschitzWith_foldCut hr).dist_le_mul x y
  rw [dist_eq_norm] at h2 h3
  rw [dist_eq_norm, h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (foldCut_nonneg r x), NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal M hM0, add_mul]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (foldCut_le_one r x)).trans h2) ?_
  calc ‖foldCut r x - foldCut r y‖ * ‖v (foldMap r y)‖
      ≤ (Real.toNNReal r⁻¹ * dist x y) * M := mul_le_mul h3 (hM _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ## The gradient of the extension -/

/-- The square of the Hilbert--Schmidt norm of the gradient. -/
noncomputable def gradSq (v : Space3 → Space3) (x : Space3) : ℝ := ∑ i : Fin 3, ‖fderiv ℝ v x (basis3 i)‖ ^ 2

lemma gradSq_nonneg (v : Space3 → Space3) (x : Space3) : 0 ≤ gradSq v x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_basis3 (i : Fin 3) : ‖basis3 i‖ = 1 := by simp [basis3]

lemma sum_smul_basis3 (z : Space3) : ∑ i : Fin 3, z i • basis3 i = z := by
  ext j
  fin_cases j <;> simp [basis3, Fin.sum_univ_three]

lemma norm_sq_apply_le (L : Space3 →L[ℝ] Space3) (z : Space3) :
    ‖L z‖ ^ 2 ≤ (∑ i : Fin 3, ‖L (basis3 i)‖ ^ 2) * ‖z‖ ^ 2 := by
  have h1 : L z = ∑ i : Fin 3, z i • L (basis3 i) := by
    conv_lhs => rw [← sum_smul_basis3 z]
    simp
  have h2 : ‖L z‖ ≤ ∑ i : Fin 3, ‖L (basis3 i)‖ * ‖z i‖ := by
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
  calc ‖L z‖ ^ 2 ≤ (∑ i : Fin 3, ‖L (basis3 i)‖ * ‖z i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ (∑ i : Fin 3, ‖L (basis3 i)‖ ^ 2) * ∑ i : Fin 3, ‖z i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [EuclideanSpace.norm_sq_eq z]

lemma fderiv_foldExt_of_lt {r : ℝ} (hr : 0 < r) (v : Space3 → Space3) {x : Space3} (h : ‖x‖ < r) :
    fderiv ℝ (foldExt r v) x = fderiv ℝ v x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
  exact foldExt_of_le hr v (le_of_lt hy)

lemma fderiv_foldExt_of_gt {r : ℝ} (hr : 0 < r) (v : Space3 → Space3) {x : Space3} (h : 2 * r < ‖x‖) :
    fderiv ℝ (foldExt r v) x = 0 := by
  have h1 : foldExt r v =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
    exact foldExt_of_ge hr v (le_of_lt hy)
  rw [h1.fderiv_eq]
  simp

lemma gradSq_foldExt_le {r : ℝ} (hr : 0 < r) {v : Space3 → Space3} (hv : Differentiable ℝ v) {x : Space3}
    (h : r < ‖x‖) (hd : DifferentiableAt ℝ (foldCut r) x) :
    gradSq (foldExt r v) x ≤ 6 * (gradSq v (foldMap r x) + r⁻¹ ^ 2 * ‖v (foldMap r x)‖ ^ 2) := by
  have hx0 : x ≠ 0 := ne_zero_of_lt_norm hr h
  have hxn : 0 < ‖x‖ := hr.trans h
  have hinv := EuclideanGeometry.hasFDerivAt_inversion (R := r) hx0
  set D : Space3 →L[ℝ] Space3 := (r / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection : Space3 →L[ℝ] Space3) with hD
  have hDn : ∀ z : Space3, ‖D z‖ ≤ ‖z‖ := by
    intro z
    have h1 : ‖D z‖ = (r / ‖x‖) ^ 2 * ‖z‖ := by
      rw [hD, dist_zero_right, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      congr 1
      exact LinearIsometryEquiv.norm_map _ z
    rw [h1]
    refine mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) ?_)
    exact (div_le_one hxn).2 h.le
  have hcomp : HasFDerivAt (fun y => v (EuclideanGeometry.inversion (0 : Space3) r y))
      ((fderiv ℝ v (EuclideanGeometry.inversion (0 : Space3) r x)).comp D) x :=
    (hv _).hasFDerivAt.comp x hinv
  have hw := hd.hasFDerivAt.smul hcomp
  have heq : foldExt r v =ᶠ[𝓝 x] fun y => foldCut r y • v (EuclideanGeometry.inversion (0 : Space3) r y) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
    rw [foldExt, foldMap_eq_inversion hy]
  have hfd := (hw.congr_of_eventuallyEq heq).fderiv
  rw [← foldMap_eq_inversion h] at hfd
  have hterm : ∀ i : Fin 3, ‖fderiv ℝ (foldExt r v) x (basis3 i)‖ ^ 2 ≤
      2 * gradSq v (foldMap r x) + 2 * (r⁻¹ ^ 2 * ‖v (foldMap r x)‖ ^ 2) := by
    intro i
    have h1 : fderiv ℝ (foldExt r v) x (basis3 i) = foldCut r x • fderiv ℝ v (foldMap r x) (D (basis3 i)) +
        (fderiv ℝ (foldCut r) x (basis3 i)) • v (foldMap r x) := by
      rw [hfd]; rfl
    have h2 : ‖fderiv ℝ v (foldMap r x) (D (basis3 i))‖ ^ 2 ≤ gradSq v (foldMap r x) := by
      refine (norm_sq_apply_le _ _).trans ?_
      have h3 : ‖D (basis3 i)‖ ^ 2 ≤ 1 := by
        have := hDn (basis3 i)
        rw [norm_basis3] at this
        exact pow_le_one₀ (norm_nonneg _) this
      exact mul_le_of_le_one_right (gradSq_nonneg v _) h3
    have h4 : ‖fderiv ℝ (foldCut r) x (basis3 i)‖ ≤ r⁻¹ := by
      have h5 := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_foldCut hr) (x₀ := x)
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hr.le)] at h5
      have h6 := (fderiv ℝ (foldCut r) x).le_opNorm (basis3 i)
      rw [norm_basis3, mul_one] at h6
      exact h6.trans h5
    have h7 : ‖fderiv ℝ (foldExt r v) x (basis3 i)‖ ≤
        ‖fderiv ℝ v (foldMap r x) (D (basis3 i))‖ + r⁻¹ * ‖v (foldMap r x)‖ := by
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (foldCut_nonneg r x)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (foldCut_le_one r x))
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    calc ‖fderiv ℝ (foldExt r v) x (basis3 i)‖ ^ 2
        ≤ (‖fderiv ℝ v (foldMap r x) (D (basis3 i))‖ + r⁻¹ * ‖v (foldMap r x)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h7 2
      _ ≤ 2 * (‖fderiv ℝ v (foldMap r x) (D (basis3 i))‖ ^ 2 + (r⁻¹ * ‖v (foldMap r x)‖) ^ 2) := add_sq_le
      _ ≤ _ := by rw [mul_pow]; linarith
  calc gradSq (foldExt r v) x ≤ ∑ _i : Fin 3, (2 * gradSq v (foldMap r x) + 2 * (r⁻¹ ^ 2 * ‖v (foldMap r x)‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-! ## Change of variables in the shell -/

/-- The open shell between the radii `r` and `2r`. -/
def foldShell (r : ℝ) : Set Space3 := {x | r < ‖x‖ ∧ ‖x‖ < 2 * r}

lemma measurableSet_foldShell (r : ℝ) : MeasurableSet (foldShell r) :=
  (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

lemma abs_det_inversion {r : ℝ} (x : Space3) :
    |((r / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection : Space3 →L[ℝ] Space3)).det| = (r / dist x 0) ^ 6 := by
  have h1 : ((r / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection : Space3 →L[ℝ] Space3)).det =
      ((r / dist x 0) ^ 2) ^ 3 * LinearMap.det (ℝ ∙ (x - 0))ᗮ.reflection.toLinearMap := by
    have h2 := LinearMap.det_smul ((r / dist x 0) ^ 2) (ℝ ∙ (x - 0))ᗮ.reflection.toLinearMap
    rw [finrank_euclideanSpace_fin] at h2
    exact h2
  rw [h1, Submodule.det_reflection, abs_mul, abs_neg_one_pow, mul_one, ← pow_mul]
  exact abs_of_nonneg (by rw [pow_mul]; positivity)

lemma lintegral_foldShell_le {r : ℝ} (hr : 0 < r) (F : Space3 → ℝ≥0∞) :
    ∫⁻ x in foldShell r, F (foldMap r x) ≤ 64 * ∫⁻ x in Metric.ball (0 : Space3) r, F x := by
  have himg := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Space3) (measurableSet_foldShell r)
    (f := EuclideanGeometry.inversion (0 : Space3) r)
    (fun x hx => (EuclideanGeometry.hasFDerivAt_inversion (R := r)
      (ne_zero_of_lt_norm hr hx.1)).hasFDerivWithinAt)
    ((EuclideanGeometry.inversion_injective (0 : Space3) hr.ne').injOn) F
  have hsub : EuclideanGeometry.inversion (0 : Space3) r '' foldShell r ⊆ Metric.ball (0 : Space3) r := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < ‖x‖ := hr.trans hx.1
    rw [Metric.mem_ball, EuclideanGeometry.dist_inversion_center, dist_zero_right, div_lt_iff₀ hx0, sq]
    exact mul_lt_mul_of_pos_left hx.1 hr
  have hpt : ∀ x ∈ foldShell r, F (foldMap r x) ≤ 64 * (ENNReal.ofReal
      |((r / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection : Space3 →L[ℝ] Space3)).det| *
        F (EuclideanGeometry.inversion (0 : Space3) r x)) := by
    intro x hx
    have hx0 : 0 < ‖x‖ := hr.trans hx.1
    rw [abs_det_inversion, foldMap_eq_inversion hx.1, ← mul_assoc, dist_zero_right]
    refine le_mul_of_one_le_left zero_le ?_
    have h1 : (64 : ℝ≥0∞) = ENNReal.ofReal 64 := by norm_num
    rw [h1, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 1 / 2 ≤ r / ‖x‖ := by rw [div_le_div_iff₀ two_pos hx0]; linarith [hx.2]
    have h3 : (1 / 2 : ℝ) ^ 6 ≤ (r / ‖x‖) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
    norm_num at h3 ⊢
    linarith
  calc ∫⁻ x in foldShell r, F (foldMap r x)
      ≤ ∫⁻ x in foldShell r, 64 * (ENNReal.ofReal
        |((r / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection : Space3 →L[ℝ] Space3)).det| *
          F (EuclideanGeometry.inversion (0 : Space3) r x)) := setLIntegral_mono' (measurableSet_foldShell r) hpt
    _ = 64 * ∫⁻ x in EuclideanGeometry.inversion (0 : Space3) r '' foldShell r, F x := by
        rw [lintegral_const_mul' _ _ (by norm_num), himg]
    _ ≤ _ := by gcongr

lemma lintegral_fold_le {r : ℝ} (hr : 0 < r) {h F : Space3 → ℝ≥0∞} (hF : Measurable F)
    (h1 : ∀ᵐ x : Space3, ‖x‖ < r → h x ≤ F x) (h2 : ∀ᵐ x : Space3, r < ‖x‖ → h x ≤ F (foldMap r x))
    (h3 : ∀ x : Space3, 2 * r < ‖x‖ → h x = 0) :
    ∫⁻ x : Space3, h x ≤ 65 * ∫⁻ x in Metric.ball (0 : Space3) r, F x := by
  have hs1 : ∀ᵐ x : Space3, x ∉ Metric.sphere (0 : Space3) r :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume _ _)
  have hs2 : ∀ᵐ x : Space3, x ∉ Metric.sphere (0 : Space3) (2 * r) :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume _ _)
  have hle : h ≤ᵐ[volume] fun x => (Metric.ball (0 : Space3) r).indicator F x +
      (foldShell r).indicator (fun y => F (foldMap r y)) x := by
    filter_upwards [h1, h2, hs1, hs2] with x hx1 hx2 hx3 hx4
    rw [mem_sphere_zero_iff_norm] at hx3 hx4
    rcases lt_or_gt_of_ne hx3 with hlt | hgt
    · rw [Set.indicator_of_mem (by simpa using hlt)]
      exact (hx1 hlt).trans le_self_add
    rcases lt_or_gt_of_ne hx4 with hlt' | hgt'
    · rw [Set.indicator_of_mem (s := foldShell r) ⟨hgt, hlt'⟩]
      exact (hx2 hgt).trans le_add_self
    · rw [h3 x hgt']
      exact zero_le
  calc ∫⁻ x : Space3, h x ≤ _ := lintegral_mono_ae hle
    _ = (∫⁻ x in Metric.ball (0 : Space3) r, F x) + ∫⁻ x in foldShell r, F (foldMap r x) := by
        rw [lintegral_add_left (hF.indicator measurableSet_ball), lintegral_indicator measurableSet_ball,
          lintegral_indicator (measurableSet_foldShell r)]
    _ ≤ (∫⁻ x in Metric.ball (0 : Space3) r, F x) + 64 * ∫⁻ x in Metric.ball (0 : Space3) r, F x := by
        gcongr; exact lintegral_foldShell_le hr F
    _ = _ := by ring

end NavierStokesPrevalence.BallInterpolation
