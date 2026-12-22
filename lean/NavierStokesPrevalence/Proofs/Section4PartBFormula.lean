-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.AnalyticFacts
public import NavierStokesPrevalence.Analysis.Profile
public import NavierStokesPrevalence.Proofs.Section3Lyapunov
public import NavierStokesPrevalence.Proofs.Section3Lemma31
public import NavierStokesPrevalence.Proofs.Section4Helpers
public import NavierStokesPrevalence.Proofs.Section4GlobalAndDeriv
public import NavierStokesPrevalence.Proofs.Section4PartBDeriv

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal Pointwise
open MeasureTheory Filter Topology

/-! ## Section 4 Part (b) — Step 1b: Exact `HasDerivWithinAt` Formula and Limit at `s = 1` -/

namespace Section4PartB

/-- Rescaled scalar pairing `q ↦ ∫ y, ⟨q^{1/2 - a} w(q, x0 + √q y), η(y)⟩ dy`. -/
noncomputable def projScalar (a : ℝ) (w : ℝ → EnergySpace) (x0 : Space3)
    (η : Space3 → Space3) (q : ℝ) : ℝ :=
  ∫ y : Space3, inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y)) (η y)

/-- Rescaled scalar derivative formula for pairing `Y(q, y) = q^{1/2 - a} w(q, x0 + √q y)`
against a smooth compact solenoidal test `η`. -/
noncomputable def projScalarDeriv (a : ℝ) (ker : MollifierKernel)
    (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (h : ℝ) (w : ℝ → EnergySpace) (x0 : Space3) (η : Space3 → Space3) (q : ℝ) : ℝ :=
  q⁻¹ * ∫ y : Space3,
    (inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
       (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)
     + ∑ r : Fin 3, ∑ k : Fin 3,
         (q ^ a * outerProd
             (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
             (q ^ ((1 : ℝ) / 2 - a) • mollify ker h (w q).1 (x0 + Real.sqrt q • y)) r k
          + outerProd
             (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
             (Real.sqrt q • V q (x0 + Real.sqrt q • y)) r k
          + outerProd
             (Real.sqrt q • V q (x0 + Real.sqrt q • y))
             (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y)) r k
          + q ^ (1 - a) * D q (x0 + Real.sqrt q • y) r k) *
           partialDerivScalar k (fun z => η z r) y)

/-- Explicit `sp.F`-valued time derivative of `q ↦ rescaledProjCoord sp w x0 q`. -/
noncomputable def rescaledProjCoordDeriv {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (ker : MollifierKernel) (V : ℝ → Space3 → Space3) (D : ℝ → Space3 → Fin 3 → Fin 3 → ℝ)
    (h : ℝ) (w : ℝ → EnergySpace) (x0 : Space3) (q : ℝ) : sp.F :=
  ∑ l : Fin sp.proj.dim, projScalarDeriv a ker V D h w x0 (sp.proj.tests l) q • sp.proj.basis l

/-- Change of variables `y ↦ x0 + r • y` in `Space3`. -/
lemma integral_comp_add_smul_space3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x0 : Space3) {r : ℝ} (hr : 0 < r) (f : Space3 → E) :
    ∫ y : Space3, f (x0 + r • y) = r ^ (-(3 : ℝ)) • ∫ x : Space3, f x := by
  have h1 := space3_smul_integral r hr (fun u : Space3 => f (x0 + u))
  have h2 := integral_add_left_eq_self (μ := (volume : Measure Space3)) f x0
  simpa [h2] using h1

/-- Reverse change of variables `x = x0 + r • y` in `Space3`. -/
lemma integral_eq_rpow_smul_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x0 : Space3) {r : ℝ} (hr : 0 < r) (f : Space3 → E) :
    ∫ x : Space3, f x = r ^ (3 : ℝ) • ∫ y : Space3, f (x0 + r • y) := by
  rw [integral_comp_add_smul_space3 x0 hr f, smul_smul, ← Real.rpow_add hr]
  norm_num

/-- Ball change of variables `∫_{B_R(0)} f(x0 + r • y) dy = r⁻³ • ∫_{B_{r R}(x0)} f(x) dx`. -/
lemma setIntegral_ball_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x0 : Space3) {r R : ℝ} (hr : 0 < r) (_hR : 0 < R) (f : Space3 → E) :
    ∫ y in Metric.ball (0 : Space3) R, f (x0 + r • y) =
      r ^ (-(3 : ℝ)) • ∫ x in Metric.ball x0 (r * R), f x := by
  have hind : (fun y : Space3 => (Metric.ball (0 : Space3) R).indicator (fun z => f (x0 + r • z)) y) =
      fun y => (Metric.ball x0 (r * R)).indicator f (x0 + r • y) := by
    funext y
    by_cases hy : y ∈ Metric.ball (0 : Space3) R
    · have hx : x0 + r • y ∈ Metric.ball x0 (r * R) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le]
        have hy' : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
        exact mul_lt_mul_of_pos_left hy' hr
      simp [hy, hx]
    · have hx : x0 + r • y ∉ Metric.ball x0 (r * R) := by
        intro hmem
        apply hy
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le] at hmem
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_mul_lt_mul_left hmem hr.le
      simp [hy, hx]
  rw [← integral_indicator measurableSet_ball, hind,
    integral_comp_add_smul_space3 x0 hr ((Metric.ball x0 (r * R)).indicator f),
    integral_indicator measurableSet_ball]

/-- Product of scalar `L²` and vector `L²` functions on `Space3` is integrable. -/
private lemma integrable_smul_of_memLp_two {f : Space3 → ℝ} {g : Space3 → Space3}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun y : Space3 => f y • g y) volume := by
  have hnorm : Integrable (fun y : Space3 => ‖f y‖ ^ 2 + ‖g y‖ ^ 2) volume :=
    hf.norm.integrable_sq.add hg.norm.integrable_sq
  refine hnorm.mono' (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  nlinarith [sq_nonneg (‖f y‖ - ‖g y‖)]

/-- Product of two scalar `L²` functions on `Space3` is integrable. -/
private lemma integrable_mul_of_memLp_two {f g : Space3 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun y : Space3 => f y * g y) volume := by
  have hnorm : Integrable (fun y : Space3 => ‖f y‖ ^ 2 + ‖g y‖ ^ 2) volume :=
    hf.norm.integrable_sq.add hg.norm.integrable_sq
  refine hnorm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f y| - |g y|)]

/-- Coordinate projection of an `L²(ℝ³; ℝ³)` function belongs to `L²(ℝ³; ℝ)`. -/
lemma memLp_coord {f : Space3 → Space3} (hf : MemLp f 2 volume) (r : Fin 3) :
    MemLp (fun y : Space3 => f y r) 2 volume :=
  hf.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le (f y) r)

/-- Linearity of `mollify ker h` on `L²(ℝ³; ℝ³)`. -/
lemma mollify_sub (ker : MollifierKernel) {h : ℝ} (hh : 0 < h)
    {u v : Space3 → Space3} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (x : Space3) :
    mollify ker h (fun y => u y - v y) x = mollify ker h u x - mollify ker h v x := by
  unfold mollify
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_mem : MemLp (fun y : Space3 => K (x - y)) 2 volume := by
    have hcont_x : Continuous (fun y : Space3 => K (x - y)) := hK_cont.comp (continuous_const.sub continuous_id)
    have hsupp_x : HasCompactSupport (fun y : Space3 => K (x - y)) := by
      let e : Space3 ≃ₜ Space3 := (Homeomorph.neg Space3).trans (Homeomorph.addLeft x)
      have heq : (fun y : Space3 => K (x - y)) = K ∘ e := by
        funext y; simp [e, sub_eq_add_neg]
      rw [heq]; exact hK_supp.comp_homeomorph e
    exact hcont_x.memLp_of_hasCompactSupport hsupp_x
  have hrew : (fun y : Space3 => K (x - y) • (u y - v y)) =
      fun y => K (x - y) • u y - K (x - y) • v y := by
    funext y; exact smul_sub _ _ _
  rw [hrew]
  exact integral_sub (integrable_smul_of_memLp_two hK_mem hu) (integrable_smul_of_memLp_two hK_mem hv)

/-- Mollification agrees pointwise for `=ᵐ`-equal `L²` functions. -/
lemma mollify_congr_ae (ker : MollifierKernel) (h : ℝ)
    {u v : Space3 → Space3} (huv : u =ᵐ[volume] v) (x : Space3) :
    mollify ker h u x = mollify ker h v x := by
  unfold mollify
  refine integral_congr_ae ?_
  filter_upwards [huv] with y hy
  rw [hy]

/-- Scalar homogeneity of `mollify ker h`. -/
lemma mollify_const_smul (ker : MollifierKernel) (h c0 : ℝ) (w : Space3 → Space3) (x : Space3) :
    mollify ker h (fun y => c0 • w y) x = c0 • mollify ker h w x := by
  unfold mollify
  rw [← integral_smul]
  congr 1; funext y
  rw [smul_comm]

/-- Scaling of `mollify`: `mollify ker h w (x0 + r • y) = mollify ker (h / r) (fun z => w (x0 + r • z)) y`. -/
lemma mollify_rescale (ker : MollifierKernel) {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (w : Space3 → Space3) (x0 y : Space3) :
    mollify ker h w (x0 + r • y) =
      mollify ker (h / r) (fun z => w (x0 + r • z)) y := by
  unfold mollify
  have h1 : ∫ z : Space3, ((h / r) ^ (-(3 : ℝ)) * ker.j ((h / r)⁻¹ • (y - z))) • w (x0 + r • z) =
      r ^ (-(3 : ℝ)) • ∫ u : Space3,
        ((h / r) ^ (-(3 : ℝ)) * ker.j ((h / r)⁻¹ • (y - r⁻¹ • u))) • w (x0 + u) := by
    have hchg := space3_smul_integral r hr (fun u : Space3 =>
      ((h / r) ^ (-(3 : ℝ)) * ker.j ((h / r)⁻¹ • (y - r⁻¹ • u))) • w (x0 + u))
    simpa [inv_smul_smul₀ hr.ne'] using hchg
  rw [h1, ← integral_smul]
  have hshift := integral_add_left_eq_self (μ := (volume : Measure Space3))
    (fun u : Space3 => r ^ (-(3 : ℝ)) • (((h / r) ^ (-(3 : ℝ)) *
      ker.j ((h / r)⁻¹ • (y - r⁻¹ • (u - x0)))) • w u)) x0
  have hshift' : ∫ u : Space3, r ^ (-(3 : ℝ)) • (((h / r) ^ (-(3 : ℝ)) *
      ker.j ((h / r)⁻¹ • (y - r⁻¹ • u))) • w (x0 + u)) =
      ∫ v : Space3, r ^ (-(3 : ℝ)) • (((h / r) ^ (-(3 : ℝ)) *
      ker.j ((h / r)⁻¹ • (y - r⁻¹ • (v - x0)))) • w v) := by
    simpa [add_sub_cancel_left] using hshift
  rw [hshift']
  congr 1; funext v
  rw [smul_smul]
  congr 1
  have hhr : r ^ (-(3 : ℝ)) * (h / r) ^ (-(3 : ℝ)) = h ^ (-(3 : ℝ)) := by
    rw [Real.div_rpow hh.le hr.le, ← mul_div_assoc, mul_comm (r ^ (-(3 : ℝ))),
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr _).ne']
  have harg : (h / r)⁻¹ • (y - r⁻¹ • (v - x0)) = h⁻¹ • (x0 + r • y - v) := by
    rw [inv_div, div_eq_mul_inv, smul_sub, smul_smul]
    have hcoeff : r * h⁻¹ * r⁻¹ = h⁻¹ := by field_simp [hr.ne']
    rw [hcoeff, smul_sub, smul_sub, smul_add, smul_smul, mul_comm h⁻¹ r]
    abel
  rw [← mul_assoc, hhr, harg]

/-- Uniform pointwise bound `‖mollify ker h w x‖ ≤ C_K * ‖w‖_{L²}` for fixed `h > 0`. -/
lemma norm_mollify_le_const_mul_norm (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (u : L2Field) (x : Space3), ‖mollify ker h u x‖ ≤ C_K * ‖u‖ := by
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_nn : ∀ z : Space3, 0 ≤ K z := fun z => mul_nonneg (Real.rpow_nonneg hh.le _) (ker.nonneg _)
  have hK_cont : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  obtain ⟨MK, hMK⟩ := hK_supp.isCompact.exists_bound_of_continuousOn hK_cont.continuousOn
  let MK' : ℝ := max MK 0 + 1
  refine ⟨Real.sqrt MK', Real.sqrt_pos.mpr (by positivity), fun u x => ?_⟩
  have h1 := norm_mollify_sq_le ker hh (Lp.memLp u) x
  have hK_le : ∀ z : Space3, K z ≤ MK' := fun z => by
    by_cases hz : z ∈ tsupport K
    · have := hMK z hz; rw [Real.norm_eq_abs] at this
      dsimp [MK']; linarith [le_abs_self (K z), le_max_left MK 0]
    · rw [image_eq_zero_of_notMem_tsupport hz]; dsimp [MK']; positivity
  have hu_sq : Integrable (fun z : Space3 => ‖(u : Space3 → Space3) (x - z)‖ ^ 2) volume :=
    ((Lp.memLp u).norm.integrable_sq).comp_sub_left x
  have hK_prod_int : Integrable (fun z : Space3 => K z * ‖(u : Space3 → Space3) (x - z)‖ ^ 2) volume :=
    (hu_sq.const_mul MK').mono' (hK_cont.aestronglyMeasurable.mul hu_sq.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hK_le z) (sq_nonneg _))
  have h2 : ∫ z : Space3, K z * ‖(u : Space3 → Space3) (x - z)‖ ^ 2 ≤ MK' * ‖u‖ ^ 2 := by
    calc ∫ z : Space3, K z * ‖(u : Space3 → Space3) (x - z)‖ ^ 2
        ≤ ∫ z : Space3, MK' * ‖(u : Space3 → Space3) (x - z)‖ ^ 2 :=
          integral_mono hK_prod_int (hu_sq.const_mul MK') fun z =>
            mul_le_mul_of_nonneg_right (hK_le z) (sq_nonneg _)
      _ = MK' * ∫ z : Space3, ‖(u : Space3 → Space3) (x - z)‖ ^ 2 := integral_const_mul _ _
      _ = MK' * ∫ y : Space3, ‖(u : Space3 → Space3) y‖ ^ 2 := by
          rw [integral_sub_left_eq_self (μ := (volume : Measure Space3))
            (fun y => ‖(u : Space3 → Space3) y‖ ^ 2) x]
      _ = MK' * ‖u‖ ^ 2 := by rw [LaneA.integral_norm_sq_eq_norm_sq]
  have hsq : ‖mollify ker h u x‖ ^ 2 ≤ (Real.sqrt MK' * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h1.trans h2
  have hnn1 : 0 ≤ ‖mollify ker h u x‖ := norm_nonneg _
  have hnn2 : 0 ≤ Real.sqrt MK' * ‖u‖ := by positivity
  nlinarith [sq_nonneg (‖mollify ker h u x‖ - Real.sqrt MK' * ‖u‖)]

/-- Continuity of `x ↦ mollify ker h u x` for any `u ∈ L²(ℝ³; ℝ³)` and `h > 0`. -/
lemma continuous_mollify (ker : MollifierKernel) {h : ℝ} (hh : 0 < h) (u : L2Field) :
    Continuous (fun x : Space3 => mollify ker h u x) := by
  let K : Space3 → ℝ := fun z => h ^ (-(3 : ℝ)) * ker.j (h⁻¹ • z)
  have hK_c : Continuous K := continuous_const.mul (ker.smooth.continuous.comp (continuous_const_smul h⁻¹))
  have hK_s : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) h)
      (Set.Subset.trans (mollifier_kernel_support_subset ker hh) Metric.ball_subset_closedBall)
  have hK_uc : UniformContinuous K := hK_s.uniformContinuous_of_continuous hK_c
  rw [Metric.continuous_iff]
  intro x0' δ hδ
  let Vh : ℝ := (volume (Metric.closedBall (0 : Space3) (h + 1))).toReal
  have hVh_nn : 0 ≤ Vh := ENNReal.toReal_nonneg
  let Mw0 : ℝ := ‖u‖ + 1
  obtain ⟨δx, hδx_pos, hδx⟩ := Metric.uniformContinuous_iff.mp hK_uc
    (δ / (Mw0 * Real.sqrt (Vh + 1))) (by positivity)
  refine ⟨min δx 1, lt_min hδx_pos one_pos, fun x hdx => ?_⟩
  rw [dist_eq_norm]
  have hint_z : ∀ z0 : Space3, Integrable (fun y : Space3 => K (z0 - y) • u y) volume := fun z0 => by
    have hc : Continuous (fun y => K (z0 - y)) := hK_c.comp (continuous_const.sub continuous_id)
    have hs : HasCompactSupport (fun y => K (z0 - y)) := by
      let e : Space3 ≃ₜ Space3 := (Homeomorph.neg Space3).trans (Homeomorph.addLeft z0)
      have heq : (fun y => K (z0 - y)) = K ∘ e := by funext y; simp [e, sub_eq_add_neg]
      rw [heq]; exact hK_s.comp_homeomorph e
    exact integrable_smul_of_memLp_two (hc.memLp_of_hasCompactSupport hs) (Lp.memLp u)
  change ‖(∫ y : Space3, K (x - y) • u y) - ∫ y : Space3, K (x0' - y) • u y‖ < δ
  rw [← integral_sub (hint_z x) (hint_z x0')]
  have hrew : (fun y : Space3 => K (x - y) • u y - K (x0' - y) • u y) =
      fun y => (K (x - y) - K (x0' - y)) • u y := by funext y; exact (sub_smul _ _ _).symm
  rw [hrew]
  let diffK : Space3 → ℝ := fun y => K (x - y) - K (x0' - y)
  have hdiff_zero : ∀ y ∉ Metric.closedBall x0' (h + 1), diffK y = 0 := by
    intro y hy
    have hy_gt : h + 1 < dist y x0' := by simpa [Metric.mem_closedBall] using hy
    have hdx1 : dist x x0' < 1 := hdx.trans_le (min_le_right _ _)
    have h1_out : K (x - y) = 0 := by
      by_contra hne
      have hmem := mollifier_kernel_support_subset ker hh hne
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hmem
      linarith [dist_triangle y x x0']
    have h2_out : K (x0' - y) = 0 := by
      by_contra hne
      have hmem := mollifier_kernel_support_subset ker hh hne
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hmem
      linarith
    simp [diffK, h1_out, h2_out]
  have hdiff_c : Continuous diffK :=
    (hK_c.comp (continuous_const.sub continuous_id)).sub (hK_c.comp (continuous_const.sub continuous_id))
  have hdiff_mem : MemLp diffK 2 volume :=
    hdiff_c.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0' (h + 1)) fun y hy => by
        by_contra hnot; exact hy (hdiff_zero y hnot))
  have hnorm_diffK : ‖hdiff_mem.toLp diffK‖ ≤ (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1) := by
    have hsq : ‖hdiff_mem.toLp diffK‖ ^ 2 ≤ ((δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (fun y : Space3 => inner ℝ ((hdiff_mem.toLp diffK) y) ((hdiff_mem.toLp diffK) y)) =ᵐ[volume]
          fun y => ‖diffK y‖ ^ 2 := by
        filter_upwards [hdiff_mem.coeFn_toLp] with y hy; rw [hy, real_inner_self_eq_norm_sq]
      rw [integral_congr_ae hcongr,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [hdiff_zero y hy, norm_zero, zero_pow (by norm_num)]]
      have hle : ∫ y in Metric.closedBall x0' (h + 1), ‖diffK y‖ ^ 2 ≤
          ∫ _y in Metric.closedBall x0' (h + 1), (δ / (Mw0 * Real.sqrt (Vh + 1))) ^ 2 :=
        setIntegral_mono_on (hdiff_mem.norm.integrable_sq).integrableOn
          (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall fun y _ => by
            have hdp_y : dist (x - y) (x0' - y) < δx := by
              simpa [dist_eq_norm] using hdx.trans_le (min_le_left _ _)
            have hlt := hδx hdp_y
            rw [Real.dist_eq] at hlt; rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      have hvol_eq : (volume (Metric.closedBall x0' (h + 1))).toReal = Vh := by
        dsimp [Vh]; rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
      rw [hvol_eq] at hle
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hpos_sq : 0 ≤ (δ / (Mw0 * Real.sqrt (Vh + 1))) ^ 2 := sq_nonneg _
      nlinarith
    have hnn1 : 0 ≤ ‖hdiff_mem.toLp diffK‖ := norm_nonneg _
    have hnn2 : 0 ≤ (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1) := by positivity
    nlinarith [sq_nonneg (‖hdiff_mem.toLp diffK‖ - (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1))]
  have hcs : ∫ y : Space3, |diffK y| * ‖u y‖ ≤ ‖hdiff_mem.toLp diffK‖ * ‖u‖ := by
    let f1 : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := hdiff_mem.norm.toLp (fun y => ‖diffK y‖)
    let f2 : MeasureTheory.Lp ℝ 2 (volume : Measure Space3) := (Lp.memLp u).norm.toLp (fun y => ‖u y‖)
    have hinner : inner ℝ f1 f2 = ∫ y : Space3, |diffK y| * ‖u y‖ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hdiff_mem.norm.coeFn_toLp, (Lp.memLp u).norm.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, mul_comm]
    have hn1 : ‖f1‖ = ‖hdiff_mem.toLp diffK‖ := by
      have hsq : ‖f1‖ ^ 2 = ‖hdiff_mem.toLp diffK‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hdiff_mem.norm.coeFn_toLp, hdiff_mem.coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_norm]
      nlinarith [norm_nonneg f1, norm_nonneg (hdiff_mem.toLp diffK)]
    have hn2 : ‖f2‖ = ‖u‖ := by
      have hsq : ‖f2‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp u).norm.coeFn_toLp] with y hy2
        rw [hy2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_norm]
      nlinarith [norm_nonneg f2, norm_nonneg u]
    have hle := abs_real_inner_le_norm f1 f2
    rw [hinner, hn1, hn2] at hle; exact (le_abs_self _).trans hle
  have hnorm_int : ‖∫ y : Space3, diffK y • u y‖ ≤ ∫ y : Space3, |diffK y| * ‖u y‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)))
    dsimp only; rw [norm_smul, Real.norm_eq_abs]
  have hs_pos : 0 < Real.sqrt (Vh + 1) := Real.sqrt_pos.mpr (by positivity)
  have hMw0_pos : 0 < Mw0 := by dsimp [Mw0]; positivity
  have hsimp : (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1) = δ / Mw0 := by
    field_simp [hs_pos.ne', hMw0_pos.ne']
  have hprod_lt : (δ / (Mw0 * Real.sqrt (Vh + 1))) * Real.sqrt (Vh + 1) * ‖u‖ < δ := by
    rw [hsimp]
    have hlt_w : ‖u‖ < Mw0 := by dsimp [Mw0]; linarith
    calc (δ / Mw0) * ‖u‖ < (δ / Mw0) * Mw0 := mul_lt_mul_of_pos_left hlt_w (by positivity)
      _ = δ := by field_simp [hMw0_pos.ne']
  exact lt_of_le_of_lt (hnorm_int.trans (hcs.trans (mul_le_mul_of_nonneg_right hnorm_diffK (norm_nonneg _)))) hprod_lt

/-- Continuity of `s ↦ ∫ x, f (s, x)` on `[ε, 1]` for jointly continuous `f` with uniform compact spatial support. -/
lemma continuousOn_integral_compact {ε R : ℝ} (_hε : 0 < ε) (_hR : 0 < R)
    {f : ℝ × Space3 → ℝ} (hf : ContinuousOn f (Set.Icc ε 1 ×ˢ Set.univ))
    (x0 : Space3) (hsupp : ∀ s ∈ Set.Icc ε 1, ∀ x : Space3, x ∉ Metric.closedBall x0 R → f (s, x) = 0) :
    ContinuousOn (fun s : ℝ => ∫ x : Space3, f (s, x)) (Set.Icc ε 1) := by
  let Kset : Set (ℝ × Space3) := Set.Icc ε 1 ×ˢ Metric.closedBall x0 R
  have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall x0 R)
  have hf_uc : UniformContinuousOn f Kset :=
    hK_comp.uniformContinuousOn_of_continuous (hf.mono (Set.prod_mono_right (Set.subset_univ _)))
  let V_R : ℝ := (volume (Metric.closedBall x0 R)).toReal
  have hVR_nn : 0 ≤ V_R := ENNReal.toReal_nonneg
  rw [Metric.continuousOn_iff]
  intro s0 hs0 δ hδ
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (δ / (V_R + 1)) (by positivity)
  refine ⟨δ1, hδ1_pos, fun s hs hdist => ?_⟩
  have hint_fn : ∀ q ∈ Set.Icc ε 1, Integrable (fun x : Space3 => f (q, x)) volume := fun q hq => by
    have hc : Continuous (fun x : Space3 => f (q, x)) :=
      hf.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hq, Set.mem_univ x⟩
    have hs' : HasCompactSupport (fun x : Space3 => f (q, x)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0 R) fun x hx => by
        by_contra hnot; exact hx (hsupp q hq x hnot)
    exact hc.integrable_of_hasCompactSupport hs'
  rw [Real.dist_eq, ← integral_sub (hint_fn s hs) (hint_fn s0 hs0)]
  have hzero_out : ∀ x ∉ Metric.closedBall x0 R, f (s, x) - f (s0, x) = 0 := fun x hx => by
    rw [hsupp s hs x hx, hsupp s0 hs0 x hx, sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  have hint_sub : IntegrableOn (fun x : Space3 => f (s, x) - f (s0, x)) (Metric.closedBall x0 R) :=
    ((hint_fn s hs).sub (hint_fn s0 hs0)).integrableOn
  calc |∫ x in Metric.closedBall x0 R, (f (s, x) - f (s0, x))|
      ≤ ∫ x in Metric.closedBall x0 R, |f (s, x) - f (s0, x)| := abs_integral_le_integral_abs
    _ ≤ ∫ _x in Metric.closedBall x0 R, (δ / (V_R + 1)) :=
        setIntegral_mono_on hint_sub.abs (integrableOn_const (hs := measure_closedBall_lt_top.ne))
          measurableSet_closedBall fun x hx => by
            have hdp : dist (s, x) (s0, x) < δ1 := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
            have hlt := hδ1 (s, x) ⟨hs, hx⟩ (s0, x) ⟨hs0, hx⟩ hdp
            rw [Real.dist_eq] at hlt; exact hlt.le
    _ = V_R * (δ / (V_R + 1)) := by rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ < δ := by
        have hpos : 0 < V_R + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith

/-- Continuous dependence of `s ↦ ∫ x, inner ℝ ((w s).1 x) (φ (s, x))` on `[ε, 1]`
when `w` is continuous into `H` and `φ` is continuous on `[ε, 1] × ℝ³` with uniform compact spatial support. -/
lemma continuousOn_pairing_L2 {ε R : ℝ} (_hε : 0 < ε) (hR : 0 < R)
    {w : ℝ → EnergySpace} (hw : ContinuousOn w (Set.Icc ε 1))
    {φ : ℝ × Space3 → Space3} (hφ : ContinuousOn φ (Set.Icc ε 1 ×ˢ Set.univ))
    (x0 : Space3) (hsupp : ∀ s ∈ Set.Icc ε 1, ∀ x : Space3, x ∉ Metric.closedBall x0 R → φ (s, x) = 0) :
    ContinuousOn (fun s : ℝ => ∫ x : Space3, inner ℝ ((w s).1 x) (φ (s, x))) (Set.Icc ε 1) := by
  let Kset : Set (ℝ × Space3) := Set.Icc ε 1 ×ˢ Metric.closedBall x0 R
  have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall x0 R)
  have hφ_uc : UniformContinuousOn φ Kset :=
    hK_comp.uniformContinuousOn_of_continuous (hφ.mono (Set.prod_mono_right (Set.subset_univ _)))
  obtain ⟨Mφ, hMφ⟩ := hK_comp.exists_bound_of_continuousOn
    (hφ.mono (Set.prod_mono_right (Set.subset_univ _)))
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let Mφ' : ℝ := max Mφ 0 + 1
  let Mw' : ℝ := max Mw 0 + 1
  let V_R : ℝ := (volume (Metric.closedBall x0 R)).toReal
  have hVR_pos : 0 < V_R := by
    dsimp [V_R]
    rw [EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hpi : 0 < Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) := by
      have h1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have h2 : 0 < Real.Gamma ((3 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    positivity
  rw [Metric.continuousOn_iff]
  intro s0 hs0 δ hδ
  have hφ_u := Metric.uniformContinuousOn_iff.mp hφ_uc (δ / (2 * Mw' * Real.sqrt V_R + 1)) (by positivity)
  rcases hφ_u with ⟨δ1, hδ1_pos, hδ1⟩
  have hw_c := Metric.continuousOn_iff.mp hw s0 hs0 (δ / (2 * Mφ' * Real.sqrt V_R + 1)) (by positivity)
  rcases hw_c with ⟨δ2, hδ2_pos, hδ2⟩
  refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun s hs hdist => ?_⟩
  have hφ_mem : ∀ q ∈ Set.Icc ε 1, MemLp (fun x : Space3 => φ (q, x)) 2 volume := fun q hq => by
    have hcont_q : Continuous (fun x : Space3 => φ (q, x)) :=
      hφ.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hq, Set.mem_univ x⟩
    have hsupp_q : HasCompactSupport (fun x : Space3 => φ (q, x)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0 R) fun x hx => by
        by_contra hnot; exact hx (hsupp q hq x hnot)
    exact hcont_q.memLp_of_hasCompactSupport hsupp_q
  let φs : L2Field := (hφ_mem s hs).toLp (fun x => φ (s, x))
  let φ0 : L2Field := (hφ_mem s0 hs0).toLp (fun x => φ (s0, x))
  have hinner_eq : ∀ q (hq : q ∈ Set.Icc ε 1),
      ∫ x : Space3, inner ℝ ((w q).1 x) (φ (q, x)) = inner ℝ (w q).1 ((hφ_mem q hq).toLp (fun x => φ (q, x))) := by
    intro q hq
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ_mem q hq).coeFn_toLp] with x hx; rw [hx]
  rw [Real.dist_eq, hinner_eq s hs, hinner_eq s0 hs0]
  have hsplit : inner ℝ (w s).1 φs - inner ℝ (w s0).1 φ0 =
      inner ℝ ((w s).1 - (w s0).1) φs + inner ℝ (w s0).1 (φs - φ0) := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hsplit]
  have hnorm_φs : ‖φs‖ ≤ Mφ' * Real.sqrt V_R := by
    have hsq : ‖φs‖ ^ 2 ≤ (Mφ' * Real.sqrt V_R) ^ 2 := by
      rw [← LaneA.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hVR_pos.le]
      have hcongr : (fun x : Space3 => ‖(φs : Space3 → Space3) x‖ ^ 2) =ᵐ[volume]
          fun x => ‖φ (s, x)‖ ^ 2 := by
        filter_upwards [(hφ_mem s hs).coeFn_toLp] with x hx; rw [hx]
      rw [integral_congr_ae hcongr,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hsupp s hs x hx]; simp]
      have hle : ∫ x in Metric.closedBall x0 R, ‖φ (s, x)‖ ^ 2 ≤
          ∫ _x in Metric.closedBall x0 R, Mφ' ^ 2 :=
        setIntegral_mono_on ((hφ_mem s hs).norm.integrable_sq).integrableOn
          (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall
          fun x hx => pow_le_pow_left₀ (norm_nonneg _)
            ((hMφ (s, x) ⟨hs, hx⟩).trans (by dsimp [Mφ']; linarith [le_max_left Mφ 0])) 2
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      linarith
    have hnn1 : 0 ≤ ‖φs‖ := norm_nonneg _
    have hnn2 : 0 ≤ Mφ' * Real.sqrt V_R := by positivity
    nlinarith [sq_nonneg (‖φs‖ - Mφ' * Real.sqrt V_R)]
  have hnorm_φdiff : ‖φs - φ0‖ ≤ (δ / (2 * Mw' * Real.sqrt V_R + 1)) * Real.sqrt V_R := by
    have hsq : ‖φs - φ0‖ ^ 2 ≤ ((δ / (2 * Mw' * Real.sqrt V_R + 1)) * Real.sqrt V_R) ^ 2 := by
      rw [← LaneA.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hVR_pos.le]
      have hcongr : (fun x : Space3 => ‖((φs - φ0 : L2Field) : Space3 → Space3) x‖ ^ 2) =ᵐ[volume]
          fun x => ‖φ (s, x) - φ (s0, x)‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub φs φ0, (hφ_mem s hs).coeFn_toLp, (hφ_mem s0 hs0).coeFn_toLp]
          with x hx1 hx2 hx3
        have : ((φs - φ0 : L2Field) : Space3 → Space3) x = φs x - φ0 x := hx1
        rw [this, hx2, hx3]
      rw [integral_congr_ae hcongr,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hsupp s hs x hx, hsupp s0 hs0 x hx, sub_self, norm_zero, zero_pow (by norm_num)]]
      have hint_diff : IntegrableOn (fun x : Space3 => ‖φ (s, x) - φ (s0, x)‖ ^ 2) (Metric.closedBall x0 R) :=
        (((hφ_mem s hs).sub (hφ_mem s0 hs0)).norm.integrable_sq).integrableOn
      have hle : ∫ x in Metric.closedBall x0 R, ‖φ (s, x) - φ (s0, x)‖ ^ 2 ≤
          ∫ _x in Metric.closedBall x0 R, (δ / (2 * Mw' * Real.sqrt V_R + 1)) ^ 2 :=
        setIntegral_mono_on hint_diff (integrableOn_const (hs := measure_closedBall_lt_top.ne))
          measurableSet_closedBall fun x hx => by
            have hd_pair : dist (s, x) (s0, x) < δ1 := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact lt_of_lt_of_le hdist (min_le_left _ _)
            have hlt := hδ1 (s, x) ⟨hs, hx⟩ (s0, x) ⟨hs0, hx⟩ hd_pair
            rw [dist_eq_norm] at hlt
            exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      linarith
    have hnn1 : 0 ≤ ‖φs - φ0‖ := norm_nonneg _
    have hnn2 : 0 ≤ (δ / (2 * Mw' * Real.sqrt V_R + 1)) * Real.sqrt V_R := by positivity
    nlinarith [sq_nonneg (‖φs - φ0‖ - (δ / (2 * Mw' * Real.sqrt V_R + 1)) * Real.sqrt V_R)]
  have hterm1 : |inner ℝ ((w s).1 - (w s0).1) φs| < δ / 2 := by
    have hws_lt : ‖(w s).1 - (w s0).1‖ < δ / (2 * Mφ' * Real.sqrt V_R + 1) := by
      have h2 := hδ2 s hs (lt_of_lt_of_le hdist (min_le_right _ _))
      simpa [dist_eq_norm] using h2
    calc |inner ℝ ((w s).1 - (w s0).1) φs|
        ≤ ‖(w s).1 - (w s0).1‖ * ‖φs‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(w s).1 - (w s0).1‖ * (Mφ' * Real.sqrt V_R) :=
          mul_le_mul_of_nonneg_left hnorm_φs (norm_nonneg _)
      _ < (δ / (2 * Mφ' * Real.sqrt V_R + 1)) * (Mφ' * Real.sqrt V_R) := by
          have hpos : 0 < Mφ' * Real.sqrt V_R := by positivity
          exact mul_lt_mul_of_pos_right hws_lt hpos
      _ < δ / 2 := by
          have hpos : 0 < 2 * Mφ' * Real.sqrt V_R + 1 := by positivity
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos two_pos]
          nlinarith
  have hterm2 : |inner ℝ (w s0).1 (φs - φ0)| < δ / 2 := by
    have hws0 : ‖(w s0).1‖ ≤ Mw' := by
      have h : ‖(w s0).1‖ ≤ Mw := hMw s0 hs0
      dsimp [Mw']; linarith [le_max_left Mw 0]
    calc |inner ℝ (w s0).1 (φs - φ0)|
        ≤ ‖(w s0).1‖ * ‖φs - φ0‖ := abs_real_inner_le_norm _ _
      _ ≤ Mw' * ((δ / (2 * Mw' * Real.sqrt V_R + 1)) * Real.sqrt V_R) :=
          mul_le_mul hws0 hnorm_φdiff (norm_nonneg _) (by positivity)
      _ = (δ * (Mw' * Real.sqrt V_R)) / (2 * Mw' * Real.sqrt V_R + 1) := by ring
      _ < δ / 2 := by
          have hpos : 0 < 2 * Mw' * Real.sqrt V_R + 1 := by positivity
          rw [div_lt_div_iff₀ hpos two_pos]
          nlinarith
  calc |inner ℝ ((w s).1 - (w s0).1) φs + inner ℝ (w s0).1 (φs - φ0)|
      ≤ |inner ℝ ((w s).1 - (w s0).1) φs| + |inner ℝ (w s0).1 (φs - φ0)| := abs_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hterm1 hterm2
    _ = δ := by ring

/-- Continuous dependence of `s ↦ ∫ x, outerProd ((w s).1 x) (mollify ker h (w s).1 x) r k * ψ (s, x)`
on `[ε, 1]` when `w` is continuous into `H` and `ψ` is continuous with uniform compact spatial support. -/
lemma continuousOn_pairing_mollify (ker : MollifierKernel) {ε h R : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hR : 0 < R)
    {w : ℝ → EnergySpace} (hw : ContinuousOn w (Set.Icc ε 1))
    {ψ : ℝ × Space3 → ℝ} (hψ : ContinuousOn ψ (Set.Icc ε 1 ×ˢ Set.univ))
    (x0 : Space3) (hsupp : ∀ s ∈ Set.Icc ε 1, ∀ x : Space3, x ∉ Metric.closedBall x0 R → ψ (s, x) = 0)
    (r k : Fin 3) :
    ContinuousOn (fun s : ℝ =>
      ∫ x : Space3, outerProd ((w s).1 x) (mollify ker h (w s).1 x) r k * ψ (s, x)) (Set.Icc ε 1) := by
  rcases norm_mollify_le_const_mul_norm ker hh with ⟨CK, hCK, hCK_bd⟩
  have hK_cont : ContinuousOn (fun p : ℝ × Space3 => (mollify ker h (w p.1).1 p.2 k) * ψ p)
      (Set.Icc ε 1 ×ˢ Set.univ) := by
    have hmoll_cont : ContinuousOn (fun p : ℝ × Space3 => mollify ker h (w p.1).1 p.2)
        (Set.Icc ε 1 ×ˢ Set.univ) := by
      rw [Metric.continuousOn_iff]
      intro p0 hp0 δ hδ
      obtain ⟨δs, hδs_pos, hδs⟩ := Metric.continuousOn_iff.mp hw p0.1 hp0.1 (δ / (2 * CK)) (by positivity)
      obtain ⟨δx, hδx_pos, hδx⟩ := Metric.continuous_iff.mp (continuous_mollify ker hh (w p0.1).1) p0.2 (δ / 2) (by positivity)
      refine ⟨min δs δx, lt_min hδs_pos hδx_pos, fun p hp hdp => ?_⟩
      have hdp' : max (dist p.1 p0.1) (dist p.2 p0.2) < min δs δx := by
        simpa [Prod.dist_eq] using hdp
      have hds : dist p.1 p0.1 < δs := ((le_max_left _ _).trans_lt hdp').trans_le (min_le_left _ _)
      have hdx : dist p.2 p0.2 < δx := ((le_max_right _ _).trans_lt hdp').trans_le (min_le_right _ _)
      rw [dist_eq_norm]
      have hsplit : mollify ker h (w p.1).1 p.2 - mollify ker h (w p0.1).1 p0.2 =
          mollify ker h (fun y => (w p.1).1 y - (w p0.1).1 y) p.2 +
          (mollify ker h (w p0.1).1 p.2 - mollify ker h (w p0.1).1 p0.2) := by
        rw [mollify_sub ker hh (Lp.memLp (w p.1).1) (Lp.memLp (w p0.1).1) p.2]; abel
      rw [hsplit]
      have h1 : ‖mollify ker h (fun y => (w p.1).1 y - (w p0.1).1 y) p.2‖ < δ / 2 := by
        let d : L2Field := (w p.1).1 - (w p0.1).1
        have hcongr : mollify ker h (fun y => (w p.1).1 y - (w p0.1).1 y) p.2 =
            mollify ker h d p.2 :=
          mollify_congr_ae ker h (Lp.coeFn_sub (w p.1).1 (w p0.1).1).symm p.2
        rw [hcongr]
        have hbd : ‖mollify ker h d p.2‖ ≤ CK * ‖d‖ := hCK_bd d p.2
        have hw_lt : ‖d‖ < δ / (2 * CK) := by simpa [d, dist_eq_norm] using hδs p.1 hp.1 hds
        calc ‖mollify ker h d p.2‖ ≤ CK * ‖d‖ := hbd
          _ < CK * (δ / (2 * CK)) := mul_lt_mul_of_pos_left hw_lt hCK
          _ = δ / 2 := by field_simp [hCK.ne']
      have h2 : ‖mollify ker h (w p0.1).1 p.2 - mollify ker h (w p0.1).1 p0.2‖ < δ / 2 := by
        simpa [dist_eq_norm] using hδx p.2 hdx
      calc ‖mollify ker h (fun y => (w p.1).1 y - (w p0.1).1 y) p.2 +
            (mollify ker h (w p0.1).1 p.2 - mollify ker h (w p0.1).1 p0.2)‖
          ≤ ‖mollify ker h (fun y => (w p.1).1 y - (w p0.1).1 y) p.2‖ +
            ‖mollify ker h (w p0.1).1 p.2 - mollify ker h (w p0.1).1 p0.2‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := by ring
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hmoll_cont).mul hψ
  let φ : ℝ × Space3 → Space3 := fun p => (mollify ker h (w p.1).1 p.2 k * ψ p) • basis3 r
  have hφ_cont : ContinuousOn φ (Set.Icc ε 1 ×ˢ Set.univ) := hK_cont.smul continuousOn_const
  have hφ_supp : ∀ s ∈ Set.Icc ε 1, ∀ x : Space3, x ∉ Metric.closedBall x0 R → φ (s, x) = 0 := by
    intro s hs x hx; simp [φ, hsupp s hs x hx]
  have hcont := continuousOn_pairing_L2 hε hR hw hφ_cont x0 hφ_supp
  refine hcont.congr fun s _ => ?_
  congr 1; funext x
  unfold outerProd
  simp only [φ, real_inner_smul_right, basis3, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  ring

/-! ### Joint Continuity of `multiApproxProfile` and `multiDefectTensor` on `[ε, 1] × ℝ³` -/

lemma continuousOn_uStar (c : CIJPProfileData) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × Space3 => uStar c p.1 p.2) (Set.Icc ε 1 ×ˢ Set.univ) := by
  have hinv : ContinuousOn (fun p : ℝ × Space3 => (Real.sqrt p.1)⁻¹) (Set.Icc ε 1 ×ˢ Set.univ) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun p hp =>
      (Real.sqrt_pos.mpr (lt_of_lt_of_le hε hp.1.1)).ne'
  exact hinv.smul (c.U_smooth.continuous.comp_continuousOn (hinv.smul continuousOn_snd))

lemma continuousOn_XMode (c : CIJPProfileData) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × Space3 => XMode c b p.1 p.2) (Set.Icc ε 1 ×ˢ Set.univ) := by
  have hinv : ContinuousOn (fun p : ℝ × Space3 => (Real.sqrt p.1)⁻¹) (Set.Icc ε 1 ×ˢ Set.univ) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun p hp =>
      (Real.sqrt_pos.mpr (lt_of_lt_of_le hε hp.1.1)).ne'
  have hrpow : ContinuousOn (fun p : ℝ × Space3 => b * p.1 ^ (c.lam - (1 / 2 : ℝ)))
      (Set.Icc ε 1 ×ˢ Set.univ) :=
    continuousOn_const.mul (continuousOn_fst.rpow_const fun p hp =>
      Or.inl (lt_of_lt_of_le hε hp.1.1).ne')
  exact hrpow.smul (c.Phi_smooth.continuous.comp_continuousOn (hinv.smul continuousOn_snd))

private lemma cutoffTail_contDiff_loc (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (cutoffTail c.U0 (θ.dilate ρ)) := by
  have hpot : ContDiff ℝ ∞ (fun y : Space3 => θ.dilate ρ y • cross3 (c.U0 y) y) :=
    LaneA.contDiff_cutoff_potential c θ hρ
  have hpart : ∀ (k i : Fin 3),
      ContDiff ℝ ∞ (fun x => partialDerivScalar k (fun y => (θ.dilate ρ y • cross3 (c.U0 y) y) i) x) :=
    fun k i => (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hpot).fderiv_right (m := ∞) (by simp))
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => cutoffTail c.U0 (θ.dilate ρ) x i) := by
    intro i; fin_cases i
    · exact (hpart 1 2).sub (hpart 2 1)
    · exact (hpart 2 0).sub (hpart 0 2)
    · exact (hpart 0 1).sub (hpart 1 0)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)

lemma continuousOn_approxProfile (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (b : ℝ) :
    ContinuousOn (fun p : ℝ × Space3 => approxProfile c (θ.dilate ρ) b p.1 p.2)
      (Set.Icc ε 1 ×ˢ Set.univ) :=
  ((continuousOn_uStar c hε).add (continuousOn_XMode c b hε)).sub
    ((cutoffTail_contDiff_loc c θ hρ).continuous.comp continuous_snd).continuousOn

lemma continuousOn_multiApproxProfile (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × Space3 => multiApproxProfile c θ cfg b p.1 p.2)
      (Set.Icc ε 1 ×ˢ Set.univ) := by
  unfold multiApproxProfile
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact (continuousOn_approxProfile c θ (cfg.radii_pos k) hε (b k).1).comp
    (f := fun p : ℝ × Space3 => (p.1, p.2 - cfg.centers k))
    (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
    fun p hp => ⟨hp.1, Set.mem_univ _⟩

private lemma continuousOn_singleDefectTensor (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (b : ℝ) (r k : Fin 3) :
    ContinuousOn (fun p : ℝ × Space3 => defectTensor c (θ.dilate ρ) b p.1 p.2 r k)
      (Set.Icc ε 1 ×ˢ Set.univ) := by
  have hW_cd := cutoffTail_contDiff_loc c θ hρ
  have hW_c : ContinuousOn (fun p : ℝ × Space3 => cutoffTail c.U0 (θ.dilate ρ) p.2)
      (Set.Icc ε 1 ×ˢ Set.univ) := (hW_cd.continuous.comp continuous_snd).continuousOn
  have hgradW_c : ContinuousOn (fun p : ℝ × Space3 =>
      partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate ρ) y r) p.2)
      (Set.Icc ε 1 ×ˢ Set.univ) := by
    have hcd_r : ContDiff ℝ ∞ (fun y => cutoffTail c.U0 (θ.dilate ρ) y r) :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hW_cd
    have hpc : Continuous (fun z => partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate ρ) y r) z) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).continuous.comp (hcd_r.continuous_fderiv (by simp))
    exact (hpc.comp continuous_snd).continuousOn
  have hX_c := continuousOn_XMode c b hε
  have huX_c : ContinuousOn (fun p : ℝ × Space3 => uStar c p.1 p.2 + XMode c b p.1 p.2)
      (Set.Icc ε 1 ×ˢ Set.univ) := (continuousOn_uStar c hε).add hX_c
  have houter : ∀ {f1 f2 : ℝ × Space3 → Space3},
      ContinuousOn f1 (Set.Icc ε 1 ×ˢ Set.univ) → ContinuousOn f2 (Set.Icc ε 1 ×ˢ Set.univ) →
      ContinuousOn (fun p => outerProd (f1 p) (f2 p) r k) (Set.Icc ε 1 ×ˢ Set.univ) :=
    fun hf1 hf2 => ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp_continuousOn hf1).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hf2)
  have hdef_eq : (fun p : ℝ × Space3 => defectTensor c (θ.dilate ρ) b p.1 p.2 r k) =
      fun p => partialDerivScalar k (fun y => cutoffTail c.U0 (θ.dilate ρ) y r) p.2
        + outerProd (XMode c b p.1 p.2) (XMode c b p.1 p.2) r k
        - outerProd (uStar c p.1 p.2 + XMode c b p.1 p.2) (cutoffTail c.U0 (θ.dilate ρ) p.2) r k
        - outerProd (cutoffTail c.U0 (θ.dilate ρ) p.2) (uStar c p.1 p.2 + XMode c b p.1 p.2) r k
        + outerProd (cutoffTail c.U0 (θ.dilate ρ) p.2) (cutoffTail c.U0 (θ.dilate ρ) p.2) r k := rfl
  rw [hdef_eq]
  exact (((hgradW_c.add (houter hX_c hX_c)).sub (houter huX_c hW_c)).sub (houter hW_c huX_c)).add
    (houter hW_c hW_c)

private lemma continuousOn_crossApprox_pair (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε)
    (i j : Fin m) (r k : Fin 3) :
    ContinuousOn (fun p : ℝ × Space3 =>
      if i = j then (0 : ℝ) else
        outerProd (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 p.1 (p.2 - cfg.centers i))
          (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 p.1 (p.2 - cfg.centers j)) r k)
      (Set.Icc ε 1 ×ˢ Set.univ) := by
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; exact continuousOn_const
  · simp only [hij, ↓reduceIte]
    have hi : ContinuousOn (fun p : ℝ × Space3 =>
        approxProfile c (θ.dilate (cfg.radii i)) (b i).1 p.1 (p.2 - cfg.centers i))
        (Set.Icc ε 1 ×ˢ Set.univ) :=
      (continuousOn_approxProfile c θ (cfg.radii_pos i) hε (b i).1).comp
        (f := fun p : ℝ × Space3 => (p.1, p.2 - cfg.centers i))
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hj : ContinuousOn (fun p : ℝ × Space3 =>
        approxProfile c (θ.dilate (cfg.radii j)) (b j).1 p.1 (p.2 - cfg.centers j))
        (Set.Icc ε 1 ×ˢ Set.univ) :=
      (continuousOn_approxProfile c θ (cfg.radii_pos j) hε (b j).1).comp
        (f := fun p : ℝ × Space3 => (p.1, p.2 - cfg.centers j))
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩
    exact ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp_continuousOn hi).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hj)

lemma continuousOn_multiDefectTensor (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε)
    (r k : Fin 3) :
    ContinuousOn (fun p : ℝ × Space3 => multiDefectTensor c θ cfg b p.1 p.2 r k)
      (Set.Icc ε 1 ×ˢ Set.univ) := by
  unfold multiDefectTensor
  have h1 : ContinuousOn (fun p : ℝ × Space3 =>
      ∑ i : Fin m, defectTensor c (θ.dilate (cfg.radii i)) (b i).1 p.1 (p.2 - cfg.centers i) r k)
      (Set.Icc ε 1 ×ˢ Set.univ) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_singleDefectTensor c θ (cfg.radii_pos i) hε (b i).1 r k).comp
        (f := fun p : ℝ × Space3 => (p.1, p.2 - cfg.centers i))
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have h2 : ContinuousOn (fun p : ℝ × Space3 =>
      ∑ i : Fin m, ∑ j : Fin m,
        if i = j then (0 : ℝ) else
          outerProd (approxProfile c (θ.dilate (cfg.radii i)) (b i).1 p.1 (p.2 - cfg.centers i))
            (approxProfile c (θ.dilate (cfg.radii j)) (b j).1 p.1 (p.2 - cfg.centers j)) r k)
      (Set.Icc ε 1 ×ˢ Set.univ) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_crossApprox_pair c θ cfg b hε i j r k
  exact h1.add h2

lemma continuous_multiApproxProfile_slice (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (x0 : Space3) (r : ℝ) :
    Continuous (fun y : Space3 => multiApproxProfile c θ cfg b q (x0 + r • y)) := by
  have hcont := continuousOn_multiApproxProfile c θ cfg b hq
  have hmap : Continuous (fun y : Space3 => (q, x0 + r • y)) :=
    continuous_const.prodMk (continuous_const.add (continuous_const_smul r))
  change Continuous (fun y : Space3 => (fun p : ℝ × Space3 => multiApproxProfile c θ cfg b p.1 p.2) (q, x0 + r • y))
  generalize (fun p : ℝ × Space3 => multiApproxProfile c θ cfg b p.1 p.2) = F at hcont ⊢
  exact hcont.comp_continuous hmap fun _ => ⟨⟨le_rfl, hq1⟩, Set.mem_univ _⟩

lemma continuous_multiDefectTensor_slice (c : CIJPProfileData) (θ : SmoothRadialCutoff)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (x0 : Space3) (r : ℝ) (r0 k0 : Fin 3) :
    Continuous (fun y : Space3 => multiDefectTensor c θ cfg b q (x0 + r • y) r0 k0) := by
  have hcont := continuousOn_multiDefectTensor c θ cfg b hq r0 k0
  have hmap : Continuous (fun y : Space3 => (q, x0 + r • y)) :=
    continuous_const.prodMk (continuous_const.add (continuous_const_smul r))
  change Continuous (fun y : Space3 => (fun p : ℝ × Space3 => multiDefectTensor c θ cfg b p.1 p.2 r0 k0) (q, x0 + r • y))
  generalize (fun p : ℝ × Space3 => multiDefectTensor c θ cfg b p.1 p.2 r0 k0) = F at hcont ⊢
  exact hcont.comp_continuous hmap fun _ => ⟨⟨le_rfl, hq1⟩, Set.mem_univ _⟩

/-! ### Exact `HasDerivWithinAt` for `projScalar` and `rescaledProjCoord` on `[ε, 1]` -/

/-- Support preservation under rescaling `x ↦ (√q)⁻¹ • (x - x0)` for `q ∈ [ε, 1]`. -/
private lemma scale_supp_zero {E : Type*} [Zero E] {ε Rη : ℝ} (hε : 0 < ε) (hRη : 0 < Rη)
    (x0 : Space3) (g : Space3 → E)
    (hg : ∀ y ∉ Metric.closedBall (0 : Space3) Rη, g y = 0)
    {q : ℝ} (hq : q ∈ Set.Icc ε 1) {x : Space3} (hx : x ∉ Metric.closedBall x0 Rη) :
    g ((Real.sqrt q)⁻¹ • (x - x0)) = 0 := by
  apply hg
  intro hmem
  apply hx
  have hq_pos : 0 < q := lt_of_lt_of_le hε hq.1
  have hsq_le1 : Real.sqrt q ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq.2
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg q)),
    inv_mul_le_iff₀ (Real.sqrt_pos.mpr hq_pos)] at hmem
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc ‖x - x0‖ ≤ Real.sqrt q * Rη := hmem
    _ ≤ 1 * Rη := mul_le_mul_of_nonneg_right hsq_le1 hRη.le
    _ = Rη := one_mul Rη

/-- Rescaling identity for `partialDerivScalar` of a scaled translated test `y ↦ c0 • η (s • (y - x0))`. -/
private lemma partialDerivScalar_rescaled {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η)
    (c0 s : ℝ) (x0 x : Space3) (r k : Fin 3) :
    partialDerivScalar k (fun y => (c0 • η (s • (y - x0))) r) x =
      (c0 * s) * partialDerivScalar k (fun z => η z r) (s • (x - x0)) := by
  have hηr : ContDiff ℝ ∞ (fun z : Space3 => η z r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hη
  have haff : HasFDerivAt (fun y : Space3 => s • (y - x0))
      (s • ContinuousLinearMap.id ℝ Space3) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x0).const_smul s
  have hcomp := ((hηr.differentiable (by simp) _).hasFDerivAt.comp x haff).const_mul c0
  have heq : (fun y : Space3 => (c0 • η (s • (y - x0))) r) =
      fun y => c0 * ((fun z : Space3 => η z r) ∘ fun y => s • (y - x0)) y := by
    funext y; simp
  have hf := hcomp.fderiv
  unfold partialDerivScalar
  rw [heq, hf]
  simp [mul_assoc]

/-- Rescaling identity for `divVec` of `y ↦ c0 • η (s • (y - x0))`. -/
private lemma divVec_rescaled {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η)
    (c0 s : ℝ) (x0 x : Space3) :
    divVec (fun y => c0 • η (s • (y - x0))) x = (c0 * s) * divVec η (s • (x - x0)) := by
  unfold divVec
  simp_rw [partialDerivScalar_rescaled hη c0 s x0 x]
  rw [Finset.mul_sum]

/-- Rescaling identity for `laplacianVec` of `y ↦ c0 • η (s • (y - x0))`. -/
private lemma laplacianVec_rescaled {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η)
    (c0 s : ℝ) (x0 x : Space3) :
    laplacianVec (fun y => c0 • η (s • (y - x0))) x =
      (c0 * s ^ 2) • laplacianVec η (s • (x - x0)) := by
  ext r
  simp only [laplacianVec, laplacianScalar, divVec, gradScalar, WithLp.equiv_symm_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : (fun y => partialDerivScalar k (fun w => (c0 • η (s • (w - x0))) r) y) =
      fun y => (c0 * s) * ((fun z => partialDerivScalar k (fun w => η w r) z) ∘ fun y => s • (y - x0)) y := by
    funext y; exact partialDerivScalar_rescaled hη c0 s x0 y r k
  change partialDerivScalar k (fun y => partialDerivScalar k (fun w => (c0 • η (s • (w - x0))) r) y) x =
    (c0 * s ^ 2) * partialDerivScalar k (fun y => partialDerivScalar k (fun z => η z r) y) (s • (x - x0))
  rw [hinner]
  have hpk_cd : ContDiff ℝ ∞ (fun z => partialDerivScalar k (fun w => η w r) z) :=
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hη).fderiv_right (m := ∞) (by simp))
  have haff : HasFDerivAt (fun y : Space3 => s • (y - x0))
      (s • ContinuousLinearMap.id ℝ Space3) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x0).const_smul s
  have hcomp := ((hpk_cd.differentiable (by simp) _).hasFDerivAt.comp x haff).const_mul (c0 * s)
  have hf := hcomp.fderiv
  unfold partialDerivScalar at hf ⊢
  rw [hf]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

private lemma contDiff_partialDerivScalar_comp {φ : Space3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : Fin 3) :
    ContDiff ℝ ∞ (fun x => partialDerivScalar k φ x) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp (hφ.fderiv_right (m := ∞) (by simp))

private lemma contDiff_laplacianVec {η : Space3 → Space3} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (laplacianVec η) := by
  have hcomp : ∀ r : Fin 3, ContDiff ℝ ∞ (fun x => laplacianVec η x r) := fun r => by
    have hr : ContDiff ℝ ∞ (fun y => η y r) := (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hη
    have hfun : (fun x : Space3 => laplacianVec η x r) =
        fun x => ∑ k : Fin 3, partialDerivScalar k (fun y => partialDerivScalar k (fun z => η z r) y) x := rfl
    rw [hfun]
    exact ContDiff.sum fun k _ => contDiff_partialDerivScalar_comp (contDiff_partialDerivScalar_comp hr k) k
  have hrew : laplacianVec η = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun x r => laplacianVec η x r := by
    funext x; ext r; rfl
  rw [hrew]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcomp)

/-- Smoothness and support inclusion for `y ↦ Δ η(y) - (1/2) (fderiv η y) y - (1 + a) η(y)`. -/
lemma isSmoothCompactVec_linAdj (a : ℝ) {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    IsSmoothCompactVec (fun y : Space3 =>
      laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) ∧
    tsupport (fun y : Space3 =>
      laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) ⊆ tsupport η := by
  have hfd_cd : ContDiff ℝ ∞ (fun y : Space3 => fderiv ℝ η y y) :=
    (hη.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id
  have hcd : ContDiff ℝ ∞ (fun y : Space3 =>
      laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) :=
    ((contDiff_laplacianVec hη.1).sub (hfd_cd.const_smul (1 / 2 : ℝ))).sub (hη.1.const_smul (1 + a))
  have hsupp_sub : Function.support (fun y : Space3 =>
      laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) ⊆ tsupport η := by
    intro y hy
    by_contra hnot
    have heq : η =ᶠ[𝓝 y] (fun _ => (0 : Space3)) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hy0 : η y = 0 := heq.eq_of_nhds
    have hfd0 : fderiv ℝ η y = 0 := by rw [heq.fderiv_eq]; exact fderiv_const_apply 0
    have hlap0 : laplacianVec η y = 0 := by
      ext r
      change ∑ k : Fin 3, partialDerivScalar k (fun w => partialDerivScalar k (fun z => η z r) w) y = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hpk0 : (fun w => partialDerivScalar k (fun z => η z r) w) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
        have heqw : (fun z => η z r) =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hw] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        unfold partialDerivScalar; rw [heqw.fderiv_eq, fderiv_const_apply]; simp
      unfold partialDerivScalar at hpk0 ⊢; rw [hpk0.fderiv_eq, fderiv_const_apply]; simp
    apply hy
    simp [hlap0, hfd0, hy0]
  exact ⟨⟨hcd, HasCompactSupport.of_support_subset_isCompact hη.2.isCompact hsupp_sub⟩,
    closure_minimal hsupp_sub (isClosed_tsupport η)⟩

private lemma continuousOn_projScalar (a ε : ℝ) (hε : 0 < ε)
    {w : ℝ → EnergySpace} (hw : ContinuousOn w (Set.Icc ε 1))
    (x0 : Space3) {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    ContinuousOn (projScalar a w x0 η) (Set.Icc ε 1) := by
  obtain ⟨R0, hR0⟩ := hη.2.isCompact.isBounded.subset_closedBall (0 : Space3)
  let Rη : ℝ := max R0 1
  have hRη_pos : 0 < Rη := lt_of_lt_of_le one_pos (le_max_right R0 1)
  have hη_supp : tsupport η ⊆ Metric.closedBall (0 : Space3) Rη :=
    hR0.trans (Metric.closedBall_subset_closedBall (le_max_left R0 1))
  have hη_zero_out : ∀ y : Space3, y ∉ Metric.closedBall (0 : Space3) Rη → η y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => hy (hη_supp hmem)
  have hinv_sqrt_cont : ContinuousOn (fun p : ℝ × Space3 => (Real.sqrt p.1)⁻¹ • (p.2 - x0))
      (Set.Icc ε 1 ×ˢ Set.univ) :=
    ((Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun p hp =>
      (Real.sqrt_pos.mpr (lt_of_lt_of_le hε hp.1.1)).ne').smul (continuous_snd.sub continuous_const).continuousOn
  let φ : ℝ × Space3 → Space3 := fun p => (p.1 ^ (-(1 : ℝ) - a)) • η ((Real.sqrt p.1)⁻¹ • (p.2 - x0))
  have hφ_c : ContinuousOn φ (Set.Icc ε 1 ×ˢ Set.univ) :=
    (continuousOn_fst.rpow_const fun p hp => Or.inl (lt_of_lt_of_le hε hp.1.1).ne').smul
      (hη.1.continuous.comp_continuousOn hinv_sqrt_cont)
  have hφ_s : ∀ q ∈ Set.Icc ε 1, ∀ x ∉ Metric.closedBall x0 Rη, φ (q, x) = 0 := fun q hq x hx => by
    simp [φ, scale_supp_zero hε hRη_pos x0 η hη_zero_out hq hx]
  refine (continuousOn_pairing_L2 hε hRη_pos hw hφ_c x0 hφ_s).congr fun q hq => ?_
  have hq_pos : 0 < q := lt_of_lt_of_le hε hq.1
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  unfold projScalar
  have hchg := integral_comp_add_smul_space3 x0 hsq_pos
    (fun x : Space3 => inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 x) (η ((Real.sqrt q)⁻¹ • (x - x0))))
  have hsimp_lhs : (fun y : Space3 =>
      inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y)) (η y)) =
      fun y => inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
        (η ((Real.sqrt q)⁻¹ • (x0 + Real.sqrt q • y - x0))) := by
    funext y; simp [add_sub_cancel_left, inv_smul_smul₀ hsq_pos.ne']
  rw [hsimp_lhs, hchg, smul_eq_mul, ← integral_const_mul]
  congr 1; funext x
  simp only [φ, real_inner_smul_left, real_inner_smul_right]
  have hexp : (Real.sqrt q) ^ (-(3 : ℝ)) * q ^ ((1 : ℝ) / 2 - a) = q ^ (-(1 : ℝ) - a) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
    congr 1; ring
  rw [← mul_assoc, hexp]

set_option maxHeartbeats 400000 in
private lemma continuousOn_projScalarDeriv
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (a ε h : ℝ) (hε : 0 < ε) (hh : 0 < h)
    {w : ℝ → EnergySpace} (hw : ContinuousOn w (Set.Icc ε 1))
    (x0 : Space3) {η : Space3 → Space3} (hη : IsSmoothCompactVec η) :
    ContinuousOn (projScalarDeriv a ker (multiApproxProfile c θ cfg b)
      (multiDefectTensor c θ cfg b) h w x0 η) (Set.Icc ε 1) := by
  let V := multiApproxProfile c θ cfg b
  let D := multiDefectTensor c θ cfg b
  obtain ⟨R0, hR0⟩ := hη.2.isCompact.isBounded.subset_closedBall (0 : Space3)
  let Rη : ℝ := max R0 1
  have hRη_pos : 0 < Rη := lt_of_lt_of_le one_pos (le_max_right R0 1)
  have hη_supp : tsupport η ⊆ Metric.closedBall (0 : Space3) Rη :=
    hR0.trans (Metric.closedBall_subset_closedBall (le_max_left R0 1))
  have hinv_sqrt_cont : ContinuousOn (fun p : ℝ × Space3 => (Real.sqrt p.1)⁻¹ • (p.2 - x0))
      (Set.Icc ε 1 ×ˢ Set.univ) :=
    ((Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun p hp =>
      (Real.sqrt_pos.mpr (lt_of_lt_of_le hε hp.1.1)).ne').smul (continuous_snd.sub continuous_const).continuousOn
  let linAdj : Space3 → Space3 := fun y =>
    laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y
  rcases isSmoothCompactVec_linAdj a hη with ⟨hlin_sc, hlin_tsupp⟩
  have hlin_zero : ∀ y ∉ Metric.closedBall (0 : Space3) Rη, linAdj y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => hy (hη_supp (hlin_tsupp hmem))
  have hpart_cd : ∀ (r k : Fin 3), ContDiff ℝ ∞ (fun z => partialDerivScalar k (fun y => η y r) z) :=
    fun r k => (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hη.1).fderiv_right (m := ∞) (by simp))
  have hpart_zero : ∀ (r k : Fin 3), ∀ y ∉ Metric.closedBall (0 : Space3) Rη,
      partialDerivScalar k (fun z => η z r) y = 0 := by
    intro r k y hy
    have hnot : y ∉ tsupport η := fun hmem => hy (hη_supp hmem)
    have heq : (fun z => η z r) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    unfold partialDerivScalar; rw [heq.fderiv_eq, fderiv_const_apply]; simp
  have hA_cont : ContinuousOn (fun q : ℝ =>
      ∫ x : Space3, inner ℝ ((w q).1 x) ((q ^ (-(2 : ℝ) - a)) • linAdj ((Real.sqrt q)⁻¹ • (x - x0))))
      (Set.Icc ε 1) :=
    continuousOn_pairing_L2 hε hRη_pos hw
      ((continuousOn_fst.rpow_const fun p hp => Or.inl (lt_of_lt_of_le hε hp.1.1).ne').smul
        (hlin_sc.1.continuous.comp_continuousOn hinv_sqrt_cont))
      x0 fun q hq x hx => by
        change (q ^ (-(2 : ℝ) - a)) • linAdj ((Real.sqrt q)⁻¹ • (x - x0)) = 0
        rw [scale_supp_zero hε hRη_pos x0 linAdj hlin_zero hq hx, smul_zero]
  let ψrk : Fin 3 → Fin 3 → ℝ × Space3 → ℝ := fun r k p =>
    p.1 ^ (-(3 : ℝ) / 2 - a) * partialDerivScalar k (fun z => η z r) ((Real.sqrt p.1)⁻¹ • (p.2 - x0))
  have hψrk_c : ∀ r k, ContinuousOn (ψrk r k) (Set.Icc ε 1 ×ˢ Set.univ) := fun r k =>
    (continuousOn_fst.rpow_const fun p hp => Or.inl (lt_of_lt_of_le hε hp.1.1).ne').mul
      ((hpart_cd r k).continuous.comp_continuousOn hinv_sqrt_cont)
  have hψrk_s : ∀ r k, ∀ q ∈ Set.Icc ε 1, ∀ x ∉ Metric.closedBall x0 Rη, ψrk r k (q, x) = 0 :=
    fun r k q hq x hx => by
      simp [ψrk, scale_supp_zero hε hRη_pos x0 (fun z => partialDerivScalar k (fun y => η y r) z)
        (hpart_zero r k) hq hx]
  have hV_c : ContinuousOn (fun p : ℝ × Space3 => V p.1 p.2) (Set.Icc ε 1 ×ˢ Set.univ) :=
    continuousOn_multiApproxProfile c θ cfg b hε
  have hB_cont : ∀ r k : Fin 3, ContinuousOn (fun q : ℝ =>
      (∫ x : Space3, outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k * ψrk r k (q, x))
      + (∫ x : Space3, outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x))
      + (∫ x : Space3, outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x))
      + (∫ x : Space3, D q x r k * ψrk r k (q, x))) (Set.Icc ε 1) := by
    intro r k
    have hm_c := continuousOn_pairing_mollify ker hε hh hRη_pos hw (hψrk_c r k) x0 (hψrk_s r k) r k
    have hv1_c : ContinuousOn (fun q : ℝ => ∫ x : Space3, outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x))
        (Set.Icc ε 1) := by
      let φ1 : ℝ × Space3 → Space3 := fun p => (V p.1 p.2 k * ψrk r k p) • basis3 r
      have hφ1_c : ContinuousOn φ1 (Set.Icc ε 1 ×ˢ Set.univ) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hV_c).mul (hψrk_c r k)).smul continuousOn_const
      refine (continuousOn_pairing_L2 hε hRη_pos hw hφ1_c x0 fun q hq x hx => by
        simp [φ1, hψrk_s r k q hq x hx]).congr fun q _ => ?_
      congr 1; funext x; unfold outerProd
      simp only [φ1, real_inner_smul_right, basis3, EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
    have hv2_c : ContinuousOn (fun q : ℝ => ∫ x : Space3, outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x))
        (Set.Icc ε 1) := by
      let φ2 : ℝ × Space3 → Space3 := fun p => (V p.1 p.2 r * ψrk r k p) • basis3 k
      have hφ2_c : ContinuousOn φ2 (Set.Icc ε 1 ×ˢ Set.univ) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp_continuousOn hV_c).mul (hψrk_c r k)).smul continuousOn_const
      refine (continuousOn_pairing_L2 hε hRη_pos hw hφ2_c x0 fun q hq x hx => by
        simp [φ2, hψrk_s r k q hq x hx]).congr fun q _ => ?_
      congr 1; funext x; unfold outerProd
      simp only [φ2, real_inner_smul_right, basis3, EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
    have hd_c : ContinuousOn (fun q : ℝ => ∫ x : Space3, D q x r k * ψrk r k (q, x)) (Set.Icc ε 1) :=
      continuousOn_integral_compact hε hRη_pos
        ((continuousOn_multiDefectTensor c θ cfg b hε r k).mul (hψrk_c r k))
        x0 fun q hq x hx => by simp [hψrk_s r k q hq x hx]
    exact ((hm_c.add hv1_c).add hv2_c).add hd_c
  have hsum_cont : ContinuousOn (fun q : ℝ =>
      (∫ x : Space3, inner ℝ ((w q).1 x) ((q ^ (-(2 : ℝ) - a)) • linAdj ((Real.sqrt q)⁻¹ • (x - x0))))
      + ∑ r : Fin 3, ∑ k : Fin 3,
          ((∫ x : Space3, outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k * ψrk r k (q, x))
           + (∫ x : Space3, outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x))
           + (∫ x : Space3, outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x))
           + (∫ x : Space3, D q x r k * ψrk r k (q, x)))) (Set.Icc ε 1) :=
    hA_cont.add (continuousOn_finsetSum _ fun r _ => continuousOn_finsetSum _ fun k _ => hB_cont r k)
  refine hsum_cont.congr fun q hq => ?_
  have hq_pos : 0 < q := lt_of_lt_of_le hε hq.1
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hint_lin : Integrable (fun x : Space3 =>
      inner ℝ ((w q).1 x) ((q ^ (-(2 : ℝ) - a)) • linAdj ((Real.sqrt q)⁻¹ • (x - x0)))) volume := by
    have hs' : HasCompactSupport (fun x : Space3 => (q ^ (-(2 : ℝ) - a)) • linAdj ((Real.sqrt q)⁻¹ • (x - x0))) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0 Rη) fun x hx => by
        by_contra hnot; apply hx; dsimp only
        rw [scale_supp_zero hε hRη_pos x0 linAdj hlin_zero hq hnot, smul_zero]
    have haff : ContDiff ℝ ∞ (fun x : Space3 => (Real.sqrt q)⁻¹ • (x - x0)) :=
      ((contDiff_id (E := Space3)).sub contDiff_const).const_smul (Real.sqrt q)⁻¹
    have hcd_lin : ContDiff ℝ ∞ (fun x : Space3 => (q ^ (-(2 : ℝ) - a)) • linAdj ((Real.sqrt q)⁻¹ • (x - x0))) :=
      (hlin_sc.1.comp haff).const_smul (q ^ (-(2 : ℝ) - a))
    exact integrable_inner_smooth_compact (w q).1 ⟨hcd_lin, hs'⟩
  have hint_rk : ∀ r k : Fin 3,
      Integrable (fun x : Space3 => outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k * ψrk r k (q, x)) volume ∧
      Integrable (fun x : Space3 => outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x)) volume ∧
      Integrable (fun x : Space3 => outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x)) volume ∧
      Integrable (fun x : Space3 => D q x r k * ψrk r k (q, x)) volume := by
    intro r k
    have hψ_c : Continuous (fun x : Space3 => ψrk r k (q, x)) :=
      (hψrk_c r k).comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hq, Set.mem_univ x⟩
    have hV_qx_c : Continuous (fun x : Space3 => V q x) := by
      simpa [V] using continuous_multiApproxProfile_slice c θ cfg b hq_pos hq.2 0 1
    have hD_qx_c : Continuous (fun x : Space3 => D q x r k) := by
      simpa [D] using continuous_multiDefectTensor_slice c θ cfg b hq_pos hq.2 0 1 r k
    have hm_c : Continuous (fun x : Space3 => mollify ker h (w q).1 x k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_mollify ker hh (w q).1)
    have hmk_int : ∀ {g : Space3 → ℝ} (hg : Continuous g) (j0 : Fin 3),
        Integrable (fun x : Space3 => ((w q).1 x j0) * (g x * ψrk r k (q, x))) volume := by
      intro g hg j0
      have hmem : MemLp (fun x : Space3 => (g x * ψrk r k (q, x)) • basis3 j0) 2 volume :=
        (hg.mul hψ_c).smul continuous_const |>.memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0 Rη) fun x hx => by
            by_contra hnot; exact hx (by simp [hψrk_s r k q hq x hnot]))
      refine (L2.integrable_inner (w q).1 (hmem.toLp _)).congr ?_
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [hx]; simp only [real_inner_smul_right, basis3, EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
    have hm_int : Integrable (fun x : Space3 => outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k * ψrk r k (q, x)) volume := by
      refine (hmk_int hm_c r).congr (Filter.Eventually.of_forall fun x => ?_); unfold outerProd; ring
    have hv1_int : Integrable (fun x : Space3 => outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x)) volume := by
      refine (hmk_int ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hV_qx_c) r).congr
        (Filter.Eventually.of_forall fun x => ?_)
      show ((w q).1 x r) * ((V q x k) * ψrk r k (q, x)) = outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x)
      unfold outerProd; ring
    have hv2_int : Integrable (fun x : Space3 => outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x)) volume := by
      refine (hmk_int ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hV_qx_c) k).congr
        (Filter.Eventually.of_forall fun x => ?_)
      show ((w q).1 x k) * ((V q x r) * ψrk r k (q, x)) = outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x)
      unfold outerProd; ring
    have hd_int : Integrable (fun x : Space3 => D q x r k * ψrk r k (q, x)) volume :=
      (hD_qx_c.mul hψ_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x0 Rη) fun x hx => by
          by_contra hnot; exact hx (by simp [hψrk_s r k q hq x hnot]))
    exact ⟨hm_int, hv1_int, hv2_int, hd_int⟩
  have hcomb : (∫ x : Space3, inner ℝ ((w q).1 x) ((q ^ (-(2 : ℝ) - a)) • linAdj ((Real.sqrt q)⁻¹ • (x - x0))))
      + ∑ r : Fin 3, ∑ k : Fin 3,
          ((∫ x : Space3, outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k * ψrk r k (q, x))
           + (∫ x : Space3, outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x))
           + (∫ x : Space3, outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x))
           + (∫ x : Space3, D q x r k * ψrk r k (q, x))) =
      ∫ x : Space3,
        (inner ℝ ((w q).1 x) ((q ^ (-(2 : ℝ) - a)) • linAdj ((Real.sqrt q)⁻¹ • (x - x0)))
         + ∑ r : Fin 3, ∑ k : Fin 3,
             (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k
              + outerProd ((w q).1 x) (V q x) r k
              + outerProd (V q x) ((w q).1 x) r k
              + D q x r k) * ψrk r k (q, x)) := by
    have hterm_rk : ∀ r k : Fin 3,
        (∫ x : Space3, outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k * ψrk r k (q, x))
        + (∫ x : Space3, outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x))
        + (∫ x : Space3, outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x))
        + (∫ x : Space3, D q x r k * ψrk r k (q, x)) =
        ∫ x : Space3, (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k
          + outerProd ((w q).1 x) (V q x) r k
          + outerProd (V q x) ((w q).1 x) r k
          + D q x r k) * ψrk r k (q, x) := by
      intro r k; rcases hint_rk r k with ⟨h1, h2, h3, h4⟩
      have h12 : Integrable (fun x : Space3 =>
          outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k * ψrk r k (q, x) +
          outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x)) volume := h1.add h2
      have h123 : Integrable (fun x : Space3 =>
          outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k * ψrk r k (q, x) +
          outerProd ((w q).1 x) (V q x) r k * ψrk r k (q, x) +
          outerProd (V q x) ((w q).1 x) r k * ψrk r k (q, x)) volume := h12.add h3
      rw [← integral_add h1 h2, ← integral_add h12 h3, ← integral_add h123 h4]
      congr 1; funext x; ring
    have hint_rk_sum : ∀ r k : Fin 3, Integrable (fun x : Space3 =>
        (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k
          + outerProd ((w q).1 x) (V q x) r k
          + outerProd (V q x) ((w q).1 x) r k
          + D q x r k) * ψrk r k (q, x)) volume := by
      intro r k; rcases hint_rk r k with ⟨h1, h2, h3, h4⟩
      refine (((h1.add h2).add h3).add h4).congr (Filter.Eventually.of_forall fun x => by
        dsimp only [Pi.add_apply]; ring)
    simp_rw [hterm_rk]
    have hinner_sum : ∀ r : Fin 3,
        (∑ k : Fin 3, ∫ x : Space3, (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k
          + outerProd ((w q).1 x) (V q x) r k + outerProd (V q x) ((w q).1 x) r k + D q x r k) * ψrk r k (q, x)) =
        ∫ x : Space3, ∑ k : Fin 3, (outerProd ((w q).1 x) (mollify ker h (w q).1 x) r k
          + outerProd ((w q).1 x) (V q x) r k + outerProd (V q x) ((w q).1 x) r k + D q x r k) * ψrk r k (q, x) :=
      fun r => (integral_finsetSum _ fun k _ => hint_rk_sum r k).symm
    simp_rw [hinner_sum]
    rw [← integral_finsetSum _ fun r _ => integrable_finsetSum _ fun k _ => hint_rk_sum r k]
    rw [← integral_add hint_lin (integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun k _ => hint_rk_sum r k)]
  dsimp only
  rw [hcomb, integral_eq_rpow_smul_comp_add_smul x0 hsq_pos, smul_eq_mul]
  unfold projScalarDeriv
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1; funext y
  have hy_inv : (Real.sqrt q)⁻¹ • (x0 + Real.sqrt q • y - x0) = y := by
    simp [add_sub_cancel_left, inv_smul_smul₀ hsq_pos.ne']
  have hq32 : (Real.sqrt q) ^ (3 : ℝ) = q ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le]; congr 1; ring
  have he1 : q ^ ((3 : ℝ) / 2) * q ^ (-(2 : ℝ) - a) = q⁻¹ * q ^ ((1 : ℝ) / 2 - a) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; ring
  have he2 : q ^ ((3 : ℝ) / 2) * q ^ (-(3 : ℝ) / 2 - a) = q ^ (-a) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have he3 : q⁻¹ * (q ^ a * (q ^ ((1 : ℝ) / 2 - a) * q ^ ((1 : ℝ) / 2 - a))) = q ^ (-a) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; ring
  have he4 : q⁻¹ * (q ^ ((1 : ℝ) / 2 - a) * Real.sqrt q) = q ^ (-a) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; ring
  have he5 : q⁻¹ * q ^ (1 - a) = q ^ (-a) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 1; ring
  simp only [ψrk, hy_inv, hq32, real_inner_smul_left, real_inner_smul_right, outerProd,
    PiLp.smul_apply, smul_eq_mul, linAdj, mul_add, Finset.mul_sum]
  congr 1
  · symm
    calc q ^ ((3 : ℝ) / 2) * (q ^ (-(2 : ℝ) - a) * inner ℝ ((w q).1 (x0 + Real.sqrt q • y))
            (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y))
        = (q ^ ((3 : ℝ) / 2) * q ^ (-(2 : ℝ) - a)) * inner ℝ ((w q).1 (x0 + Real.sqrt q • y))
            (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) := by ring
      _ = (q⁻¹ * q ^ ((1 : ℝ) / 2 - a)) * inner ℝ ((w q).1 (x0 + Real.sqrt q • y))
            (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) := by rw [he1]
      _ = q⁻¹ * (q ^ ((1 : ℝ) / 2 - a) * inner ℝ ((w q).1 (x0 + Real.sqrt q • y))
            (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)) := by ring
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    set wx := (w q).1 (x0 + Real.sqrt q • y)
    set mx := mollify ker h (w q).1 (x0 + Real.sqrt q • y)
    set vx := V q (x0 + Real.sqrt q • y)
    set dx := D q (x0 + Real.sqrt q • y) r k
    set dη := partialDerivScalar k (fun z => η z r) y
    have hL : q ^ ((3 : ℝ) / 2) * ((wx r * mx k + wx r * vx k + vx r * wx k + dx) *
          (q ^ (-(3 : ℝ) / 2 - a) * dη)) =
        q ^ (-a) * (wx r * mx k + wx r * vx k + vx r * wx k + dx) * dη := by rw [← he2]; ring
    have hR : q⁻¹ * ((q ^ a * (q ^ ((1 : ℝ) / 2 - a) * wx r * (q ^ ((1 : ℝ) / 2 - a) * mx k))
          + q ^ ((1 : ℝ) / 2 - a) * wx r * (Real.sqrt q * vx k)
          + Real.sqrt q * vx r * (q ^ ((1 : ℝ) / 2 - a) * wx k)
          + q ^ (1 - a) * dx) * dη) =
        q ^ (-a) * (wx r * mx k + wx r * vx k + vx r * wx k + dx) * dη := by
      calc q⁻¹ * ((q ^ a * (q ^ ((1 : ℝ) / 2 - a) * wx r * (q ^ ((1 : ℝ) / 2 - a) * mx k))
            + q ^ ((1 : ℝ) / 2 - a) * wx r * (Real.sqrt q * vx k)
            + Real.sqrt q * vx r * (q ^ ((1 : ℝ) / 2 - a) * wx k)
            + q ^ (1 - a) * dx) * dη)
          = ((q⁻¹ * (q ^ a * (q ^ ((1 : ℝ) / 2 - a) * q ^ ((1 : ℝ) / 2 - a)))) * (wx r * mx k)
            + (q⁻¹ * (q ^ ((1 : ℝ) / 2 - a) * Real.sqrt q)) * (wx r * vx k)
            + (q⁻¹ * (q ^ ((1 : ℝ) / 2 - a) * Real.sqrt q)) * (vx r * wx k)
            + (q⁻¹ * q ^ (1 - a)) * dx) * dη := by ring
        _ = q ^ (-a) * (wx r * mx k + wx r * vx k + vx r * wx k + dx) * dη := by
            rw [he3, he4, he5]; ring
    rw [hL, hR]

/-- Helper: `y ↦ u (x0 + r • y)` belongs to `L²(ℝ³; ℝ³)` when `u ∈ L²(ℝ³; ℝ³)` and `r > 0`. -/
lemma memLp_comp_add_smul (u : L2Field) (x0 : Space3) {r : ℝ} (hr : 0 < r) :
    MemLp (fun y : Space3 => u (x0 + r • y)) 2 volume := by
  have hsmul : Integrable (fun y : Space3 => ‖u (x0 + r • y)‖ ^ 2) volume :=
    (((Lp.memLp u).norm.integrable_sq).comp_add_left x0).comp_smul hr.ne'
  have hmeas : AEStronglyMeasurable (fun y : Space3 => u (x0 + r • y)) volume := by
    have hqmp : QuasiMeasurePreserving (fun y : Space3 => x0 + r • y) volume volume := by
      let hhomeo : Homeomorph Space3 Space3 :=
        (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x0)
      have hfun : (fun y : Space3 => x0 + r • y) = ⇑hhomeo := by funext y; rfl
      rw [hfun]
      refine ⟨hhomeo.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.map_apply hhomeo.measurable hs]
      have hpre : hhomeo ⁻¹' s = r⁻¹ • ((fun u => x0 + u) ⁻¹' s) := by
        ext y; simp [hhomeo, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne')]
      change volume (hhomeo ⁻¹' s) = 0
      rw [hpre, Measure.addHaar_smul, finrank_euclideanSpace_fin]
      have hshift0 : volume ((fun u : Space3 => x0 + u) ⁻¹' s) = 0 := by
        rw [(measurePreserving_add_left (volume : Measure Space3) x0).measure_preimage hs.nullMeasurableSet, h0]
      rw [hshift0, mul_zero]
    exact (Lp.memLp u).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsmul

set_option maxHeartbeats 800000 in
private lemma weak_deriv_projScalar
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (a ε h : ℝ) (hε : 0 < ε) (hh : 0 < h)
    {w0 : EnergySpace} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b)
      (multiDefectTensor c θ cfg b) w0 ε h w gradW p)
    (x0 : Space3) {η : Space3 → Space3} (hη : IsSmoothCompactSolenoidal η)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Set.Ioo ε 1) :
    ∫ q in Set.Ioo ε 1,
      (-projScalar a w x0 η q * deriv χ q -
        projScalarDeriv a ker (multiApproxProfile c θ cfg b)
          (multiDefectTensor c θ cfg b) h w x0 η q * χ q) = 0 := by
  let V := multiApproxProfile c θ cfg b
  let D := multiDefectTensor c θ cfg b
  obtain ⟨R0, hR0⟩ := hη.1.2.isCompact.isBounded.subset_closedBall (0 : Space3)
  let Rη : ℝ := max R0 1
  have hRη_pos : 0 < Rη := lt_of_lt_of_le one_pos (le_max_right R0 1)
  have hη_supp : tsupport η ⊆ Metric.closedBall (0 : Space3) Rη :=
    hR0.trans (Metric.closedBall_subset_closedBall (le_max_left R0 1))
  have hη_zero_out : ∀ y : Space3, y ∉ Metric.closedBall (0 : Space3) Rη → η y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => hy (hη_supp hmem)
  let η_test : ℝ × Space3 → Space3 := fun px =>
    if px.1 ≤ 0 then 0 else (χ px.1 * px.1 ^ (-(1 : ℝ) - a)) • η ((Real.sqrt px.1)⁻¹ • (px.2 - x0))
  have hηt_cd : ContDiff ℝ ∞ η_test := by
    rw [contDiff_iff_contDiffAt]
    intro px
    by_cases hpos : 0 < px.1
    · have hev : η_test =ᶠ[𝓝 px] fun qx =>
          (χ qx.1 * qx.1 ^ (-(1 : ℝ) - a)) • η ((Real.sqrt qx.1)⁻¹ • (qx.2 - x0)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hpos] with qx hqx
        simp [η_test, not_le.mpr hqx]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiffAt ℝ ∞ (fun qx : ℝ × Space3 => χ qx.1) px := (hχ_cd.comp contDiff_fst).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun qx : ℝ × Space3 => qx.1 ^ (-(1 : ℝ) - a)) px :=
        ContDiffAt.rpow_const_of_ne (f := fun qx : ℝ × Space3 => qx.1) contDiffAt_fst hpos.ne'
      have h3 : ContDiffAt ℝ ∞ (fun qx : ℝ × Space3 => (Real.sqrt qx.1)⁻¹) px :=
        ((Real.contDiffAt_sqrt hpos.ne').comp px contDiffAt_fst).inv (Real.sqrt_pos.mpr hpos).ne'
      exact (h1.mul h2).smul (hη.1.1.contDiffAt.comp _ (h3.smul (contDiffAt_snd.sub contDiffAt_const)))
    · have hlt : px.1 < ε := lt_of_le_of_lt (not_lt.mp hpos) hε
      have hev : η_test =ᶠ[𝓝 px] fun _ => (0 : Space3) := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with qx hqx
        by_cases hq0 : qx.1 ≤ 0
        · simp [η_test, hq0]
        · have hχ0 : χ qx.1 = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
            not_lt.mpr (hχ_sub hmem).1.le hqx
          simp [η_test, hq0, hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hηt_supp_sub : Function.support η_test ⊆ tsupport χ ×ˢ Metric.closedBall x0 Rη := by
    intro px hpx
    have hpos : 0 < px.1 := by
      by_contra hle; apply hpx; simp [η_test, not_lt.mp hle]
    have hχ_ne : χ px.1 ≠ 0 := by
      intro h0; apply hpx; simp [η_test, not_le.mpr hpos, h0]
    have hmem_χ : px.1 ∈ tsupport χ := subset_tsupport χ hχ_ne
    have hmem_Ioo := hχ_sub hmem_χ
    have hη_ne : η ((Real.sqrt px.1)⁻¹ • (px.2 - x0)) ≠ 0 := by
      intro h0; apply hpx; simp [η_test, not_le.mpr hpos, h0]
    have hx_mem : px.2 ∈ Metric.closedBall x0 Rη := by
      by_contra hnot
      exact hη_ne (scale_supp_zero hε hRη_pos x0 η hη_zero_out ⟨hmem_Ioo.1.le, hmem_Ioo.2.le⟩ hnot)
    exact ⟨hmem_χ, hx_mem⟩
  have hηt_supp : HasCompactSupport η_test :=
    HasCompactSupport.of_support_subset_isCompact (hχ_supp.isCompact.prod (isCompact_closedBall x0 Rη))
      hηt_supp_sub
  have hηt_tsupp : tsupport η_test ⊆ Set.Ioo ε 1 ×ˢ (Set.univ : Set Space3) :=
    (closure_minimal hηt_supp_sub ((isClosed_tsupport χ).prod Metric.isClosed_closedBall)).trans
      (Set.prod_mono hχ_sub (Set.subset_univ _))
  have hdist := hreg.distributional_eq η_test hηt_cd hηt_supp hηt_tsupp
  rw [← hdist]
  refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
  have hq_pos : 0 < q := lt_of_lt_of_le hε hq.1.le
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hslice : (fun y : Space3 => η_test (q, y)) =
      fun y => (χ q * q ^ (-(1 : ℝ) - a)) • η ((Real.sqrt q)⁻¹ • (y - x0)) := by
    funext y; simp [η_test, not_le.mpr hq_pos]
  have hdiv0 : ∀ x : Space3, divVec (fun y => η_test (q, y)) x = 0 := fun x => by
    rw [hslice, divVec_rescaled hη.1.1, hη.2, mul_zero]
  have hlap : ∀ x : Space3, laplacianVec (fun y => η_test (q, y)) x =
      (χ q * q ^ (-(2 : ℝ) - a)) • laplacianVec η ((Real.sqrt q)⁻¹ • (x - x0)) := fun x => by
    rw [hslice, laplacianVec_rescaled hη.1.1]
    congr 1
    rw [inv_pow, Real.sq_sqrt hq_pos.le, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos]
    congr 2; ring
  have hpart : ∀ (r k : Fin 3) (x : Space3),
      partialDerivScalar k (fun y => η_test (q, y) r) x =
        (χ q * q ^ (-(3 : ℝ) / 2 - a)) * partialDerivScalar k (fun z => η z r) ((Real.sqrt q)⁻¹ • (x - x0)) := by
    intro r k x
    have hslice_r : (fun y : Space3 => η_test (q, y) r) =
        fun y => ((χ q * q ^ (-(1 : ℝ) - a)) • η ((Real.sqrt q)⁻¹ • (y - x0))) r := by
      funext y; simp [η_test, not_le.mpr hq_pos]
    rw [hslice_r, partialDerivScalar_rescaled hη.1.1]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq_pos.le, mul_assoc, ← Real.rpow_add hq_pos]
    congr 2; ring
  have hdt : ∀ x : Space3, timeDerivVec η_test q x =
      (deriv χ q * q ^ (-(1 : ℝ) - a)) • η ((Real.sqrt q)⁻¹ • (x - x0))
      + (χ q * q ^ (-(2 : ℝ) - a)) •
          (-(1 + a) • η ((Real.sqrt q)⁻¹ • (x - x0))
           - (1 / 2 : ℝ) • fderiv ℝ η ((Real.sqrt q)⁻¹ • (x - x0)) ((Real.sqrt q)⁻¹ • (x - x0))) := by
    intro x
    let y : Space3 := (Real.sqrt q)⁻¹ • (x - x0)
    have hev : (fun s : ℝ => η_test (s, x)) =ᶠ[𝓝 q]
        fun s => (χ s * s ^ (-(1 : ℝ) - a)) • η ((Real.sqrt s)⁻¹ • (x - x0)) := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hq_pos] with s hs
      simp [η_test, not_le.mpr hs]
    have hd_χ : HasDerivAt χ (deriv χ q) q := (hχ_cd.differentiable (by simp) q).hasDerivAt
    have hd_rp : HasDerivAt (fun s : ℝ => s ^ (-(1 : ℝ) - a)) ((-(1 : ℝ) - a) * q ^ (-(1 : ℝ) - a - 1)) q :=
      Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    have hd_c := hd_χ.mul hd_rp
    have hd_invsq : HasDerivAt (fun s : ℝ => (Real.sqrt s)⁻¹) (-(1 / 2 : ℝ) * q⁻¹ * (Real.sqrt q)⁻¹) q := by
      have h1 := (Real.hasDerivAt_sqrt hq_pos.ne').inv hsq_pos.ne'
      convert h1 using 1
      have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
      field_simp [hq_pos.ne', hsq_pos.ne']; linarith [hsq2]
    have hd_arg : HasDerivAt (fun s : ℝ => (Real.sqrt s)⁻¹ • (x - x0)) ((-(1 / 2 : ℝ) * q⁻¹) • y) q := by
      convert hd_invsq.smul_const (x - x0) using 1
      dsimp [y]; rw [smul_smul]
    have hd_η := ((hη.1.1.differentiable (by simp) y).hasFDerivAt).comp_hasDerivAt q hd_arg
    have hd_all : HasDerivAt (fun s : ℝ => (χ s * s ^ (-(1 : ℝ) - a)) • η ((Real.sqrt s)⁻¹ • (x - x0))) _ q :=
      hd_c.smul hd_η
    unfold timeDerivVec
    rw [hev.deriv_eq, hd_all.deriv]
    change (χ q * q ^ (-(1 : ℝ) - a)) • (fderiv ℝ η y) ((-(1 / 2 : ℝ) * q⁻¹) • y) +
        (deriv χ q * q ^ (-(1 : ℝ) - a) + χ q * ((-(1 : ℝ) - a) * q ^ (-(1 : ℝ) - a - 1))) • η y =
      (deriv χ q * q ^ (-(1 : ℝ) - a)) • η y +
        (χ q * q ^ (-(2 : ℝ) - a)) • (-(1 + a) • η y - (1 / 2 : ℝ) • (fderiv ℝ η y) y)
    rw [map_smul, smul_smul, add_smul]
    have hq_exp1 : q ^ (-(1 : ℝ) - a - 1) = q ^ (-(2 : ℝ) - a) := by congr 1; ring
    have hq_exp2 : q ^ (-(1 : ℝ) - a) * q⁻¹ = q ^ (-(2 : ℝ) - a) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 1; ring
    rw [hq_exp1]
    have hlin1 : (χ q * ((-(1 : ℝ) - a) * q ^ (-(2 : ℝ) - a))) • η y =
        (χ q * q ^ (-(2 : ℝ) - a)) • (-(1 + a) • η y) := by rw [smul_smul]; congr 1; ring
    have hlin2 : (χ q * q ^ (-(1 : ℝ) - a) * (-(1 / 2 : ℝ) * q⁻¹)) • fderiv ℝ η y y =
        -((χ q * q ^ (-(2 : ℝ) - a)) • ((1 / 2 : ℝ) • fderiv ℝ η y y)) := by
      rw [smul_smul, ← neg_smul]; congr 1
      calc χ q * q ^ (-(1 : ℝ) - a) * (-(1 / 2 : ℝ) * q⁻¹)
          = -(χ q * (q ^ (-(1 : ℝ) - a) * q⁻¹) * (1 / 2 : ℝ)) := by ring
        _ = -(χ q * q ^ (-(2 : ℝ) - a) * (1 / 2 : ℝ)) := by rw [hq_exp2]
    rw [hlin1, hlin2, smul_sub]
    ext j0
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [integral_eq_rpow_smul_comp_add_smul x0 hsq_pos, smul_eq_mul]
  have hq32 : (Real.sqrt q) ^ (3 : ℝ) = q ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le]; congr 1; ring
  have he_t : q ^ ((3 : ℝ) / 2) * q ^ (-(1 : ℝ) - a) = q ^ ((1 : ℝ) / 2 - a) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have he_l : q ^ ((3 : ℝ) / 2) * q ^ (-(2 : ℝ) - a) = q⁻¹ * q ^ ((1 : ℝ) / 2 - a) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; ring
  have he_nl : q ^ ((3 : ℝ) / 2) * q ^ (-(3 : ℝ) / 2 - a) = q ^ (-a) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have he3 : q⁻¹ * (q ^ a * (q ^ ((1 : ℝ) / 2 - a) * q ^ ((1 : ℝ) / 2 - a))) = q ^ (-a) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; ring
  have he4 : q⁻¹ * (q ^ ((1 : ℝ) / 2 - a) * Real.sqrt q) = q ^ (-a) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; ring
  have he5 : q⁻¹ * q ^ (1 - a) = q ^ (-a) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 1; ring
  rw [hq32, ← integral_const_mul]
  let f_int : Space3 → ℝ := fun y =>
    inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y)) (η y)
  let g_int : Space3 → ℝ := fun y =>
    inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
      (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)
    + ∑ r : Fin 3, ∑ k : Fin 3,
        (q ^ a * outerProd
            (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
            (q ^ ((1 : ℝ) / 2 - a) • mollify ker h (w q).1 (x0 + Real.sqrt q • y)) r k
         + outerProd
            (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
            (Real.sqrt q • V q (x0 + Real.sqrt q • y)) r k
         + outerProd
            (Real.sqrt q • V q (x0 + Real.sqrt q • y))
            (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y)) r k
         + q ^ (1 - a) * D q (x0 + Real.sqrt q • y) r k) *
          partialDerivScalar k (fun z => η z r) y
  have hpt : ∀ y : Space3,
      q ^ ((3 : ℝ) / 2) *
        (-inner ℝ ((w q).1 (x0 + Real.sqrt q • y))
            (timeDerivVec η_test q (x0 + Real.sqrt q • y) +
              laplacianVec (fun z => η_test (q, z)) (x0 + Real.sqrt q • y))
          - ∑ r : Fin 3, ∑ k : Fin 3,
              (outerProd ((w q).1 (x0 + Real.sqrt q • y)) (mollify ker h (w q).1 (x0 + Real.sqrt q • y)) r k
                + outerProd ((w q).1 (x0 + Real.sqrt q • y)) (V q (x0 + Real.sqrt q • y)) r k
                + outerProd (V q (x0 + Real.sqrt q • y)) ((w q).1 (x0 + Real.sqrt q • y)) r k
                + D q (x0 + Real.sqrt q • y) r k) *
                partialDerivScalar k (fun z => η_test (q, z) r) (x0 + Real.sqrt q • y)
          - p q (x0 + Real.sqrt q • y) * divVec (fun z => η_test (q, z)) (x0 + Real.sqrt q • y)) =
      (-deriv χ q) * f_int y - (χ q * q⁻¹) * g_int y := by
    intro y
    have hy_inv : (Real.sqrt q)⁻¹ • (x0 + Real.sqrt q • y - x0) = y := by
      simp [add_sub_cancel_left, inv_smul_smul₀ hsq_pos.ne']
    rw [hdiv0, mul_zero, sub_zero, hdt, hlap]
    simp_rw [hpart, hy_inv]
    have hvec_add : (deriv χ q * q ^ (-(1 : ℝ) - a)) • η y +
        (χ q * q ^ (-(2 : ℝ) - a)) • (-(1 + a) • η y - (1 / 2 : ℝ) • fderiv ℝ η y y) +
        (χ q * q ^ (-(2 : ℝ) - a)) • laplacianVec η y =
        (deriv χ q * q ^ (-(1 : ℝ) - a)) • η y +
        (χ q * q ^ (-(2 : ℝ) - a)) • (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) := by
      rw [add_assoc, ← smul_add]
      congr 2
      ext j0; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hvec_add, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp [f_int, g_int]
    rw [real_inner_smul_left, real_inner_smul_left]
    have hsum_eq : q ^ ((3 : ℝ) / 2) * ∑ r : Fin 3, ∑ k : Fin 3,
          (outerProd ((w q).1 (x0 + Real.sqrt q • y)) (mollify ker h (w q).1 (x0 + Real.sqrt q • y)) r k
            + outerProd ((w q).1 (x0 + Real.sqrt q • y)) (V q (x0 + Real.sqrt q • y)) r k
            + outerProd (V q (x0 + Real.sqrt q • y)) ((w q).1 (x0 + Real.sqrt q • y)) r k
            + D q (x0 + Real.sqrt q • y) r k) *
            (χ q * q ^ (-(3 : ℝ) / 2 - a) * partialDerivScalar k (fun z => η z r) y) =
        (χ q * q⁻¹) * ∑ r : Fin 3, ∑ k : Fin 3,
          (q ^ a * outerProd (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
              (q ^ ((1 : ℝ) / 2 - a) • mollify ker h (w q).1 (x0 + Real.sqrt q • y)) r k
           + outerProd (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
              (Real.sqrt q • V q (x0 + Real.sqrt q • y)) r k
           + outerProd (Real.sqrt q • V q (x0 + Real.sqrt q • y))
              (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y)) r k
           + q ^ (1 - a) * D q (x0 + Real.sqrt q • y) r k) *
            partialDerivScalar k (fun z => η z r) y := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [outerProd, PiLp.smul_apply, smul_eq_mul]
      set wx := (w q).1 (x0 + Real.sqrt q • y)
      set mx := mollify ker h (w q).1 (x0 + Real.sqrt q • y)
      set vx := V q (x0 + Real.sqrt q • y)
      set dx := D q (x0 + Real.sqrt q • y) r k
      set dη := partialDerivScalar k (fun z => η z r) y
      calc q ^ ((3 : ℝ) / 2) * ((wx r * mx k + wx r * vx k + vx r * wx k + dx) * (χ q * q ^ (-(3 : ℝ) / 2 - a) * dη))
          = χ q * (q ^ ((3 : ℝ) / 2) * q ^ (-(3 : ℝ) / 2 - a)) * (wx r * mx k + wx r * vx k + vx r * wx k + dx) * dη := by ring
        _ = χ q * q ^ (-a) * (wx r * mx k + wx r * vx k + vx r * wx k + dx) * dη := by rw [he_nl]
        _ = χ q * ((q⁻¹ * (q ^ a * (q ^ ((1 : ℝ) / 2 - a) * q ^ ((1 : ℝ) / 2 - a)))) * (wx r * mx k)
              + (q⁻¹ * (q ^ ((1 : ℝ) / 2 - a) * Real.sqrt q)) * (wx r * vx k)
              + (q⁻¹ * (q ^ ((1 : ℝ) / 2 - a) * Real.sqrt q)) * (vx r * wx k)
              + (q⁻¹ * q ^ (1 - a)) * dx) * dη := by rw [he3, he4, he5]; ring
        _ = χ q * q⁻¹ * ((q ^ a * (q ^ ((1 : ℝ) / 2 - a) * wx r * (q ^ ((1 : ℝ) / 2 - a) * mx k))
              + q ^ ((1 : ℝ) / 2 - a) * wx r * (Real.sqrt q * vx k)
              + Real.sqrt q * vx r * (q ^ ((1 : ℝ) / 2 - a) * wx k)
              + q ^ (1 - a) * dx) * dη) := by ring
    set I1 := inner ℝ ((w q).1 (x0 + Real.sqrt q • y)) (η y)
    set I2 := inner ℝ ((w q).1 (x0 + Real.sqrt q • y)) (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)
    set S_old := ∑ r : Fin 3, ∑ k : Fin 3,
      (outerProd ((w q).1 (x0 + Real.sqrt q • y)) (mollify ker h (w q).1 (x0 + Real.sqrt q • y)) r k
        + outerProd ((w q).1 (x0 + Real.sqrt q • y)) (V q (x0 + Real.sqrt q • y)) r k
        + outerProd (V q (x0 + Real.sqrt q • y)) ((w q).1 (x0 + Real.sqrt q • y)) r k
        + D q (x0 + Real.sqrt q • y) r k) *
        (χ q * q ^ (-(3 : ℝ) / 2 - a) * partialDerivScalar k (fun z => η z r) y)
    set S_new := ∑ r : Fin 3, ∑ k : Fin 3,
      (q ^ a * outerProd (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
          (q ^ ((1 : ℝ) / 2 - a) • mollify ker h (w q).1 (x0 + Real.sqrt q • y)) r k
       + outerProd (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
          (Real.sqrt q • V q (x0 + Real.sqrt q • y)) r k
       + outerProd (Real.sqrt q • V q (x0 + Real.sqrt q • y))
          (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y)) r k
       + q ^ (1 - a) * D q (x0 + Real.sqrt q • y) r k) *
        partialDerivScalar k (fun z => η z r) y
    calc q ^ ((3 : ℝ) / 2) * (-(deriv χ q * q ^ (-(1 : ℝ) - a) * I1 + χ q * q ^ (-(2 : ℝ) - a) * I2) - S_old)
        = -(deriv χ q * (q ^ ((3 : ℝ) / 2) * q ^ (-(1 : ℝ) - a)) * I1)
          - χ q * (q ^ ((3 : ℝ) / 2) * q ^ (-(2 : ℝ) - a)) * I2 - q ^ ((3 : ℝ) / 2) * S_old := by ring
      _ = -(deriv χ q * q ^ ((1 : ℝ) / 2 - a) * I1)
          - χ q * (q⁻¹ * q ^ ((1 : ℝ) / 2 - a)) * I2 - (χ q * q⁻¹) * S_new := by rw [he_t, he_l, hsum_eq]
      _ = (-deriv χ q) * (q ^ ((1 : ℝ) / 2 - a) * I1) - (χ q * q⁻¹) * (q ^ ((1 : ℝ) / 2 - a) * I2 + S_new) := by ring
  have hw_rescaled_mem : MemLp (fun y : Space3 => (w q).1 (x0 + Real.sqrt q • y)) 2 volume :=
    memLp_comp_add_smul (w q).1 x0 hsq_pos
  have hf_int_int : Integrable f_int volume := by
    have hmem_η : MemLp η 2 volume := hη.1.1.continuous.memLp_of_hasCompactSupport hη.1.2
    refine (L2.integrable_inner ((hw_rescaled_mem.const_smul (q ^ ((1 : ℝ) / 2 - a))).toLp _)
      (hmem_η.toLp η)).congr ?_
    filter_upwards [(hw_rescaled_mem.const_smul (q ^ ((1 : ℝ) / 2 - a))).coeFn_toLp, hmem_η.coeFn_toLp]
      with y hy1 hy2; dsimp [f_int]; rw [hy1, hy2]; rfl
  have hg_int_int : Integrable g_int volume := by
    rcases isSmoothCompactVec_linAdj a hη.1 with ⟨hlin_sc, _⟩
    have hmem_lin : MemLp (fun y => laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) 2 volume :=
      hlin_sc.1.continuous.memLp_of_hasCompactSupport hlin_sc.2
    have h1 : Integrable (fun y => inner ℝ (q ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt q • y))
        (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)) volume := by
      refine (L2.integrable_inner ((hw_rescaled_mem.const_smul (q ^ ((1 : ℝ) / 2 - a))).toLp _)
        (hmem_lin.toLp _)).congr ?_
      filter_upwards [(hw_rescaled_mem.const_smul (q ^ ((1 : ℝ) / 2 - a))).coeFn_toLp, hmem_lin.coeFn_toLp]
        with y hy1 hy2; rw [hy1, hy2]; rfl
    refine h1.add (integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun k _ => ?_)
    have hpart_cd : ContDiff ℝ ∞ (fun z => partialDerivScalar k (fun y => η y r) z) :=
      (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hη.1.1).fderiv_right (m := ∞) (by simp))
    have hpart_supp : HasCompactSupport (fun z => partialDerivScalar k (fun y => η y r) z) :=
      HasCompactSupport.of_support_subset_isCompact hη.1.2.isCompact fun z hz => by
        by_contra hnot
        have heq : (fun y => η y r) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
          simp [image_eq_zero_of_notMem_tsupport hw]
        apply hz; dsimp only; unfold partialDerivScalar; rw [heq.fderiv_eq, fderiv_const_apply]; simp
    have hV_c : Continuous (fun y : Space3 => V q (x0 + Real.sqrt q • y)) :=
      continuous_multiApproxProfile_slice c θ cfg b hq_pos hq.2.le x0 (Real.sqrt q)
    have hD_c : Continuous (fun y : Space3 => D q (x0 + Real.sqrt q • y) r k) :=
      continuous_multiDefectTensor_slice c θ cfg b hq_pos hq.2.le x0 (Real.sqrt q) r k
    have hm_cont : Continuous (fun y : Space3 => mollify ker h (w q).1 (x0 + Real.sqrt q • y) k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        ((continuous_mollify ker hh (w q).1).comp (continuous_const.add (continuous_const_smul _)))
    have hw_r_mem : MemLp (fun y : Space3 => (w q).1 (x0 + Real.sqrt q • y) r) 2 volume :=
      memLp_coord hw_rescaled_mem r
    have hw_k_mem : MemLp (fun y : Space3 => (w q).1 (x0 + Real.sqrt q • y) k) 2 volume :=
      memLp_coord hw_rescaled_mem k
    have hmul_c_mem : ∀ {g : Space3 → ℝ}, Continuous g →
        MemLp (fun y => g y * partialDerivScalar k (fun z => η z r) y) 2 volume := fun hg =>
      (hg.mul hpart_cd.continuous).memLp_of_hasCompactSupport (hpart_supp.mul_left)
    have h_m := (integrable_mul_of_memLp_two hw_r_mem (hmul_c_mem hm_cont)).const_mul
      (q ^ a * (q ^ ((1 : ℝ) / 2 - a) * q ^ ((1 : ℝ) / 2 - a)))
    have h_v1 := (integrable_mul_of_memLp_two hw_r_mem (hmul_c_mem ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hV_c))).const_mul
      (q ^ ((1 : ℝ) / 2 - a) * Real.sqrt q)
    have h_v2 := (integrable_mul_of_memLp_two hw_k_mem (hmul_c_mem ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hV_c))).const_mul
      (Real.sqrt q * q ^ ((1 : ℝ) / 2 - a))
    have h_d : Integrable (fun y => q ^ (1 - a) * D q (x0 + Real.sqrt q • y) r k *
        partialDerivScalar k (fun z => η z r) y) volume :=
      ((continuous_const.mul hD_c).mul hpart_cd.continuous).integrable_of_hasCompactSupport (hpart_supp.mul_left)
    refine (((h_m.add h_v1).add h_v2).add h_d).congr (Filter.Eventually.of_forall fun y => ?_)
    show (q ^ a * (q ^ ((1 : ℝ) / 2 - a) * q ^ ((1 : ℝ) / 2 - a))) *
            ((w q).1 (x0 + Real.sqrt q • y) r * (mollify ker h (w q).1 (x0 + Real.sqrt q • y) k *
              partialDerivScalar k (fun z => η z r) y))
          + (q ^ ((1 : ℝ) / 2 - a) * Real.sqrt q) *
            ((w q).1 (x0 + Real.sqrt q • y) r * (V q (x0 + Real.sqrt q • y) k *
              partialDerivScalar k (fun z => η z r) y))
          + (Real.sqrt q * q ^ ((1 : ℝ) / 2 - a)) *
            ((w q).1 (x0 + Real.sqrt q • y) k * (V q (x0 + Real.sqrt q • y) r *
              partialDerivScalar k (fun z => η z r) y))
          + q ^ (1 - a) * D q (x0 + Real.sqrt q • y) r k * partialDerivScalar k (fun z => η z r) y = _
    simp only [outerProd, PiLp.smul_apply, smul_eq_mul]; ring
  have hcongr_y : ∫ y : Space3,
      q ^ ((3 : ℝ) / 2) *
        (-inner ℝ ((w q).1 (x0 + Real.sqrt q • y))
            (timeDerivVec η_test q (x0 + Real.sqrt q • y) +
              laplacianVec (fun z => η_test (q, z)) (x0 + Real.sqrt q • y))
          - ∑ r : Fin 3, ∑ k : Fin 3,
              (outerProd ((w q).1 (x0 + Real.sqrt q • y)) (mollify ker h (w q).1 (x0 + Real.sqrt q • y)) r k
                + outerProd ((w q).1 (x0 + Real.sqrt q • y)) (V q (x0 + Real.sqrt q • y)) r k
                + outerProd (V q (x0 + Real.sqrt q • y)) ((w q).1 (x0 + Real.sqrt q • y)) r k
                + D q (x0 + Real.sqrt q • y) r k) *
                partialDerivScalar k (fun z => η_test (q, z) r) (x0 + Real.sqrt q • y)
          - p q (x0 + Real.sqrt q • y) * divVec (fun z => η_test (q, z)) (x0 + Real.sqrt q • y)) =
      ∫ y : Space3, ((-deriv χ q) * f_int y - (χ q * q⁻¹) * g_int y) := by
    congr 1; funext y; exact hpt y
  rw [hcongr_y, integral_sub (hf_int_int.const_mul _) (hg_int_int.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold projScalar projScalarDeriv
  dsimp [f_int, g_int]; ring

/-- Exact `HasDerivWithinAt` on `[ε, 1]` for `projScalar a w x0 η` along any regularized solution
with `V = multiApproxProfile c θ cfg b`, `D = multiDefectTensor c θ cfg b`, `0 < ε < 1`, `0 < h`. -/
lemma projScalar_hasDerivWithinAt
    (c : CIJPProfileData) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (a ε h : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hh : 0 < h)
    {w0 : EnergySpace} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b)
      (multiDefectTensor c θ cfg b) w0 ε h w gradW p)
    (x0 : Space3) {η : Space3 → Space3} (hη : IsSmoothCompactSolenoidal η) :
    ∀ q ∈ Set.Icc ε 1,
      HasDerivWithinAt (projScalar a w x0 η)
        (projScalarDeriv a ker (multiApproxProfile c θ cfg b)
          (multiDefectTensor c θ cfg b) h w x0 η q) (Set.Icc ε 1) q :=
  hasDerivWithinAt_of_weak_deriv_continuous hε1
    (continuousOn_projScalar a ε hε hreg.continuous_H x0 hη.1)
    (continuousOn_projScalarDeriv c θ ker cfg b a ε h hε hh hreg.continuous_H x0 hη.1)
    fun _ hχ1 hχ2 hχ3 => weak_deriv_projScalar c θ ker cfg b a ε h hε hh hreg x0 hη hχ1 hχ2 hχ3

/-- Exact `HasDerivWithinAt` on `[ε, 1]` for the `sp.F`-valued coordinate `rescaledProjCoord`. -/
lemma rescaledProjCoord_hasDerivWithinAt
    {c : CIJPProfileData} {a : ℝ} (sp : SpectralSplitAt c a)
    (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (b : Fin m → Set.Icc (-1 : ℝ) 1)
    (ε h : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hh : 0 < h)
    {w0 : EnergySpace} {w : ℝ → EnergySpace}
    {gradW : ℝ → Space3 → Fin 3 → Space3} {p : ℝ → Space3 → ℝ}
    (hreg : IsRegularizedSolution ker (multiApproxProfile c θ cfg b)
      (multiDefectTensor c θ cfg b) w0 ε h w gradW p)
    (x0 : Space3) :
    ∀ q ∈ Set.Icc ε 1,
      HasDerivWithinAt (fun s => rescaledProjCoord sp w x0 s)
        (rescaledProjCoordDeriv sp ker (multiApproxProfile c θ cfg b)
          (multiDefectTensor c θ cfg b) h w x0 q) (Set.Icc ε 1) q := by
  intro q hq
  unfold rescaledProjCoord rescaledProjCoordDeriv SpectralSplitAt.P CompactTestProjection.apply
  exact HasDerivWithinAt.fun_sum fun l _ =>
    (projScalar_hasDerivWithinAt c θ ker cfg b a ε h hε hε1 hh hreg x0 (sp.proj.tests_solenoidal l) q hq).smul_const
      (sp.proj.basis l)

/-! ### Rescaled Ball Energy Extraction from `supCenteredEnergy` and Limit at `s = 1` -/

/-- Extract uniform rescaled ball `L²` and gradient `L²` bounds from `supCenteredEnergy ≤ M²`. -/
lemma rescaled_ball_energy_le_of_supCenteredEnergy
    {a ε t M : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεt : ε ≤ t) (ht1 : t ≤ 1) (_hM : 0 < M)
    {w : ℝ → EnergySpace} (hw : ContinuousOn w (Set.Icc ε 1))
    {gradW : ℝ → Space3 → Fin 3 → Space3}
    (hgrad : ∀ i : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW tx.1 tx.2 i) 2
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)))
    (x0 : Space3) (hE : supCenteredEnergy w gradW x0 a ε t ≤ M ^ 2) :
    (∀ q ∈ Set.Icc ε t, ∀ R : ℝ, 1 ≤ R →
      ∫ y in Metric.ball (0 : Space3) R,
        ‖t ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt t • y)‖ ^ 2 ≤
          (M * R ^ ((1 : ℝ) / 2 + 2 * a)) ^ 2) ∧
    (∀ R : ℝ, 1 ≤ R →
      ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 (R * Real.sqrt t), gradNormSq gradW q y ≤
        M ^ 2 * (R * Real.sqrt t) ^ (2 * ((1 : ℝ) / 2 + 2 * a))) := by
  have ht_pos : 0 < t := lt_of_lt_of_le hε hεt
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hd_pos : 0 < (1 : ℝ) / 2 + 2 * a := by positivity
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let Mw' : ℝ := max Mw 0
  have hgrad_tot_int : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
      ((volume.restrict (Set.Ioo ε 1)).prod (volume : Measure Space3)) :=
    integrable_finsetSum _ fun i _ => (hgrad i).norm.integrable_sq
  let Gtot : ℝ := ∫ q in Set.Ioo ε 1, ∫ x : Space3, gradNormSq gradW q x
  have hGtot_nn : 0 ≤ Gtot :=
    setIntegral_nonneg measurableSet_Ioo fun q _ => integral_nonneg fun x =>
      Finset.sum_nonneg fun i _ => sq_nonneg _
  have hinner_bdd : ∀ r : ℝ, BddAbove { val : ℝ | ∃ q ∈ Set.Icc ε t,
      val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } := by
    intro r
    refine ⟨Mw' ^ 2, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hball_le : ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 ≤ ∫ y : Space3, ‖(w q).1 y‖ ^ 2 :=
      setIntegral_le_integral ((Lp.memLp (w q).1).norm.integrable_sq)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    rw [LaneA.integral_norm_sq_eq_norm_sq] at hball_le
    have hq_mem : q ∈ Set.Icc ε 1 := ⟨hq.1, hq.2.trans ht1⟩
    have hq_bd : ‖(w q).1‖ ≤ Mw' := (hMw q hq_mem).trans (le_max_left Mw 0)
    exact hball_le.trans (pow_le_pow_left₀ (norm_nonneg _) hq_bd 2)
  have hgrad_le_tot : ∀ r : ℝ,
      ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq gradW q y ≤ Gtot := by
    intro r
    have hprod_ball : Integrable (fun tx : ℝ × Space3 => gradNormSq gradW tx.1 tx.2)
        ((volume.restrict (Set.Ioo ε t)).prod (volume.restrict (Metric.ball x0 r))) :=
      hgrad_tot_int.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl) Measure.restrict_le_self)
    have hae_int : ∀ᵐ q ∂(volume.restrict (Set.Ioo ε 1)),
        Integrable (fun x : Space3 => gradNormSq gradW q x) volume := hgrad_tot_int.prod_right_ae
    have h1 : ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq gradW q y ≤
        ∫ q in Set.Ioo ε t, ∫ x : Space3, gradNormSq gradW q x := by
      refine integral_mono_ae hprod_ball.integral_prod_left
        (hgrad_tot_int.integral_prod_left.mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht1) le_rfl)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht1) hae_int]
        with q hq_int
      exact setIntegral_le_integral hq_int (Filter.Eventually.of_forall fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact h1.trans (setIntegral_mono_set hgrad_tot_int.integral_prod_left
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_right ht1)))
  have houter_bdd : BddAbove { val : ℝ | ∃ r : ℝ, Real.sqrt t ≤ r ∧
      val = centeredEnergy w gradW x0 a ε r t } := by
    refine ⟨(Real.sqrt t) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) * (Mw' ^ 2 + Gtot), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    unfold centeredEnergy
    have hr_pos : 0 < r := lt_of_lt_of_le hsq_pos hr
    have hrpow_le : r ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) ≤
        (Real.sqrt t) ^ (-(2 * ((1 : ℝ) / 2 + 2 * a))) :=
      Real.rpow_le_rpow_of_nonpos hsq_pos hr (by linarith)
    have hsup_le : sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } ≤ Mw' ^ 2 := by
      refine csSup_le ⟨∫ y in Metric.ball x0 r, ‖(w t).1 y‖ ^ 2, t, ⟨hεt, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      have hball_le : ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 ≤ ∫ y : Space3, ‖(w q).1 y‖ ^ 2 :=
        setIntegral_le_integral ((Lp.memLp (w q).1).norm.integrable_sq)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      rw [LaneA.integral_norm_sq_eq_norm_sq] at hball_le
      have hq_bd : ‖(w q).1‖ ≤ Mw' := (hMw q ⟨hq.1, hq.2.trans ht1⟩).trans (le_max_left Mw 0)
      exact hball_le.trans (pow_le_pow_left₀ (norm_nonneg _) hq_bd 2)
    have hsum_nn : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } +
        ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq gradW q y := by
      have h1 : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } :=
        (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _).trans
          (le_csSup (hinner_bdd r) ⟨t, ⟨hεt, le_rfl⟩, rfl⟩)
      have h2 : 0 ≤ ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq gradW q y :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ => setIntegral_nonneg measurableSet_ball fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    exact mul_le_mul hrpow_le (add_le_add hsup_le (hgrad_le_tot r)) hsum_nn (Real.rpow_nonneg hsq_pos.le _)
  have hE_at : ∀ r : ℝ, Real.sqrt t ≤ r →
      (sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball x0 r, ‖(w q).1 y‖ ^ 2 } +
        ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 r, gradNormSq gradW q y) ≤
        M ^ 2 * r ^ (2 * ((1 : ℝ) / 2 + 2 * a)) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hsq_pos hr
    have hce : centeredEnergy w gradW x0 a ε r t ≤ M ^ 2 :=
      (le_csSup houter_bdd ⟨r, hr, rfl⟩).trans hE
    unfold centeredEnergy at hce
    have hmul := mul_le_mul_of_nonneg_left hce (Real.rpow_nonneg hr_pos.le (2 * ((1 : ℝ) / 2 + 2 * a)))
    rw [← mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, one_mul, mul_comm] at hmul
    exact hmul
  constructor
  · intro q hq R hR
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR
    have hr_ge : Real.sqrt t ≤ R * Real.sqrt t := by nlinarith
    have hgrad_nn : 0 ≤ ∫ q in Set.Ioo ε t, ∫ y in Metric.ball x0 (R * Real.sqrt t), gradNormSq gradW q y :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => setIntegral_nonneg measurableSet_ball fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hball_le : ∫ x in Metric.ball x0 (R * Real.sqrt t), ‖(w q).1 x‖ ^ 2 ≤
        M ^ 2 * (R * Real.sqrt t) ^ (2 * ((1 : ℝ) / 2 + 2 * a)) := by
      have h1 := le_csSup (hinner_bdd (R * Real.sqrt t)) ⟨q, hq, rfl⟩
      linarith [hE_at (R * Real.sqrt t) hr_ge]
    have hchg := setIntegral_ball_comp_add_smul x0 hsq_pos hR_pos
      (fun x : Space3 => ‖(w q).1 x‖ ^ 2)
    have hnorm_eq : (fun y : Space3 => ‖t ^ ((1 : ℝ) / 2 - a) • (w q).1 (x0 + Real.sqrt t • y)‖ ^ 2) =
        fun y => (t ^ ((1 : ℝ) / 2 - a)) ^ 2 * ‖(w q).1 (x0 + Real.sqrt t • y)‖ ^ 2 := by
      funext y; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), mul_pow]
    rw [hnorm_eq, integral_const_mul, hchg, smul_eq_mul, mul_comm (Real.sqrt t) R]
    have hcoeff : (t ^ ((1 : ℝ) / 2 - a)) ^ 2 * (Real.sqrt t) ^ (-(3 : ℝ)) =
        t ^ (-(1 : ℝ) / 2 - 2 * a) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1; ring
    have hrpow_split : (R * Real.sqrt t) ^ (2 * ((1 : ℝ) / 2 + 2 * a)) =
        R ^ (2 * ((1 : ℝ) / 2 + 2 * a)) * t ^ ((1 : ℝ) / 2 + 2 * a) := by
      rw [Real.mul_rpow hR_pos.le hsq_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]
      congr 2; ring
    calc (t ^ ((1 : ℝ) / 2 - a)) ^ 2 * ((Real.sqrt t) ^ (-(3 : ℝ)) *
            ∫ x in Metric.ball x0 (R * Real.sqrt t), ‖(w q).1 x‖ ^ 2)
        = t ^ (-(1 : ℝ) / 2 - 2 * a) * ∫ x in Metric.ball x0 (R * Real.sqrt t), ‖(w q).1 x‖ ^ 2 := by
            rw [← mul_assoc, hcoeff]
      _ ≤ t ^ (-(1 : ℝ) / 2 - 2 * a) * (M ^ 2 * (R * Real.sqrt t) ^ (2 * ((1 : ℝ) / 2 + 2 * a))) :=
            mul_le_mul_of_nonneg_left hball_le (Real.rpow_nonneg ht_pos.le _)
      _ = M ^ 2 * R ^ (2 * ((1 : ℝ) / 2 + 2 * a)) *
            (t ^ (-(1 : ℝ) / 2 - 2 * a) * t ^ ((1 : ℝ) / 2 + 2 * a)) := by rw [hrpow_split]; ring
      _ = (M * R ^ ((1 : ℝ) / 2 + 2 * a)) ^ 2 := by
            rw [← Real.rpow_add ht_pos, show (-(1 : ℝ) / 2 - 2 * a) + ((1 : ℝ) / 2 + 2 * a) = 0 by ring,
              Real.rpow_zero, mul_one, mul_pow, ← Real.rpow_natCast (R ^ ((1 : ℝ) / 2 + 2 * a)) 2,
              ← Real.rpow_mul hR_pos.le]
            congr 2; ring
  · intro R hR
    have hr_ge : Real.sqrt t ≤ R * Real.sqrt t := by nlinarith
    have hsup_nn : 0 ≤ sSup { val : ℝ | ∃ q ∈ Set.Icc ε t, val = ∫ y in Metric.ball x0 (R * Real.sqrt t), ‖(w q).1 y‖ ^ 2 } :=
      (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _).trans
        (le_csSup (hinner_bdd (R * Real.sqrt t)) ⟨t, ⟨hεt, le_rfl⟩, rfl⟩)
    linarith [hE_at (R * Real.sqrt t) hr_ge]

/-- Cauchy--Schwarz on `Metric.ball 0 R`: `∫_{B_R} |f| |g| ≤ √(∫_{B_R} f²) √(∫_{B_R} g²)`. -/
lemma setIntegral_ball_mul_le_sqrt {R : ℝ} {f g : Space3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : Space3) R)))
    (hg : MemLp g 2 (volume.restrict (Metric.ball (0 : Space3) R))) :
    ∫ y in Metric.ball (0 : Space3) R, |f y| * |g y| ≤
      Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (f y) ^ 2) *
      Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (g y) ^ 2) := by
  let μ := volume.restrict (Metric.ball (0 : Space3) R)
  let f1 : MeasureTheory.Lp ℝ 2 μ := hf.norm.toLp (fun y => ‖f y‖)
  let f2 : MeasureTheory.Lp ℝ 2 μ := hg.norm.toLp (fun y => ‖g y‖)
  have hinner : inner ℝ f1 f2 = ∫ y in Metric.ball (0 : Space3) R, |f y| * |g y| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  have hn1 : ‖f1‖ = Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (f y) ^ 2) := by
    have hsq : ‖f1‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, (f y) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.norm.coeFn_toLp] with y hy1
      rw [hy1, real_inner_self_eq_norm_sq, norm_norm, Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hn2 : ‖f2‖ = Real.sqrt (∫ y in Metric.ball (0 : Space3) R, (g y) ^ 2) := by
    have hsq : ‖f2‖ ^ 2 = ∫ y in Metric.ball (0 : Space3) R, (g y) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.norm.coeFn_toLp] with y hy2
      rw [hy2, real_inner_self_eq_norm_sq, norm_norm, Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hle := abs_real_inner_le_norm f1 f2
  rw [hinner, hn1, hn2] at hle
  exact (le_abs_self _).trans hle

set_option maxHeartbeats 800000 in
/-- Passing to the limit `t j → 0` in `rescaledProjCoord` and `t j • rescaledProjCoordDeriv`
once `Y_j(t j) = (t j)^{1/2 - a} w_j(t j, x_i + √(t j) ·)` converges weakly against all
`IsSmoothCompactVec` tests to `(sp.embed v).1`. -/
lemma tendsto_rescaledProjCoord_and_logDeriv
    {c : CIJPProfileData} {a : ℝ} (ha1 : c.lam < a) (ha2 : a < (1 : ℝ) / 4)
    (sp : SpectralSplitAt c a) (θ : SmoothRadialCutoff) (ker : MollifierKernel)
    {m : ℕ} (cfg : SeparatedCenters m) (i : Fin m)
    (M : ℝ) (hM : 0 < M)
    (b : ℕ → Fin m → Set.Icc (-1 : ℝ) 1) (ε h t : ℕ → ℝ)
    (w : ℕ → ℝ → EnergySpace) (gradW : ℕ → ℝ → Space3 → Fin 3 → Space3)
    (ht_pos : ∀ j, 0 < ε j ∧ ε j ≤ t j ∧ t j ≤ 1 ∧ 0 < h j ∧ h j ≤ Real.sqrt (ε j))
    (ht_zero : Filter.Tendsto t Filter.atTop (nhds 0))
    (hw_cont : ∀ j, ContinuousOn (w j) (Set.Icc (ε j) 1))
    (hgrad_mem : ∀ j, ∀ k : Fin 3, MemLp (fun tx : ℝ × Space3 => gradW j tx.1 tx.2 k) 2
      ((volume.restrict (Set.Ioo (ε j) 1)).prod (volume : Measure Space3)))
    (hE_bd : ∀ j, supCenteredEnergy (w j) (gradW j) (cfg.centers i) a (ε j) (t j) ≤ M ^ 2)
    (v : sp.F)
    (hweak : ∀ η : Space3 → Space3, IsSmoothCompactVec η →
      Filter.Tendsto (fun j =>
        ∫ y : Space3, inner ℝ ((t j) ^ ((1 : ℝ) / 2 - a) • (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) (η y))
        Filter.atTop (nhds (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (η y)))) :
    Filter.Tendsto (fun j => rescaledProjCoord sp (w j) (cfg.centers i) (t j))
      Filter.atTop (nhds v) ∧
    Filter.Tendsto (fun j => t j • rescaledProjCoordDeriv sp ker
      (multiApproxProfile c θ cfg (b j)) (multiDefectTensor c θ cfg (b j))
      (h j) (w j) (cfg.centers i) (t j))
      Filter.atTop (nhds (sp.A v)) := by
  have ha_pos : 0 < a := lt_trans (by linarith [c.lam_bounds.1]) ha1
  let d : ℝ := (1 : ℝ) / 2 + 2 * a
  let Y : ℕ → Space3 → Space3 := fun j y =>
    (t j) ^ ((1 : ℝ) / 2 - a) • (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)
  have hY_ball : ∀ j, ∀ R : ℝ, 1 ≤ R →
      ∫ y in Metric.ball (0 : Space3) R, ‖Y j y‖ ^ 2 ≤ (M * R ^ d) ^ 2 := fun j R hR => by
    have hres := rescaled_ball_energy_le_of_supCenteredEnergy ha_pos (ht_pos j).1 (ht_pos j).2.1
      (ht_pos j).2.2.1 hM (hw_cont j) (hgrad_mem j) (cfg.centers i) (hE_bd j)
    exact hres.1 (t j) ⟨(ht_pos j).2.1, le_rfl⟩ R hR
  have hY_mem : ∀ j, MemLp (Y j) 2 volume := fun j =>
    show MemLp (fun y : Space3 => (t j) ^ ((1 : ℝ) / 2 - a) • (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) 2 volume from
      (memLp_comp_add_smul (w j (t j)).1 (cfg.centers i)
        (Real.sqrt_pos.mpr (lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1))).const_smul ((t j) ^ ((1 : ℝ) / 2 - a))
  -- Part 1: `rescaledProjCoord → v`
  have hcoord : Filter.Tendsto (fun j => rescaledProjCoord sp (w j) (cfg.centers i) (t j))
      Filter.atTop (nhds v) := by
    have hv_eq : v = ∑ l : Fin sp.proj.dim,
        (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (sp.proj.tests l y)) • sp.proj.basis l :=
      (compactTestProj_apply_embed sp.proj v).symm
    rw [hv_eq]
    unfold rescaledProjCoord SpectralSplitAt.P CompactTestProjection.apply
    exact tendsto_finsetSum _ fun l _ =>
      (hweak (sp.proj.tests l) (sp.proj.tests_solenoidal l).1).smul_const (sp.proj.basis l)
  -- Part 2: `t j • rescaledProjCoordDeriv → sp.A v`
  rcases multiDefectTensor_uniform_L2_bound c θ cfg with ⟨C_D, hCD_pos, hCD_bd⟩
  have hscalar_deriv : ∀ l : Fin sp.proj.dim,
      Filter.Tendsto (fun j => t j * projScalarDeriv a ker (multiApproxProfile c θ cfg (b j))
          (multiDefectTensor c θ cfg (b j)) (h j) (w j) (cfg.centers i) (sp.proj.tests l) (t j))
        Filter.atTop (nhds (∫ y : Space3, inner ℝ ((sp.embed (sp.A v)).1 y) (sp.proj.tests l y))) := by
    intro l
    let η := sp.proj.tests l
    have hη_sol : IsSmoothCompactSolenoidal η := sp.proj.tests_solenoidal l
    obtain ⟨R0, hR0⟩ := hη_sol.1.2.isCompact.isBounded.subset_closedBall (0 : Space3)
    let Rη : ℝ := max R0 1 + 1
    have hRη_ge1 : 1 ≤ Rη := by dsimp [Rη]; linarith [le_max_right R0 1]
    have hRη_pos : 0 < Rη := lt_of_lt_of_le one_pos hRη_ge1
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) Rη)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hη_ball : tsupport η ⊆ Metric.ball (0 : Space3) Rη :=
      hR0.trans ((Metric.closedBall_subset_closedBall (le_max_left R0 1)).trans
        (Metric.closedBall_subset_ball (by dsimp [Rη]; linarith)))
    have hpart_cd : ∀ r k : Fin 3, ContDiff ℝ ∞ (fun z => partialDerivScalar k (fun y => η y r) z) :=
      fun r k => (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).contDiff.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hη_sol.1.1).fderiv_right (m := ∞) (by simp))
    have hpart_supp : ∀ r k : Fin 3, tsupport (fun z => partialDerivScalar k (fun y => η y r) z) ⊆ tsupport η := by
      intro r k
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport η)
      by_contra hnot
      have heq : (fun y => η y r) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      apply hz; dsimp only; unfold partialDerivScalar; rw [heq.fderiv_eq, fderiv_const_apply]; simp
    have hpart_zero : ∀ r k : Fin 3, ∀ y ∉ Metric.ball (0 : Space3) Rη,
        partialDerivScalar k (fun z => η z r) y = 0 := fun r k y hy =>
      image_eq_zero_of_notMem_tsupport fun hmem => hy (hη_ball (hpart_supp r k hmem))
    have hpart_hasC : ∀ r k : Fin 3, HasCompactSupport (fun z => partialDerivScalar k (fun y => η y r) z) :=
      fun r k => HasCompactSupport.of_support_subset_isCompact hη_sol.1.2.isCompact
        ((subset_tsupport _).trans (hpart_supp r k))
    -- 1. Linear term limit
    have hlin_lim : Filter.Tendsto (fun j =>
        ∫ y : Space3, inner ℝ (Y j y) (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y))
        Filter.atTop (nhds (∫ y : Space3, inner ℝ ((sp.embed v).1 y)
          (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y))) :=
      hweak _ (isSmoothCompactVec_linAdj a hη_sol.1).1
    -- 2. Nonlinear mollified term → 0
    have hnl_lim : ∀ r k : Fin 3, Filter.Tendsto (fun j =>
        (t j) ^ a * ∫ y : Space3, outerProd (Y j y)
          ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k *
          partialDerivScalar k (fun z => η z r) y) Filter.atTop (nhds 0) := by
      intro r k
      obtain ⟨Mη, hMη⟩ := (isCompact_closedBall (0 : Space3) Rη).exists_bound_of_continuousOn
        (hpart_cd r k).continuous.continuousOn
      let Mη' : ℝ := max Mη 0
      have hMη_nn : 0 ≤ Mη' := le_max_right Mη 0
      have hbd_j : ∀ j, ‖(t j) ^ a * ∫ y : Space3, outerProd (Y j y)
          ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k *
          partialDerivScalar k (fun z => η z r) y‖ ≤
          (t j) ^ a * (Mη' * (M * Rη ^ d) * (M * (Rη + 1) ^ d)) := by
        intro j
        have ht_j : 0 < t j := lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1
        have hsq_j : 0 < Real.sqrt (t j) := Real.sqrt_pos.mpr ht_j
        have hhj : 0 < h j := (ht_pos j).2.2.2.1
        have hδ_pos : 0 < h j / Real.sqrt (t j) := div_pos hhj hsq_j
        have hδ_le1 : h j / Real.sqrt (t j) ≤ 1 := by
          rw [div_le_one hsq_j]
          exact (ht_pos j).2.2.2.2.trans (Real.sqrt_le_sqrt (ht_pos j).2.1)
        have hmoll_eq : ∀ y : Space3,
            (t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y) =
            mollify ker (h j / Real.sqrt (t j)) (Y j) y := fun y => by
          rw [mollify_rescale ker hhj hsq_j (w j (t j)).1 (cfg.centers i) y, ← mollify_const_smul]
        simp_rw [hmoll_eq]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_j a)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht_j.le a)
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hpart_zero r k y hy, mul_zero]]
        have hmoll_mem : MemLp (mollify ker (h j / Real.sqrt (t j)) (Y j)) 2 volume :=
          (integral_mollify_sq_le ker hδ_pos (hY_mem j)).1
        have hint_ball : IntegrableOn (fun y : Space3 =>
            outerProd (Y j y) (mollify ker (h j / Real.sqrt (t j)) (Y j) y) r k *
              partialDerivScalar k (fun z => η z r) y) (Metric.ball (0 : Space3) Rη) := by
          have h1 : Integrable (fun y : Space3 => |Y j y r| * |mollify ker (h j / Real.sqrt (t j)) (Y j) y k|) volume :=
            integrable_mul_of_memLp_two (memLp_coord (hY_mem j) r).norm
              (memLp_coord hmoll_mem k).norm
          refine (h1.const_mul Mη').integrableOn.mono'
            ((((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp_aestronglyMeasurable (hY_mem j).aestronglyMeasurable).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable hmoll_mem.aestronglyMeasurable)).mul
              (hpart_cd r k).continuous.aestronglyMeasurable).restrict ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [Real.norm_eq_abs, abs_mul, outerProd, abs_mul, mul_comm (|Y j y r| * _)]
          have hle : |partialDerivScalar k (fun z => η z r) y| ≤ Mη' :=
            (show |partialDerivScalar k (fun z => η z r) y| ≤ Mη from
              by simpa [Real.norm_eq_abs] using hMη y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right hle (by positivity)
        have hstep1 : |∫ y in Metric.ball (0 : Space3) Rη,
            outerProd (Y j y) (mollify ker (h j / Real.sqrt (t j)) (Y j) y) r k *
              partialDerivScalar k (fun z => η z r) y| ≤
            Mη' * ∫ y in Metric.ball (0 : Space3) Rη,
              ‖Y j y‖ * ‖mollify ker (h j / Real.sqrt (t j)) (Y j) y‖ := by
          rw [← integral_const_mul]
          refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hint_ball.abs
            ((integrable_mul_of_memLp_two (hY_mem j).norm hmoll_mem.norm).const_mul Mη').integrableOn
            measurableSet_ball fun y hy => ?_)
          rw [abs_mul, outerProd, abs_mul]
          have hle_p : |partialDerivScalar k (fun z => η z r) y| ≤ Mη' :=
            (show |partialDerivScalar k (fun z => η z r) y| ≤ Mη from
              by simpa [Real.norm_eq_abs] using hMη y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _)
          have h1 : |Y j y r| ≤ ‖Y j y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y j y) r
          have h2 : |mollify ker (h j / Real.sqrt (t j)) (Y j) y k| ≤ ‖mollify ker (h j / Real.sqrt (t j)) (Y j) y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mollify ker (h j / Real.sqrt (t j)) (Y j) y) k
          have h12 : |Y j y r| * |mollify ker (h j / Real.sqrt (t j)) (Y j) y k| ≤
              ‖Y j y‖ * ‖mollify ker (h j / Real.sqrt (t j)) (Y j) y‖ :=
            mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          calc |Y j y r| * |mollify ker (h j / Real.sqrt (t j)) (Y j) y k| * |partialDerivScalar k (fun z => η z r) y|
              ≤ ‖Y j y‖ * ‖mollify ker (h j / Real.sqrt (t j)) (Y j) y‖ * Mη' :=
                mul_le_mul h12 hle_p (abs_nonneg _) (by positivity)
            _ = Mη' * (‖Y j y‖ * ‖mollify ker (h j / Real.sqrt (t j)) (Y j) y‖) := by ring
        have hcs := setIntegral_ball_mul_le_sqrt (R := Rη)
          ((hY_mem j).norm.restrict (s := Metric.ball (0 : Space3) Rη))
          (hmoll_mem.norm.restrict (s := Metric.ball (0 : Space3) Rη))
        simp_rw [abs_of_nonneg (norm_nonneg _)] at hcs
        have hnorm_Y : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖Y j y‖ ^ 2) ≤ M * Rη ^ d := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ M * Rη ^ d)]
          exact Real.sqrt_le_sqrt (hY_ball j Rη hRη_ge1)
        have hnorm_moll : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖mollify ker (h j / Real.sqrt (t j)) (Y j) y‖ ^ 2) ≤
            M * (Rη + 1) ^ d := by
          have h1 := integral_ball_mollify_sq_le ker hδ_pos hRη_pos 0 (hY_mem j)
          have h2 : ∫ y in Metric.ball (0 : Space3) (Rη + h j / Real.sqrt (t j)), ‖Y j y‖ ^ 2 ≤
              ∫ y in Metric.ball (0 : Space3) (Rη + 1), ‖Y j y‖ ^ 2 :=
            setIntegral_mono_set ((hY_mem j).norm.integrable_sq).integrableOn
              (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
          have h3 := hY_ball j (Rη + 1) (by linarith)
          rw [← Real.sqrt_sq (by positivity : 0 ≤ M * (Rη + 1) ^ d)]
          exact Real.sqrt_le_sqrt ((h1.trans h2).trans h3)
        calc |∫ y in Metric.ball (0 : Space3) Rη,
              outerProd (Y j y) (mollify ker (h j / Real.sqrt (t j)) (Y j) y) r k *
                partialDerivScalar k (fun z => η z r) y|
            ≤ Mη' * ∫ y in Metric.ball (0 : Space3) Rη,
                ‖Y j y‖ * ‖mollify ker (h j / Real.sqrt (t j)) (Y j) y‖ := hstep1
          _ ≤ Mη' * ((M * Rη ^ d) * (M * (Rη + 1) ^ d)) :=
                mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hnorm_Y hnorm_moll (Real.sqrt_nonneg _) (by positivity))) hMη_nn
          _ = Mη' * (M * Rη ^ d) * (M * (Rη + 1) ^ d) := by ring
      have ht_a : Filter.Tendsto (fun j => (t j) ^ a * (Mη' * (M * Rη ^ d) * (M * (Rη + 1) ^ d)))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun j => (t j) ^ a) Filter.atTop (nhds ((0 : ℝ) ^ a)) :=
          (Real.continuous_rpow_const ha_pos.le).continuousAt.tendsto.comp ht_zero
        rw [Real.zero_rpow ha_pos.ne'] at h1
        simpa using h1.mul_const (Mη' * (M * Rη ^ d) * (M * (Rη + 1) ^ d))
      exact squeeze_zero_norm hbd_j ht_a
    -- 3. Drift terms limit (both `Y ⊗ V` and `V ⊗ Y`)
    have hdrift1_lim : ∀ r k : Fin 3, Filter.Tendsto (fun j =>
        ∫ y : Space3, outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) r k * partialDerivScalar k (fun z => η z r) y)
        Filter.atTop (nhds (∫ y : Space3, outerProd ((sp.embed v).1 y) (c.U y) r k *
          partialDerivScalar k (fun z => η z r) y)) := by
      intro r k
      let ψ : Space3 → Space3 := fun y => (c.U y k * partialDerivScalar k (fun z => η z r) y) • basis3 r
      have hψ_sc : IsSmoothCompactVec ψ :=
        ⟨(((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp c.U_smooth).mul (hpart_cd r k)).smul contDiff_const,
          (hpart_hasC r k).mul_left.smul_right⟩
      have hmain : Filter.Tendsto (fun j =>
          ∫ y : Space3, outerProd (Y j y) (c.U y) r k * partialDerivScalar k (fun z => η z r) y)
          Filter.atTop (nhds (∫ y : Space3, outerProd ((sp.embed v).1 y) (c.U y) r k *
            partialDerivScalar k (fun z => η z r) y)) := by
        have hrew : ∀ (u : Space3 → Space3),
            (fun y : Space3 => inner ℝ (u y) (ψ y)) =
            fun y => outerProd (u y) (c.U y) r k * partialDerivScalar k (fun z => η z r) y := fun u => by
          funext y; unfold outerProd
          simp only [ψ, real_inner_smul_right, basis3, EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
        simpa only [hrew] using hweak ψ hψ_sc
      have hrem : Filter.Tendsto (fun j =>
          ∫ y : Space3, outerProd (Y j y)
            (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r k *
            partialDerivScalar k (fun z => η z r) y) Filter.atTop (nhds 0) := by
        obtain ⟨Mη, hMη⟩ := (isCompact_closedBall (0 : Space3) Rη).exists_bound_of_continuousOn
          (hpart_cd r k).continuous.continuousOn
        let Mη' : ℝ := max Mη 0 + 1
        let V_B : ℝ := (volume (Metric.ball (0 : Space3) Rη)).toReal
        have hVB_nn : 0 ≤ V_B := ENNReal.toReal_nonneg
        rw [Metric.tendsto_atTop]
        intro δ hδ
        let δ_V : ℝ := δ / (Mη' * (M * Rη ^ d) * Real.sqrt (V_B + 1) + 1)
        rcases multiApproxProfile_rescaled_tendsto c θ cfg i one_pos hRη_pos δ_V (by positivity) with ⟨r0, hr0, hV_unif⟩
        have hsq_zero : Filter.Tendsto (fun j => Real.sqrt (t j)) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht_zero
        rcases Metric.tendsto_atTop.mp hsq_zero r0 hr0 with ⟨N0, hN0⟩
        refine ⟨N0, fun j hj => ?_⟩
        have ht_j : 0 < t j := lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1
        have hsq_j : 0 < Real.sqrt (t j) := Real.sqrt_pos.mpr ht_j
        have hsq_lt : Real.sqrt (t j) < r0 := by
          have := hN0 j hj; rw [Real.dist_eq, sub_zero, abs_of_pos hsq_j] at this; exact this
        have hV_small : ∀ y ∈ Metric.closedBall (0 : Space3) Rη,
            ‖Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y‖ < δ_V := by
          intro y hy
          have h := hV_unif (Real.sqrt (t j)) hsq_j hsq_lt (b j) 1 le_rfl le_rfl y hy
          simpa [Real.sq_sqrt ht_j.le, uStar, Real.sqrt_one] using h
        rw [Real.dist_eq, sub_zero,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hpart_zero r k y hy, mul_zero]]
        have hdiff_c : Continuous (fun y : Space3 =>
            Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) :=
          ((continuous_multiApproxProfile_slice c θ cfg (b j) ht_j (ht_pos j).2.2.1 (cfg.centers i) (Real.sqrt (t j))).const_smul (Real.sqrt (t j))).sub c.U_smooth.continuous
        have hint_rem : IntegrableOn (fun y : Space3 => outerProd (Y j y)
            (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r k *
            partialDerivScalar k (fun z => η z r) y) (Metric.ball (0 : Space3) Rη) := by
          have hmem2 : MemLp (fun y : Space3 =>
              (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) k *
                partialDerivScalar k (fun z => η z r) y) 2 volume :=
            (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hdiff_c).mul (hpart_cd r k).continuous).memLp_of_hasCompactSupport
              (hpart_hasC r k).mul_left
          exact (integrable_mul_of_memLp_two (memLp_coord (hY_mem j) r) hmem2).integrableOn.congr
            (Filter.Eventually.of_forall fun y => by unfold outerProd; ring)
        have hcs := setIntegral_ball_mul_le_sqrt (R := Rη)
          ((hY_mem j).norm.restrict (s := Metric.ball (0 : Space3) Rη)) (memLp_const (1 : ℝ))
        simp only [abs_of_nonneg (norm_nonneg _), abs_one, mul_one, one_pow,
          setIntegral_const, smul_eq_mul, Measure.real] at hcs
        have hY_L1 : ∫ y in Metric.ball (0 : Space3) Rη, ‖Y j y‖ ≤ (M * Rη ^ d) * Real.sqrt (V_B + 1) := by
          have h1 : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖Y j y‖ ^ 2) ≤ M * Rη ^ d := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ M * Rη ^ d)]
            exact Real.sqrt_le_sqrt (hY_ball j Rη hRη_ge1)
          have h2 : Real.sqrt V_B ≤ Real.sqrt (V_B + 1) := Real.sqrt_le_sqrt (by linarith)
          exact hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))
        calc |∫ y in Metric.ball (0 : Space3) Rη, outerProd (Y j y)
                (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r k *
                partialDerivScalar k (fun z => η z r) y|
            ≤ ∫ y in Metric.ball (0 : Space3) Rη, |outerProd (Y j y)
                (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r k *
                partialDerivScalar k (fun z => η z r) y| := abs_integral_le_integral_abs
          _ ≤ ∫ y in Metric.ball (0 : Space3) Rη, (δ_V * Mη') * ‖Y j y‖ := by
                refine setIntegral_mono_on hint_rem.abs
                  ((((hY_mem j).norm.restrict (s := Metric.ball (0 : Space3) Rη)).integrable one_le_two).const_mul (δ_V * Mη'))
                  measurableSet_ball fun y hy => ?_
                rw [abs_mul, outerProd, abs_mul]
                have h1 : |Y j y r| ≤ ‖Y j y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y j y) r
                have h2 : |(Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                    (cfg.centers i + Real.sqrt (t j) • y) - c.U y) k| ≤ δ_V := by
                  have h2' := PiLp.norm_apply_le (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                    (cfg.centers i + Real.sqrt (t j) • y) - c.U y) k
                  rw [Real.norm_eq_abs] at h2'
                  exact h2'.trans (hV_small y (Metric.ball_subset_closedBall hy)).le
                have h3 : |partialDerivScalar k (fun z => η z r) y| ≤ Mη' := by
                  have := hMη y (Metric.ball_subset_closedBall hy)
                  rw [Real.norm_eq_abs] at this; dsimp [Mη']; linarith [le_max_left Mη 0]
                have h23 : |(Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                    (cfg.centers i + Real.sqrt (t j) • y) - c.U y) k| * |partialDerivScalar k (fun z => η z r) y| ≤
                    δ_V * Mη' := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
                calc |Y j y r| * |(Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                        (cfg.centers i + Real.sqrt (t j) • y) - c.U y) k| * |partialDerivScalar k (fun z => η z r) y|
                    = (|(Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                        (cfg.centers i + Real.sqrt (t j) • y) - c.U y) k| * |partialDerivScalar k (fun z => η z r) y|) * |Y j y r| := by ring
                  _ ≤ (δ_V * Mη') * ‖Y j y‖ := mul_le_mul h23 h1 (abs_nonneg _) (by positivity)
          _ = (δ_V * Mη') * ∫ y in Metric.ball (0 : Space3) Rη, ‖Y j y‖ := integral_const_mul _ _
          _ ≤ (δ_V * Mη') * ((M * Rη ^ d) * Real.sqrt (V_B + 1)) :=
                mul_le_mul_of_nonneg_left hY_L1 (by positivity)
          _ < δ := by
                dsimp [δ_V]
                have hden : 0 < Mη' * (M * Rη ^ d) * Real.sqrt (V_B + 1) + 1 := by positivity
                rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ hden]
                nlinarith
      have htot := hmain.add hrem
      rw [add_zero] at htot
      refine htot.congr fun j => ?_
      have hV_c : Continuous (fun y : Space3 =>
          Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y)) :=
        (continuous_multiApproxProfile_slice c θ cfg (b j) (lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1)
          (ht_pos j).2.2.1 (cfg.centers i) (Real.sqrt (t j))).const_smul (Real.sqrt (t j))
      have hint_u : ∀ {G : Space3 → Space3}, Continuous G →
          Integrable (fun y : Space3 => outerProd (Y j y) (G y) r k * partialDerivScalar k (fun z => η z r) y) volume := by
        intro G hG
        have hmem2 : MemLp (fun y : Space3 => G y k * partialDerivScalar k (fun z => η z r) y) 2 volume :=
          (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hG).mul (hpart_cd r k).continuous).memLp_of_hasCompactSupport
            (hpart_hasC r k).mul_left
        exact (integrable_mul_of_memLp_two (memLp_coord (hY_mem j) r) hmem2).congr
          (Filter.Eventually.of_forall fun y => by unfold outerProd; ring)
      have hV_diff_c : Continuous (fun y : Space3 =>
          Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) :=
        hV_c.sub c.U_smooth.continuous
      rw [← integral_add (hint_u c.U_smooth.continuous) (hint_u hV_diff_c)]
      congr 1; funext y; simp only [outerProd, PiLp.sub_apply]; ring
    have hdrift2_lim : ∀ r k : Fin 3, Filter.Tendsto (fun j =>
        ∫ y : Space3, outerProd (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k * partialDerivScalar k (fun z => η z r) y)
        Filter.atTop (nhds (∫ y : Space3, outerProd (c.U y) ((sp.embed v).1 y) r k *
          partialDerivScalar k (fun z => η z r) y)) := by
      intro r k
      let ψ : Space3 → Space3 := fun y => (c.U y r * partialDerivScalar k (fun z => η z r) y) • basis3 k
      have hψ_sc : IsSmoothCompactVec ψ :=
        ⟨(((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp c.U_smooth).mul (hpart_cd r k)).smul contDiff_const,
          (hpart_hasC r k).mul_left.smul_right⟩
      have hmain : Filter.Tendsto (fun j =>
          ∫ y : Space3, outerProd (c.U y) (Y j y) r k * partialDerivScalar k (fun z => η z r) y)
          Filter.atTop (nhds (∫ y : Space3, outerProd (c.U y) ((sp.embed v).1 y) r k *
            partialDerivScalar k (fun z => η z r) y)) := by
        have hrew : ∀ (u : Space3 → Space3),
            (fun y : Space3 => inner ℝ (u y) (ψ y)) =
            fun y => outerProd (c.U y) (u y) r k * partialDerivScalar k (fun z => η z r) y := fun u => by
          funext y; unfold outerProd
          simp only [ψ, real_inner_smul_right, basis3, EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
        simpa only [hrew] using hweak ψ hψ_sc
      have hrem : Filter.Tendsto (fun j =>
          ∫ y : Space3, outerProd
            (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y)
            (Y j y) r k * partialDerivScalar k (fun z => η z r) y) Filter.atTop (nhds 0) := by
        obtain ⟨Mη, hMη⟩ := (isCompact_closedBall (0 : Space3) Rη).exists_bound_of_continuousOn
          (hpart_cd r k).continuous.continuousOn
        let Mη' : ℝ := max Mη 0 + 1
        let V_B : ℝ := (volume (Metric.ball (0 : Space3) Rη)).toReal
        have hVB_nn : 0 ≤ V_B := ENNReal.toReal_nonneg
        rw [Metric.tendsto_atTop]
        intro δ hδ
        let δ_V : ℝ := δ / (Mη' * (M * Rη ^ d) * Real.sqrt (V_B + 1) + 1)
        rcases multiApproxProfile_rescaled_tendsto c θ cfg i one_pos hRη_pos δ_V (by positivity) with ⟨r0, hr0, hV_unif⟩
        have hsq_zero : Filter.Tendsto (fun j => Real.sqrt (t j)) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht_zero
        rcases Metric.tendsto_atTop.mp hsq_zero r0 hr0 with ⟨N0, hN0⟩
        refine ⟨N0, fun j hj => ?_⟩
        have ht_j : 0 < t j := lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1
        have hsq_j : 0 < Real.sqrt (t j) := Real.sqrt_pos.mpr ht_j
        have hsq_lt : Real.sqrt (t j) < r0 := by
          have := hN0 j hj; rw [Real.dist_eq, sub_zero, abs_of_pos hsq_j] at this; exact this
        have hV_small : ∀ y ∈ Metric.closedBall (0 : Space3) Rη,
            ‖Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y‖ < δ_V := by
          intro y hy
          have h := hV_unif (Real.sqrt (t j)) hsq_j hsq_lt (b j) 1 le_rfl le_rfl y hy
          simpa [Real.sq_sqrt ht_j.le, uStar, Real.sqrt_one] using h
        rw [Real.dist_eq, sub_zero,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hpart_zero r k y hy, mul_zero]]
        have hdiff_c : Continuous (fun y : Space3 =>
            Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) :=
          ((continuous_multiApproxProfile_slice c θ cfg (b j) ht_j (ht_pos j).2.2.1 (cfg.centers i) (Real.sqrt (t j))).const_smul (Real.sqrt (t j))).sub c.U_smooth.continuous
        have hint_rem : IntegrableOn (fun y : Space3 => outerProd
            (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y)
            (Y j y) r k * partialDerivScalar k (fun z => η z r) y) (Metric.ball (0 : Space3) Rη) := by
          have hmem2 : MemLp (fun y : Space3 =>
              (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r *
                partialDerivScalar k (fun z => η z r) y) 2 volume :=
            (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hdiff_c).mul (hpart_cd r k).continuous).memLp_of_hasCompactSupport
              (hpart_hasC r k).mul_left
          exact (integrable_mul_of_memLp_two (memLp_coord (hY_mem j) k) hmem2).integrableOn.congr
            (Filter.Eventually.of_forall fun y => by unfold outerProd; ring)
        have hcs := setIntegral_ball_mul_le_sqrt (R := Rη)
          ((hY_mem j).norm.restrict (s := Metric.ball (0 : Space3) Rη)) (memLp_const (1 : ℝ))
        simp only [abs_of_nonneg (norm_nonneg _), abs_one, mul_one, one_pow,
          setIntegral_const, smul_eq_mul, Measure.real] at hcs
        have hY_L1 : ∫ y in Metric.ball (0 : Space3) Rη, ‖Y j y‖ ≤ (M * Rη ^ d) * Real.sqrt (V_B + 1) := by
          have h1 : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, ‖Y j y‖ ^ 2) ≤ M * Rη ^ d := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ M * Rη ^ d)]
            exact Real.sqrt_le_sqrt (hY_ball j Rη hRη_ge1)
          have h2 : Real.sqrt V_B ≤ Real.sqrt (V_B + 1) := Real.sqrt_le_sqrt (by linarith)
          exact hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))
        calc |∫ y in Metric.ball (0 : Space3) Rη, outerProd
                (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y)
                (Y j y) r k * partialDerivScalar k (fun z => η z r) y|
            ≤ ∫ y in Metric.ball (0 : Space3) Rη, |outerProd
                (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y)
                (Y j y) r k * partialDerivScalar k (fun z => η z r) y| := abs_integral_le_integral_abs
          _ ≤ ∫ y in Metric.ball (0 : Space3) Rη, (δ_V * Mη') * ‖Y j y‖ := by
                refine setIntegral_mono_on hint_rem.abs
                  ((((hY_mem j).norm.restrict (s := Metric.ball (0 : Space3) Rη)).integrable one_le_two).const_mul (δ_V * Mη'))
                  measurableSet_ball fun y hy => ?_
                rw [abs_mul, outerProd, abs_mul]
                have h1 : |Y j y k| ≤ ‖Y j y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y j y) k
                have h2 : |(Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                    (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r| ≤ δ_V := by
                  have h2' := PiLp.norm_apply_le (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                    (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r
                  rw [Real.norm_eq_abs] at h2'
                  exact h2'.trans (hV_small y (Metric.ball_subset_closedBall hy)).le
                have h3 : |partialDerivScalar k (fun z => η z r) y| ≤ Mη' := by
                  have := hMη y (Metric.ball_subset_closedBall hy)
                  rw [Real.norm_eq_abs] at this; dsimp [Mη']; linarith [le_max_left Mη 0]
                have h23 : |(Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                    (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r| * |partialDerivScalar k (fun z => η z r) y| ≤
                    δ_V * Mη' := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
                calc |(Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                        (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r| * |Y j y k| * |partialDerivScalar k (fun z => η z r) y|
                    = (|(Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                        (cfg.centers i + Real.sqrt (t j) • y) - c.U y) r| * |partialDerivScalar k (fun z => η z r) y|) * |Y j y k| := by ring
                  _ ≤ (δ_V * Mη') * ‖Y j y‖ := mul_le_mul h23 h1 (abs_nonneg _) (by positivity)
          _ = (δ_V * Mη') * ∫ y in Metric.ball (0 : Space3) Rη, ‖Y j y‖ := integral_const_mul _ _
          _ ≤ (δ_V * Mη') * ((M * Rη ^ d) * Real.sqrt (V_B + 1)) :=
                mul_le_mul_of_nonneg_left hY_L1 (by positivity)
          _ < δ := by
                dsimp [δ_V]
                have hden : 0 < Mη' * (M * Rη ^ d) * Real.sqrt (V_B + 1) + 1 := by positivity
                rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ hden]
                nlinarith
      have htot := hmain.add hrem
      rw [add_zero] at htot
      refine htot.congr fun j => ?_
      have hV_c : Continuous (fun y : Space3 =>
          Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y)) :=
        (continuous_multiApproxProfile_slice c θ cfg (b j) (lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1)
          (ht_pos j).2.2.1 (cfg.centers i) (Real.sqrt (t j))).const_smul (Real.sqrt (t j))
      have hint_u : ∀ {G : Space3 → Space3}, Continuous G →
          Integrable (fun y : Space3 => outerProd (G y) (Y j y) r k * partialDerivScalar k (fun z => η z r) y) volume := by
        intro G hG
        have hmem2 : MemLp (fun y : Space3 => G y r * partialDerivScalar k (fun z => η z r) y) 2 volume :=
          (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hG).mul (hpart_cd r k).continuous).memLp_of_hasCompactSupport
            (hpart_hasC r k).mul_left
        exact (integrable_mul_of_memLp_two (memLp_coord (hY_mem j) k) hmem2).congr
          (Filter.Eventually.of_forall fun y => by unfold outerProd; ring)
      have hV_diff_c : Continuous (fun y : Space3 =>
          Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) - c.U y) :=
        hV_c.sub c.U_smooth.continuous
      rw [← integral_add (hint_u c.U_smooth.continuous) (hint_u hV_diff_c)]
      congr 1; funext y; simp only [outerProd, PiLp.sub_apply]; ring
    -- 4. Defect term → 0 (exponent `(1/4 - a) > 0`)
    have hdef_lim : ∀ r k : Fin 3, Filter.Tendsto (fun j =>
        (t j) ^ (1 - a) * ∫ y : Space3, multiDefectTensor c θ cfg (b j) (t j)
          (cfg.centers i + Real.sqrt (t j) • y) r k * partialDerivScalar k (fun z => η z r) y)
        Filter.atTop (nhds 0) := by
      intro r k
      have hpart_mem : MemLp (fun z : Space3 => partialDerivScalar k (fun y => η y r) z) 2 volume :=
        (hpart_cd r k).continuous.memLp_of_hasCompactSupport (hpart_hasC r k)
      let Nη : ℝ := Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη, (partialDerivScalar k (fun z => η z r) y) ^ 2)
      have hNη_nn : 0 ≤ Nη := Real.sqrt_nonneg _
      have hbd_j : ∀ j, ‖(t j) ^ (1 - a) * ∫ y : Space3, multiDefectTensor c θ cfg (b j) (t j)
          (cfg.centers i + Real.sqrt (t j) • y) r k * partialDerivScalar k (fun z => η z r) y‖ ≤
          (t j) ^ ((1 : ℝ) / 4 - a) * (Real.sqrt C_D * Nη) := by
        intro j
        have ht_j : 0 < t j := lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1
        have hsq_j : 0 < Real.sqrt (t j) := Real.sqrt_pos.mpr ht_j
        rcases hCD_bd (b j) (t j) ht_j (ht_pos j).2.2.1 with ⟨hD_mem, hD_int⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_j _),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hpart_zero r k y hy, mul_zero]]
        have hD_c : Continuous (fun y : Space3 => multiDefectTensor c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y) r k) :=
          continuous_multiDefectTensor_slice c θ cfg (b j) ht_j (ht_pos j).2.2.1 (cfg.centers i) (Real.sqrt (t j)) r k
        have hD_ball_mem : MemLp (fun y : Space3 => multiDefectTensor c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y) r k) 2 (volume.restrict (Metric.ball (0 : Space3) Rη)) := by
          obtain ⟨MD, hMD⟩ := (isCompact_closedBall (0 : Space3) Rη).exists_bound_of_continuousOn hD_c.continuousOn
          exact (memLp_const (max MD 0)).mono' hD_c.aestronglyMeasurable.restrict
            (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
                exact (hMD y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _))
        have hcs := setIntegral_ball_mul_le_sqrt (R := Rη) hD_ball_mem
          (hpart_mem.restrict (s := Metric.ball (0 : Space3) Rη))
        have hD_L2 : ∫ y in Metric.ball (0 : Space3) Rη,
            (multiDefectTensor c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) r k) ^ 2 ≤
            (t j) ^ (-(3 : ℝ) / 2) * C_D := by
          have h1 : ∫ y in Metric.ball (0 : Space3) Rη,
              (multiDefectTensor c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) r k) ^ 2 ≤
              ∫ y : Space3, (multiDefectTensor c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) r k) ^ 2 := by
            have hD_sq_int : Integrable (fun y : Space3 =>
                (multiDefectTensor c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) r k) ^ 2) volume := by
              have hsq0 : Integrable (fun x : Space3 => (multiDefectTensor c θ cfg (b j) (t j) x r k) ^ 2) volume :=
                ((hD_mem r k).norm.integrable_sq).congr (Filter.Eventually.of_forall fun x => by
                  dsimp only; rw [Real.norm_eq_abs, sq_abs])
              exact (hsq0.comp_add_left (cfg.centers i)).comp_smul hsq_j.ne'
            exact setIntegral_le_integral hD_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          have h2 := integral_comp_add_smul_space3 (cfg.centers i) hsq_j
            (fun x : Space3 => (multiDefectTensor c θ cfg (b j) (t j) x r k) ^ 2)
          rw [h2, smul_eq_mul] at h1
          have h3 : ∫ x : Space3, (multiDefectTensor c θ cfg (b j) (t j) x r k) ^ 2 ≤ C_D := by
            refine (integral_mono (((hD_mem r k).norm.integrable_sq).congr
              (Filter.Eventually.of_forall fun x => by dsimp only; rw [Real.norm_eq_abs, sq_abs]))
              (integrable_finsetSum _ fun p0 _ => integrable_finsetSum _ fun q0 _ =>
                ((hD_mem p0 q0).norm.integrable_sq).congr (Filter.Eventually.of_forall fun x => by
                  dsimp only; rw [Real.norm_eq_abs, sq_abs])) fun x => ?_).trans hD_int
            dsimp only
            exact le_trans (Finset.single_le_sum (fun q0 _ => sq_nonneg _) (Finset.mem_univ k))
              (Finset.single_le_sum (fun p0 _ => Finset.sum_nonneg fun q0 _ => sq_nonneg _) (Finset.mem_univ r))
          have hsq3 : (Real.sqrt (t j)) ^ (-(3 : ℝ)) = (t j) ^ (-(3 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_j.le]; congr 1; ring
          rw [hsq3] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht_j.le _))
        have hsqrt_D : Real.sqrt (∫ y in Metric.ball (0 : Space3) Rη,
            (multiDefectTensor c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) r k) ^ 2) ≤
            (t j) ^ (-(3 : ℝ) / 4) * Real.sqrt C_D := by
          have h1 := Real.sqrt_le_sqrt hD_L2
          rw [Real.sqrt_mul (Real.rpow_nonneg ht_j.le _), Real.sqrt_eq_rpow ((t j) ^ (-(3 : ℝ) / 2)),
            ← Real.rpow_mul ht_j.le] at h1
          simpa [show (-(3 : ℝ) / 2) * (2 : ℝ)⁻¹ = -(3 : ℝ) / 4 by ring] using h1
        have hstep1 : |∫ y in Metric.ball (0 : Space3) Rη, multiDefectTensor c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y) r k * partialDerivScalar k (fun z => η z r) y| ≤
            ∫ y in Metric.ball (0 : Space3) Rη, |multiDefectTensor c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y) r k| * |partialDerivScalar k (fun z => η z r) y| := by
          refine abs_integral_le_integral_abs.trans (le_of_eq (setIntegral_congr_fun measurableSet_ball fun y _ => abs_mul _ _))
        calc (t j) ^ (1 - a) * |∫ y in Metric.ball (0 : Space3) Rη, multiDefectTensor c θ cfg (b j) (t j)
                (cfg.centers i + Real.sqrt (t j) • y) r k * partialDerivScalar k (fun z => η z r) y|
            ≤ (t j) ^ (1 - a) * ((t j) ^ (-(3 : ℝ) / 4) * Real.sqrt C_D * Nη) :=
                mul_le_mul_of_nonneg_left (hstep1.trans (hcs.trans (mul_le_mul_of_nonneg_right hsqrt_D hNη_nn)))
                  (Real.rpow_nonneg ht_j.le _)
          _ = ((t j) ^ (1 - a) * (t j) ^ (-(3 : ℝ) / 4)) * (Real.sqrt C_D * Nη) := by ring
          _ = (t j) ^ ((1 : ℝ) / 4 - a) * (Real.sqrt C_D * Nη) := by
                rw [← Real.rpow_add ht_j]; congr 2; ring
      have ht_exp : Filter.Tendsto (fun j => (t j) ^ ((1 : ℝ) / 4 - a) * (Real.sqrt C_D * Nη))
          Filter.atTop (nhds 0) := by
        have hpos_e : 0 < (1 : ℝ) / 4 - a := by linarith
        have h1 : Filter.Tendsto (fun j => (t j) ^ ((1 : ℝ) / 4 - a)) Filter.atTop (nhds ((0 : ℝ) ^ ((1 : ℝ) / 4 - a))) :=
          (Real.continuous_rpow_const hpos_e.le).continuousAt.tendsto.comp ht_zero
        rw [Real.zero_rpow hpos_e.ne'] at h1
        simpa using h1.mul_const (Real.sqrt C_D * Nη)
      exact squeeze_zero_norm hbd_j ht_exp
    -- Combine Terms 1-4 and match `sp.L_eq_scriptL`
    have hsum_lim : Filter.Tendsto (fun j =>
        (∫ y : Space3, inner ℝ (Y j y) (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)) +
        ∑ r : Fin 3, ∑ k : Fin 3,
          (((t j) ^ a * (∫ y : Space3, outerProd (Y j y)
              ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k *
              partialDerivScalar k (fun z => η z r) y))
           + (∫ y : Space3, outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y)) r k * partialDerivScalar k (fun z => η z r) y)
           + (∫ y : Space3, outerProd (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k * partialDerivScalar k (fun z => η z r) y)
           + ((t j) ^ (1 - a) * (∫ y : Space3, multiDefectTensor c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y) r k * partialDerivScalar k (fun z => η z r) y))))
        Filter.atTop (nhds (
          (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)) +
          ∑ r : Fin 3, ∑ k : Fin 3,
            (0 + (∫ y : Space3, outerProd ((sp.embed v).1 y) (c.U y) r k * partialDerivScalar k (fun z => η z r) y)
               + (∫ y : Space3, outerProd (c.U y) ((sp.embed v).1 y) r k * partialDerivScalar k (fun z => η z r) y)
               + 0))) :=
      hlin_lim.add (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun k _ =>
        (((hnl_lim r k).add (hdrift1_lim r k)).add (hdrift2_lim r k)).add (hdef_lim r k))
    -- Identify the RHS limit with `∫ y, inner ℝ ((sp.embed (sp.A v)).1 y) (η y)`
    have hlim_eq :
        (∫ y : Space3, inner ℝ ((sp.embed v).1 y) (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)) +
        ∑ r : Fin 3, ∑ k : Fin 3,
          (0 + (∫ y : Space3, outerProd ((sp.embed v).1 y) (c.U y) r k * partialDerivScalar k (fun z => η z r) y)
             + (∫ y : Space3, outerProd (c.U y) ((sp.embed v).1 y) r k * partialDerivScalar k (fun z => η z r) y)
             + 0) =
        ∫ y : Space3, inner ℝ ((sp.embed (sp.A v)).1 y) (η y) := by
      have hA_eq : ∫ y : Space3, inner ℝ ((sp.embed (sp.A v)).1 y) (η y) =
          linearOpWeakPairing c (sp.embed v).1 η - a * ∫ y : Space3, inner ℝ ((sp.embed v).1 y) (η y) := by
        have hmap : (sp.embed (sp.A v)).1 = (sp.embed (sp.L v)).1 - a • (sp.embed v).1 := by
          simp [SpectralSplitAt.A]
        have hae : (fun y : Space3 => inner ℝ ((sp.embed (sp.A v)).1 y) (η y)) =ᵐ[volume]
            fun y => inner ℝ ((sp.embed (sp.L v)).1 y) (η y) - a * inner ℝ ((sp.embed v).1 y) (η y) := by
          rw [hmap]
          filter_upwards [Lp.coeFn_sub (sp.embed (sp.L v)).1 (a • (sp.embed v).1),
            Lp.coeFn_smul a (sp.embed v).1] with y hy1 hy2
          have h1 : (((sp.embed (sp.L v)).1 - a • (sp.embed v).1 : L2Field) : Space3 → Space3) y =
              (sp.embed (sp.L v)).1 y - (a • (sp.embed v).1 : L2Field) y := hy1
          have h2 : ((a • (sp.embed v).1 : L2Field) : Space3 → Space3) y = a • (sp.embed v).1 y := hy2
          rw [h1, h2, inner_sub_left, real_inner_smul_left]
        rw [integral_congr_ae hae,
          integral_sub (integrable_inner_smooth_compact (sp.embed (sp.L v)).1 hη_sol.1)
            ((integrable_inner_smooth_compact (sp.embed v).1 hη_sol.1).const_mul a),
          integral_const_mul, sp.L_eq_scriptL v η hη_sol]
      rw [hA_eq]
      unfold linearOpWeakPairing
      have hlin0_sc : IsSmoothCompactVec (fun y : Space3 =>
          laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - η y) := by
        simpa using (isSmoothCompactVec_linAdj 0 hη_sol.1).1
      have hint_lin0 : Integrable (fun y : Space3 =>
          inner ℝ ((sp.embed v).1 y) (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - η y)) volume :=
        integrable_inner_smooth_compact (sp.embed v).1 hlin0_sc
      have hint_u1 : ∀ r k : Fin 3, Integrable (fun y : Space3 =>
          outerProd ((sp.embed v).1 y) (c.U y) r k * partialDerivScalar k (fun z => η z r) y) volume := fun r k => by
        have hmem2 : MemLp (fun y : Space3 => c.U y k * partialDerivScalar k (fun z => η z r) y) 2 volume :=
          (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp c.U_smooth.continuous).mul
            (hpart_cd r k).continuous).memLp_of_hasCompactSupport (hpart_hasC r k).mul_left
        exact (integrable_mul_of_memLp_two (memLp_coord (Lp.memLp (sp.embed v).1) r) hmem2).congr
          (Filter.Eventually.of_forall fun y => by dsimp only; unfold outerProd; ring)
      have hint_u2 : ∀ r k : Fin 3, Integrable (fun y : Space3 =>
          outerProd (c.U y) ((sp.embed v).1 y) r k * partialDerivScalar k (fun z => η z r) y) volume := fun r k => by
        have hmem2 : MemLp (fun y : Space3 => c.U y r * partialDerivScalar k (fun z => η z r) y) 2 volume :=
          (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp c.U_smooth.continuous).mul
            (hpart_cd r k).continuous).memLp_of_hasCompactSupport (hpart_hasC r k).mul_left
        exact (integrable_mul_of_memLp_two (memLp_coord (Lp.memLp (sp.embed v).1) k) hmem2).congr
          (Filter.Eventually.of_forall fun y => by dsimp only; unfold outerProd; ring)
      have hint_u12 : ∀ r k : Fin 3, Integrable (fun y : Space3 =>
          (outerProd (c.U y) ((sp.embed v).1 y) r k + outerProd ((sp.embed v).1 y) (c.U y) r k) *
            partialDerivScalar k (fun z => η z r) y) volume := fun r k =>
        ((hint_u2 r k).add (hint_u1 r k)).congr (Filter.Eventually.of_forall fun y => by dsimp only [Pi.add_apply]; ring)
      have hlin_split : (∫ y : Space3, inner ℝ ((sp.embed v).1 y)
            (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)) =
          (∫ y : Space3, inner ℝ ((sp.embed v).1 y)
            (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - η y)) -
          a * ∫ y : Space3, inner ℝ ((sp.embed v).1 y) (η y) := by
        rw [← integral_const_mul, ← integral_sub hint_lin0 ((integrable_inner_smooth_compact (sp.embed v).1 hη_sol.1).const_mul a)]
        congr 1; funext y
        rw [add_smul, one_smul, sub_add_eq_sub_sub, inner_sub_right, real_inner_smul_right]
      have hsum_rk : ∀ r k : Fin 3,
          (0 + (∫ y : Space3, outerProd ((sp.embed v).1 y) (c.U y) r k * partialDerivScalar k (fun z => η z r) y)
             + (∫ y : Space3, outerProd (c.U y) ((sp.embed v).1 y) r k * partialDerivScalar k (fun z => η z r) y) + 0) =
          ∫ y : Space3, (outerProd (c.U y) ((sp.embed v).1 y) r k + outerProd ((sp.embed v).1 y) (c.U y) r k) *
            partialDerivScalar k (fun z => η z r) y := by
        intro r k
        rw [zero_add, add_zero, add_comm, ← integral_add (hint_u2 r k) (hint_u1 r k)]
        congr 1; funext y; ring
      have hinner_s : ∀ r : Fin 3,
          (∑ k : Fin 3, ∫ y : Space3, (outerProd (c.U y) ((sp.embed v).1 y) r k + outerProd ((sp.embed v).1 y) (c.U y) r k) *
            partialDerivScalar k (fun z => η z r) y) =
          ∫ y : Space3, ∑ k : Fin 3, (outerProd (c.U y) ((sp.embed v).1 y) r k + outerProd ((sp.embed v).1 y) (c.U y) r k) *
            partialDerivScalar k (fun z => η z r) y := fun r => (integral_finsetSum _ fun k _ => hint_u12 r k).symm
      rw [hlin_split]
      simp_rw [hsum_rk, hinner_s]
      rw [← integral_finsetSum _ fun r _ => integrable_finsetSum _ fun k _ => hint_u12 r k,
        integral_add hint_lin0 (integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun k _ => hint_u12 r k)]
      ring
    rw [hlim_eq] at hsum_lim
    refine hsum_lim.congr fun j => ?_
    have ht_j : 0 < t j := lt_of_lt_of_le (ht_pos j).1 (ht_pos j).2.1
    have hsq_j : 0 < Real.sqrt (t j) := Real.sqrt_pos.mpr ht_j
    unfold projScalarDeriv
    rw [← mul_assoc, mul_inv_cancel₀ ht_j.ne', one_mul]
    have hmem_lin : MemLp (fun y : Space3 => laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y) 2 volume :=
      (isSmoothCompactVec_linAdj a hη_sol.1).1.1.continuous.memLp_of_hasCompactSupport
        (isSmoothCompactVec_linAdj a hη_sol.1).1.2
    have hint_lin_j : Integrable (fun y : Space3 => inner ℝ (Y j y)
        (laplacianVec η y - (1 / 2 : ℝ) • fderiv ℝ η y y - (1 + a) • η y)) volume := by
      refine (L2.integrable_inner ((hY_mem j).toLp _) (hmem_lin.toLp _)).congr ?_
      filter_upwards [(hY_mem j).coeFn_toLp, hmem_lin.coeFn_toLp] with y hy1 hy2; rw [hy1, hy2]
    have hint_rk_j : ∀ r k : Fin 3,
        Integrable (fun y : Space3 => (t j) ^ a * outerProd (Y j y)
          ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k *
          partialDerivScalar k (fun z => η z r) y) volume ∧
        Integrable (fun y : Space3 => outerProd (Y j y)
          (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y)) r k *
          partialDerivScalar k (fun z => η z r) y) volume ∧
        Integrable (fun y : Space3 => outerProd
          (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k *
          partialDerivScalar k (fun z => η z r) y) volume ∧
        Integrable (fun y : Space3 => (t j) ^ (1 - a) * multiDefectTensor c θ cfg (b j) (t j)
          (cfg.centers i + Real.sqrt (t j) • y) r k * partialDerivScalar k (fun z => η z r) y) volume := by
      intro r k
      have hlin_y : Continuous (fun y : Space3 => cfg.centers i + Real.sqrt (t j) • y) :=
        continuous_const.add (continuous_const_smul (Real.sqrt (t j)))
      have hm_c : Continuous (fun y : Space3 =>
          ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
          (((continuous_mollify ker (ht_pos j).2.2.2.1 (w j (t j)).1).comp hlin_y).const_smul ((t j) ^ ((1 : ℝ) / 2 - a)))
      have hV_c : Continuous (fun y : Space3 =>
          Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y)) :=
        (continuous_multiApproxProfile_slice c θ cfg (b j) ht_j (ht_pos j).2.2.1 (cfg.centers i) (Real.sqrt (t j))).const_smul (Real.sqrt (t j))
      have hD_c : Continuous (fun y : Space3 =>
          multiDefectTensor c θ cfg (b j) (t j) (cfg.centers i + Real.sqrt (t j) • y) r k) :=
        continuous_multiDefectTensor_slice c θ cfg (b j) ht_j (ht_pos j).2.2.1 (cfg.centers i) (Real.sqrt (t j)) r k
      have hmul_c : ∀ {G : Space3 → ℝ}, Continuous G →
          MemLp (fun y => G y * partialDerivScalar k (fun z => η z r) y) 2 volume := fun hG =>
        (hG.mul (hpart_cd r k).continuous).memLp_of_hasCompactSupport (hpart_hasC r k).mul_left
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ((integrable_mul_of_memLp_two (memLp_coord (hY_mem j) r)
            (hmul_c hm_c)).const_mul ((t j) ^ a)).congr (Filter.Eventually.of_forall fun y => by dsimp only; unfold outerProd; ring)
      · exact (integrable_mul_of_memLp_two (memLp_coord (hY_mem j) r)
            (hmul_c ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hV_c))).congr
            (Filter.Eventually.of_forall fun y => by
              show (Y j y r) * ((Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                (cfg.centers i + Real.sqrt (t j) • y)) k * partialDerivScalar k (fun z => η z r) y) = _
              unfold outerProd; ring)
      · exact (integrable_mul_of_memLp_two (memLp_coord (hY_mem j) k)
            (hmul_c ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hV_c))).congr
            (Filter.Eventually.of_forall fun y => by
              show (Y j y k) * ((Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
                (cfg.centers i + Real.sqrt (t j) • y)) r * partialDerivScalar k (fun z => η z r) y) = _
              unfold outerProd; ring)
      · exact ((continuous_const.mul hD_c).mul (hpart_cd r k).continuous).integrable_of_hasCompactSupport
          (hpart_hasC r k).mul_left
    have hsum_comb : ∀ r k : Fin 3,
        (((t j) ^ a * (∫ y : Space3, outerProd (Y j y)
            ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k *
            partialDerivScalar k (fun z => η z r) y))
         + (∫ y : Space3, outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) r k * partialDerivScalar k (fun z => η z r) y)
         + (∫ y : Space3, outerProd (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k * partialDerivScalar k (fun z => η z r) y)
         + ((t j) ^ (1 - a) * (∫ y : Space3, multiDefectTensor c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y) r k * partialDerivScalar k (fun z => η z r) y))) =
        ∫ y : Space3,
          ((t j) ^ a * outerProd (Y j y)
              ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k
           + outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y)) r k
           + outerProd (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k
           + (t j) ^ (1 - a) * multiDefectTensor c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y) r k) * partialDerivScalar k (fun z => η z r) y := by
      intro r k
      rcases hint_rk_j r k with ⟨h1, h2, h3, h4⟩
      rw [← integral_const_mul, ← integral_const_mul]
      have h1' : Integrable (fun y => (t j) ^ a * (outerProd (Y j y)
          ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k *
          partialDerivScalar k (fun z => η z r) y)) volume :=
        h1.congr (Filter.Eventually.of_forall fun y => by dsimp only; ring)
      have h4' : Integrable (fun y => (t j) ^ (1 - a) * (multiDefectTensor c θ cfg (b j) (t j)
          (cfg.centers i + Real.sqrt (t j) • y) r k * partialDerivScalar k (fun z => η z r) y)) volume :=
        h4.congr (Filter.Eventually.of_forall fun y => by dsimp only; ring)
      have h12 : Integrable (fun y => (t j) ^ a * (outerProd (Y j y)
          ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k *
          partialDerivScalar k (fun z => η z r) y) +
          outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) r k * partialDerivScalar k (fun z => η z r) y) volume := h1'.add h2
      have h123 : Integrable (fun y => (t j) ^ a * (outerProd (Y j y)
          ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k *
          partialDerivScalar k (fun z => η z r) y) +
          outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) r k * partialDerivScalar k (fun z => η z r) y +
          outerProd (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k * partialDerivScalar k (fun z => η z r) y) volume := h12.add h3
      rw [← integral_add h1' h2, ← integral_add h12 h3, ← integral_add h123 h4']
      congr 1; funext y; ring
    have hint_rk_tot : ∀ r k : Fin 3, Integrable (fun y : Space3 =>
        ((t j) ^ a * outerProd (Y j y)
            ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k
         + outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) r k
         + outerProd (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k
         + (t j) ^ (1 - a) * multiDefectTensor c θ cfg (b j) (t j)
            (cfg.centers i + Real.sqrt (t j) • y) r k) * partialDerivScalar k (fun z => η z r) y) volume := by
      intro r k; rcases hint_rk_j r k with ⟨h1, h2, h3, h4⟩
      exact (((h1.add h2).add h3).add h4).congr (Filter.Eventually.of_forall fun y => by dsimp only [Pi.add_apply]; ring)
    simp_rw [hsum_comb]
    have hinner_j : ∀ r : Fin 3,
        (∑ k : Fin 3, ∫ y : Space3,
          ((t j) ^ a * outerProd (Y j y)
              ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k
           + outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y)) r k
           + outerProd (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k
           + (t j) ^ (1 - a) * multiDefectTensor c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y) r k) * partialDerivScalar k (fun z => η z r) y) =
        ∫ y : Space3, ∑ k : Fin 3,
          ((t j) ^ a * outerProd (Y j y)
              ((t j) ^ ((1 : ℝ) / 2 - a) • mollify ker (h j) (w j (t j)).1 (cfg.centers i + Real.sqrt (t j) • y)) r k
           + outerProd (Y j y) (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y)) r k
           + outerProd (Real.sqrt (t j) • multiApproxProfile c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y)) (Y j y) r k
           + (t j) ^ (1 - a) * multiDefectTensor c θ cfg (b j) (t j)
              (cfg.centers i + Real.sqrt (t j) • y) r k) * partialDerivScalar k (fun z => η z r) y :=
      fun r => (integral_finsetSum _ fun k _ => hint_rk_tot r k).symm
    simp_rw [hinner_j]
    rw [← integral_finsetSum _ fun r _ => integrable_finsetSum _ fun k _ => hint_rk_tot r k]
    rw [← integral_add hint_lin_j (integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun k _ => hint_rk_tot r k)]
  have hderiv_lim : Filter.Tendsto (fun j => t j • rescaledProjCoordDeriv sp ker
      (multiApproxProfile c θ cfg (b j)) (multiDefectTensor c θ cfg (b j))
      (h j) (w j) (cfg.centers i) (t j)) Filter.atTop (nhds (sp.A v)) := by
    have hAv_eq : sp.A v = ∑ l : Fin sp.proj.dim,
        (∫ y : Space3, inner ℝ ((sp.embed (sp.A v)).1 y) (sp.proj.tests l y)) • sp.proj.basis l :=
      (compactTestProj_apply_embed sp.proj (sp.A v)).symm
    rw [hAv_eq]
    have hrew : ∀ j, t j • rescaledProjCoordDeriv sp ker (multiApproxProfile c θ cfg (b j))
        (multiDefectTensor c θ cfg (b j)) (h j) (w j) (cfg.centers i) (t j) =
        ∑ l : Fin sp.proj.dim, (t j * projScalarDeriv a ker (multiApproxProfile c θ cfg (b j))
          (multiDefectTensor c θ cfg (b j)) (h j) (w j) (cfg.centers i) (sp.proj.tests l) (t j)) • sp.proj.basis l := by
      intro j; unfold rescaledProjCoordDeriv
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [smul_smul]
    simp_rw [hrew]
    exact tendsto_finsetSum _ fun l _ => (hscalar_deriv l).smul_const (sp.proj.basis l)
  exact ⟨hcoord, hderiv_lim⟩

end Section4PartB

end NavierStokesPrevalence
