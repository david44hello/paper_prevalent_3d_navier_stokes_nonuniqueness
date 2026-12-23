-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NavierStokesPrevalence.Defs.Unified
public import NavierStokesPrevalence.Analysis.HeatTests.Calculus
public import NavierStokesPrevalence.Analysis.HeatTests.Kernel
public import NavierStokesPrevalence.Analysis.HeatTests.Pairing
public import NavierStokesPrevalence.Analysis.HeatTests.MaxPrinciple
public import NavierStokesPrevalence.Analysis.HeatTests.WeakTime
import Mathlib

@[expose] public section

namespace NavierStokesPrevalence

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Filter Topology

/-! # Uniqueness for the heat equation and Liouville's theorem with growth

Liouville's theorem is proved with the mean value property. The potentials `pot ε x₀` equal `1/|x - x₀|` outside the ball
of radius `ε`, so the difference of two of them has compact support and the averages of the field against their Laplacians
do not depend on `ε`. The growth bound sends them to zero as the radius grows. Uniqueness for the heat equation reduces to
the maximum principle for the function `(s, x) ↦ ∫ ⟨w s y, η (y - x)⟩ dy`, a classical solution of linear growth. -/

/-- Local square integrability with the growth `‖w‖_{L²(B_R)} ≤ C (1 + R^d)`. -/
def LocGrowth (d C : ℝ) (w : Space3 → Space3) : Prop :=
  (∀ R : ℝ, 0 < R → MemLp w 2 (volume.restrict (Metric.ball (0 : Space3) R))) ∧
    ∀ R : ℝ, 0 < R → ∫ y in Metric.ball (0 : Space3) R, ‖w y‖ ^ 2 ≤ (C * (1 + R ^ d)) ^ 2

namespace HeatTests

lemma growth_integrableOn {d C : ℝ} {w : Space3 → Space3} (hw : LocGrowth d C w) {R : ℝ} (hR : 0 < R) :
    IntegrableOn w (Metric.ball (0 : Space3) R) :=
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space3) R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  (hw.1 R hR).integrable one_le_two

lemma growth_locallyIntegrable {d C : ℝ} {w : Space3 → Space3} (hw : LocGrowth d C w) :
    LocallyIntegrable w volume := fun x =>
  ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by simp),
    growth_integrableOn hw (by positivity)⟩

/-- The `L¹` norm on a subset of a ball, by Young's inequality with a parameter. -/
lemma growth_integral_norm_le {d C : ℝ} {w : Space3 → Space3} (hw : LocGrowth d C w) {R l : ℝ} (hR : 0 < R)
    (hl : 0 < l) {A : Set Space3} (hsub : A ⊆ Metric.ball (0 : Space3) R) :
    ∫ y in A, ‖w y‖ ≤ l / 2 * (C * (1 + R ^ d)) ^ 2 + volume.real A * (1 / (2 * l)) := by
  have h1 : IntegrableOn (fun y => ‖w y‖) A := ((growth_integrableOn hw hR).mono_set hsub).norm
  have h2 : IntegrableOn (fun y => ‖w y‖ ^ 2) (Metric.ball (0 : Space3) R) := (hw.1 R hR).norm.integrable_sq
  have h3 : IntegrableOn (fun y => ‖w y‖ ^ 2) A := h2.mono_set hsub
  have hAf : volume A ≠ ⊤ := ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have h4 : IntegrableOn (fun _ : Space3 => 1 / (2 * l)) A := integrableOn_const hAf
  have h5 : ∫ y in A, ‖w y‖ ≤ ∫ y in A, (l / 2 * ‖w y‖ ^ 2 + 1 / (2 * l)) := by
    refine setIntegral_mono h1 ((h3.const_mul _).add h4) fun y => ?_
    have h6 : l / 2 * ‖w y‖ ^ 2 + 1 / (2 * l) - ‖w y‖ = (l * ‖w y‖ - 1) ^ 2 / (2 * l) := by
      field_simp
      ring
    have h7 : 0 ≤ (l * ‖w y‖ - 1) ^ 2 / (2 * l) := by positivity
    change ‖w y‖ ≤ l / 2 * ‖w y‖ ^ 2 + 1 / (2 * l)
    linarith
  have h8 : ∫ y in A, ‖w y‖ ^ 2 ≤ (C * (1 + R ^ d)) ^ 2 :=
    (setIntegral_mono_set h2 (Eventually.of_forall fun y => by positivity) hsub.eventuallyLE).trans (hw.2 R hR)
  rw [integral_add (h3.const_mul _) h4, integral_const_mul, setIntegral_const, smul_eq_mul] at h5
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ l / 2 by positivity)
  linarith

/-! ### The mean value property -/

lemma continuous_ker_smul (ε : ℝ) (x₀ : Space3) (i : Fin 3) :
    Continuous (fun y => ker ε x₀ y • basis3 i) := (continuous_ker ε x₀).smul continuous_const

lemma compact_ker_smul {ε : ℝ} (hε : 0 < ε) (x₀ : Space3) (i : Fin 3) :
    HasCompactSupport (fun y => ker ε x₀ y • basis3 i) :=
  HasCompactSupport.intro (isCompact_closedBall x₀ ε) fun y hy => by simp [ker_eq_zero hε hy]

/-- The averages against the kernels do not depend on the radius. -/
lemma average_eq {w : Space3 → Space3} (hw : LocallyIntegrable w volume)
    (hdiv : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ y : Space3, inner ℝ (w y) (gradScalar φ y) = 0)
    (horth : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ (w y) (η y) = 0)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (x₀ : Space3) (i : Fin 3) :
    ∫ y, inner ℝ (w y) (ker ε x₀ y • basis3 i) = ∫ y, inner ℝ (w y) (ker R x₀ y • basis3 i) := by
  have hb := pot_sub_test hε hR x₀
  have hg : IsSmoothCompactScalar (partialDerivScalar i fun y => pot ε x₀ y - pot R x₀ y) :=
    ⟨contDiff_pd hb.1 i, hasCompactSupport_pd hb.2 i⟩
  have ht := laplacian_basis_sub_grad_test hb i
  have h1 := horth _ ht
  have h2 := hdiv _ hg
  have h3 : ∀ y, inner ℝ (w y) (ker ε x₀ y • basis3 i) - inner ℝ (w y) (ker R x₀ y • basis3 i) =
      inner ℝ (w y) (laplacianScalar (fun y => pot ε x₀ y - pot R x₀ y) y • basis3 i -
        gradScalar (partialDerivScalar i fun y => pot ε x₀ y - pot R x₀ y) y) +
      inner ℝ (w y) (gradScalar (partialDerivScalar i fun y => pot ε x₀ y - pot R x₀ y) y) := by
    intro y
    rw [← inner_add_right, sub_add_cancel, laplacianScalar_sub (contDiff_pot ε x₀) (contDiff_pot R x₀),
      laplacian_pot, laplacian_pot, sub_smul, inner_sub_right]
  rw [← sub_eq_zero, ← integral_sub (integrable_pair hw (continuous_ker_smul ε x₀ i) (compact_ker_smul hε x₀ i))
    (integrable_pair hw (continuous_ker_smul R x₀ i) (compact_ker_smul hR x₀ i)),
    integral_congr_ae (Eventually.of_forall h3),
    integral_add (integrable_pair hw ht.1.1.continuous ht.1.2)
      (integrable_pair hw (continuous_gradScalar_of_smooth hg.1) (hasCompactSupport_gradScalar hg)), h1, h2, add_zero]

lemma volume_real_closedBall (x₀ : Space3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x₀ r) = r ^ 3 * volume.real (Metric.ball (0 : Space3) 1) := by
  rw [Measure.addHaar_real_closedBall volume x₀ hr]
  simp

lemma tendsto_growth_ratio {d : ℝ} (hd1 : d < 1) :
    Tendsto (fun R : ℝ => R⁻¹ * (1 + (2 * R) ^ d)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => R⁻¹ + 2 ^ d * R ^ (-(1 - d))) atTop (𝓝 (0 + 2 ^ d * 0)) :=
    tendsto_inv_atTop_zero.add ((tendsto_rpow_neg_atTop (by linarith)).const_mul _)
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [Real.mul_rpow (by norm_num) hR.le, show -(1 - d) = d - 1 by ring, Real.rpow_sub_one hR.ne']
  field_simp

/-- All averages against the kernels vanish. -/
lemma average_zero {d C : ℝ} (hd1 : d < 1) {w : Space3 → Space3} (hw : LocGrowth d C w)
    (hdiv : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ y : Space3, inner ℝ (w y) (gradScalar φ y) = 0)
    (horth : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ (w y) (η y) = 0)
    {ε : ℝ} (hε : 0 < ε) (x₀ : Space3) (i : Fin 3) :
    ∫ y, inner ℝ (w y) (ker ε x₀ y • basis3 i) = 0 := by
  have hloc := growth_locallyIntegrable hw
  obtain ⟨M, hM0, hM⟩ := exists_kern_bound
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Space3) 1) := ⟨_, rfl⟩
  have hb : ‖basis3 i‖ = 1 := by simp [basis3]
  have hlim : Tendsto (fun R : ℝ => M * (C ^ 2 / 2 * (R⁻¹ * (1 + (2 * R) ^ d)) ^ 2 + V / 2 * R⁻¹)) atTop
      (𝓝 (M * (C ^ 2 / 2 * 0 ^ 2 + V / 2 * 0))) :=
    ((((tendsto_growth_ratio hd1).pow 2).const_mul _).add (tendsto_inv_atTop_zero.const_mul _)).const_mul _
  have hle : |∫ y, inner ℝ (w y) (ker ε x₀ y • basis3 i)| ≤ M * (C ^ 2 / 2 * 0 ^ 2 + V / 2 * 0) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (‖x₀‖ + 1)] with R hR
    have hR0 : 0 < R := by linarith [norm_nonneg x₀]
    rw [average_eq hloc hdiv horth hε hR0 x₀ i]
    have hsub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : Space3) (2 * R) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      have := norm_add_le (y - x₀) x₀
      rw [sub_add_cancel] at this
      linarith
    have h1 := (pair_bound (M := R⁻¹ ^ 3 * M) Metric.isClosed_closedBall.measurableSet hloc.aestronglyMeasurable
      (hloc.integrableOn_isCompact (isCompact_closedBall x₀ R)) (continuous_ker_smul R x₀ i)
      (fun y => by
        rw [norm_smul, hb, mul_one]
        exact ker_bound hM hR0 x₀ y)
      (fun y hy => by rw [ker_eq_zero hR0 hy, zero_smul])).2
    have h2 := growth_integral_norm_le hw (R := 2 * R) (l := R) (by linarith) hR0 hsub
    rw [volume_real_closedBall x₀ hR0.le, ← hV] at h2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
    field_simp
  have h0 : M * (C ^ 2 / 2 * 0 ^ 2 + V / 2 * 0) = 0 := by ring
  rw [h0] at hle
  exact abs_nonpos_iff.1 hle

lemma average_zero_vec {w : Space3 → Space3} (hw : LocallyIntegrable w volume) {ε : ℝ} (hε : 0 < ε) (x₀ : Space3)
    (h : ∀ i : Fin 3, ∫ y, inner ℝ (w y) (ker ε x₀ y • basis3 i) = 0) : ∫ y, ker ε x₀ y • w y = 0 := by
  have hc : HasCompactSupport (ker ε x₀) :=
    HasCompactSupport.intro (isCompact_closedBall x₀ ε) fun y hy => ker_eq_zero hε hy
  have hi : Integrable fun y => ker ε x₀ y • w y :=
    hw.integrable_smul_left_of_hasCompactSupport (continuous_ker ε x₀) hc
  ext i
  have h1 := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).integral_comp_comm hi
  change (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) (∫ y, ker ε x₀ y • w y) = 0
  rw [← h1, ← h i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [basis3, real_inner_smul_right, EuclideanSpace.inner_single_right]

/-- A locally integrable field whose averages against all kernels vanish is zero almost everywhere. -/
lemma ae_zero_of_average_zero {w : Space3 → Space3} (hw : LocallyIntegrable w volume)
    (h : ∀ (ε : ℝ) (x₀ : Space3), 0 < ε → ∫ y, ker ε x₀ y • w y = 0) : w =ᵐ[volume] fun _ => 0 := by
  obtain ⟨M, hM0, hM⟩ := exists_kern_bound
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Space3) 1) := ⟨_, rfl⟩
  have hV0 : 0 < V := by
    rw [hV]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure Space3)).ae_tendsto_average_norm_sub hw] with x₀ hx₀
  have h1 := hx₀.comp (Besicovitch.tendsto_filterAt volume x₀)
  have h2 := tendsto_integral_smul_of_tendsto_average_norm_sub (μ := (volume : Measure Space3))
    (g := fun (ε : ℝ) (y : Space3) => kerMass⁻¹ * ker ε x₀ y) (|kerMass⁻¹| * M * V) h1
    (Eventually.of_forall fun ε => hw.integrableOn_isCompact (isCompact_closedBall x₀ ε)) ?_ ?_ ?_
  · refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [mul_smul]
    rw [integral_smul, h ε x₀ hε, smul_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [integral_const_mul, integral_ker hε, inv_mul_cancel₀ kerMass_ne_zero]
  · filter_upwards [self_mem_nhdsWithin] with ε hε y hy
    by_contra hy'
    exact hy (by simp only [ker_eq_zero hε hy', mul_zero])
  · filter_upwards [self_mem_nhdsWithin] with ε hε y
    have hε' : 0 < ε := hε
    rw [volume_real_closedBall x₀ hε'.le, ← hV, abs_mul]
    refine (mul_le_mul_of_nonneg_left (ker_bound hM hε' x₀ y) (abs_nonneg _)).trans (le_of_eq ?_)
    field_simp

end HeatTests

/-- A weakly divergence-free field of growth `R^d`, `d < 1`, that is orthogonal to all smooth compactly supported
solenoidal fields vanishes. -/
theorem solenoidal_liouville (d C : ℝ) (hd : 0 < d) (hd1 : d < 1) (hC : 0 ≤ C) (w : Space3 → Space3)
    (hw : LocGrowth d C w)
    (hdiv : ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ → ∫ y : Space3, inner ℝ (w y) (gradScalar φ y) = 0)
    (horth : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ (w y) (η y) = 0) :
    w =ᵐ[volume] fun _ => 0 := by
  have hloc := HeatTests.growth_locallyIntegrable hw
  exact HeatTests.ae_zero_of_average_zero hloc fun ε x₀ hε =>
    HeatTests.average_zero_vec hloc hε x₀ fun i => HeatTests.average_zero hd1 hw hdiv horth hε x₀ i

namespace HeatTests

/-! ### The heat equation for the pairings with translated tests -/

/-- The pairing with the translate by `x` of a test field. -/
noncomputable def pairT (w ζ : Space3 → Space3) (x : Space3) : ℝ := ∫ y, inner ℝ (w y) (ζ (y - x))

lemma pairT_growth {d C r M : ℝ} (hd : 0 < d) (hd1 : d < 1) (hr : 0 < r) (hM0 : 0 ≤ M) {ζ : Space3 → Space3}
    (hζ : Continuous ζ) (hM : ∀ z, ‖ζ z‖ ≤ M) (hz : ∀ z, r < ‖z‖ → ζ z = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : Space3 → Space3, LocGrowth d C w → ∀ x, |pairT w ζ x| ≤ K * (1 + ‖x‖) := by
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Space3) 1) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  refine ⟨M * ((C ^ 2 + r ^ 3 * V) / 2) * (3 + r), by positivity, fun w hw x => ?_⟩
  have hloc := growth_locallyIntegrable hw
  have hx := norm_nonneg x
  obtain ⟨R, hR⟩ : ∃ R, R = ‖x‖ + r + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by linarith
  have hsub : Metric.closedBall x r ⊆ Metric.ball (0 : Space3) R := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_add_le (y - x) x
    rw [sub_add_cancel] at this
    linarith
  have h1 := (pair_bound (ζ := fun y => ζ (y - x)) (M := M) Metric.isClosed_closedBall.measurableSet
    hloc.aestronglyMeasurable (hloc.integrableOn_isCompact (isCompact_closedBall x r))
    (hζ.comp (continuous_id.sub continuous_const)) (fun y => hM _)
    (fun y hy => hz _ (by rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hy))).2
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + R ^ d := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have h2 := growth_integral_norm_le hw (R := R) (l := q⁻¹) (by linarith) (inv_pos.2 hq0) hsub
  rw [volume_real_closedBall x hr.le, ← hV, ← hq] at h2
  have h3 : q⁻¹ / 2 * (C * q) ^ 2 + r ^ 3 * V * (1 / (2 * q⁻¹)) = (C ^ 2 + r ^ 3 * V) / 2 * q := by
    field_simp
  have h4 : q ≤ (3 + r) * (1 + ‖x‖) := by
    have h5 : R ^ d ≤ R := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR1 hd1.le
    have h6 : 0 ≤ r * ‖x‖ := by positivity
    rw [hq]
    nlinarith
  rw [h3] at h2
  calc |pairT w ζ x| ≤ M * ∫ y in Metric.closedBall x r, ‖w y‖ := h1
    _ ≤ M * ((C ^ 2 + r ^ 3 * V) / 2 * q) := mul_le_mul_of_nonneg_left h2 hM0
    _ ≤ M * ((C ^ 2 + r ^ 3 * V) / 2 * ((3 + r) * (1 + ‖x‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hM0
    _ = _ := by ring

/-- The pairings are Lipschitz in the translation on every ball, uniformly over the growth class. -/
lemma pairT_lipschitz {d C : ℝ} {ζ : Space3 → Space3} (hζ : IsSmoothCompactVec ζ) (R : ℝ) :
    ∃ K : NNReal, ∀ w : Space3 → Space3, LocGrowth d C w →
      LipschitzOnWith K (pairT w ζ) (Metric.closedBall (0 : Space3) R) := by
  obtain ⟨r, M, hr, hM0, hM, hz⟩ := exists_bounds hζ.1.continuous hζ.2
  obtain ⟨Λ, hΛ⟩ := hζ.1.lipschitzWith_of_hasCompactSupport hζ.2 (by simp)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = |R| + r + 1 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 / 2 * (C * (1 + ρ ^ d)) ^ 2 +
    volume.real (Metric.ball (0 : Space3) ρ) * (1 / (2 * 1)) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  refine ⟨Λ * J.toNNReal, fun w hw => LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_⟩
  have hloc := growth_locallyIntegrable hw
  rw [mem_closedBall_zero_iff] at hx hx'
  have hzero : ∀ y, y ∉ Metric.ball (0 : Space3) ρ → ∀ a : Space3, ‖a‖ ≤ R → ζ (y - a) = 0 := by
    intro y hy a ha
    rw [mem_ball_zero_iff, not_lt] at hy
    refine hz _ ?_
    have := norm_sub_norm_le y a
    linarith [le_abs_self R]
  have hs := shift_vec hζ x
  have hs' := shift_vec hζ x'
  have h1 := (pair_bound (ζ := fun y => ζ (y - x) - ζ (y - x')) (M := Λ * dist x x')
    Metric.isOpen_ball.measurableSet hloc.aestronglyMeasurable (growth_integrableOn hw hρ0)
    (hs.1.continuous.sub hs'.1.continuous)
    (fun y => by
      have := hΛ.dist_le_mul (y - x) (y - x')
      rwa [dist_eq_norm, dist_sub_left] at this)
    (fun y hy => by rw [hzero y hy x hx, hzero y hy x' hx', sub_zero])).2
  have h2 := growth_integral_norm_le hw hρ0 one_pos subset_rfl
  rw [← hJ] at h2
  have h3 : pairT w ζ x - pairT w ζ x' = ∫ y, inner ℝ (w y) (ζ (y - x) - ζ (y - x')) := by
    unfold pairT
    rw [← integral_sub (integrable_pair hloc hs.1.continuous hs.2) (integrable_pair hloc hs'.1.continuous hs'.2)]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [inner_sub_right])
  rw [Real.dist_eq, h3]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hJ0]
  ring

/-- The product of a test in time and a solenoidal test in space, put into the weak equation. -/
lemma product_test {σ S : ℝ} {w : ℝ → Space3 → Space3}
    (hloc : ∀ s ∈ Set.Icc σ S, LocallyIntegrable (w s) volume)
    (heq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
      (∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) →
      ∫ s in Set.Ioo σ S, ∫ y : Space3,
        -inner ℝ (w s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) = 0)
    {η : Space3 → Space3} (hη : IsSmoothCompactSolenoidal η) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρt : tsupport ρ ⊆ Set.Ioo σ S) :
    ∫ s in Set.Ioo σ S, (deriv ρ s * (∫ y, inner ℝ (w s y) (η y)) +
      ρ s * ∫ y, inner ℝ (w s y) (laplacianVec η y)) = 0 := by
  have hη' := laplacianVec_test hη
  have h1 := heq (fun p => ρ p.1 • η p.2) ((hρ.comp contDiff_fst).smul (hη.1.1.comp contDiff_snd))
    (HasCompactSupport.intro (hρc.isCompact.prod hη.1.2.isCompact) fun p hp => by
      rw [Set.mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · simp only [image_eq_zero_of_notMem_tsupport hp, zero_smul]
      · simp only [image_eq_zero_of_notMem_tsupport hp, smul_zero])
    (by
      have hsub : tsupport (fun p : ℝ × Space3 => ρ p.1 • η p.2) ⊆ tsupport ρ ×ˢ Set.univ := by
        refine closure_minimal (fun p hp => ⟨?_, Set.mem_univ _⟩) ((isClosed_tsupport ρ).prod isClosed_univ)
        by_contra h
        exact hp (by simp only [image_eq_zero_of_notMem_tsupport h, zero_smul])
      exact hsub.trans (Set.prod_mono hρt subset_rfl))
    (fun s y => by
      change divVec (fun x => ρ s • η x) y = 0
      rw [divVec_smul hη.1.1, hη.2, mul_zero])
  have h2 : ∀ s ∈ Set.Ioo σ S, (∫ y : Space3, -inner ℝ (w s y) (timeDerivVec (fun p => ρ p.1 • η p.2) s y +
      laplacianVec (fun x => (fun p : ℝ × Space3 => ρ p.1 • η p.2) (s, x)) y)) =
      -(deriv ρ s * (∫ y, inner ℝ (w s y) (η y)) + ρ s * ∫ y, inner ℝ (w s y) (laplacianVec η y)) := by
    intro s hs
    have hl := hloc s (Set.Ioo_subset_Icc_self hs)
    have h3 : ∀ y, -inner ℝ (w s y) (timeDerivVec (fun p => ρ p.1 • η p.2) s y +
        laplacianVec (fun x => (fun p : ℝ × Space3 => ρ p.1 • η p.2) (s, x)) y) =
        -(deriv ρ s * inner ℝ (w s y) (η y) + ρ s * inner ℝ (w s y) (laplacianVec η y)) := by
      intro y
      have h4 : timeDerivVec (fun p => ρ p.1 • η p.2) s y = deriv ρ s • η y :=
        ((differentiable_of_smooth hρ s).hasDerivAt.smul_const (η y)).deriv
      have h5 : laplacianVec (fun x => (fun p : ℝ × Space3 => ρ p.1 • η p.2) (s, x)) y = ρ s • laplacianVec η y :=
        laplacianVec_smul hη.1.1 (ρ s) y
      rw [h4, h5, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [integral_congr_ae (Eventually.of_forall h3), integral_neg,
      integral_add ((integrable_pair hl hη.1.1.continuous hη.1.2).const_mul _)
        ((integrable_pair hl hη'.1.1.continuous hη'.1.2).const_mul _), integral_const_mul, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo h2, integral_neg, neg_eq_zero] at h1
  exact h1

/-- Upper bound for the pairings of a weak solution with zero initial value, by the maximum principle. -/
lemma pairT_nonpos {σ S d C : ℝ} (hσS : σ < S) (hd : 0 < d) (hd1 : d < 1)
    {w : ℝ → Space3 → Space3} (hw : ∀ s ∈ Set.Icc σ S, LocGrowth d C (w s))
    (hcont : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (w s y) (η y)) (Set.Icc σ S))
    (heq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
      (∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) →
      ∫ s in Set.Ioo σ S, ∫ y : Space3,
        -inner ℝ (w s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) = 0)
    (hzero : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ (w σ y) (η y) = 0)
    {η : Space3 → Space3} (hη : IsSmoothCompactSolenoidal η) :
    ∀ s ∈ Set.Ioo σ S, ∀ x, pairT (w s) η x ≤ 0 := by
  have hloc : ∀ s ∈ Set.Icc σ S, LocallyIntegrable (w s) volume := fun s hs => growth_locallyIntegrable (hw s hs)
  obtain ⟨r, M, hr, hM0, hM, hz⟩ := exists_bounds hη.1.1.continuous hη.1.2
  obtain ⟨K, hK0, hK⟩ := pairT_growth (C := C) hd hd1 hr hM0 hη.1.1.continuous hM hz
  refine heat_max (fun s x => pairT (w s) η x) (fun i s x => pairT (w s) (negD i η) x)
    (fun i s x => pairT (w s) (negD i (negD i η)) x) K hK0 (fun R => ?_)
    (fun s hs x => (le_abs_self _).trans (hK (w s) (hw s hs) x)) (fun x => (hzero _ (shift_test hη x)).le)
    (fun s hs x => ?_)
    (fun s hs i x t => hasDerivAt_pair (hloc s (Set.Ioo_subset_Icc_self hs)) hη.1 i x t)
    (fun s hs i x t => hasDerivAt_pair (hloc s (Set.Ioo_subset_Icc_self hs)) (negD_vec hη.1 i) i x t)
  · obtain ⟨Λ, hΛ⟩ := pairT_lipschitz (d := d) (C := C) hη.1 R
    exact continuousOn_prod_of_continuousOn_lipschitzOnWith' _ Λ (fun s hs => hΛ (w s) (hw s hs))
      fun x _ => hcont _ (shift_test hη x)
  · have hx := shift_test hη x
    have h1 := hasDerivAt_of_weak hσS (hcont _ hx) (hcont _ (laplacianVec_test hx))
      (fun ρ hρ hρc hρt => product_test hloc heq hx hρ hρc hρt) s hs
    refine h1.congr_deriv ?_
    have hl := hloc s (Set.Ioo_subset_Icc_self hs)
    unfold pairT
    rw [← integral_finsetSum _ fun i _ => integrable_pair hl
      (shift_vec (negD_vec (negD_vec hη.1 i) i) x).1.continuous (shift_vec (negD_vec (negD_vec hη.1 i) i) x).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [laplacianVec_shift, ← sum_negD_negD hη.1, inner_sum]

end HeatTests

/-- Uniqueness for the heat equation tested against solenoidal fields, in the class of growth `R^d`, `d < 1`. -/
theorem heat_uniqueness (σ S d C : ℝ) (hσS : σ < S) (hd : 0 < d) (hd1 : d < 1) (hC : 0 ≤ C)
    (w : ℝ → Space3 → Space3) (hw : ∀ s ∈ Set.Icc σ S, LocGrowth d C (w s))
    (hdiv : ∀ s ∈ Set.Icc σ S, ∀ φ : Space3 → ℝ, IsSmoothCompactScalar φ →
      ∫ y : Space3, inner ℝ (w s y) (gradScalar φ y) = 0)
    (hcont : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η →
      ContinuousOn (fun s : ℝ => ∫ y : Space3, inner ℝ (w s y) (η y)) (Set.Icc σ S))
    (heq : ∀ η : ℝ × Space3 → Space3, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo σ S ×ˢ (Set.univ : Set Space3) →
      (∀ s : ℝ, ∀ y : Space3, divVec (fun x => η (s, x)) y = 0) →
      ∫ s in Set.Ioo σ S, ∫ y : Space3,
        -inner ℝ (w s y) (timeDerivVec η s y + laplacianVec (fun x => η (s, x)) y) = 0)
    (hzero : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∫ y : Space3, inner ℝ (w σ y) (η y) = 0) :
    ∀ s ∈ Set.Icc σ S, w s =ᵐ[volume] fun _ => 0 := by
  have hopen : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∀ s ∈ Set.Ioo σ S,
      ∫ y : Space3, inner ℝ (w s y) (η y) = 0 := by
    intro η hη s hs
    have h1 := HeatTests.pairT_nonpos hσS hd hd1 hw hcont heq hzero hη s hs 0
    have h2 := HeatTests.pairT_nonpos hσS hd hd1 hw hcont heq hzero (HeatTests.smul_test hη (-1)) s hs 0
    simp only [HeatTests.pairT, sub_zero, real_inner_smul_right, integral_const_mul] at h1 h2
    linarith
  have hall : ∀ η : Space3 → Space3, IsSmoothCompactSolenoidal η → ∀ s ∈ Set.Icc σ S,
      ∫ y : Space3, inner ℝ (w s y) (η y) = 0 := by
    intro η hη
    have h1 : Set.EqOn (fun s : ℝ => ∫ y : Space3, inner ℝ (w s y) (η y)) (fun _ => 0) (Set.Ioo σ S) :=
      fun s hs => hopen η hη s hs
    exact fun s hs => h1.of_subset_closure (hcont η hη) continuousOn_const Set.Ioo_subset_Icc_self
      (closure_Ioo hσS.ne).ge hs
  exact fun s hs => solenoidal_liouville d C hd hd1 hC (w s) (hw s hs) (hdiv s hs) fun η hη => hall η hη s hs

end NavierStokesPrevalence
